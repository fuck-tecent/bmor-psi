import Conjectures.Tfc.Route255.Continuity
import Conjectures.Tfc.Route255.Cert
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace Route255Linearize

open MeasureTheory Filter Topology Real
open scoped BigOperators ENNReal InnerProductSpace
open Route255Helpers Route255Banach Route255CertData Route255Cert

/-! ### Section 1: Finite Measure Instance and Exact Linearization Weight phiStar -/

instance instIsFiniteMeasureMu : IsFiniteMeasure mu := by
  constructor
  dsimp only [mu]
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∀ t : ISet, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2)) ≤
      ENNReal.ofReal (2 / Real.pi) := by
    intro t
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : 1 - (t.val) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t.val]
    have hrt : Real.sqrt (1 - (t.val) ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - (t.val) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
        _ = 1 := Real.sqrt_one
    nlinarith [div_pos zero_lt_two Real.pi_pos]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_const]
  have hvol : ((volume : Measure ℝ).comap (Subtype.val : ISet → ℝ)) Set.univ < ∞ := by
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol

noncomputable def phiStar (t : ISet) : ℝ :=
  15 * vFun t * (yStarField t) ^ 2 / (1 + 5 * (vFun t) ^ 4 * (yStarField t) ^ 4)

lemma continuous_phiStar : Continuous phiStar := by
  have hv : Continuous vFun := (continuous_const.add continuous_subtype_val).div_const 2
  have hy : Continuous yStarField := yStarField.continuous
  have hnum : Continuous (fun t : ISet => 15 * vFun t * (yStarField t) ^ 2) :=
    (continuous_const.mul hv).mul (hy.pow 2)
  have hden : Continuous (fun t : ISet => 1 + 5 * (vFun t) ^ 4 * (yStarField t) ^ 4) :=
    continuous_const.add ((continuous_const.mul (hv.pow 4)).mul (hy.pow 4))
  exact hnum.div hden (fun t => by positivity)

lemma vFun_bounds (t : ISet) : 0 ≤ vFun t ∧ vFun t ≤ 1 := by
  dsimp only [vFun]
  exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩

lemma wFun_v_WStar (t : ISet) : wFun (vFun t * WStarField t) = vFun t * yStarField t := by
  have heq : vFun t * WStarField t = (vFun t * yStarField t) + (vFun t * yStarField t) ^ 5 := by
    rw [WStar_eq t]; ring
  rw [heq]; exact w_g (vFun t * yStarField t)

lemma phiStar_bounds (t : ISet) : 0 ≤ phiStar t ∧ phiStar t < 17 / 3 := by
  obtain ⟨hv0, hv1⟩ := vFun_bounds t
  by_cases hvz : vFun t = 0
  · dsimp only [phiStar]; rw [hvz]; norm_num
  · have hv_pos : 0 < vFun t := lt_of_le_of_ne hv0 (Ne.symm hvz)
    obtain ⟨hb1, hb2⟩ := WStar_box t
    have hzb : |vFun t * WStarField t| ≤ bOfV (vFun t) := by
      dsimp only [bOfV]
      by_cases hve1 : vFun t = 1
      · rw [if_pos hve1]; linarith
      · rw [if_neg hve1]
        refine le_min (by linarith) ?_
        have h1m : 0 < 1 - vFun t := by linarith [lt_of_le_of_ne hv1 hve1]
        rw [le_div_iff₀ h1m]
        have hmul : |vFun t * WStarField t| * (1 - vFun t) = vFun t * |(1 - vFun t) * WStarField t| := by
          rw [abs_mul, abs_mul, abs_of_pos hv_pos, abs_of_pos h1m]; ring
        rw [hmul]
        nlinarith
    have hsb := slope_bound_17_3 hv_pos hv1 hzb
    have hpeq : phiStar t =
        (15 / vFun t) * ((wFun (vFun t * WStarField t)) ^ 2 / (1 + 5 * (wFun (vFun t * WStarField t)) ^ 4)) := by
      rw [wFun_v_WStar t]
      dsimp only [phiStar]
      have hden : 1 + 5 * (vFun t) ^ 4 * (yStarField t) ^ 4 ≠ 0 := by positivity
      have hden2 : 1 + 5 * (vFun t * yStarField t) ^ 4 ≠ 0 := by positivity
      field_simp [hvz, hden, hden2]
    rw [hpeq]
    exact hsb

lemma abs_phiStar_le (t : ISet) : |phiStar t| ≤ 17 / 3 := by
  obtain ⟨h0, h1⟩ := phiStar_bounds t
  rw [abs_of_nonneg h0]; linarith

private lemma len_phMultEx : phMultEx.length = 95 := by
  rw [phMultEx, length_umulList Aph Amult (by decide) (by decide)]; decide

lemma ph_mult_err : l1Norm (fun k => qApSeq k - bmul phSeq multApSeq k) ≤ 6 / 10000 := by
  have hrew : bmul phSeq multApSeq = ofU phMultEx (Dp * Dm) := bmul_ofU Aph Amult (by decide) (by decide)
  rw [hrew]
  exact le_trans (l1Norm_sub_ofU_le Aq phMultEx Dm (Dp * Dm) Dp 1 (by decide) (by decide) (by decide)
    (by decide) (by rw [len_phMultEx]; decide) cert_ph_mult) (by dsimp only [Dm, Dp]; norm_num)

lemma abs_phiStar_sub_phSeq (t : ISet) : |phiStar t - evalB phSeq t| ≤ 18 / 10000 := by
  obtain ⟨hv0, hv1⟩ := vFun_bounds t
  set v := vFun t
  set y1 := yStarField t
  set y0 := evalB b0Seq t
  have hy1_b := yStar_bounds t
  have hy_diff : |y1 - y0| ≤ 3 / 100000 := by
    have heq : y1 - y0 = evalB (fun k => bStar k - b0Seq k) t := by
      change evalB bStar t - evalB b0Seq t = _
      exact (evalB_sub isL1_bStar (isL1_ofU Ab0 Db) t).symm
    rw [heq]
    exact le_trans (abs_evalB_le (isL1_sub isL1_bStar (isL1_ofU Ab0 Db)) t) bStar_sub_b0_le
  have hy0_b : 0 ≤ y0 ∧ y0 ≤ 1 := by
    rw [abs_le] at hy_diff
    exact ⟨by linarith, by linarith⟩
  have hmult_eval : evalB multTrueSeq t = 1 + 5 * v ^ 4 * y0 ^ 4 := by
    have hm_eq : multTrueSeq = fun k => oneSeq k + 5 * bmul v4Seq (bpow b0Seq 4) k := rfl
    rw [hm_eq, evalB_add isL1_oneSeq (isL1_smul 5 (isL1_bmul (isL1_ofU Av4 256) (isL1_bpow (isL1_ofU Ab0 Db) 4))),
      evalB_oneSeq, evalB_smul, evalB_bmul (isL1_ofU Av4 256) (isL1_bpow (isL1_ofU Ab0 Db) 4),
      evalB_bpow (isL1_ofU Ab0 Db) t 4]
    have hv4 : evalB v4Seq t = v ^ 4 := by
      have hv4_eq : v4Seq = ofU [42, 48, 27, 8, 1] 256 := rfl
      rw [hv4_eq, ← bpow_vSeq_four, evalB_bpow (isL1_ofU [2, 1] 4) t 4, evalB_vSeq]
    rw [hv4]; ring
  have hq_eval : evalB qTrueSeq t = 15 * v * y0 ^ 2 := by
    have hq_eq : qTrueSeq = fun k => 15 * bmul vSeq (bpow b0Seq 2) k := rfl
    rw [hq_eq, evalB_smul, evalB_bmul (isL1_ofU Av 4) (isL1_bpow (isL1_ofU Ab0 Db) 2),
      evalB_vSeq', evalB_bpow (isL1_ofU Ab0 Db) t 2]; ring
  set phi0 : ℝ := 15 * v * y0 ^ 2 / (1 + 5 * v ^ 4 * y0 ^ 4)
  have hpart1 : |phiStar t - phi0| ≤ 9 / 10000 := by
    dsimp only [phiStar, phi0]
    have hd1 : 0 < 1 + 5 * v ^ 4 * y1 ^ 4 := by positivity
    have hd0 : 0 < 1 + 5 * v ^ 4 * y0 ^ 4 := by positivity
    have hfac : 15 * v * y1 ^ 2 / (1 + 5 * v ^ 4 * y1 ^ 4) -
        15 * v * y0 ^ 2 / (1 + 5 * v ^ 4 * y0 ^ 4) =
        15 * v * (y1 - y0) * (y1 + y0) * (1 - 5 * v ^ 4 * y1 ^ 2 * y0 ^ 2) /
          ((1 + 5 * v ^ 4 * y1 ^ 4) * (1 + 5 * v ^ 4 * y0 ^ 4)) := by
      field_simp [hd1.ne', hd0.ne']; ring
    rw [hfac, abs_div, abs_of_pos (mul_pos hd1 hd0), div_le_iff₀ (mul_pos hd1 hd0)]
    have hmid : |1 - 5 * v ^ 4 * y1 ^ 2 * y0 ^ 2| ≤ (1 + 5 * v ^ 4 * y1 ^ 4) * (1 + 5 * v ^ 4 * y0 ^ 4) := by
      rw [abs_le]
      have hsq : 0 ≤ 5 * v ^ 4 * (y1 ^ 2 - y0 ^ 2) ^ 2 := by positivity
      have hnn : 0 ≤ 25 * v ^ 8 * y1 ^ 4 * y0 ^ 4 := by positivity
      have hnn2 : 0 ≤ 5 * v ^ 4 * y1 ^ 2 * y0 ^ 2 := by positivity
      have hnn3 : 0 ≤ 5 * v ^ 4 * y1 ^ 4 := by positivity
      have hnn4 : 0 ≤ 5 * v ^ 4 * y0 ^ 4 := by positivity
      constructor <;> nlinarith
    have hpre : |15 * v * (y1 - y0) * (y1 + y0)| ≤ 9 / 10000 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15),
        abs_of_nonneg hv0, abs_of_nonneg (by linarith : 0 ≤ y1 + y0)]
      have hsum2 : y1 + y0 ≤ 2 := by linarith
      have h1 : 15 * v * |y1 - y0| ≤ 15 * 1 * (3 / 100000) := by
        have hv_abs : v * |y1 - y0| ≤ 1 * (3 / 100000) :=
          mul_le_mul hv1 hy_diff (abs_nonneg _) (by norm_num)
        linarith
      nlinarith [abs_nonneg (y1 - y0)]
    rw [abs_mul]
    exact mul_le_mul hpre hmid (abs_nonneg _) (by norm_num)
  have hpart2 : |phi0 - evalB phSeq t| ≤ 9 / 10000 := by
    have hd0 : 1 ≤ evalB multTrueSeq t := by rw [hmult_eval]; nlinarith [show 0 ≤ 5 * v ^ 4 * y0 ^ 4 by positivity]
    have heq : phi0 - evalB phSeq t =
        (evalB qTrueSeq t - evalB phSeq t * evalB multTrueSeq t) / evalB multTrueSeq t := by
      dsimp only [phi0]; rw [hq_eval, hmult_eval]
      have hpos : (0 : ℝ) < 1 + 5 * v ^ 4 * y0 ^ 4 := by positivity
      field_simp [hpos.ne']
    rw [heq, abs_div, abs_of_pos (by linarith : 0 < evalB multTrueSeq t)]
    refine le_trans (div_le_self (abs_nonneg _) hd0) ?_
    have hseq : evalB qTrueSeq t - evalB phSeq t * evalB multTrueSeq t =
        evalB (fun k => (qTrueSeq k - qApSeq k) + (qApSeq k - bmul phSeq multApSeq k) +
          bmul phSeq (fun j => multApSeq j - multTrueSeq j) k) t := by
      rw [evalB_add (isL1_add (isL1_sub isL1_qTrue (isL1_ofU Aq Dm))
            (isL1_sub (isL1_ofU Aq Dm) (isL1_bmul (isL1_ofU Aph Dp) (isL1_ofU Amult Dm))))
          (isL1_bmul (isL1_ofU Aph Dp) (isL1_sub (isL1_ofU Amult Dm) isL1_multTrue)),
        evalB_add (isL1_sub isL1_qTrue (isL1_ofU Aq Dm))
          (isL1_sub (isL1_ofU Aq Dm) (isL1_bmul (isL1_ofU Aph Dp) (isL1_ofU Amult Dm))),
        evalB_sub isL1_qTrue (isL1_ofU Aq Dm),
        evalB_sub (isL1_ofU Aq Dm) (isL1_bmul (isL1_ofU Aph Dp) (isL1_ofU Amult Dm)),
        evalB_bmul (isL1_ofU Aph Dp) (isL1_ofU Amult Dm),
        evalB_bmul (isL1_ofU Aph Dp) (isL1_sub (isL1_ofU Amult Dm) isL1_multTrue),
        evalB_sub (isL1_ofU Amult Dm) isL1_multTrue]
      ring
    rw [hseq]
    have hb0 := abs_evalB_le (isL1_add (isL1_add (isL1_sub isL1_qTrue (isL1_ofU Aq Dm))
        (isL1_sub (isL1_ofU Aq Dm) (isL1_bmul (isL1_ofU Aph Dp) (isL1_ofU Amult Dm))))
      (isL1_bmul (isL1_ofU Aph Dp) (isL1_sub (isL1_ofU Amult Dm) isL1_multTrue))) t
    have ht1 := l1Norm_add_le (isL1_add (isL1_sub isL1_qTrue (isL1_ofU Aq Dm))
        (isL1_sub (isL1_ofU Aq Dm) (isL1_bmul (isL1_ofU Aph Dp) (isL1_ofU Amult Dm))))
      (isL1_bmul (isL1_ofU Aph Dp) (isL1_sub (isL1_ofU Amult Dm) isL1_multTrue))
    have ht2 := l1Norm_add_le (isL1_sub isL1_qTrue (isL1_ofU Aq Dm))
      (isL1_sub (isL1_ofU Aq Dm) (isL1_bmul (isL1_ofU Aph Dp) (isL1_ofU Amult Dm)))
    have hbm := l1Norm_bmul_le (isL1_ofU Aph Dp) (isL1_sub (isL1_ofU Amult Dm) isL1_multTrue)
    have hneg : l1Norm (fun j => multApSeq j - multTrueSeq j) = l1Norm (fun j => multTrueSeq j - multApSeq j) := by
      rw [← l1Norm_neg]; congr 1; ext j; ring
    rw [hneg] at hbm
    nlinarith [hb0, ht1, ht2, hbm, q_err, ph_mult_err, ph_norm_le, mult_err,
      l1Norm_nonneg phSeq, l1Norm_nonneg (fun j => multTrueSeq j - multApSeq j)]
  have htri := abs_sub_le (phiStar t) phi0 (evalB phSeq t)
  linarith

/-! ### Section 2: Second-Order Taylor Remainder for srcFun / nsFun -/

lemma abs_phi''_le (c : ℝ) : |phi'' c| ≤ 6 := by
  dsimp only [phi'']
  set u := wFun c
  have hden_pos : 0 < 1 + 5 * u ^ 4 := by positivity
  rw [abs_div, abs_pow, abs_of_pos hden_pos, div_le_iff₀ (pow_pos hden_pos 3)]
  have hu : |u| ≤ 1 + 5 * u ^ 4 := by
    have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have h4 : u ^ 4 = |u| ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hsq]; ring
    rw [h4]
    have ha0 : 0 ≤ |u| := abs_nonneg u
    nlinarith [sq_nonneg (|u| - 1), sq_nonneg (|u| ^ 2 - 1)]
  have h15 : |1 - 5 * u ^ 4| ≤ 1 + 5 * u ^ 4 := by
    rw [abs_le]; constructor <;> nlinarith [pow_nonneg (sq_nonneg u) 2]
  have hge1 : 1 ≤ 1 + 5 * u ^ 4 := by nlinarith [pow_nonneg (sq_nonneg u) 2]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have h1 : |u| * |1 - 5 * u ^ 4| ≤ (1 + 5 * u ^ 4) ^ 2 := by
    have := mul_le_mul hu h15 (abs_nonneg _) hden_pos.le
    nlinarith
  have h2 : (1 + 5 * u ^ 4) ^ 2 ≤ (1 + 5 * u ^ 4) ^ 3 := by
    nlinarith [sq_nonneg (1 + 5 * u ^ 4)]
  linarith

lemma phi'_lip (a b : ℝ) : |phi' a - phi' b| ≤ 6 * |a - b| := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcont : ContinuousOn phi' (Set.Icc a b) :=
        fun x _ => (hasDerivAt_phi' x).continuousAt.continuousWithinAt
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope phi' phi'' hlt hcont
        (fun x _ => hasDerivAt_phi' x)
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have heq : phi' b - phi' a = phi'' ξ * (b - a) := ((eq_div_iff hba).mp hξ).symm
      rw [← abs_neg, neg_sub, heq, abs_mul, ← abs_neg (a - b), neg_sub]
      exact mul_le_mul_of_nonneg_right (abs_phi''_le ξ) (abs_nonneg _)
    · have hcont : ContinuousOn phi' (Set.Icc b a) :=
        fun x _ => (hasDerivAt_phi' x).continuousAt.continuousWithinAt
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope phi' phi'' hlt hcont
        (fun x _ => hasDerivAt_phi' x)
      have hab : a - b ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have heq : phi' a - phi' b = phi'' ξ * (a - b) := ((eq_div_iff hab).mp hξ).symm
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_phi''_le ξ) (abs_nonneg _)

lemma phi_taylor_rem (c₀ c : ℝ) : |phi c - phi c₀ - phi' c₀ * (c - c₀)| ≤ 6 * (c - c₀) ^ 2 := by
  rcases eq_or_ne c c₀ with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcont : ContinuousOn phi (Set.Icc c c₀) :=
        fun x _ => (hasDerivAt_phi x).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξm, hξ⟩ := exists_hasDerivAt_eq_slope phi phi' hlt hcont
        (fun x _ => hasDerivAt_phi x)
      have hne' : c₀ - c ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have heq : phi c₀ - phi c = phi' ξ * (c₀ - c) := ((eq_div_iff hne').mp hξ).symm
      have hdiff : phi c - phi c₀ - phi' c₀ * (c - c₀) = (phi' ξ - phi' c₀) * (c - c₀) := by linarith
      rw [hdiff, abs_mul]
      have hξd : |ξ - c₀| ≤ |c - c₀| := by
        rw [abs_of_neg (by linarith [hξm.2]), abs_of_neg (by linarith)]; linarith [hξm.1]
      have hlip := le_trans (phi'_lip ξ c₀) (mul_le_mul_of_nonneg_left hξd (by norm_num))
      have hmul := mul_le_mul_of_nonneg_right hlip (abs_nonneg (c - c₀))
      rw [mul_assoc, ← sq, sq_abs] at hmul; exact hmul
    · have hcont : ContinuousOn phi (Set.Icc c₀ c) :=
        fun x _ => (hasDerivAt_phi x).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξm, hξ⟩ := exists_hasDerivAt_eq_slope phi phi' hlt hcont
        (fun x _ => hasDerivAt_phi x)
      have hne' : c - c₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have heq : phi c - phi c₀ = phi' ξ * (c - c₀) := ((eq_div_iff hne').mp hξ).symm
      have hdiff : phi c - phi c₀ - phi' c₀ * (c - c₀) = (phi' ξ - phi' c₀) * (c - c₀) := by linarith
      rw [hdiff, abs_mul]
      have hξd : |ξ - c₀| ≤ |c - c₀| := by
        rw [abs_of_pos (by linarith [hξm.1]), abs_of_pos (by linarith)]; linarith [hξm.2]
      have hlip := le_trans (phi'_lip ξ c₀) (mul_le_mul_of_nonneg_left hξd (by norm_num))
      have hmul := mul_le_mul_of_nonneg_right hlip (abs_nonneg (c - c₀))
      rw [mul_assoc, ← sq, sq_abs] at hmul; exact hmul

lemma nsFun_taylor_rem (W : FieldT)
    (hW : ∀ t : ISet, |vFun t * W t| ≤ 3 ∧ |(1 - vFun t) * W t| ≤ 12 / 25) (t : ISet) :
    |nsFun W t - nsFun WStarField t - phiStar t * (W t - WStarField t)| ≤
      30 * (W t - WStarField t) ^ 2 := by
  dsimp only [nsFun]
  obtain ⟨h1, h2⟩ := hW t
  obtain ⟨hs1, hs2⟩ := WStar_box t
  rw [srcFun_untrimmed t (W t) h1 h2, srcFun_untrimmed t (WStarField t) (by linarith) (by linarith)]
  by_cases hv0 : vFun t = 0
  · simp [hv0, phiStar]; positivity
  · rw [if_neg hv0, if_neg hv0]
    have hphi_eq : phiStar t = (5 / vFun t) * phi' (vFun t * WStarField t) := by
      dsimp only [phiStar, phi']
      rw [wFun_v_WStar t]
      have hden1 : 1 + 5 * (vFun t) ^ 4 * (yStarField t) ^ 4 ≠ 0 := by positivity
      have hden2 : 1 + 5 * (vFun t * yStarField t) ^ 4 ≠ 0 := by positivity
      field_simp [hv0, hden1, hden2]; ring
    rw [hphi_eq]
    have hfac : 5 / (vFun t) ^ 2 * (wFun (vFun t * W t)) ^ 3 -
        5 / (vFun t) ^ 2 * (wFun (vFun t * WStarField t)) ^ 3 -
        5 / vFun t * phi' (vFun t * WStarField t) * (W t - WStarField t) =
        (5 / (vFun t) ^ 2) * (phi (vFun t * W t) - phi (vFun t * WStarField t) -
          phi' (vFun t * WStarField t) * (vFun t * W t - vFun t * WStarField t)) := by
      dsimp only [phi]; field_simp [hv0]
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 / (vFun t) ^ 2)]
    have htay := phi_taylor_rem (vFun t * WStarField t) (vFun t * W t)
    have hmul := mul_le_mul_of_nonneg_left htay (by positivity : (0 : ℝ) ≤ 5 / (vFun t) ^ 2)
    have hsimp : 5 / (vFun t) ^ 2 * (6 * (vFun t * W t - vFun t * WStarField t) ^ 2) =
        30 * (W t - WStarField t) ^ 2 := by
      have hv2 : (vFun t) ^ 2 ≠ 0 := pow_ne_zero 2 hv0
      rw [← mul_sub, mul_pow,
        show 5 / (vFun t) ^ 2 * (6 * ((vFun t) ^ 2 * (W t - WStarField t) ^ 2)) =
          (vFun t) ^ 2 / (vFun t) ^ 2 * (30 * (W t - WStarField t) ^ 2) by ring,
        div_self hv2, one_mul]
    linarith

lemma exists_delta_untrimmed :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Fin 5 → ℝ, dist z cStar < δ →
      ∀ t : ISet, |vFun t * field5 z t| ≤ 3 ∧ |(1 - vFun t) * field5 z t| ≤ 12 / 25 := by
  have hcont := Metric.continuous_iff.mp continuous_field5 cStar (1 / 500) (by norm_num)
  obtain ⟨δ, hδpos, hδ⟩ := hcont
  refine ⟨δ, hδpos, fun z hz t => ?_⟩
  have hd : ‖field5 z - WStarField‖ < 1 / 500 := by
    have := hδ z hz
    rw [field5_cStar, dist_eq_norm] at this
    exact this
  have hpt : |field5 z t - WStarField t| ≤ 1 / 500 :=
    le_trans (ContinuousMap.norm_coe_le_norm (field5 z - WStarField) t) hd.le
  obtain ⟨hv0, hv1⟩ := vFun_bounds t
  obtain ⟨hb1, hb2⟩ := WStar_box t
  constructor
  · have htri : |vFun t * field5 z t| ≤ |vFun t * WStarField t| + |vFun t * (field5 z t - WStarField t)| := by
      have : vFun t * field5 z t = vFun t * WStarField t + vFun t * (field5 z t - WStarField t) := by ring
      rw [this]; exact abs_add_le _ _
    have hdiff_b : |vFun t * (field5 z t - WStarField t)| ≤ 1 / 500 := by
      rw [abs_mul, abs_of_nonneg hv0]; nlinarith [abs_nonneg (field5 z t - WStarField t)]
    linarith
  · have htri : |(1 - vFun t) * field5 z t| ≤
        |(1 - vFun t) * WStarField t| + |(1 - vFun t) * (field5 z t - WStarField t)| := by
      have : (1 - vFun t) * field5 z t =
          (1 - vFun t) * WStarField t + (1 - vFun t) * (field5 z t - WStarField t) := by ring
      rw [this]; exact abs_add_le _ _
    have hdiff_b : |(1 - vFun t) * (field5 z t - WStarField t)| ≤ 1 / 500 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - vFun t)]; nlinarith [abs_nonneg (field5 z t - WStarField t)]
    linarith

/-! ### Section 3: L² Hilbert Space, Orthonormal Basis, and Linearized Contraction -/

noncomputable abbrev L2Mu := Lp ℝ 2 mu

noncomputable def toLpC (f : FieldT) : L2Mu := ContinuousMap.toLp 2 mu ℝ f

noncomputable def UField (l : ℕ) : FieldT := ⟨UFun l, continuous_U l⟩

noncomputable def U_Lp (l : ℕ) : L2Mu := toLpC (UField l)

lemma inner_toLpC (f g : FieldT) : ⟪toLpC f, toLpC g⟫_ℝ = ∫ t : ISet, f t * g t ∂mu := by
  dsimp only [toLpC]
  rw [ContinuousMap.inner_toLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => by simp [mul_comm])

lemma norm_toLpC_sq (f : FieldT) : ‖toLpC f‖ ^ 2 = ∫ t : ISet, (f t) ^ 2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq, inner_toLpC]
  congr 1; ext t; ring

lemma inner_toLpC_U (f : FieldT) (l : ℕ) : ⟪U_Lp l, toLpC f⟫_ℝ = cfFun f l := by
  rw [real_inner_comm, U_Lp, inner_toLpC]; rfl

lemma toLpC_add (f g : FieldT) : toLpC (f + g) = toLpC f + toLpC g :=
  map_add (ContinuousMap.toLp 2 mu ℝ) f g

lemma toLpC_sub (f g : FieldT) : toLpC (f - g) = toLpC f - toLpC g :=
  map_sub (ContinuousMap.toLp 2 mu ℝ) f g

lemma toLpC_smul (c : ℝ) (f : FieldT) : toLpC (c • f) = c • toLpC f :=
  map_smul (ContinuousMap.toLp 2 mu ℝ) c f

lemma orthonormal_U_Lp : Orthonormal ℝ U_Lp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [U_Lp, U_Lp, inner_toLpC]
  have h := cf_U m n
  dsimp only [cfFun] at h
  change ∫ t : ISet, UFun m t * UFun n t ∂mu = if m = n then 1 else 0
  rw [h]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn, Ne.symm hmn]

noncomputable def HSpace : Submodule ℝ L2Mu :=
  (Submodule.span ℝ (Set.range U_Lp)).topologicalClosure

instance instCompleteSpaceHSpace : CompleteSpace HSpace :=
  (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (Set.range U_Lp))).completeSpace_coe

noncomputable def U_H (l : ℕ) : HSpace :=
  ⟨U_Lp l, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, rfl⟩)⟩

lemma orthonormal_U_H : Orthonormal ℝ U_H := by
  rw [orthonormal_iff_ite]
  intro m n
  exact (orthonormal_iff_ite.mp orthonormal_U_Lp) m n

lemma hSpace_dense : (⊤ : Submodule ℝ HSpace) ≤ (Submodule.span ℝ (Set.range U_H)).topologicalClosure := by
  intro x _
  change x ∈ closure (Submodule.span ℝ (Set.range U_H) : Set HSpace)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx : x.val ∈ closure (Submodule.span ℝ (Set.range U_Lp) : Set L2Mu) := x.property
  rw [Metric.mem_closure_iff] at hx
  obtain ⟨y, hy, hdist⟩ := hx ε hε
  have hyH : y ∈ HSpace := Submodule.le_topologicalClosure _ hy
  have hy_span : (⟨y, hyH⟩ : HSpace) ∈ Submodule.span ℝ (Set.range U_H) := by
    have hmap : Submodule.map HSpace.subtype (Submodule.span ℝ (Set.range U_H)) =
        Submodule.span ℝ (Set.range U_Lp) := by
      rw [Submodule.map_span]
      congr 1
      ext z
      simp [U_H]
    rw [← hmap] at hy
    obtain ⟨w, hw, hweq⟩ := hy
    have : w = ⟨y, hyH⟩ := Subtype.ext hweq
    rwa [← this]
  exact ⟨⟨y, hyH⟩, hy_span, hdist⟩

noncomputable def hBasis : HilbertBasis ℕ ℝ HSpace :=
  HilbertBasis.mk orthonormal_U_H hSpace_dense

lemma hBasis_apply (l : ℕ) : hBasis l = U_H l := by
  have h := HilbertBasis.coe_mk orthonormal_U_H hSpace_dense
  exact congr_fun h l

lemma hBasis_repr_apply (x : HSpace) (l : ℕ) : hBasis.repr x l = ⟪U_Lp l, x.val⟫_ℝ := by
  rw [HilbertBasis.repr_apply_apply, hBasis_apply]; rfl

lemma toLpC_mem_HSpace (f : FieldT) : toLpC f ∈ HSpace := by
  change toLpC f ∈ closure (Submodule.span ℝ (Set.range U_Lp) : Set L2Mu)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hparse := parseval_field f
  have htend : Tendsto (fun M => ∑ l ∈ Finset.range M, (cfFun f l) ^ 2) atTop (nhds (∫ t, (f t) ^ 2 ∂mu)) := by
    rw [← hparse.2]
    exact hparse.1.hasSum.tendsto_sum_nat
  have htend0 : Tendsto (fun M => (∫ t, (f t) ^ 2 ∂mu) - ∑ l ∈ Finset.range M, (cfFun f l) ^ 2) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := ∫ t, (f t) ^ 2 ∂mu)).sub htend
    rwa [sub_self] at h
  have hev := (Metric.tendsto_atTop.mp htend0) (ε ^ 2) (by positivity)
  obtain ⟨M, hM⟩ := hev
  let p : FieldT := ∑ l ∈ Finset.range M, cfFun f l • UField l
  have hp_toLp : toLpC p = ∑ l ∈ Finset.range M, cfFun f l • U_Lp l := by
    dsimp only [p, toLpC, U_Lp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => map_smul (ContinuousMap.toLp 2 mu ℝ) _ _
  have hp_mem : toLpC p ∈ Submodule.span ℝ (Set.range U_Lp) := by
    rw [hp_toLp]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine ⟨toLpC p, hp_mem, ?_⟩
  rw [dist_eq_norm, ← toLpC_sub]
  have hsq : ‖toLpC (f - p)‖ ^ 2 = (∫ t, (f t) ^ 2 ∂mu) - ∑ l ∈ Finset.range M, (cfFun f l) ^ 2 := by
    rw [norm_toLpC_sq]
    have hfun : (fun t : ISet => ((f - p) t) ^ 2) =
        fun t => (f t - ∑ l ∈ Finset.range M, cfFun f l * UFun l t) ^ 2 := by
      ext t
      have hp_ev : p t = ∑ l ∈ Finset.range M, cfFun f l * UFun l t := by
        dsimp only [p]
        rw [ContinuousMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun l _ => rfl
      change (f t - p t) ^ 2 = _
      rw [hp_ev]
    rw [hfun]
    exact l2_sub_partial_sum f f.continuous M
  have hlt : ‖toLpC (f - p)‖ ^ 2 < ε ^ 2 := by
    have h0 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [← hsq]; positivity)] at h0
    linarith
  nlinarith [norm_nonneg (toLpC (f - p))]

noncomputable def toH (f : FieldT) : HSpace := ⟨toLpC f, toLpC_mem_HSpace f⟩

lemma mulPhi_memLp (V : L2Mu) : MemLp (fun t : ISet => phiStar t * V t) 2 mu := by
  have hmeas : AEStronglyMeasurable (fun t : ISet => phiStar t * V t) mu :=
    continuous_phiStar.aestronglyMeasurable.mul (Lp.aestronglyMeasurable V)
  have hg : MemLp (fun t : ISet => (17 / 3 : ℝ) * ‖V t‖) 2 mu := (Lp.memLp V).norm.const_mul (17 / 3)
  refine hg.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_phiStar_le t) (abs_nonneg _)

noncomputable def mulPhiLp (V : L2Mu) : L2Mu := (mulPhi_memLp V).toLp (fun t => phiStar t * V t)

lemma coeFn_mulPhiLp (V : L2Mu) : (mulPhiLp V : ISet → ℝ) =ᵐ[mu] fun t => phiStar t * V t :=
  (mulPhi_memLp V).coeFn_toLp

lemma norm_mulPhiLp_le (V : L2Mu) : ‖mulPhiLp V‖ ≤ (17 / 3 : ℝ) * ‖V‖ := by
  rw [mulPhiLp, Lp.norm_toLp, Lp.norm_def]
  have he : eLpNorm (fun t : ISet => phiStar t * V t) 2 mu ≤ eLpNorm (fun t : ISet => (17 / 3 : ℝ) * V t) 2 mu := by
    refine eLpNorm_mono_ae (mulPhi_memLp V).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 17 / 3)]
    exact mul_le_mul_of_nonneg_right (abs_phiStar_le t) (abs_nonneg _)
  have hsm : eLpNorm (fun t : ISet => (17 / 3 : ℝ) * V t) 2 mu = ENNReal.ofReal (17 / 3) * eLpNorm V 2 mu := by
    have hfun : (fun t : ISet => (17 / 3 : ℝ) * V t) = (17 / 3 : ℝ) • (V : ISet → ℝ) := rfl
    rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 17 / 3)]
  have hne : ENNReal.ofReal (17 / 3) * eLpNorm V 2 mu ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top V)
  have htr := ENNReal.toReal_mono hne (hsm ▸ he)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htr
  exact htr

lemma mulPhiLp_add (V₁ V₂ : L2Mu) : mulPhiLp (V₁ + V₂) = mulPhiLp V₁ + mulPhiLp V₂ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulPhiLp (V₁ + V₂), coeFn_mulPhiLp V₁, coeFn_mulPhiLp V₂,
    Lp.coeFn_add V₁ V₂, Lp.coeFn_add (mulPhiLp V₁) (mulPhiLp V₂)] with t h12 h1 h2 ha1 ha2
  rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply]; ring

lemma mulPhiLp_sub (V₁ V₂ : L2Mu) : mulPhiLp (V₁ - V₂) = mulPhiLp V₁ - mulPhiLp V₂ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulPhiLp (V₁ - V₂), coeFn_mulPhiLp V₁, coeFn_mulPhiLp V₂,
    Lp.coeFn_sub V₁ V₂, Lp.coeFn_sub (mulPhiLp V₁) (mulPhiLp V₂)] with t h12 h1 h2 hs1 hs2
  rw [h12, hs2, Pi.sub_apply, h1, h2, hs1, Pi.sub_apply]; ring

lemma mulPhiLp_smul (c : ℝ) (V : L2Mu) : mulPhiLp (c • V) = c • mulPhiLp V := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulPhiLp (c • V), coeFn_mulPhiLp V,
    Lp.coeFn_smul c V, Lp.coeFn_smul c (mulPhiLp V)] with t hcv hv hs1 hs2
  rw [hcv, hs2, Pi.smul_apply, smul_eq_mul, hv, hs1, Pi.smul_apply, smul_eq_mul]; ring

lemma mulPhiLp_toLpC (f : FieldT) :
    mulPhiLp (toLpC f) = toLpC (⟨phiStar, continuous_phiStar⟩ * f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulPhiLp (toLpC f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) mu f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) mu (⟨phiStar, continuous_phiStar⟩ * f)] with t h1 h2 h3
  dsimp only [toLpC] at h1 ⊢
  rw [h1, h2, h3]; rfl

private lemma lp2_norm_sq (a : lp (fun _ : ℕ => ℝ) 2) : ‖a‖ ^ 2 = ∑' j : ℕ, (a j) ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp a
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at h
  have hrhs : (∑' j : ℕ, ‖a j‖ ^ (2 : ℝ)) = ∑' j : ℕ, (a j) ^ 2 := by
    refine tsum_congr fun j => ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Real.rpow_two] at h
  rw [h, hrhs]

private lemma memℓp_of_summable_sq {f : ℕ → ℝ} (hf : Summable (fun j => (f j) ^ 2)) :
    Memℓp (E := fun _ : ℕ => ℝ) f 2 := by
  refine memℓp_gen (p := 2) ?_
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2]
  refine hf.congr fun j => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma T_lin_seq_memℓp (h : Fin 5 → ℝ) (V : HSpace) :
    Memℓp (E := fun _ : ℕ => ℝ)
      (fun j : ℕ => if hj : j < 5 then h ⟨j, hj⟩ else ⟪mulPhiLp V.val, U_Lp j⟫_ℝ / ((j : ℝ) + 1)) 2 := by
  refine memℓp_of_summable_sq ?_
  have hb : Summable (fun j : ℕ => ‖⟪U_Lp j, mulPhiLp V.val⟫_ℝ‖ ^ 2) :=
    orthonormal_U_Lp.inner_products_summable (mulPhiLp V.val)
  have hhi : Summable (fun j : ℕ => (if 5 ≤ j then ⟪mulPhiLp V.val, U_Lp j⟫_ℝ / ((j : ℝ) + 1) else 0) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) hb
    split_ifs with hj
    · rw [real_inner_comm (mulPhiLp V.val), div_pow, Real.norm_eq_abs, sq_abs]
      exact div_le_self (sq_nonneg _) (by have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith)
    · simp; positivity
  have hlo : Summable (fun j : ℕ => if hj : j < 5 then (h ⟨j, hj⟩) ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := Finset.range 5) fun j hj => by
      rw [Finset.mem_range] at hj; rw [dif_neg hj]
  refine (hlo.add hhi).congr fun j => ?_
  by_cases hj : j < 5
  · rw [dif_pos hj, dif_pos hj, if_neg (not_le.mpr hj)]; ring
  · rw [dif_neg hj, dif_neg hj, if_pos (not_lt.mp hj)]; ring

noncomputable def T_lin (h : Fin 5 → ℝ) (V : HSpace) : HSpace :=
  hBasis.repr.symm ⟨fun j => if hj : j < 5 then h ⟨j, hj⟩ else ⟪mulPhiLp V.val, U_Lp j⟫_ℝ / ((j : ℝ) + 1),
    T_lin_seq_memℓp h V⟩

lemma hBasis_repr_T_lin (h : Fin 5 → ℝ) (V : HSpace) (j : ℕ) :
    hBasis.repr (T_lin h V) j = if hj : j < 5 then h ⟨j, hj⟩ else ⟪mulPhiLp V.val, U_Lp j⟫_ℝ / ((j : ℝ) + 1) := by
  dsimp only [T_lin]
  rw [LinearIsometryEquiv.apply_symm_apply]

lemma T_lin_contracting (h : Fin 5 → ℝ) : ContractingWith (17 / 18 : NNReal) (T_lin h) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun V₁ V₂ => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hrepr : ‖T_lin h V₁ - T_lin h V₂‖ ^ 2 =
      ∑' j : ℕ, (hBasis.repr (T_lin h V₁) j - hBasis.repr (T_lin h V₂) j) ^ 2 := by
    have h1 : ‖T_lin h V₁ - T_lin h V₂‖ = ‖hBasis.repr (T_lin h V₁) - hBasis.repr (T_lin h V₂)‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rw [h1, lp2_norm_sq]
    rfl
  have hdiff_le : ∀ j : ℕ, (hBasis.repr (T_lin h V₁) j - hBasis.repr (T_lin h V₂) j) ^ 2 ≤
      (1 / 36 : ℝ) * ‖⟪U_Lp j, mulPhiLp (V₁.val - V₂.val)⟫_ℝ‖ ^ 2 := fun j => by
    rw [hBasis_repr_T_lin, hBasis_repr_T_lin]
    by_cases hj : j < 5
    · rw [dif_pos hj, dif_pos hj, sub_self]; norm_num; positivity
    · rw [dif_neg hj, dif_neg hj, ← sub_div, ← inner_sub_left, ← mulPhiLp_sub,
        real_inner_comm (mulPhiLp (V₁.val - V₂.val)), div_pow, Real.norm_eq_abs, sq_abs]
      have hge : (36 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
        have : (6 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ j + 1)
        nlinarith
      have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg ⟪U_Lp j, mulPhiLp (V₁.val - V₂.val)⟫_ℝ]
  have hs1 : Summable (fun j : ℕ => (hBasis.repr (T_lin h V₁) j - hBasis.repr (T_lin h V₂) j) ^ 2) := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h := (lp.memℓp (hBasis.repr (T_lin h V₁) - hBasis.repr (T_lin h V₂))).summable hp
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2] at h
    exact h.congr fun j => by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]; rfl
  have hb := orthonormal_U_Lp.inner_products_summable (mulPhiLp (V₁.val - V₂.val))
  have hsq_le : ‖T_lin h V₁ - T_lin h V₂‖ ^ 2 ≤ ((17 / 18 : ℝ) * ‖V₁ - V₂‖) ^ 2 := by
    calc ‖T_lin h V₁ - T_lin h V₂‖ ^ 2
        ≤ ∑' j : ℕ, (1 / 36 : ℝ) * ‖⟪U_Lp j, mulPhiLp (V₁.val - V₂.val)⟫_ℝ‖ ^ 2 := by
          rw [hrepr]; exact hs1.tsum_le_tsum hdiff_le (hb.mul_left _)
      _ = (1 / 36 : ℝ) * ∑' j : ℕ, ‖⟪U_Lp j, mulPhiLp (V₁.val - V₂.val)⟫_ℝ‖ ^ 2 := tsum_mul_left
      _ ≤ (1 / 36 : ℝ) * ‖mulPhiLp (V₁.val - V₂.val)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (orthonormal_U_Lp.tsum_inner_products_le _) (by norm_num)
      _ ≤ (1 / 36 : ℝ) * ((17 / 3 : ℝ) * ‖V₁.val - V₂.val‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_mulPhiLp_le _) 2
      _ = ((17 / 18 : ℝ) * ‖V₁ - V₂‖) ^ 2 := by
          have : ‖V₁.val - V₂.val‖ = ‖V₁ - V₂‖ := rfl
          rw [this]; ring
  have hnn1 : 0 ≤ ‖T_lin h V₁ - T_lin h V₂‖ := norm_nonneg _
  have hnn2 : 0 ≤ (17 / 18 : ℝ) * ‖V₁ - V₂‖ := by positivity
  change ‖T_lin h V₁ - T_lin h V₂‖ ≤ ((17 / 18 : NNReal) : ℝ) * ‖V₁ - V₂‖
  push_cast
  nlinarith

noncomputable def linH (h : Fin 5 → ℝ) : HSpace :=
  (T_lin_contracting h).fixedPoint (T_lin h)

lemma linH_fixed (h : Fin 5 → ℝ) : T_lin h (linH h) = linH h :=
  (T_lin_contracting h).fixedPoint_isFixedPt

lemma linH_unique {h : Fin 5 → ℝ} {V : HSpace} (hV : T_lin h V = V) : V = linH h :=
  (T_lin_contracting h).fixedPoint_unique hV

lemma linH_low (h : Fin 5 → ℝ) (i : Fin 5) : ⟪U_Lp i.val, (linH h).val⟫_ℝ = h i := by
  rw [← hBasis_repr_apply, ← linH_fixed h, hBasis_repr_T_lin, dif_pos i.isLt]

lemma linH_high (h : Fin 5 → ℝ) (j : ℕ) (hj : 5 ≤ j) :
    ⟪U_Lp j, (linH h).val⟫_ℝ = ⟪mulPhiLp (linH h).val, U_Lp j⟫_ℝ / ((j : ℝ) + 1) := by
  conv_lhs => rw [← hBasis_repr_apply, ← linH_fixed h, hBasis_repr_T_lin, dif_neg (not_lt.mpr hj)]

lemma linH_add (h₁ h₂ : Fin 5 → ℝ) : linH (h₁ + h₂) = linH h₁ + linH h₂ := by
  symm
  refine linH_unique ?_
  refine hBasis.repr.injective ?_
  ext j
  rw [hBasis_repr_T_lin, map_add, lp.coeFn_add, Pi.add_apply]
  conv_rhs => rw [← linH_fixed h₁, ← linH_fixed h₂, hBasis_repr_T_lin, hBasis_repr_T_lin]
  by_cases hj : j < 5
  · rw [dif_pos hj, dif_pos hj, dif_pos hj]; rfl
  · rw [dif_neg hj, dif_neg hj, dif_neg hj]
    change ⟪mulPhiLp ((linH h₁).val + (linH h₂).val), U_Lp j⟫_ℝ / ((j : ℝ) + 1) = _
    rw [mulPhiLp_add, inner_add_left, add_div]

lemma linH_smul (c : ℝ) (h : Fin 5 → ℝ) : linH (c • h) = c • linH h := by
  symm
  refine linH_unique ?_
  refine hBasis.repr.injective ?_
  ext j
  rw [hBasis_repr_T_lin, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← linH_fixed h, hBasis_repr_T_lin]
  by_cases hj : j < 5
  · rw [dif_pos hj, dif_pos hj]; rfl
  · rw [dif_neg hj, dif_neg hj]
    change ⟪mulPhiLp (c • (linH h).val), U_Lp j⟫_ℝ / ((j : ℝ) + 1) = _
    rw [mulPhiLp_smul, inner_smul_left, mul_div_assoc]; simp

noncomputable def linJ_lm : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun h i := ⟪mulPhiLp (linH h).val, U_Lp i.val⟫_ℝ / ((i.val : ℝ) + 1) - h i
  map_add' h₁ h₂ := by
    ext i; dsimp only [Pi.add_apply]
    rw [linH_add]
    change ⟪mulPhiLp ((linH h₁).val + (linH h₂).val), U_Lp i.val⟫_ℝ / ((i.val : ℝ) + 1) - (h₁ i + h₂ i) = _
    rw [mulPhiLp_add, inner_add_left, add_div]; ring
  map_smul' c h := by
    ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [linH_smul]
    change ⟪mulPhiLp (c • (linH h).val), U_Lp i.val⟫_ℝ / ((i.val : ℝ) + 1) - c * h i = _
    rw [mulPhiLp_smul, inner_smul_left]; simp; ring

noncomputable def linJ : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap linJ_lm

lemma linJ_apply (h : Fin 5 → ℝ) (i : Fin 5) :
    linJ h i = ⟪mulPhiLp (linH h).val, U_Lp i.val⟫_ℝ / ((i.val : ℝ) + 1) - h i := rfl

/-! ### Section 4: L² Lipschitz Bound for field5 and HasFDerivAt residual5 linJ cStar -/

lemma field5_l2_lip (c₁ c₂ : Fin 5 → ℝ) :
    ‖toLpC (field5 c₁ - field5 c₂)‖ ≤ 8 * ‖c₁ - c₂‖ := by
  set D : FieldT := field5 c₁ - field5 c₂
  have hD_coe : (D : ISet → ℝ) = fun t => field5 c₁ t - field5 c₂ t := rfl
  have hparse := parseval_field D
  have hlow : ∑ l ∈ Finset.range 5, (cfFun D l) ^ 2 ≤ 5 * ‖c₁ - c₂‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc ∑ i : Fin 5, (cfFun D i.val) ^ 2
        ≤ ∑ _i : Fin 5, ‖c₁ - c₂‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hcf : cfFun D i.val = c₁ i - c₂ i := by
            rw [hD_coe, cf_sub (field5 c₁).continuous (field5 c₂).continuous,
              (field5_spec c₁).1 i, (field5_spec c₂).1 i]
          rw [hcf, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by
            have := norm_le_pi_norm (c₁ - c₂) i
            simpa [Real.norm_eq_abs] using this) 2
      _ = 5 * ‖c₁ - c₂‖ ^ 2 := by simp
  have htail_le : ∀ l : ℕ, 5 ≤ l → (cfFun D l) ^ 2 ≤
      (1 / 36 : ℝ) * (cfFun (fun t => nsFun (field5 c₁) t - nsFun (field5 c₂) t) l) ^ 2 := fun l hl => by
    have hcf : ((l : ℝ) + 1) * cfFun D l = cfFun (fun t => nsFun (field5 c₁) t - nsFun (field5 c₂) t) l := by
      rw [hD_coe, cf_sub (field5 c₁).continuous (field5 c₂).continuous, mul_sub,
        (field5_spec c₁).2 l hl, (field5_spec c₂).2 l hl,
        cf_sub (continuous_ns (field5 c₁)) (continuous_ns (field5 c₂))]
    have hsq : ((l : ℝ) + 1) ^ 2 * (cfFun D l) ^ 2 =
        (cfFun (fun t => nsFun (field5 c₁) t - nsFun (field5 c₂) t) l) ^ 2 := by
      rw [← mul_pow, hcf]
    have hge : (36 : ℝ) ≤ ((l : ℝ) + 1) ^ 2 := by
      have : (6 : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ l + 1)
      nlinarith
    nlinarith [sq_nonneg (cfFun D l)]
  let hns_field : FieldT := ⟨fun t => nsFun (field5 c₁) t - nsFun (field5 c₂) t,
    (continuous_ns (field5 c₁)).sub (continuous_ns (field5 c₂))⟩
  have hns_parse := parseval_field hns_field
  have hhi : ∑' l : ℕ, (if 5 ≤ l then (cfFun D l) ^ 2 else 0) ≤
      (289 / 324 : ℝ) * ∫ t : ISet, (D t) ^ 2 ∂mu := by
    have hs_hi : Summable (fun l : ℕ => if 5 ≤ l then (cfFun D l) ^ 2 else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun l => by split_ifs; exact le_rfl; exact sq_nonneg _) hparse.1
    have h1 : (∑' l : ℕ, if 5 ≤ l then (cfFun D l) ^ 2 else 0) ≤
        (1 / 36 : ℝ) * ∑' l : ℕ, (cfFun hns_field l) ^ 2 := by
      rw [← tsum_mul_left]
      refine hs_hi.tsum_le_tsum (fun l => ?_) (hns_parse.1.mul_left _)
      split_ifs with hl
      · exact htail_le l hl
      · positivity
    have h2 : ∫ t : ISet, (hns_field t) ^ 2 ∂mu ≤ (289 / 9 : ℝ) * ∫ t : ISet, (D t) ^ 2 ∂mu := by
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_mu_of_continuous (hns_field.continuous.pow 2))
        (integrable_mu_of_continuous (continuous_const.mul (D.continuous.pow 2))) fun t => ?_
      have hlip := src_lip t (field5 c₁ t) (field5 c₂ t)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      change (nsFun (field5 c₁) t - nsFun (field5 c₂) t) ^ 2 ≤ (289 / 9 : ℝ) * (field5 c₁ t - field5 c₂ t) ^ 2
      linarith
    rw [hns_parse.2] at h1
    linarith
  have hsplit : (∑' l : ℕ, (cfFun D l) ^ 2) =
      (∑ l ∈ Finset.range 5, (cfFun D l) ^ 2) + ∑' l : ℕ, (if 5 ≤ l then (cfFun D l) ^ 2 else 0) := by
    have hlo_s : (∑ l ∈ Finset.range 5, (cfFun D l) ^ 2) =
        ∑' l : ℕ, if l < 5 then (cfFun D l) ^ 2 else 0 := by
      rw [tsum_eq_sum (s := Finset.range 5) (fun l hl => by
        rw [Finset.mem_range] at hl; rw [if_neg hl])]
      refine Finset.sum_congr rfl fun l hl => by rw [Finset.mem_range] at hl; rw [if_pos hl]
    rw [hlo_s]
    have hs_lo : Summable (fun l : ℕ => if l < 5 then (cfFun D l) ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := Finset.range 5) fun l hl => by
        rw [Finset.mem_range] at hl; rw [if_neg hl]
    have hs_hi : Summable (fun l : ℕ => if 5 ≤ l then (cfFun D l) ^ 2 else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun l => by split_ifs; exact le_rfl; exact sq_nonneg _) hparse.1
    rw [← hs_lo.tsum_add hs_hi]
    refine tsum_congr fun l => ?_
    by_cases hl : l < 5
    · rw [if_pos hl, if_neg (not_le.mpr hl), add_zero]
    · rw [if_neg hl, if_pos (not_lt.mp hl), zero_add]
  have hnorm_sq := norm_toLpC_sq D
  have htot : ‖toLpC D‖ ^ 2 ≤ (8 * ‖c₁ - c₂‖) ^ 2 := by
    have hS : ∫ t : ISet, (D t) ^ 2 ∂mu ≤ 50 * ‖c₁ - c₂‖ ^ 2 := by
      linarith [hparse.2, hsplit, hlow, hhi, sq_nonneg ‖c₁ - c₂‖]
    nlinarith [sq_nonneg ‖c₁ - c₂‖]
  nlinarith [norm_nonneg (toLpC D), norm_nonneg (c₁ - c₂)]

lemma hasFDerivAt_residual5_linJ : HasFDerivAt residual5 linJ cStar := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := exists_delta_untrimmed
  have hcont := Metric.continuous_iff.mp continuous_field5 cStar (ε / 5000) (by positivity)
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := hcont
  refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁pos hδ₂pos, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  set z : Fin 5 → ℝ := cStar + h
  have hz1 : dist z cStar < δ₁ := by
    have : z - cStar = h := add_sub_cancel_left cStar h
    rw [dist_eq_norm, this]; exact lt_of_lt_of_le hh (min_le_left _ _)
  have hz2 : dist z cStar < δ₂ := by
    have : z - cStar = h := add_sub_cancel_left cStar h
    rw [dist_eq_norm, this]; exact lt_of_lt_of_le hh (min_le_right _ _)
  have hW_box := hδ₁ z hz1
  set D : FieldT := field5 z - WStarField
  have hD_coe : (D : ISet → ℝ) = fun t => field5 z t - WStarField t := rfl
  have hD_inf : ‖D‖ < ε / 5000 := by
    have := hδ₂ z hz2
    rw [field5_cStar, dist_eq_norm] at this
    exact this
  let R : FieldT := ⟨fun t => nsFun (field5 z) t - nsFun WStarField t - phiStar t * D t,
    ((continuous_ns (field5 z)).sub (continuous_ns WStarField)).sub (continuous_phiStar.mul D.continuous)⟩
  have hR_norm : ‖toLpC R‖ ≤ 30 * ‖D‖ * ‖toLpC D‖ := by
    have hsq : ‖toLpC R‖ ^ 2 ≤ (30 * ‖D‖ * ‖toLpC D‖) ^ 2 := by
      rw [norm_toLpC_sq, show (30 * ‖D‖ * ‖toLpC D‖) ^ 2 = (30 * ‖D‖) ^ 2 * ‖toLpC D‖ ^ 2 by ring,
        norm_toLpC_sq, ← integral_const_mul]
      refine integral_mono
        (integrable_mu_of_continuous (R.continuous.pow 2))
        (integrable_mu_of_continuous (continuous_const.mul (D.continuous.pow 2))) fun t => ?_
      have htay := nsFun_taylor_rem (field5 z) hW_box t
      have hDt : |D t| ≤ ‖D‖ := ContinuousMap.norm_coe_le_norm D t
      have hRt : |R t| ≤ 30 * ‖D‖ * |D t| := by
        calc |R t| ≤ 30 * (D t) ^ 2 := htay
          _ = 30 * (|D t| * |D t|) := by rw [← sq, sq_abs]
          _ ≤ 30 * (‖D‖ * |D t|) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hDt (abs_nonneg _)) (by norm_num)
          _ = 30 * ‖D‖ * |D t| := by ring
      have hsq2 := pow_le_pow_left₀ (abs_nonneg _) hRt 2
      rw [sq_abs, mul_pow, sq_abs] at hsq2
      exact hsq2
    have hnn : 0 ≤ 30 * ‖D‖ * ‖toLpC D‖ := by positivity
    nlinarith [norm_nonneg (toLpC R), hnn]
  have hD_l2 : ‖toLpC D‖ ≤ 8 * ‖h‖ := by
    have h1 := field5_l2_lip z cStar
    have hzc : z - cStar = h := add_sub_cancel_left cStar h
    rw [field5_cStar, hzc] at h1
    exact h1
  set E : HSpace := toH D - linH h
  have hE_norm : ‖E‖ ≤ 3 * ‖toLpC R‖ := by
    have hrepr : ‖E‖ ^ 2 = ∑' j : ℕ, (hBasis.repr E j) ^ 2 := by
      rw [← LinearIsometryEquiv.norm_map hBasis.repr, lp2_norm_sq]
    have hlow_zero : ∀ j : ℕ, j < 5 → hBasis.repr E j = 0 := fun j hj => by
      dsimp only [E]
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hBasis_repr_apply, hBasis_repr_apply]
      change ⟪U_Lp j, toLpC D⟫_ℝ - ⟪U_Lp j, (linH h).val⟫_ℝ = 0
      rw [inner_toLpC_U, linH_low h ⟨j, hj⟩]
      have hcf : cfFun D j = h ⟨j, hj⟩ := by
        rw [hD_coe, cf_sub (field5 z).continuous WStarField.continuous,
          (field5_spec z).1 ⟨j, hj⟩, ← field5_cStar, (field5_spec cStar).1 ⟨j, hj⟩]
        dsimp only [z]; simp
      rw [hcf, sub_self]
    have hhi_eq : ∀ j : ℕ, 5 ≤ j → hBasis.repr E j =
        ⟪U_Lp j, toLpC R + mulPhiLp E.val⟫_ℝ / ((j : ℝ) + 1) := fun j hj => by
      dsimp only [E]
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hBasis_repr_apply, hBasis_repr_apply]
      change ⟪U_Lp j, toLpC D⟫_ℝ - ⟪U_Lp j, (linH h).val⟫_ℝ = _
      rw [inner_toLpC_U, linH_high h j hj]
      have hcfD : cfFun D j = ⟪U_Lp j, toLpC R + mulPhiLp (toLpC D)⟫_ℝ / ((j : ℝ) + 1) := by
        have h1 : ((j : ℝ) + 1) * cfFun D j = cfFun (fun t => nsFun (field5 z) t - nsFun WStarField t) j := by
          rw [hD_coe, cf_sub (field5 z).continuous WStarField.continuous, mul_sub,
            (field5_spec z).2 j hj, ← field5_cStar, (field5_spec cStar).2 j hj,
            cf_sub (continuous_ns (field5 z)) (continuous_ns (field5 cStar))]
        have hns_eq : (⟨fun t => nsFun (field5 z) t - nsFun WStarField t,
            (continuous_ns (field5 z)).sub (continuous_ns WStarField)⟩ : FieldT) =
            R + ⟨phiStar, continuous_phiStar⟩ * D := by
          ext t; change nsFun (field5 z) t - nsFun WStarField t = _
          dsimp only [R]; change _ = (nsFun (field5 z) t - nsFun WStarField t - phiStar t * D t) + phiStar t * D t
          ring
        have h2 : cfFun (fun t => nsFun (field5 z) t - nsFun WStarField t) j =
            ⟪U_Lp j, toLpC R + mulPhiLp (toLpC D)⟫_ℝ := by
          have := inner_toLpC_U (⟨fun t => nsFun (field5 z) t - nsFun WStarField t,
            (continuous_ns (field5 z)).sub (continuous_ns WStarField)⟩ : FieldT) j
          conv_lhs at this => rw [hns_eq, toLpC_add, ← mulPhiLp_toLpC]
          exact this.symm
        have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        rw [← h2, ← h1, mul_div_cancel_left₀ _ hj1]
      rw [hcfD, ← sub_div, real_inner_comm (U_Lp j) (mulPhiLp (linH h).val), ← inner_sub_right]
      congr 1
      change ⟪U_Lp j, (toLpC R + mulPhiLp (toLpC D)) - mulPhiLp (linH h).val⟫_ℝ =
        ⟪U_Lp j, toLpC R + mulPhiLp (toLpC D - (linH h).val)⟫_ℝ
      rw [mulPhiLp_sub, add_sub_assoc]
    have hsE : Summable (fun j : ℕ => (hBasis.repr E j) ^ 2) := by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h1 := (lp.memℓp (hBasis.repr E)).summable hp
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [h2] at h1
      exact h1.congr fun j => by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hbu := orthonormal_U_Lp.inner_products_summable (toLpC R + mulPhiLp E.val)
    have hsq_le : ‖E‖ ^ 2 ≤ ((1 / 6 : ℝ) * ‖toLpC R + mulPhiLp E.val‖) ^ 2 := by
      calc ‖E‖ ^ 2
          ≤ ∑' j : ℕ, (1 / 36 : ℝ) * ‖⟪U_Lp j, toLpC R + mulPhiLp E.val⟫_ℝ‖ ^ 2 := by
            rw [hrepr]
            refine hsE.tsum_le_tsum (fun j => ?_) (hbu.mul_left _)
            by_cases hj : j < 5
            · rw [hlow_zero j hj]; norm_num; positivity
            · rw [hhi_eq j (not_lt.mp hj), div_pow, Real.norm_eq_abs, sq_abs]
              have hge : (36 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
                have : (6 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ j + 1)
                nlinarith
              rw [div_le_iff₀ (by positivity)]
              nlinarith [sq_nonneg ⟪U_Lp j, toLpC R + mulPhiLp E.val⟫_ℝ]
        _ = (1 / 36 : ℝ) * ∑' j : ℕ, ‖⟪U_Lp j, toLpC R + mulPhiLp E.val⟫_ℝ‖ ^ 2 := tsum_mul_left
        _ ≤ (1 / 36 : ℝ) * ‖toLpC R + mulPhiLp E.val‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (orthonormal_U_Lp.tsum_inner_products_le _) (by norm_num)
        _ = ((1 / 6 : ℝ) * ‖toLpC R + mulPhiLp E.val‖) ^ 2 := by ring
    have hE1 : ‖E‖ ≤ (1 / 6 : ℝ) * ‖toLpC R + mulPhiLp E.val‖ := by
      nlinarith [norm_nonneg E, norm_nonneg (toLpC R + mulPhiLp E.val)]
    have htri := norm_add_le (toLpC R) (mulPhiLp E.val)
    have hmp := norm_mulPhiLp_le E.val
    have hEv : ‖E.val‖ = ‖E‖ := rfl
    linarith
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg h))]
  intro i
  rw [Real.norm_eq_abs]
  have hcomp : (residual5 z - residual5 cStar - linJ h) i =
      ⟪U_Lp i.val, toLpC R + mulPhiLp E.val⟫_ℝ / ((i.val : ℝ) + 1) := by
    change residual5 z i - residual5 cStar i - linJ h i = _
    dsimp only [residual5]
    rw [linJ_apply, field5_cStar]
    have hsub : cfFun (nsFun (field5 z)) i.val / ((i.val : ℝ) + 1) - z i -
        (cfFun (nsFun WStarField) i.val / ((i.val : ℝ) + 1) - cStar i) -
        (⟪mulPhiLp (linH h).val, U_Lp i.val⟫_ℝ / ((i.val : ℝ) + 1) - h i) =
        (cfFun (fun t => nsFun (field5 z) t - nsFun WStarField t) i.val -
          ⟪mulPhiLp (linH h).val, U_Lp i.val⟫_ℝ) / ((i.val : ℝ) + 1) := by
      rw [cf_sub (continuous_ns (field5 z)) (continuous_ns WStarField)]
      have hzh : h i = z i - cStar i := by dsimp only [z]; simp
      rw [hzh]
      field_simp [show ((i.val : ℝ) + 1) ≠ 0 by positivity]; ring
    rw [hsub]
    congr 1
    have hns_eq : (⟨fun t => nsFun (field5 z) t - nsFun WStarField t,
        (continuous_ns (field5 z)).sub (continuous_ns WStarField)⟩ : FieldT) =
        R + ⟨phiStar, continuous_phiStar⟩ * D := by
      ext t; change nsFun (field5 z) t - nsFun WStarField t = _
      dsimp only [R]; change _ = (nsFun (field5 z) t - nsFun WStarField t - phiStar t * D t) + phiStar t * D t
      ring
    have hcf := inner_toLpC_U (⟨fun t => nsFun (field5 z) t - nsFun WStarField t,
      (continuous_ns (field5 z)).sub (continuous_ns WStarField)⟩ : FieldT) i.val
    conv_lhs at hcf => rw [hns_eq, toLpC_add, ← mulPhiLp_toLpC]
    have hcf' : ⟪U_Lp i.val, toLpC R + mulPhiLp (toLpC D)⟫_ℝ =
        cfFun (fun t => nsFun (field5 z) t - nsFun WStarField t) i.val := hcf
    rw [← hcf', real_inner_comm (U_Lp i.val) (mulPhiLp (linH h).val), ← inner_sub_right]
    change ⟪U_Lp i.val, toLpC R + mulPhiLp (toLpC D) - mulPhiLp (linH h).val⟫_ℝ =
      ⟪U_Lp i.val, toLpC R + mulPhiLp (toLpC D - (linH h).val)⟫_ℝ
    rw [mulPhiLp_sub, add_sub_assoc]
  rw [hcomp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i.val : ℝ) + 1)]
  have hdiv : |⟪U_Lp i.val, toLpC R + mulPhiLp E.val⟫_ℝ| / ((i.val : ℝ) + 1) ≤
      |⟪U_Lp i.val, toLpC R + mulPhiLp E.val⟫_ℝ| := div_le_self (abs_nonneg _) (by linarith)
  have hcs : |⟪U_Lp i.val, toLpC R + mulPhiLp E.val⟫_ℝ| ≤ ‖toLpC R + mulPhiLp E.val‖ := by
    have := abs_real_inner_le_norm (U_Lp i.val) (toLpC R + mulPhiLp E.val)
    have hu1 : ‖U_Lp i.val‖ = 1 := orthonormal_U_Lp.1 i.val
    rw [hu1, one_mul] at this
    exact this
  have htri := norm_add_le (toLpC R) (mulPhiLp E.val)
  have hmp := norm_mulPhiLp_le E.val
  have hEv : ‖E.val‖ = ‖E‖ := rfl
  have htot : ‖toLpC R + mulPhiLp E.val‖ ≤ 18 * ‖toLpC R‖ := by linarith
  have hfinal : 18 * ‖toLpC R‖ ≤ 4320 * ‖D‖ * ‖h‖ := by
    have h1 : 30 * ‖D‖ * ‖toLpC D‖ ≤ 240 * ‖D‖ * ‖h‖ := by
      have := mul_le_mul_of_nonneg_left hD_l2 (by positivity : 0 ≤ 30 * ‖D‖)
      linarith
    linarith
  have hlt : 4320 * ‖D‖ * ‖h‖ ≤ ε * ‖h‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
    linarith
  linarith

/-! ### Section 5: Certified Invertibility of linJ and Local Isolation of cStar -/

noncomputable def PField (r : Fin 5) : FieldT := evalBField (isL1_ofU (APList r) DP)

noncomputable def PH (r : Fin 5) : HSpace := toH (PField r)

lemma cfFun_PField (r : Fin 5) (k : ℕ) :
    cfFun (PField r) k = (getListI (APList r) k : ℝ) / (DP : ℝ) := by
  have h := cf_evalB (isL1_ofU (APList r) DP) k
  change cfFun (PField r) k = ofU (APList r) DP k / ((k : ℝ) + 1) at h
  rw [h]; dsimp only [ofU]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hk]

lemma norm_PH_le (r : Fin 5) : ‖PH r‖ ≤ 105 / 100 := by
  have hsq : ‖PH r‖ ^ 2 = (l2SqInt (APList r) : ℝ) / ((DP : ℝ) ^ 2) := by
    change ‖toLpC (PField r)‖ ^ 2 = _
    rw [norm_toLpC_sq, ← (parseval_field (PField r)).2]
    have hlen : (APList r).length = 28 := cert_AP_len r
    rw [tsum_eq_sum (s := Finset.range 28) (fun k hk => by
      rw [Finset.mem_range, not_lt] at hk
      rw [cfFun_PField, getListI_eq_zero_of_ge (APList r) (by omega)]; simp)]
    dsimp only [l2SqInt]
    rw [hlen, sumTree_eq_finset_sum _ 0 28 (by decide)]
    push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cfFun_PField]; simp only [zero_add, div_pow, sq]; ring
  have hcert : (l2SqInt (APList r) : ℝ) ≤ 1102500000000 := by exact_mod_cast cert_P_l2 r
  have hle : ‖PH r‖ ^ 2 ≤ (105 / 100 : ℝ) ^ 2 := by
    rw [hsq]
    have hdiv := div_le_div_of_nonneg_right hcert (by dsimp only [DP]; positivity : (0 : ℝ) ≤ (DP : ℝ) ^ 2)
    exact le_trans hdiv (by dsimp only [DP]; norm_num)
  nlinarith [norm_nonneg (PH r)]

lemma len_phAPEx (r : Fin 5) : (phAPEx r).length = 75 := by
  dsimp only [phAPEx]
  have hne1 : Aph ≠ [] := by decide
  have hne2 : APList r ≠ [] := List.ne_nil_of_length_pos (by rw [cert_AP_len r]; omega)
  rw [length_umulList Aph (APList r) hne1 hne2, cert_AP_len r]
  have : Aph.length = 48 := by decide
  omega

lemma cfFun_ph_mul_PField (r : Fin 5) (k : ℕ) :
    cfFun ((⟨evalB phSeq, continuous_evalB (isL1_ofU Aph Dp)⟩ * PField r : FieldT)) k =
      (getListI (phAPEx r) k : ℝ) / (((Dp * DP : ℕ) : ℝ)) := by
  have hbm : bmul phSeq (ofU (APList r) DP) = ofU (phAPEx r) (Dp * DP) :=
    bmul_ofU Aph (APList r) (by decide) (by decide)
  have heq : (⟨evalB phSeq, continuous_evalB (isL1_ofU Aph Dp)⟩ * PField r : FieldT) =
      evalBField (isL1_ofU (phAPEx r) (Dp * DP)) := by
    ext t
    change evalB phSeq t * evalB (ofU (APList r) DP) t = evalB (ofU (phAPEx r) (Dp * DP)) t
    rw [← evalB_bmul (isL1_ofU Aph Dp) (isL1_ofU (APList r) DP) t, hbm]
  rw [heq]
  have h := cf_evalB (isL1_ofU (phAPEx r) (Dp * DP)) k
  change cfFun (evalBField (isL1_ofU (phAPEx r) (Dp * DP))) k = ofU (phAPEx r) (Dp * DP) k / ((k : ℝ) + 1) at h
  rw [h]; dsimp only [ofU]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hk]

lemma linH_sub_PH_le (r : Fin 5) :
    ‖linH (Pi.single r (1 : ℝ)) - PH r‖ ≤ 111 / 10000 := by
  set er : Fin 5 → ℝ := Pi.single r (1 : ℝ)
  have hT_err : ‖T_lin er (PH r) - PH r‖ ≤ 37 / 60000 := by
    let phiApF : FieldT := ⟨evalB phSeq, continuous_evalB (isL1_ofU Aph Dp)⟩
    let phiDiffF : FieldT := ⟨fun t => phiStar t - evalB phSeq t,
      continuous_phiStar.sub (continuous_evalB (isL1_ofU Aph Dp))⟩
    have hdiff_l2 : ‖toLpC (phiDiffF * PField r)‖ ≤ 189 / 100000 := by
      have hsq : ‖toLpC (phiDiffF * PField r)‖ ^ 2 ≤ ((18 / 10000 : ℝ) * ‖PH r‖) ^ 2 := by
        rw [norm_toLpC_sq, mul_pow, show ‖PH r‖ ^ 2 = ∫ t : ISet, (PField r t) ^ 2 ∂mu from norm_toLpC_sq (PField r),
          ← integral_const_mul]
        refine integral_mono
          (integrable_mu_of_continuous ((phiDiffF * PField r).continuous.pow 2))
          (integrable_mu_of_continuous (continuous_const.mul ((PField r).continuous.pow 2))) fun t => ?_
        change ((phiStar t - evalB phSeq t) * PField r t) ^ 2 ≤ (18 / 10000 : ℝ) ^ 2 * (PField r t) ^ 2
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_phiStar_sub_phSeq t) 2
      have h1 : ‖toLpC (phiDiffF * PField r)‖ ≤ (18 / 10000 : ℝ) * ‖PH r‖ := by
        nlinarith [norm_nonneg (toLpC (phiDiffF * PField r)), norm_nonneg (PH r)]
      linarith [h1, norm_PH_le r]
    let resSeq : ℕ → ℝ := fun j =>
      if 5 ≤ j then (cfFun ((phiApF * PField r : FieldT)) j - ((j : ℝ) + 1) * cfFun (PField r) j) / ((j : ℝ) + 1) else 0
    let remSeq : ℕ → ℝ := fun j =>
      if 5 ≤ j then ⟪U_Lp j, toLpC (phiDiffF * PField r)⟫_ℝ / ((j : ℝ) + 1) else 0
    have hres_supp : ∀ j : ℕ, 80 ≤ j → resSeq j = 0 := fun j hj => by
      dsimp only [resSeq]
      split_ifs with h5
      · rw [cfFun_ph_mul_PField r j, cfFun_PField r j,
          getListI_eq_zero_of_ge (phAPEx r) (by rw [len_phAPEx r]; omega),
          getListI_eq_zero_of_ge (APList r) (by rw [cert_AP_len r]; omega)]
        simp
      · rfl
    have hres_mem : Memℓp (E := fun _ : ℕ => ℝ) resSeq 2 :=
      memℓp_of_summable_sq (summable_of_ne_finset_zero (s := Finset.range 80) fun j hj => by
        rw [Finset.mem_range, not_lt] at hj; rw [hres_supp j hj]; ring)
    have hrem_mem : Memℓp (E := fun _ : ℕ => ℝ) remSeq 2 := by
      refine memℓp_of_summable_sq ?_
      have hb := orthonormal_U_Lp.inner_products_summable (toLpC (phiDiffF * PField r))
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) hb
      dsimp only [remSeq]; split_ifs with h5
      · rw [div_pow, Real.norm_eq_abs, sq_abs]
        exact div_le_self (sq_nonneg _) (by have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith)
      · simp; positivity
    have hrepr_eq : hBasis.repr (T_lin er (PH r) - PH r) =
        ⟨resSeq, hres_mem⟩ + ⟨remSeq, hrem_mem⟩ := by
      ext j
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply,
        hBasis_repr_T_lin, hBasis_repr_apply]
      change (if hj : j < 5 then er ⟨j, hj⟩ else ⟪mulPhiLp (toLpC (PField r)), U_Lp j⟫_ℝ / ((j : ℝ) + 1)) -
        ⟪U_Lp j, toLpC (PField r)⟫_ℝ = resSeq j + remSeq j
      rw [inner_toLpC_U]
      by_cases hj : j < 5
      · rw [dif_pos hj]
        dsimp only [resSeq, remSeq]
        rw [if_neg (not_le.mpr hj), if_neg (not_le.mpr hj), add_zero]
        rw [cfFun_PField r j]
        have hlow := cert_AP_low r ⟨j, hj⟩
        dsimp only [er]
        by_cases hjr : j = r.val
        · have heq : (⟨j, hj⟩ : Fin 5) = r := Fin.ext hjr
          subst heq
          simp only [Pi.single_eq_same, beq_self_eq_true, ↓reduceIte] at hlow ⊢
          rw [hlow]
          have hDP : (DP : ℝ) ≠ 0 := by dsimp only [DP]; norm_num
          field_simp [hDP]; push_cast; ring
        · have hne : (⟨j, hj⟩ : Fin 5) ≠ r := fun heq => hjr (congr_arg Fin.val heq)
          have hbf : (j == r.val) = false := beq_false_of_ne hjr
          simp only [Pi.single_eq_of_ne hne, hbf, Bool.false_eq_true, ↓reduceIte] at hlow ⊢
          rw [hlow]; simp
      · have h5 : 5 ≤ j := not_lt.mp hj
        rw [dif_neg hj]
        dsimp only [resSeq, remSeq]
        rw [if_pos h5, if_pos h5]
        have hmp : mulPhiLp (toLpC (PField r)) = toLpC (phiApF * PField r) + toLpC (phiDiffF * PField r) := by
          rw [mulPhiLp_toLpC, ← toLpC_add]
          congr 1; ext t
          change phiStar t * PField r t = evalB phSeq t * PField r t + (phiStar t - evalB phSeq t) * PField r t
          ring
        rw [hmp, real_inner_comm (U_Lp j) _, inner_add_right, inner_toLpC_U]
        have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hj1]; ring
    have hnorm_res : ‖(⟨resSeq, hres_mem⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤ 3 / 10000 := by
      have hsq : ‖(⟨resSeq, hres_mem⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ^ 2 ≤ (3 / 10000 : ℝ) ^ 2 := by
        rw [lp2_norm_sq]
        change (∑' j : ℕ, (resSeq j) ^ 2) ≤ (3 / 10000 : ℝ) ^ 2
        rw [tsum_eq_sum (s := Finset.range 80) (fun j hj => by
          rw [Finset.mem_range, not_lt] at hj; rw [hres_supp j hj]; ring)]
        have hsum_le : ∑ j ∈ Finset.range 80, (resSeq j) ^ 2 ≤
            (1 / 36 : ℝ) * ((l2ResP36Int r : ℝ) / (((Dp * DP : ℕ) : ℝ) ^ 2)) := by
          dsimp only [l2ResP36Int]
          rw [sumTree_eq_finset_sum _ 5 75 (by decide)]
          push_cast
          rw [Finset.sum_div, Finset.mul_sum]
          have hsplit80 : ∑ j ∈ Finset.range 80, (resSeq j) ^ 2 =
              ∑ k ∈ Finset.range 75, (resSeq (5 + k)) ^ 2 := by
            rw [show (80 : ℕ) = 5 + 75 by decide, Finset.sum_range_add]
            have h0 : ∑ x ∈ Finset.range 5, (resSeq x) ^ 2 = 0 :=
              Finset.sum_eq_zero fun x hx => by
                rw [Finset.mem_range] at hx; dsimp only [resSeq]; rw [if_neg (not_le.mpr hx)]; ring
            rw [h0, zero_add]
          rw [hsplit80]
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp only [resSeq]
          rw [if_pos (by omega : 5 ≤ 5 + k), cfFun_ph_mul_PField r (5 + k), cfFun_PField r (5 + k)]
          have hnum : (getListI (phAPEx r) (5 + k) : ℝ) / ((Dp * DP : ℕ) : ℝ) -
              (((5 + k : ℕ) : ℝ) + 1) * ((getListI (APList r) (5 + k) : ℝ) / (DP : ℝ)) =
              ((getListI (phAPEx r) (5 + k) : ℝ) -
                (((5 + k : ℕ) : ℝ) + 1) * (Dp : ℝ) * (getListI (APList r) (5 + k) : ℝ)) /
                ((Dp : ℝ) * (DP : ℝ)) := by
            have hDp : (Dp : ℝ) ≠ 0 := by dsimp only [Dp]; norm_num
            have hDP : (DP : ℝ) ≠ 0 := by dsimp only [DP]; norm_num
            push_cast; field_simp [hDp, hDP]
          rw [hnum, div_pow, div_pow]
          have hge : (36 : ℝ) ≤ (((5 + k : ℕ) : ℝ) + 1) ^ 2 := by
            have : (6 : ℝ) ≤ ((5 + k : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ (5 + k) + 1)
            nlinarith
          have hden_pos : (0 : ℝ) < (((5 + k : ℕ) : ℝ) + 1) ^ 2 := by positivity
          have hD_pos : (0 : ℝ) < ((Dp : ℝ) * (DP : ℝ)) ^ 2 := by dsimp only [Dp, DP]; positivity
          rw [div_le_iff₀ hden_pos]
          have heq_rhs : (1 / 36 : ℝ) *
              (((getListI (phAPEx r) (5 + k) : ℝ) - ((5 + k : ℝ) + 1) * (Dp : ℝ) * (getListI (APList r) (5 + k) : ℝ)) *
               ((getListI (phAPEx r) (5 + k) : ℝ) - ((5 + k : ℝ) + 1) * (Dp : ℝ) * (getListI (APList r) (5 + k) : ℝ)) /
               ((Dp : ℝ) * (DP : ℝ)) ^ 2) * (((5 + k : ℕ) : ℝ) + 1) ^ 2 =
              ((((5 + k : ℕ) : ℝ) + 1) ^ 2 / 36) *
                (((getListI (phAPEx r) (5 + k) : ℝ) - (((5 + k : ℕ) : ℝ) + 1) * (Dp : ℝ) * (getListI (APList r) (5 + k) : ℝ)) ^ 2 /
                ((Dp : ℝ) * (DP : ℝ)) ^ 2) := by
            push_cast; ring
          rw [heq_rhs]
          have hfrac : (1 : ℝ) ≤ (((5 + k : ℕ) : ℝ) + 1) ^ 2 / 36 := by
            rw [le_div_iff₀ (by norm_num)]; linarith
          nlinarith [div_nonneg (sq_nonneg ((getListI (phAPEx r) (5 + k) : ℝ) -
            (((5 + k : ℕ) : ℝ) + 1) * (Dp : ℝ) * (getListI (APList r) (5 + k) : ℝ))) hD_pos.le]
        have hcert : (l2ResP36Int r : ℝ) ≤ 324000000000000000000 := by exact_mod_cast cert_P_res r
        have hdiv := div_le_div_of_nonneg_right hcert (by dsimp only [Dp, DP]; positivity : (0 : ℝ) ≤ ((Dp * DP : ℕ) : ℝ) ^ 2)
        have hnum_le : (1 / 36 : ℝ) * (324000000000000000000 / ((Dp * DP : ℕ) : ℝ) ^ 2) ≤ (3 / 10000 : ℝ) ^ 2 := by
          dsimp only [Dp, DP]; norm_num
        linarith [hsum_le, hdiv, hnum_le]
      nlinarith [norm_nonneg (⟨resSeq, hres_mem⟩ : lp (fun _ : ℕ => ℝ) 2)]
    have hnorm_rem : ‖(⟨remSeq, hrem_mem⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤ 189 / 600000 := by
      have hsq : ‖(⟨remSeq, hrem_mem⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ^ 2 ≤ ((1 / 6 : ℝ) * ‖toLpC (phiDiffF * PField r)‖) ^ 2 := by
        rw [lp2_norm_sq]
        change (∑' j : ℕ, (remSeq j) ^ 2) ≤ _
        have hs_rem : Summable (fun j : ℕ => (remSeq j) ^ 2) := by
          have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
          have h := hrem_mem.summable hp
          have h2 : (2 : ENNReal).toReal = 2 := by norm_num
          rw [h2] at h
          exact h.congr fun j => by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
        have hb := orthonormal_U_Lp.inner_products_summable (toLpC (phiDiffF * PField r))
        calc ∑' j : ℕ, (remSeq j) ^ 2
            ≤ ∑' j : ℕ, (1 / 36 : ℝ) * ‖⟪U_Lp j, toLpC (phiDiffF * PField r)⟫_ℝ‖ ^ 2 := by
              refine hs_rem.tsum_le_tsum (fun j => ?_) (hb.mul_left _)
              dsimp only [remSeq]; split_ifs with h5
              · rw [div_pow, Real.norm_eq_abs, sq_abs]
                have hge : (36 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
                  have : (6 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ j + 1)
                  nlinarith
                rw [div_le_iff₀ (by positivity)]
                nlinarith [sq_nonneg ⟪U_Lp j, toLpC (phiDiffF * PField r)⟫_ℝ]
              · simp; positivity
          _ = (1 / 36 : ℝ) * ∑' j : ℕ, ‖⟪U_Lp j, toLpC (phiDiffF * PField r)⟫_ℝ‖ ^ 2 := tsum_mul_left
          _ ≤ (1 / 36 : ℝ) * ‖toLpC (phiDiffF * PField r)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (orthonormal_U_Lp.tsum_inner_products_le _) (by norm_num)
          _ = ((1 / 6 : ℝ) * ‖toLpC (phiDiffF * PField r)‖) ^ 2 := by ring
      have h1 : ‖(⟨remSeq, hrem_mem⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤ (1 / 6 : ℝ) * ‖toLpC (phiDiffF * PField r)‖ := by
        nlinarith [norm_nonneg (⟨remSeq, hrem_mem⟩ : lp (fun _ : ℕ => ℝ) 2), norm_nonneg (toLpC (phiDiffF * PField r))]
      linarith
    have hnorm_tot : ‖T_lin er (PH r) - PH r‖ ≤
        ‖(⟨resSeq, hres_mem⟩ : lp (fun _ : ℕ => ℝ) 2)‖ + ‖(⟨remSeq, hrem_mem⟩ : lp (fun _ : ℕ => ℝ) 2)‖ := by
      rw [← LinearIsometryEquiv.norm_map hBasis.repr, hrepr_eq]
      exact norm_add_le _ _
    linarith
  -- Contraction a posteriori bound: ||x* - x0|| <= 18 * ||T x0 - x0||
  have hcontr : ‖linH er - PH r‖ ≤ (17 / 18 : ℝ) * ‖linH er - PH r‖ + ‖T_lin er (PH r) - PH r‖ := by
    have hsplit : linH er - PH r = (T_lin er (linH er) - T_lin er (PH r)) + (T_lin er (PH r) - PH r) := by
      rw [linH_fixed er]; abel
    have htri : ‖linH er - PH r‖ ≤ ‖T_lin er (linH er) - T_lin er (PH r)‖ + ‖T_lin er (PH r) - PH r‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hlip := (T_lin_contracting er).2.dist_le_mul (linH er) (PH r)
    rw [dist_eq_norm, dist_eq_norm] at hlip
    push_cast at hlip
    linarith
  linarith

noncomputable def JAp (i r : Fin 5) : ℝ :=
  (JAp60Int i r : ℝ) / ((60 * Dp * DP : ℕ) : ℝ)

lemma JAp_eq (i r : Fin 5) :
    JAp i r = (getListI (phAPEx r) i.val : ℝ) / (((Dp * DP : ℕ) : ℝ) * ((i.val : ℝ) + 1)) -
      (if i.val = r.val then (1 : ℝ) else 0) := by
  dsimp only [JAp, JAp60Int]
  have hDp : (Dp : ℝ) ≠ 0 := by dsimp only [Dp]; norm_num
  have hDP : (DP : ℝ) ≠ 0 := by dsimp only [DP]; norm_num
  have h60 : ((60 : Int) / ((i.val + 1 : Int)) : Int) * ((i.val + 1 : Int)) = 60 := by
    fin_cases i <;> decide
  have h60R : (((60 : Int) / ((i.val + 1 : Int)) : Int) : ℝ) * ((i.val : ℝ) + 1) = 60 := by
    have := (Int.cast_inj (α := ℝ)).mpr h60
    push_cast at this; exact this
  have hi1 : ((i.val : ℝ) + 1) ≠ 0 := by positivity
  by_cases hir : i.val = r.val
  · have hb : (i.val == r.val) = true := beq_iff_eq.mpr hir
    rw [if_pos hir, hb]; simp only [↓reduceIte]
    push_cast
    rw [div_sub_one (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (getListI (phAPEx r) i.val : ℝ) * (Dp : ℝ) * (DP : ℝ) * h60R
  · have hb : (i.val == r.val) = false := beq_false_of_ne hir
    rw [if_neg hir, hb]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (getListI (phAPEx r) i.val : ℝ) * (Dp : ℝ) * (DP : ℝ) * h60R

lemma col_err_l1_le (r : Fin 5) :
    ∑ i : Fin 5, |linJ (Pi.single r (1 : ℝ)) i - JAp i r| ≤ 82 / 1000 := by
  set er : Fin 5 → ℝ := Pi.single r (1 : ℝ)
  let phiApF : FieldT := ⟨evalB phSeq, continuous_evalB (isL1_ofU Aph Dp)⟩
  let phiDiffF : FieldT := ⟨fun t => phiStar t - evalB phSeq t,
    continuous_phiStar.sub (continuous_evalB (isL1_ofU Aph Dp))⟩
  set W : L2Mu := toLpC (phiDiffF * PField r) + mulPhiLp ((linH er - PH r).val)
  have hW_norm : ‖W‖ ≤ 65 / 1000 := by
    have hdiff_l2 : ‖toLpC (phiDiffF * PField r)‖ ≤ 189 / 100000 := by
      have hsq : ‖toLpC (phiDiffF * PField r)‖ ^ 2 ≤ ((18 / 10000 : ℝ) * ‖PH r‖) ^ 2 := by
        rw [norm_toLpC_sq, mul_pow, show ‖PH r‖ ^ 2 = ∫ t : ISet, (PField r t) ^ 2 ∂mu from norm_toLpC_sq (PField r),
          ← integral_const_mul]
        refine integral_mono
          (integrable_mu_of_continuous ((phiDiffF * PField r).continuous.pow 2))
          (integrable_mu_of_continuous (continuous_const.mul ((PField r).continuous.pow 2))) fun t => ?_
        change ((phiStar t - evalB phSeq t) * PField r t) ^ 2 ≤ (18 / 10000 : ℝ) ^ 2 * (PField r t) ^ 2
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_phiStar_sub_phSeq t) 2
      have h1 : ‖toLpC (phiDiffF * PField r)‖ ≤ (18 / 10000 : ℝ) * ‖PH r‖ := by
        nlinarith [norm_nonneg (toLpC (phiDiffF * PField r)), norm_nonneg (PH r)]
      linarith [h1, norm_PH_le r]
    have htri := norm_add_le (toLpC (phiDiffF * PField r)) (mulPhiLp ((linH er - PH r).val))
    have hmp := norm_mulPhiLp_le ((linH er - PH r).val)
    have hv : ‖(linH er - PH r).val‖ = ‖linH er - PH r‖ := rfl
    linarith [hdiff_l2, htri, hmp, hv, linH_sub_PH_le r]
  have hterm : ∀ i : Fin 5, linJ er i - JAp i r = ⟪U_Lp i.val, W⟫_ℝ / ((i.val : ℝ) + 1) := fun i => by
    rw [linJ_apply, JAp_eq]
    have her_eq : er i = if i.val = r.val then (1 : ℝ) else 0 := by
      dsimp only [er]
      by_cases h : i = r
      · subst h; simp
      · have hne : i.val ≠ r.val := fun heq => h (Fin.ext heq)
        rw [Pi.single_eq_of_ne h, if_neg hne]
    rw [her_eq]
    have hsub : ⟪mulPhiLp (linH er).val, U_Lp i.val⟫_ℝ / ((i.val : ℝ) + 1) -
        (if i.val = r.val then (1 : ℝ) else 0) -
        ((getListI (phAPEx r) i.val : ℝ) / (((Dp * DP : ℕ) : ℝ) * ((i.val : ℝ) + 1)) -
          (if i.val = r.val then (1 : ℝ) else 0)) =
        (⟪U_Lp i.val, mulPhiLp (linH er).val⟫_ℝ - cfFun ((phiApF * PField r : FieldT)) i.val) / ((i.val : ℝ) + 1) := by
      rw [cfFun_ph_mul_PField r i.val, real_inner_comm (mulPhiLp (linH er).val)]
      rw [div_mul_eq_div_div, sub_div]
      ring
    rw [hsub]
    congr 1
    rw [← inner_toLpC_U (phiApF * PField r) i.val, ← inner_sub_right]
    congr 1
    have hmp : mulPhiLp (toLpC (PField r)) = toLpC (phiApF * PField r) + toLpC (phiDiffF * PField r) := by
      rw [mulPhiLp_toLpC, ← toLpC_add]
      congr 1; ext t
      change phiStar t * PField r t = evalB phSeq t * PField r t + (phiStar t - evalB phSeq t) * PField r t
      ring
    have hsplit : mulPhiLp (linH er).val = mulPhiLp (toLpC (PField r)) + mulPhiLp ((linH er - PH r).val) := by
      have : (linH er).val = toLpC (PField r) + (linH er - PH r).val := by
        change (linH er).val = (PH r).val + ((linH er).val - (PH r).val); abel
      rw [this, mulPhiLp_add]
    rw [hsplit, hmp]
    dsimp only [W]; abel
  -- Cauchy-Schwarz over Fin 5: (sum |<U_i, W>| / (i+1))^2 <= (sum 1/(i+1)^2) * (sum <U_i, W>^2) <= (25/16) * ||W||^2
  have hsq : (∑ i : Fin 5, |linJ er i - JAp i r|) ^ 2 ≤ ((5 / 4 : ℝ) * ‖W‖) ^ 2 := by
    have hrew : ∑ i : Fin 5, |linJ er i - JAp i r| =
        ∑ i : Fin 5, (1 / ((i.val : ℝ) + 1)) * |⟪U_Lp i.val, W⟫_ℝ| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hterm i, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i.val : ℝ) + 1), one_div_mul_eq_div]
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 5 => (1 : ℝ) / ((i.val : ℝ) + 1)) (fun i : Fin 5 => |⟪U_Lp i.val, W⟫_ℝ|)
    have hfac : ∑ i : Fin 5, ((1 : ℝ) / ((i.val : ℝ) + 1)) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_five]; norm_num
    have hbes : ∑ i : Fin 5, |⟪U_Lp i.val, W⟫_ℝ| ^ 2 ≤ ‖W‖ ^ 2 := by
      have h1 : ∑ i : Fin 5, |⟪U_Lp i.val, W⟫_ℝ| ^ 2 =
          ∑ k ∈ Finset.range 5, ‖⟪U_Lp k, W⟫_ℝ‖ ^ 2 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs]
      rw [h1]
      exact orthonormal_U_Lp.sum_inner_products_le W
    have hprod := mul_le_mul hfac hbes (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [mul_pow]
    exact le_trans hcs hprod
  have hsum_nn : 0 ≤ ∑ i : Fin 5, |linJ er i - JAp i r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∑ i : Fin 5, |linJ er i - JAp i r| ≤ (5 / 4 : ℝ) * ‖W‖ := by
    nlinarith [norm_nonneg W]
  linarith

noncomputable def JinvMat (row col : Fin 5) : ℝ :=
  (JinvInt row col : ℝ) / (DJ : ℝ)

lemma linJ_injective : Function.Injective linJ_lm := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hJ_col : ∀ r : Fin 5,
      ∑ row : Fin 5, |(if row = r then (1 : ℝ) else 0) -
        ∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i| ≤ 1 / 2 := fun r => by
    have hres_ap : ∑ row : Fin 5, |(if row = r then (1 : ℝ) else 0) -
        ∑ i : Fin 5, JinvMat row i * JAp i r| ≤ 1 / 1000 := by
      have hsum_eq : ∑ row : Fin 5, |(if row = r then (1 : ℝ) else 0) -
            ∑ i : Fin 5, JinvMat row i * JAp i r| =
          (JInvErrColInt r : ℝ) / ((60 * DJ * Dp * DP : ℕ) : ℝ) := by
        dsimp only [JInvErrColInt]
        rw [Fin.sum_univ_five]
        have hterm : ∀ row : Fin 5,
            |(if row = r then (1 : ℝ) else 0) - ∑ i : Fin 5, JinvMat row i * JAp i r| =
            ((((if row.val == r.val then (60 : Int) * (DJ : Int) * (Dp : Int) * (DP : Int) else 0) -
              (JinvInt row 0 * JAp60Int 0 r + JinvInt row 1 * JAp60Int 1 r +
               JinvInt row 2 * JAp60Int 2 r + JinvInt row 3 * JAp60Int 3 r +
               JinvInt row 4 * JAp60Int 4 r)).natAbs : Int) : ℝ) / ((60 * DJ * Dp * DP : ℕ) : ℝ) := fun row => by
          rw [Fin.sum_univ_five]
          dsimp only [JinvMat, JAp]
          have hD : (0 : ℝ) < ((60 * DJ * Dp * DP : ℕ) : ℝ) := by dsimp only [DJ, Dp, DP]; positivity
          have hDJ : (DJ : ℝ) ≠ 0 := by dsimp only [DJ]; norm_num
          have hDp : (Dp : ℝ) ≠ 0 := by dsimp only [Dp]; norm_num
          have hDP : (DP : ℝ) ≠ 0 := by dsimp only [DP]; norm_num
          have heq : (if row = r then (1 : ℝ) else 0) -
              ((JinvInt row 0 : ℝ) / (DJ : ℝ) * ((JAp60Int 0 r : ℝ) / ((60 * Dp * DP : ℕ) : ℝ)) +
               (JinvInt row 1 : ℝ) / (DJ : ℝ) * ((JAp60Int 1 r : ℝ) / ((60 * Dp * DP : ℕ) : ℝ)) +
               (JinvInt row 2 : ℝ) / (DJ : ℝ) * ((JAp60Int 2 r : ℝ) / ((60 * Dp * DP : ℕ) : ℝ)) +
               (JinvInt row 3 : ℝ) / (DJ : ℝ) * ((JAp60Int 3 r : ℝ) / ((60 * Dp * DP : ℕ) : ℝ)) +
               (JinvInt row 4 : ℝ) / (DJ : ℝ) * ((JAp60Int 4 r : ℝ) / ((60 * Dp * DP : ℕ) : ℝ))) =
              ((if row.val == r.val then (60 : ℝ) * (DJ : ℝ) * (Dp : ℝ) * (DP : ℝ) else 0) -
                ((JinvInt row 0 : ℝ) * (JAp60Int 0 r : ℝ) + (JinvInt row 1 : ℝ) * (JAp60Int 1 r : ℝ) +
                 (JinvInt row 2 : ℝ) * (JAp60Int 2 r : ℝ) + (JinvInt row 3 : ℝ) * (JAp60Int 3 r : ℝ) +
                 (JinvInt row 4 : ℝ) * (JAp60Int 4 r : ℝ))) / ((60 * DJ * Dp * DP : ℕ) : ℝ) := by
            by_cases hrr : row = r
            · subst hrr; simp only [↓reduceIte, beq_self_eq_true]
              push_cast; field_simp [hDJ, hDp, hDP]
            · have hne : row.val ≠ r.val := fun h => hrr (Fin.ext h)
              have hb : (row.val == r.val) = false := beq_false_of_ne hne
              rw [if_neg hrr, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
              push_cast; field_simp [hDJ, hDp, hDP]; ring
          rw [heq, abs_div, abs_of_pos hD]
          push_cast
          by_cases hrr : row = r
          · subst hrr; simp
          · have hne : row.val ≠ r.val := fun h => hrr (Fin.ext h)
            have hb : (row.val == r.val) = false := beq_false_of_ne hne
            simp [hb]
        rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4]
        push_cast; ring
      rw [hsum_eq]
      have hc : (JInvErrColInt r : ℝ) ≤ 6000000000000000 := by exact_mod_cast cert_Jinv_res r
      have hdiv := div_le_div_of_nonneg_right hc (by dsimp only [DJ, Dp, DP]; positivity : (0 : ℝ) ≤ ((60 * DJ * Dp * DP : ℕ) : ℝ))
      exact le_trans hdiv (by dsimp only [DJ, Dp, DP]; norm_num)
    have hinv_col : ∀ i : Fin 5, ∑ row : Fin 5, |JinvMat row i| ≤ 385 / 100 := fun i => by
      have hsum : ∑ row : Fin 5, |JinvMat row i| = (JInvColNormInt i : ℝ) / (DJ : ℝ) := by
        dsimp only [JInvColNormInt, JinvMat]
        rw [Fin.sum_univ_five]
        have hDJ : (0 : ℝ) < (DJ : ℝ) := by dsimp only [DJ]; positivity
        simp_rw [abs_div, abs_of_pos hDJ]
        push_cast; ring
      rw [hsum]
      have hc : (JInvColNormInt i : ℝ) ≤ 38500 := by exact_mod_cast cert_Jinv_norm i
      have hdiv := div_le_div_of_nonneg_right hc (by dsimp only [DJ]; positivity : (0 : ℝ) ≤ (DJ : ℝ))
      exact le_trans hdiv (by dsimp only [DJ]; norm_num)
    have hdiff_sum : ∑ row : Fin 5, |∑ i : Fin 5, JinvMat row i * (linJ (Pi.single r (1 : ℝ)) i - JAp i r)| ≤
        (385 / 100 : ℝ) * (82 / 1000 : ℝ) := by
      calc ∑ row : Fin 5, |∑ i : Fin 5, JinvMat row i * (linJ (Pi.single r (1 : ℝ)) i - JAp i r)|
          ≤ ∑ row : Fin 5, ∑ i : Fin 5, |JinvMat row i| * |linJ (Pi.single r (1 : ℝ)) i - JAp i r| := by
            refine Finset.sum_le_sum fun row _ => ?_
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => by rw [abs_mul])
        _ = ∑ i : Fin 5, (∑ row : Fin 5, |JinvMat row i|) * |linJ (Pi.single r (1 : ℝ)) i - JAp i r| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ i : Fin 5, (385 / 100 : ℝ) * |linJ (Pi.single r (1 : ℝ)) i - JAp i r| :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hinv_col i) (abs_nonneg _)
        _ = (385 / 100 : ℝ) * ∑ i : Fin 5, |linJ (Pi.single r (1 : ℝ)) i - JAp i r| := (Finset.mul_sum _ _ _).symm
        _ ≤ (385 / 100 : ℝ) * (82 / 1000 : ℝ) := mul_le_mul_of_nonneg_left (col_err_l1_le r) (by norm_num)
    have htri : ∑ row : Fin 5, |(if row = r then (1 : ℝ) else 0) -
          ∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i| ≤
        (∑ row : Fin 5, |(if row = r then (1 : ℝ) else 0) - ∑ i : Fin 5, JinvMat row i * JAp i r|) +
        ∑ row : Fin 5, |∑ i : Fin 5, JinvMat row i * (linJ (Pi.single r (1 : ℝ)) i - JAp i r)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun row _ => ?_
      have heq : (if row = r then (1 : ℝ) else 0) - ∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i =
          ((if row = r then (1 : ℝ) else 0) - ∑ i : Fin 5, JinvMat row i * JAp i r) -
          ∑ i : Fin 5, JinvMat row i * (linJ (Pi.single r (1 : ℝ)) i - JAp i r) := by
        have : ∑ i : Fin 5, JinvMat row i * (linJ (Pi.single r (1 : ℝ)) i - JAp i r) =
            (∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i) -
            ∑ i : Fin 5, JinvMat row i * JAp i r := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      rw [heq]; exact abs_sub _ _
    linarith [htri, hres_ap, hdiff_sum]
  -- Now use linJ_lm v = 0 to prove sum |v r| <= (1/2) * sum |v r|
  have hv_expand : v = ∑ r : Fin 5, v r • Pi.single r (1 : ℝ) := by
    ext row
    rw [Finset.sum_apply, Finset.sum_eq_single row]
    · simp
    · intro r _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJv_expand : ∀ i : Fin 5, ∑ r : Fin 5, v r * linJ (Pi.single r (1 : ℝ)) i = 0 := fun i => by
    have h0 : linJ_lm v i = 0 := congr_fun hv i
    rw [hv_expand, map_sum, Finset.sum_apply] at h0
    have heq : (∑ r : Fin 5, linJ_lm (v r • Pi.single r (1 : ℝ)) i) =
        ∑ r : Fin 5, v r * linJ (Pi.single r (1 : ℝ)) i := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul]; rfl
    linarith
  have hv_id : ∀ row : Fin 5, v row =
      ∑ r : Fin 5, ((if row = r then (1 : ℝ) else 0) -
        ∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i) * v r := fun row => by
    have h1 : ∑ r : Fin 5, (if row = r then (1 : ℝ) else 0) * v r = v row := by
      rw [Finset.sum_eq_single row]
      · simp
      · intro r _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ r : Fin 5, (∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i) * v r = 0 := by
      have hrew : (∑ r : Fin 5, (∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i) * v r) =
          ∑ i : Fin 5, JinvMat row i * ∑ r : Fin 5, v r * linJ (Pi.single r (1 : ℝ)) i := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hrew]
      refine Finset.sum_eq_zero fun i _ => by rw [hJv_expand i, mul_zero]
    have hsub : ∑ r : Fin 5, ((if row = r then (1 : ℝ) else 0) -
          ∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i) * v r =
        (∑ r : Fin 5, (if row = r then (1 : ℝ) else 0) * v r) -
        ∑ r : Fin 5, (∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i) * v r := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  have hl1_le : ∑ row : Fin 5, |v row| ≤ (1 / 2 : ℝ) * ∑ r : Fin 5, |v r| := by
    calc ∑ row : Fin 5, |v row|
        ≤ ∑ row : Fin 5, ∑ r : Fin 5,
            |(if row = r then (1 : ℝ) else 0) - ∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i| * |v r| := by
          refine Finset.sum_le_sum fun row _ => ?_
          rw [hv_id row]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => by rw [abs_mul])
      _ = ∑ r : Fin 5, (∑ row : Fin 5,
            |(if row = r then (1 : ℝ) else 0) - ∑ i : Fin 5, JinvMat row i * linJ (Pi.single r (1 : ℝ)) i|) * |v r| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ r : Fin 5, (1 / 2 : ℝ) * |v r| :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hJ_col r) (abs_nonneg _)
      _ = (1 / 2 : ℝ) * ∑ r : Fin 5, |v r| := (Finset.mul_sum _ _ _).symm
  have hsum0 : ∑ r : Fin 5, |v r| = 0 := by
    have hnn : 0 ≤ ∑ r : Fin 5, |v r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  ext r
  have hr0 : |v r| = 0 := by
    have hle := Finset.single_le_sum (f := fun i : Fin 5 => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    linarith [abs_nonneg (v r)]
  exact abs_eq_zero.mp hr0

lemma exists_deriv_equiv_residual5 :
    ∃ d : (Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ), HasFDerivAt residual5 d.toContinuousLinearMap cStar := by
  let e : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) := LinearEquiv.ofInjectiveEndo linJ_lm linJ_injective
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  have heq : e.toContinuousLinearEquiv.toContinuousLinearMap = linJ := by
    ext h i
    rfl
  rw [heq]
  exact hasFDerivAt_residual5_linJ

lemma exists_isolated_cStar :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : Fin 5 → ℝ, dist z cStar < ε → residual5 z = 0 → z = cStar := by
  obtain ⟨d, hd⟩ := exists_deriv_equiv_residual5
  have hcoerc : ∃ C : ℝ, 0 < C ∧ ∀ h : Fin 5 → ℝ, C * ‖h‖ ≤ ‖d h‖ := by
    let M : ℝ := ‖(d.symm : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ))‖ + 1
    refine ⟨1 / M, by positivity, fun h => ?_⟩
    have h1 : ‖h‖ = ‖d.symm (d h)‖ := by rw [d.symm_apply_apply]
    have h2 : ‖d.symm (d h)‖ ≤ ‖(d.symm : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ))‖ * ‖d h‖ :=
      (d.symm : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)).le_opNorm (d h)
    have h3 : ‖h‖ ≤ M * ‖d h‖ := by
      dsimp only [M]; nlinarith [norm_nonneg (d h)]
    rw [one_div_mul_eq_div, div_le_iff₀ (by dsimp only [M]; positivity)]
    linarith
  obtain ⟨C, hCpos, hC⟩ := hcoerc
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd
  have hev := Metric.eventually_nhds_iff.mp (hd (half_pos hCpos))
  obtain ⟨ε, hεpos, hε⟩ := hev
  refine ⟨ε, hεpos, fun z hz hres => ?_⟩
  set h : Fin 5 → ℝ := z - cStar
  have hh : dist h 0 < ε := by rw [dist_zero_right]; rw [dist_eq_norm] at hz; exact hz
  have hsmall := hε hh
  have hch : cStar + h = z := add_sub_cancel cStar z
  rw [hch, hres, residual5_cStar, sub_zero, zero_sub, norm_neg] at hsmall
  have h1 : C * ‖h‖ ≤ ‖(d : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) h‖ := hC h
  have hnorm0 : ‖h‖ = 0 := by nlinarith [norm_nonneg h]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end Route255Linearize
