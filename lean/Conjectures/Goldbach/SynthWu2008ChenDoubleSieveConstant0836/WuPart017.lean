import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart008
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart009
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart010

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMinusFirstCrossingProducer

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10MinusFirstCrossingProducer

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

open Section10Equation1053MinusFirstCrossing

open Section10CanonicalXi

set_option maxHeartbeats 1200000 in

lemma normalizedMinusBase_continuousAt
    {R : ℝ → ℝ} {β s : ℝ} (h : FirstCrossingDDEApparatus R β)
    (hβs : β < s) :
    ContinuousAt (normalizedMinusBase R xi) s := by
  have hsR : β - 1 < s := by linarith
  have hsmR : β - 1 < s - 1 := by linarith
  have hs0 : s ≠ 0 := by linarith [h.beta_ge_one]
  have hRs : 0 < R s := h.positive s hsR
  have hRc : ContinuousAt R s :=
    h.continuous.continuousAt (Ioi_mem_nhds hsR)
  have hRmc : ContinuousAt (fun u : ℝ => R (u - 1)) s :=
    (h.continuous.continuousAt (Ioi_mem_nhds hsmR)).comp_of_eq
      (continuousAt_id.sub continuousAt_const) (by simp)
  exact (((hRmc.neg.div (continuousAt_id.mul hRc)
    (mul_ne_zero hs0 (ne_of_gt hRs))).add xi_continuous.continuousAt).sub
      (continuousAt_const.div continuousAt_id hs0))

set_option maxHeartbeats 1200000 in

theorem minusFirstCrossing_of_reaches
    {R : ℝ → ℝ} {β c S v : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβS : β < S) (hβoneS : β + 1 ≤ S)
    (hinitial : ∀ u ∈ Icc β S, normalizedMinusBase R xi u < c)
    (hSv : S ≤ v) (hv : c ≤ normalizedMinusBase R xi v) :
    ∃ w : MinusFirstCrossing R xi c β S, S ≤ w.s := by
  let f : ℝ → ℝ := normalizedMinusBase R xi
  let K : Set ℝ := Icc S v ∩ f ⁻¹' Ici c
  have hfcont : ContinuousOn f (Icc S v) := by
    intro u hu
    exact (normalizedMinusBase_continuousAt h (hβS.trans_le hu.1)).continuousWithinAt
  have hKclosed : IsClosed K :=
    hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hKcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hKclosed inter_subset_left
  have hvK : v ∈ K := by
    exact ⟨⟨hSv, le_rfl⟩, hv⟩
  obtain ⟨s, hsK, hsleast⟩ := hKcompact.exists_isLeast ⟨v, hvK⟩
  have hSs : S ≤ s := hsK.1.1
  have hsv : s ≤ v := hsK.1.2
  have hcross : c ≤ f s := hsK.2
  have hSlt : S < s := by
    apply lt_of_le_of_ne hSs
    intro hEq
    have hfs : f S < c := hinitial S ⟨hβS.le, le_rfl⟩
    rw [← hEq] at hcross
    exact (not_le_of_gt hfs) hcross
  let slope : ℝ → ℝ := fun u => f u - c
  have hslope_cont : ContinuousAt slope s := by
    exact (normalizedMinusBase_continuousAt h (hβS.trans hSlt)).sub continuousAt_const
  have hlogCont : ContinuousOn (logEnvelopeMinus R xi c) (Icc β s) := by
    intro u hu
    have huR : β - 1 < u := by linarith [hu.1]
    have hRu : 0 < R u := h.positive u huR
    have hRc : ContinuousAt R u :=
      h.continuous.continuousAt (Ioi_mem_nhds huR)
    exact ((hRc.log (ne_of_gt hRu)).add
      (xiPhase_hasDerivAt canonicalXi_proposition1020 u).continuousAt |>.sub
        ((hasDerivAt_id u).const_mul c).continuousAt).continuousWithinAt
  have hderiv : ∀ u ∈ Ioc β s,
      HasDerivAt (logEnvelopeMinus R xi c) (slope u) u := by
    intro u hu
    have hβ0 : 0 < β := zero_lt_one.trans_le h.beta_ge_one
    have hu0 : 0 < u := hβ0.trans hu.1
    have hRu : 0 < R u := h.positive u
      ((sub_lt_self β one_pos).trans hu.1)
    have hdde : HasDerivAt R (-(2 * R u + R (u - 1)) / u) u :=
      h.original_dde u hu.1
    have hlog := lemma1028_logEnvelopeMinus_hasDerivAt
      canonicalXi_proposition1020 (c := c) hu0 hRu hdde
    convert hlog using 1
    dsimp [slope, f, normalizedMinusBase]
    ring
  have hinitialSlope : ∀ u ∈ Icc β S, slope u < 0 := by
    intro u hu
    dsimp [slope, f]
    linarith [hinitial u hu]
  have hbefore : ∀ u, S < u → u < s → slope u < 0 := by
    intro u hSu hus
    have huv : u ≤ v := le_trans hus.le hsv
    have hnotK : u ∉ K := by
      intro huK
      exact (not_le_of_gt hus) (hsleast huK)
    have hfc : f u < c := by
      by_contra hn
      have hcf : c ≤ f u := le_of_not_gt hn
      exact hnotK ⟨⟨hSu.le, huv⟩, hcf⟩
    dsimp [slope]
    linarith
  have hcrossSlope : 0 ≤ slope s := by
    dsimp [slope]
    exact sub_nonneg.mpr hcross
  let w : MinusFirstCrossing R xi c β S :=
    { s := s
      slope := slope
      beta_lt_s₀ := hβS
      s₀_lt_s := hSlt
      beta_add_one_le_s := hβoneS.trans hSs
      slope_continuousAt := hslope_cont
      log_continuousOn := hlogCont
      hasDeriv := hderiv
      initial_neg := hinitialSlope
      before_crossing_neg := hbefore
      crossing_nonneg := hcrossSlope }
  exact ⟨w, hSs⟩

end Section10MinusFirstCrossingProducer

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCanonicalXiQuantitativeDerivatives

open Set Filter Topology

namespace Section10CanonicalXi

set_option maxHeartbeats 800000 in

noncomputable def xiSlope (s : ℝ) : ℝ :=
  s - (s - 1) / xi s

set_option maxHeartbeats 800000 in

lemma xi_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt xi (xiSlope s)⁻¹ s := by
  have hxp := xi_pos hs
  have hd := eta_hasDerivAt hxp
  have hi := hd.of_local_left_inverse xi_continuous.continuousAt
    (by linarith [eta_slope_gt_half hxp]) (by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [eta_xi, max_eq_left hy.le])
  apply hi.congr_deriv
  change (eta (xi s) - (eta (xi s) - 1) / xi s)⁻¹ =
    (xiSlope s)⁻¹
  rw [eta_xi, max_eq_left hs.le]
  rfl

set_option maxHeartbeats 800000 in

lemma xi_deriv {s : ℝ} (hs : 1 < s) :
    deriv xi s = (xiSlope s)⁻¹ :=
  (xi_hasDerivAt hs).deriv

set_option maxHeartbeats 800000 in

lemma xiSlope_pos {s : ℝ} (hs : 1 < s) : 0 < xiSlope s := by
  dsimp only [xiSlope]
  linarith [xi_etaSlopeLower hs]

set_option maxHeartbeats 800000 in

lemma xi_gt_one {s : ℝ} (hs : Real.exp 1 ≤ s) : 1 < xi s := by
  have hs1 : 1 < s := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hs
  have hx0 : 0 ≤ xi s := (xi_pos hs1).le
  by_contra h
  have hx1 : xi s ≤ 1 := le_of_not_gt h
  have heta_le := eta_strictMonoOn.monotoneOn hx0 (by norm_num : (0 : ℝ) ≤ 1) hx1
  have heta_s : eta (xi s) = s := by rw [eta_xi, max_eq_left hs1.le]
  have heta_one : eta 1 = Real.exp 1 - 1 := by
    rw [eta_eq_div (by norm_num : (1 : ℝ) ≠ 0)]
    ring
  rw [heta_s, heta_one] at heta_le
  linarith

set_option maxHeartbeats 800000 in

lemma log_lt_xi {s : ℝ} (hs : Real.exp 1 ≤ s) : Real.log s < xi s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 1) hs
  have hs1 : 1 < s := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hs
  have hx1 := xi_gt_one hs
  have heq := xi_equation hs1
  have hexp : s < Real.exp (xi s) := by nlinarith
  exact Real.exp_lt_exp.mp (by simpa only [Real.exp_log hspos] using hexp)

set_option maxHeartbeats 800000 in

private lemma wu293_one_lt_of_exp_two_le {s : ℝ} (hs : Real.exp 2 ≤ s) : 1 < s :=
  (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hs

set_option maxHeartbeats 800000 in

lemma two_le_log {s : ℝ} (hs : Real.exp 2 ≤ s) : 2 ≤ Real.log s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  rw [← Real.exp_log hspos] at hs
  exact Real.exp_le_exp.mp hs

set_option maxHeartbeats 800000 in

lemma two_lt_xi {s : ℝ} (hs : Real.exp 2 ≤ s) : 2 < xi s := by
  have he21 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  exact lt_of_le_of_lt (two_le_log hs) (log_lt_xi (he21.trans hs))

set_option maxHeartbeats 800000 in

lemma xiSlope_eq {s : ℝ} (hs : 1 < s) :
    xiSlope s = (s * (xi s - 1) + 1) / xi s := by
  have hx0 : xi s ≠ 0 := ne_of_gt (xi_pos hs)
  dsimp only [xiSlope]
  field_simp [hx0]
  ring

set_option maxHeartbeats 800000 in

lemma xi_deriv_sub_reciprocal_eq {s : ℝ} (hs : 1 < s) :
    deriv xi s - 1 / s =
      (s - 1) / (s * (s * (xi s - 1) + 1)) := by
  have hs0 : s ≠ 0 := by linarith
  have hx0 : xi s ≠ 0 := ne_of_gt (xi_pos hs)
  have hB : s * (xi s - 1) + 1 ≠ 0 := by
    intro h
    have := xiSlope_pos hs
    rw [xiSlope_eq hs, h] at this
    simp at this
  rw [xi_deriv hs, xiSlope_eq hs]
  field_simp [hs0, hx0, hB]
  ring

set_option maxHeartbeats 800000 in

lemma xiSlope_ge_half {s : ℝ} (hs : Real.exp 2 ≤ s) : s / 2 ≤ xiSlope s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  have hs1 : 1 < s := wu293_one_lt_of_exp_two_le hs
  have hx2 : 2 < xi s := two_lt_xi hs
  rw [xiSlope_eq hs1]
  apply (le_div_iff₀ (by linarith : 0 < xi s)).2
  nlinarith

set_option maxHeartbeats 800000 in

lemma xi_deriv_le_two_div {s : ℝ} (hs : Real.exp 2 ≤ s) :
    deriv xi s ≤ 2 / s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  have hs1 : 1 < s := wu293_one_lt_of_exp_two_le hs
  rw [xi_deriv hs1]
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (xiSlope_pos hs1) hspos).2
  nlinarith [xiSlope_ge_half hs]

end Section10CanonicalXi

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1056UniformStationary

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Equation1056UniformStationary

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

open Section10Equation1053

open Section10Equation1053NonCircular

open Section10Equation1053MinusFirstCrossing

open Section10Equation1053KernelExpansion

open Section10Equation1056ScalarAbsorption

open Section10MinusFirstCrossingProducer

open Section10CanonicalXi

set_option maxHeartbeats 2400000 in

structure Lemma1027AdjointRComparison (R : ℝ → ℝ) where
  K : ℝ
  cutoff : ℝ
  K_nonneg : 0 ≤ K
  comparison : ∀ s, cutoff ≤ s →
    (1 - K / s) * (s * R s) ≤ R (s - 1)

set_option maxHeartbeats 2400000 in

structure QhatMinusMajorant (R : ℝ → ℝ) where
  cMinus : ℝ
  cutoff : ℝ
  A : ℝ
  four_le_cutoff : 4 ≤ cutoff
  one_le_A : 1 ≤ A
  majorizes_log : ∀ s, cutoff ≤ s →
    (1 / A) * Real.log (Real.exp 1 * s) ≤ xi s - cMinus - 2 / s
  envelope_slope_nonpos : ∀ s, cutoff ≤ s →
    -(R (s - 1)) + s * (xi s - cMinus - 2 / s) * R s ≤ 0

set_option maxHeartbeats 2400000 in

noncomputable def stationaryCutoff {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) : ℝ :=
  max h27.cutoff (max (2 * h27.K + 2) (Real.exp 2 + 21))

set_option maxHeartbeats 2400000 in

lemma stationaryCutoff_ge_comparison {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) :
    h27.cutoff ≤ stationaryCutoff h27 :=
  le_max_left _ _

set_option maxHeartbeats 2400000 in

lemma stationaryCutoff_ge_K {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) :
    2 * h27.K + 2 ≤ stationaryCutoff h27 :=
  (le_max_left _ _).trans (le_max_right _ _)

set_option maxHeartbeats 2400000 in

lemma stationaryCutoff_ge_numeric {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) :
    Real.exp 2 + 21 ≤ stationaryCutoff h27 :=
  (le_max_right _ _).trans (le_max_right _ _)

set_option maxHeartbeats 2400000 in

lemma equation1046_of_stationary_and_comparison
    {R : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβ : β ≤ 3)
    (h27 : Lemma1027AdjointRComparison R)
    (hs : stationaryCutoff h27 ≤ s)
    (hstat : normalizedMinusBase R xi s = c) :
    1 - h27.K / s ≤ xi s - c - 2 / s := by
  have hsnum := stationaryCutoff_ge_numeric h27 |>.trans hs
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hdom : β - 1 < s := by
    have hleft : β - 1 ≤ 2 := by linarith
    have hright : 2 < s := by nlinarith [Real.exp_pos 2]
    exact hleft.trans_lt hright
  have hRs : 0 < R s := h.positive s hdom
  have hden : 0 < s * R s := mul_pos hs0 hRs
  have hcmp := h27.comparison s ((stationaryCutoff_ge_comparison h27).trans hs)
  have hratio : 1 - h27.K / s ≤ R (s - 1) / (s * R s) :=
    (le_div_iff₀ hden).2 hcmp
  dsimp [normalizedMinusBase] at hstat
  rw [neg_div] at hstat
  have heq : xi s - c - 2 / s = R (s - 1) / (s * R s) := by
    linarith
  rwa [heq]

set_option maxHeartbeats 2400000 in

lemma stationary_prefactor_ge_half
    {R : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβ : β ≤ 3)
    (h27 : Lemma1027AdjointRComparison R)
    (hs : stationaryCutoff h27 ≤ s)
    (hstat : normalizedMinusBase R xi s = c) :
    (1 / 2 : ℝ) ≤ xi s - c - 2 / s := by
  have hsK := stationaryCutoff_ge_K h27 |>.trans hs
  have hsnum := stationaryCutoff_ge_numeric h27 |>.trans hs
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hKdiv : h27.K / s ≤ 1 / 2 := by
    apply (div_le_iff₀ hs0).2
    linarith [h27.K_nonneg]
  linarith [equation1046_of_stationary_and_comparison h hβ h27 hs hstat]

set_option maxHeartbeats 2400000 in

lemma exp_parameter_dominates (c : ℝ) (hc : 1152 ≤ c) :
    20 * c + 40 < Real.exp c := by
  have hc0 : 0 < c / 2 := by linarith
  have he := Real.add_one_lt_exp (ne_of_gt hc0)
  have hb0 : 0 < 1 + c / 2 := by linarith
  have hexp0 : 0 < Real.exp (c / 2) := Real.exp_pos _
  calc
    20 * c + 40 < (1 + c / 2) ^ 2 := by nlinarith
    _ < (Real.exp (c / 2)) ^ 2 := by nlinarith
    _ = Real.exp c := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring

set_option maxHeartbeats 2400000 in

theorem scalarRatio_lt_one_of_stationary
    {R : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβ : β ≤ 3)
    (h27 : Lemma1027AdjointRComparison R)
    (hc : 1152 ≤ c)
    (hs : stationaryCutoff h27 ≤ s)
    (hstat : normalizedMinusBase R xi s = c) :
    Equation1053EarliestScalarInequality xi c s := by
  have hsnum := stationaryCutoff_ge_numeric h27 |>.trans hs
  have hs4 : 4 ≤ s := by linarith [Real.exp_pos 2]
  have hs3 : 3 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hsm0 : 0 < s - 1 := by linarith
  have hsexp : Real.exp 2 ≤ s - 1 := by linarith
  have hx2 : 2 ≤ xi (s - 1) := (two_lt_xi hsexp).le
  let A : ℝ := xi s - c - 2 / s
  let m : ℝ := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  have hAhalf : (1 / 2 : ℝ) ≤ A := by
    exact stationary_prefactor_ge_half h hβ h27 hs hstat
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hAhalf
  have hdelta0 := proposition1020_secant_nonneg canonicalXi_proposition1020
    (t := s - 1) (s := s) (by linarith) (by linarith)
  have hdelta := xi_unit_increment_le hs4 hx2
  have hk0 := kappaOneLogSlope_nonneg (u := s - 1) (by linarith)
  have hk := kappaOneLogSlope_le_three_div (u := s - 1) (by linarith)
  have htwo' : 2 / (s - 1) ≤ 4 / s := by
    apply (div_le_div_iff₀ hsm0 hs0).2
    nlinarith
  have hthree : 3 / (s - 1) ≤ 6 / s := by
    apply (div_le_div_iff₀ hsm0 hs0).2
    nlinarith
  have hsmall : 10 / s < 1 / 2 := by
    apply (div_lt_iff₀ hs0).2
    nlinarith [Real.exp_pos 2]
  have hgapUpper : A - m ≤ 10 / s := by
    have hd := hdelta.trans htwo'
    have hkk := hk.trans hthree
    have hsum : (xi s - xi (s - 1)) + kappaOneLogSlope (s - 1) ≤ 10 / s := by
      calc
        _ ≤ 4 / s + 6 / s := add_le_add hd hkk
        _ = 10 / s := by ring
    have htwo0 : 0 ≤ 2 / s := div_nonneg (by norm_num) hs0.le
    have heq : A - m = (xi s - xi (s - 1)) - 2 / s +
        kappaOneLogSlope (s - 1) := by
      dsimp [A, m]
      ring
    rw [heq]
    linarith
  have hmpos : 0 < m := by
    linarith only [hgapUpper, hAhalf, hsmall]
  have hxprev_pos : 0 < xi (s - 1) := by linarith
  have hEqXi := xi_equation (by linarith : 1 < s - 1)
  have hnegxi : Real.exp (-(xi (s - 1))) =
      1 / (1 + (s - 1) * xi (s - 1)) := by
    have he : Real.exp (xi (s - 1)) = 1 + (s - 1) * xi (s - 1) := by
      linarith
    rw [Real.exp_neg, he, one_div]
  have hdenpos : 0 < 1 + (s - 1) * xi (s - 1) := by positivity
  have hdenle : 1 + (s - 1) * xi (s - 1) ≤ s * xi (s - 1) := by
    nlinarith
  have hbase : 1 / (s * xi (s - 1)) ≤ Real.exp (-(xi (s - 1))) := by
    rw [hnegxi]
    exact one_div_le_one_div_of_le hdenpos hdenle
  have htwoS : 2 / s ≤ 1 := by
    apply (div_le_iff₀ hs0).2
    nlinarith
  have hxprev_le : xi (s - 1) ≤ A + c + 1 := by
    dsimp [A]
    linarith
  have hfactor : xi (s - 1) ≤ (2 * c + 4) * A := by
    have hc0 : 0 ≤ c := by linarith
    nlinarith
  have hcp : 0 < 2 * c + 4 := by linarith
  have hexpc : 10 * (2 * c + 4) < Real.exp c := by
    nlinarith [exp_parameter_dominates c hc]
  have hratioConst : 10 / s < A * (Real.exp c * (1 / (s * xi (s - 1)))) := by
    have hdenall : 0 < s * xi (s - 1) := mul_pos hs0 hxprev_pos
    apply (div_lt_iff₀ hs0).2
    have hscaled : (2 * c + 4) * A / xi (s - 1) ≥ 1 := by
      apply (le_div_iff₀ hxprev_pos).2
      simpa [mul_assoc, mul_comm, mul_left_comm] using hfactor
    have hAc : 10 * (2 * c + 4) * A < Real.exp c * A :=
      mul_lt_mul_of_pos_right hexpc hApos
    have hdiv : 10 < Real.exp c * A / xi (s - 1) := by
      apply (lt_div_iff₀ hxprev_pos).2
      calc
        10 * xi (s - 1) ≤ 10 * ((2 * c + 4) * A) :=
          mul_le_mul_of_nonneg_left hfactor (by norm_num)
        _ < Real.exp c * A := by
          simpa [mul_assoc] using hAc
    field_simp [ne_of_gt hxprev_pos]
    nlinarith
  have heqc : Real.exp (-m) =
      Real.exp c * Real.exp (kappaOneLogSlope (s - 1)) *
        Real.exp (-(xi (s - 1))) := by
    dsimp [m]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexpk : 1 ≤ Real.exp (kappaOneLogSlope (s - 1)) :=
    Real.one_le_exp hk0
  have hExpLower : Real.exp c * (1 / (s * xi (s - 1))) ≤ Real.exp (-m) := by
    rw [heqc]
    have h1 := mul_le_mul_of_nonneg_left hbase (Real.exp_pos c).le
    have h2 := mul_le_mul_of_nonneg_right hexpk
      (Real.exp_pos (-(xi (s - 1)))).le
    simp only [one_mul] at h2
    calc
      Real.exp c * (1 / (s * xi (s - 1))) ≤
          Real.exp c * Real.exp (-(xi (s - 1))) := h1
      _ ≤ Real.exp c * (Real.exp (kappaOneLogSlope (s - 1)) *
            Real.exp (-(xi (s - 1)))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos c).le
      _ = _ := by ring
  have hrhs : 10 / s < A * Real.exp (-m) :=
    hratioConst.trans_le (mul_le_mul_of_nonneg_left hExpLower hApos.le)
  apply scalar_absorption_of_elementary_bounds hs3 (by simpa [m] using hmpos)
    (by simpa [A] using hApos)
  dsimp [A, m] at hgapUpper hrhs ⊢
  exact hgapUpper.trans_lt hrhs

set_option maxHeartbeats 2400000 in

lemma minusFirstCrossing_scalarRatio_ge_one_local
    {R : ℝ → ℝ} {β c s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : MinusFirstCrossing R xi c β s₀) :
    1 ≤ equation1056ScalarRatio xi c w.s := by
  have hs2 : 2 ≤ w.s := by linarith [h.beta_ge_one, w.beta_add_one_le_s]
  have hs0 : 0 < w.s := by linarith
  have hRs : 0 < R w.s := h.positive w.s (by linarith [w.beta_lt_s₀, w.s₀_lt_s])
  have hadjs : 0 < explicitKappaOneAdjointPlus w.s :=
    explicitKappaOneAdjointPlus_pos (by linarith)
  have hkernelCont : ContinuousOn
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hd := (psiMinus_kappaOne_hasDerivAt_local
      (c := c) (s := t) (by linarith [ht.1])).continuousAt.neg
    exact (Real.continuous_exp.continuousAt.comp hd).continuousWithinAt
  have hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hkernelCont.intervalIntegrable_of_Icc (by linarith)
  have hprodCont : ContinuousOn
      (fun t => envelopeMinus R xi c t *
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hRc : ContinuousAt R t := h.continuous.continuousAt
      (Ioi_mem_nhds (by linarith [ht.1, w.beta_add_one_le_s]))
    have hphase : ContinuousAt (phiMinus xi c) t :=
      ((xiPhase_hasDerivAt canonicalXi_proposition1020 t).sub
        (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c)).continuousAt
    have hkneg := (psiMinus_kappaOne_hasDerivAt_local
      (c := c) (s := t) (by linarith [ht.1])).continuousAt.neg
    exact ((hRc.mul (Real.continuous_exp.continuousAt.comp hphase)).mul
      (Real.continuous_exp.continuousAt.comp hkneg)).continuousWithinAt
  have hprodInt : IntervalIntegrable
      (fun t => envelopeMinus R xi c t *
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hprodCont.intervalIntegrable_of_Icc (by linarith)
  have hpair := Section10Equation1053MinusFirstCrossing.pairing_le_leftEndpoint_kernel
    h hadj w hs2 hprodInt hkernelInt
  have hstat := w.normalizedMinusBase_eq h canonicalXi_proposition1020
  have hAeq : xi w.s - c - 2 / w.s = R (w.s - 1) / (w.s * R w.s) := by
    dsimp [normalizedMinusBase] at hstat
    have hden : w.s * R w.s ≠ 0 := mul_ne_zero (ne_of_gt hs0) (ne_of_gt hRs)
    rw [neg_div] at hstat
    linarith
  have hleftPos : 0 < w.s * explicitKappaOneAdjointPlus w.s * R w.s :=
    mul_pos (mul_pos hs0 hadjs) hRs
  have hratio : equation1056ScalarRatio xi c w.s =
      (envelopeMinus R xi c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) /
        (w.s * explicitKappaOneAdjointPlus w.s * R w.s) := by
    unfold equation1056ScalarRatio
    rw [hAeq]
    have hadjshift : 0 < explicitKappaOneAdjointPlus (w.s - 1 + 1) := by
      convert hadjs using 1; ring
    rw [exp_neg_psiMinus hadjshift]
    dsimp [envelopeMinus]
    field_simp [ne_of_gt hs0, ne_of_gt hRs, ne_of_gt hadjs, Real.exp_ne_zero]
    rw [show w.s - 1 + 1 = w.s by ring]
    have hcancel : Real.exp (-phiMinus xi c (w.s - 1)) *
        Real.exp (phiMinus xi c (w.s - 1)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      (R (w.s - 1) * (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) *
          explicitKappaOneAdjointPlus w.s =
        (R (w.s - 1) * (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) *
          explicitKappaOneAdjointPlus w.s * 1 := by ring
      _ = (R (w.s - 1) * (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) *
          explicitKappaOneAdjointPlus w.s *
          (Real.exp (-phiMinus xi c (w.s - 1)) *
            Real.exp (phiMinus xi c (w.s - 1))) := by rw [hcancel]
      _ = _ := by ring
  rw [hratio]
  exact (le_div_iff₀ hleftPos).2 (by simpa only [one_mul] using hpair)

set_option maxHeartbeats 2400000 in

theorem no_uniform_minusFirstCrossing
    {R : ℝ → ℝ} {β c s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (h27 : Lemma1027AdjointRComparison R)
    (hβ : β ≤ 3)
    (hc : 1152 ≤ c)
    (w : MinusFirstCrossing R xi c β s₀)
    (hs : stationaryCutoff h27 ≤ w.s) : False := by
  have hstat := w.normalizedMinusBase_eq h canonicalXi_proposition1020
  have hupper := scalarRatio_lt_one_of_stationary h hβ h27 hc hs hstat
  have hlower := minusFirstCrossing_scalarRatio_ge_one_local h hadj w
  exact (not_lt_of_ge hlower) hupper

set_option maxHeartbeats 2400000 in

lemma canonical_eventual_log_lower_local (c : ℝ) :
    ∃ T : ℝ, ∀ s, T ≤ s →
      (1 / 2 : ℝ) * Real.log (Real.exp 1 * s) ≤ xi s - c - 2 / s := by
  let L : ℝ := max 2 (2 * c + 5)
  let T : ℝ := Real.exp L
  refine ⟨T, ?_⟩
  intro s hs
  have hL2 : 2 ≤ L := le_max_left _ _
  have hLc : 2 * c + 5 ≤ L := le_max_right _ _
  have hTpos : 0 < T := Real.exp_pos L
  have hspos : 0 < s := hTpos.trans_le hs
  have hlog : L ≤ Real.log s := by
    rw [← Real.log_exp L]
    exact Real.strictMonoOn_log.monotoneOn hTpos hspos hs
  have hexp1s : Real.exp 1 ≤ s :=
    (Real.exp_le_exp.mpr (by linarith)).trans hs
  have hxi : Real.log s < xi s := log_lt_xi hexp1s
  have hsone : 1 ≤ s := by
    exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le.trans hexp1s
  have htwo : 2 / s ≤ 2 := (div_le_iff₀ hspos).2 (by nlinarith)
  rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
  norm_num
  nlinarith

set_option maxHeartbeats 2400000 in

noncomputable def qhatMinusMajorant_of_uniform_stationary
    {R : ℝ → ℝ} {β : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (h27 : Lemma1027AdjointRComparison R)
    (hβ : β ≤ 3)
    (hcompact : ContinuousOn (normalizedMinusBase R xi)
      (Icc β (stationaryCutoff h27))) :
    QhatMinusMajorant R := by
  let S := stationaryCutoff h27
  have hSnum : Real.exp 2 + 21 ≤ S := stationaryCutoff_ge_numeric h27
  have hβS : β < S := by linarith [Real.exp_pos 2]
  have hβoneS : β + 1 ≤ S := by linarith [Real.exp_pos 2]
  have hb := isCompact_Icc.bddAbove_image hcompact
  have hbex : ∃ B : ℝ, ∀ z ∈ normalizedMinusBase R xi '' Icc β S, z ≤ B := by
    rw [bddAbove_def] at hb
    simpa [S] using hb
  let B : ℝ := Classical.choose hbex
  have hB : ∀ z ∈ normalizedMinusBase R xi '' Icc β S, z ≤ B :=
    Classical.choose_spec hbex
  let c : ℝ := max 1152 (B + 1)
  have hc : 1152 ≤ c := le_max_left _ _
  have hinitial : ∀ u ∈ Icc β S, normalizedMinusBase R xi u < c := by
    intro u hu
    have huB : normalizedMinusBase R xi u ≤ B := hB _ ⟨u, hu, rfl⟩
    have hBc : B + 1 ≤ c := le_max_right _ _
    linarith
  have hglobal : ∀ s, 4 ≤ s → normalizedMinusBase R xi s - c ≤ 0 := by
    intro v hv4
    by_cases hvS : v ≤ S
    · have hβv : β ≤ v := hβ.trans (by linarith)
      linarith [hinitial v ⟨hβv, hvS⟩]
    · have hSv : S ≤ v := (lt_of_not_ge hvS).le
      by_contra hn
      have hvreach : c ≤ normalizedMinusBase R xi v := by linarith
      obtain ⟨w, hSw⟩ := minusFirstCrossing_of_reaches h hβS hβoneS
        hinitial hSv hvreach
      exact no_uniform_minusFirstCrossing h hadj h27 hβ hc w hSw
  let hw := canonical_eventual_log_lower_local c
  let T : ℝ := Classical.choose hw
  have hlog := Classical.choose_spec hw
  let U : ℝ := max 4 T
  refine ⟨c, U, 2, le_max_left _ _, by norm_num, ?_, ?_⟩
  · intro s hs
    exact hlog s ((le_max_right 4 T).trans hs)
  · intro s hs
    have hs4 : 4 ≤ s := (le_max_left 4 T).trans hs
    have hs0 : 0 < s := by linarith
    have hRs : 0 < R s := h.positive s (by linarith [hβ])
    have hn := hglobal s hs4
    have hscale : 0 < s * R s := mul_pos hs0 hRs
    have heq :
        -(R (s - 1)) + s * (xi s - c - 2 / s) * R s =
          (s * R s) * (normalizedMinusBase R xi s - c) := by
      dsimp [normalizedMinusBase]
      field_simp [ne_of_gt hs0, ne_of_gt hRs]
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos hscale.le hn

end Section10Equation1056UniformStationary

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition1023Phase

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10CanonicalXi

set_option maxHeartbeats 800000 in

private noncomputable def wu294_phaseThreshold : ℝ := Real.exp 2

set_option maxHeartbeats 800000 in

private noncomputable def wu294_phaseLogConstant : ℝ := xi wu294_phaseThreshold + 3

set_option maxHeartbeats 800000 in

private noncomputable def wu294_phaseConstant : ℝ :=
  xi wu294_phaseThreshold + Real.log wu294_phaseLogConstant

set_option maxHeartbeats 800000 in

lemma xi_monotone : Monotone xi := by
  intro a b hab
  change ((etaOrderIso.symm ⟨max a 1, le_max_right a 1⟩ : Ici (0 : ℝ)) : ℝ) ≤
    ((etaOrderIso.symm ⟨max b 1, le_max_right b 1⟩ : Ici (0 : ℝ)) : ℝ)
  exact etaOrderIso.symm.monotone (max_le_max hab le_rfl)

set_option maxHeartbeats 800000 in

lemma xi_sub_two_log_antitone :
    AntitoneOn (fun s : ℝ => xi s - 2 * Real.log s) (Ici wu294_phaseThreshold) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici wu294_phaseThreshold)
  · apply xi_continuous.continuousOn.sub
    intro s hs
    exact (Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le (by
      dsimp [wu294_phaseThreshold]
      exact Real.exp_pos 2) hs))).const_mul 2 |>.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hspos : 0 < s := lt_trans (by
      dsimp [wu294_phaseThreshold]
      exact Real.exp_pos 2) hs
    exact ((xi_hasDerivAt (lt_trans (by
      dsimp [wu294_phaseThreshold]
      exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)).differentiableAt.sub
        ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2).differentiableAt).differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs' : wu294_phaseThreshold ≤ s := hs.le
    have hspos : 0 < s := lt_of_lt_of_le (by
      dsimp [wu294_phaseThreshold]
      exact Real.exp_pos 2) hs'
    have hs0 : s ≠ 0 := ne_of_gt hspos
    have hderiv : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
        deriv xi s - 2 / s := by
      have hd := ((xi_hasDerivAt (lt_trans (by
        dsimp [wu294_phaseThreshold]
        exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)).sub
          ((Real.hasDerivAt_log hs0).const_mul 2)).deriv
      have hfun : (xi - fun u : ℝ => 2 * Real.log u) =
          (fun u : ℝ => xi u - 2 * Real.log u) := by
        funext u
        rfl
      have hd' : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
          (xiSlope s)⁻¹ - 2 * s⁻¹ := by
        rw [← hfun]
        exact hd
      rw [hd', ← xi_deriv (lt_trans (by
        dsimp [wu294_phaseThreshold]
        exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)]
      field_simp [hs0]
    rw [hderiv]
    exact sub_nonpos.mpr (xi_deriv_le_two_div hs')

set_option maxHeartbeats 800000 in

lemma xi_le_two_log_add {s : ℝ} (hs : wu294_phaseThreshold ≤ s) :
    xi s ≤ xi wu294_phaseThreshold + 2 * Real.log s := by
  have h := xi_sub_two_log_antitone (show wu294_phaseThreshold ∈ Ici wu294_phaseThreshold by simp)
    (show s ∈ Ici wu294_phaseThreshold from hs) hs
  have hlogA : Real.log wu294_phaseThreshold = 2 := by
    dsimp [wu294_phaseThreshold]
    rw [Real.log_exp]
  simp only at h
  rw [hlogA] at h
  linarith

set_option maxHeartbeats 800000 in

lemma phaseLogConstant_gt_one : 1 < wu294_phaseLogConstant := by
  have hA1 : 1 < wu294_phaseThreshold := by
    dsimp [wu294_phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hx : 0 < xi wu294_phaseThreshold := xi_pos hA1
  dsimp [wu294_phaseLogConstant]
  linarith

set_option maxHeartbeats 800000 in

lemma xi_le_coarse_phase {s : ℝ} (hs : wu294_phaseThreshold ≤ s) :
    xi s ≤ Real.log s + Real.log (Real.log (3 * s)) +
      Real.log wu294_phaseLogConstant := by
  have hspos : 0 < s := lt_of_lt_of_le (by
    dsimp [wu294_phaseThreshold]
    exact Real.exp_pos 2) hs
  have hs1 : 1 < s := lt_of_lt_of_le (by
    dsimp [wu294_phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num)) hs
  have hlogs : 2 ≤ Real.log s := by
    rw [← Real.exp_log hspos] at hs
    dsimp [wu294_phaseThreshold] at hs
    exact Real.exp_le_exp.mp hs
  have h3spos : 0 < 3 * s := mul_pos (by norm_num) hspos
  have hlogmono : Real.log s ≤ Real.log (3 * s) :=
    Real.strictMonoOn_log.monotoneOn hspos h3spos (by nlinarith)
  have hlog3s : 1 < Real.log (3 * s) := lt_of_lt_of_le (by norm_num) hlogs |>.trans_le hlogmono
  have hxA0 : 0 ≤ xi wu294_phaseThreshold := (xi_pos (by
    dsimp [wu294_phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num))).le
  have hinv : 1 / s ≤ 1 := (div_le_one hspos).2 (by linarith)
  have hxi := xi_le_two_log_add hs
  have hprod : xi wu294_phaseThreshold + 2 * Real.log s + 1 ≤
      wu294_phaseLogConstant * Real.log (3 * s) := by
    dsimp [wu294_phaseLogConstant]
    nlinarith [mul_nonneg hxA0 (sub_nonneg.mpr hlog3s.le)]
  have harg : xi s + 1 / s ≤ wu294_phaseLogConstant * Real.log (3 * s) := by
    linarith
  have hargpos : 0 < xi s + 1 / s := add_pos (xi_pos hs1) (by positivity)
  have hLpos : 0 < wu294_phaseLogConstant := lt_trans (by norm_num) phaseLogConstant_gt_one
  have hlogpos : 0 < Real.log (3 * s) := lt_trans (by norm_num) hlog3s
  have hlogarg : Real.log (xi s + 1 / s) ≤
      Real.log (wu294_phaseLogConstant * Real.log (3 * s)) :=
    Real.strictMonoOn_log.monotoneOn hargpos (mul_pos hLpos hlogpos) harg
  have heq : Real.exp (xi s) = s * (xi s + 1 / s) := by
    calc
      Real.exp (xi s) = s * xi s + 1 := by linarith [xi_equation hs1]
      _ = s * (xi s + 1 / s) := by field_simp [ne_of_gt hspos]
  have hlogeq := congrArg Real.log heq
  rw [Real.log_exp, Real.log_mul (ne_of_gt hspos) (ne_of_gt hargpos)] at hlogeq
  rw [Real.log_mul (ne_of_gt hLpos) (ne_of_gt hlogpos)] at hlogarg
  linarith

set_option maxHeartbeats 800000 in

lemma coarse_phase_uniform_on_Icc {s t : ℝ} (hs : wu294_phaseThreshold ≤ s)
    (ht : t ∈ Icc 1 s) :
    xi t ≤ Real.log s + Real.log (Real.log (3 * s)) + wu294_phaseConstant := by
  have hxA0 : 0 ≤ xi wu294_phaseThreshold := (xi_pos (by
    dsimp [wu294_phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num))).le
  have hbound := (xi_monotone ht.2).trans (xi_le_coarse_phase hs)
  dsimp [wu294_phaseConstant]
  linarith

end Section10CanonicalXi

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1022DownwardCrossingCore

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Lemma1022

open Section10CanonicalXi

set_option maxHeartbeats 800000 in

noncomputable def lowerPhase (b c s : ℝ) : ℝ :=
  (∫ t in b..s, xi (t / b)) + c * Real.log (s + Real.exp 1)

set_option maxHeartbeats 800000 in

lemma lowerPhase_continuousOn {s₀ b c : ℝ} (hs₀ : 0 ≤ s₀) :
    ContinuousOn (lowerPhase b c) (Ici s₀) := by
  have hxi : Continuous (fun t : ℝ => xi (t / b)) :=
    xi_continuous.comp (continuous_id.div_const b)
  have hprimitive : Continuous (fun s : ℝ => ∫ t in b..s, xi (t / b)) :=
    intervalIntegral.continuous_primitive
      (fun a d => hxi.intervalIntegrable a d) b
  have harg : Continuous (fun s : ℝ => s + Real.exp 1) :=
    continuous_id.add continuous_const
  intro s hs
  have hne : s + Real.exp 1 ≠ 0 := by
    have : 0 < s + Real.exp 1 := add_pos_of_nonneg_of_pos (hs₀.trans hs) (Real.exp_pos 1)
    exact ne_of_gt this
  exact hprimitive.continuousAt.add
    ((harg.continuousAt.log hne).const_mul c) |>.continuousWithinAt

set_option maxHeartbeats 800000 in

noncomputable def lowerWeighted (f : ℝ → ℝ) (b c s : ℝ) : ℝ :=
  f s * Real.exp (lowerPhase b c s)

set_option maxHeartbeats 800000 in

lemma lowerWeighted_continuousOn {f : ℝ → ℝ} {s₀ b c : ℝ}
    (hs₀ : 0 ≤ s₀) (hf : ContinuousOn f (Ici s₀)) :
    ContinuousOn (lowerWeighted f b c) (Ici s₀) := by
  exact hf.mul ((Real.continuous_exp.comp_continuousOn
    (lowerPhase_continuousOn hs₀)))

set_option maxHeartbeats 800000 in

lemma least_downward_crossing
    {g : ℝ → ℝ} {S L : ℝ}
    (hcont : ContinuousOn g (Ici (S - 1)))
    (hinit : ∀ t ∈ Icc (S - 1) S, L ≤ g t)
    (hboost : ∀ s, S ≤ s →
      (∀ t ∈ Icc (s - 1) s, L ≤ g t) → L < g s) :
    ∀ s, S ≤ s → L < g s := by
  intro x hx
  by_contra hnot
  have hxL : g x ≤ L := le_of_not_gt hnot
  have hGS : L < g S := hboost S le_rfl hinit
  have hcont_Icc (y : ℝ) : ContinuousOn g (Icc S y) :=
    hcont.mono (fun u hu => (sub_le_self S zero_le_one).trans hu.1)
  have hcross : ∃ z ∈ Icc S x, g z = L := by
    have himage := intermediate_value_Icc' hx (hcont_Icc x)
    have hLI : L ∈ Icc (g x) (g S) := ⟨hxL, hGS.le⟩
    rcases himage hLI with ⟨z, hz, hzeq⟩
    exact ⟨z, hz, hzeq⟩
  let B : Set ℝ := Icc S x ∩ g ⁻¹' {L}
  have hBne : B.Nonempty := by
    rcases hcross with ⟨z, hz, hzeq⟩
    exact ⟨z, hz, hzeq⟩
  have hBclosed : IsClosed B :=
    (hcont_Icc x).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hBcompact : IsCompact B :=
    isCompact_Icc.of_isClosed_subset hBclosed inter_subset_left
  obtain ⟨z, hzleast⟩ := hBcompact.exists_isLeast hBne
  have hzB := hzleast.1
  have hzS : S ≤ z := hzB.1.1
  have hzg : g z = L := hzB.2
  have hwindow : ∀ t ∈ Icc (z - 1) z, L ≤ g t := by
    intro t ht
    by_cases htS : t < S
    · exact hinit t ⟨by linarith [ht.1, hzS], le_of_lt htS⟩
    · have htS' : S ≤ t := le_of_not_gt htS
      by_cases htz : t = z
      · subst t
        exact hzg.ge
      · have htz' : t < z := lt_of_le_of_ne ht.2 htz
        by_contra htbad
        have htbad' : g t < L := lt_of_not_ge htbad
        have himage := intermediate_value_Icc' htS' (hcont_Icc t)
        have hLI : L ∈ Icc (g t) (g S) := ⟨htbad'.le, hGS.le⟩
        rcases himage hLI with ⟨y, hy, hyeq⟩
        have hyB : y ∈ B :=
          ⟨⟨hy.1, hy.2.trans (ht.2.trans hzB.1.2)⟩, hyeq⟩
        have hzy := hzleast.2 hyB
        linarith [hy.2]
  exact (not_lt_of_ge hzg.le) (hboost z hzS hwindow)

end Section10Lemma1022

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1022CanonicalKernel

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Lemma1022

open Section10CanonicalXi

set_option maxHeartbeats 800000 in

noncomputable def lowerKernel (b E c s : ℝ) : ℝ :=
  b / (s + E) *
    ∫ t in s - 1..s, Real.exp (lowerPhase b c s - lowerPhase b c t)

set_option maxHeartbeats 800000 in

def CanonicalKernelGrowth (b E : ℝ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
    0 < s + E ∧ 1 < lowerKernel b E c s

set_option maxHeartbeats 800000 in

lemma log_sub_log_ge_endpoint_slope {t s : ℝ}
    (ht : 0 < t + Real.exp 1) (hts : t ≤ s) :
    (s - t) / (s + Real.exp 1) ≤
      Real.log (s + Real.exp 1) - Real.log (t + Real.exp 1) := by
  have hs : 0 < s + Real.exp 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div (ne_of_gt ht) (ne_of_gt hs)] at h
  have hratio :
      (t + Real.exp 1) / (s + Real.exp 1) - 1 =
        -((s - t) / (s + Real.exp 1)) := by
    field_simp [ne_of_gt hs]
    ring
  rw [hratio] at h
  linarith

set_option maxHeartbeats 800000 in

lemma integral_exp_endpoint (A s : ℝ) (hA : A ≠ 0) :
    (∫ t in s - 1..s, Real.exp (A * (s - t))) =
      (Real.exp A - 1) / A := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => Real.exp (A * u)) s]
  have hderiv : ∀ u ∈ uIcc (s - s) (s - (s - 1)),
      HasDerivAt (fun v : ℝ => Real.exp (A * v) / A)
        (Real.exp (A * u)) u := by
    intro u _
    apply (((hasDerivAt_const u A).mul (hasDerivAt_id u)).exp.div_const A).congr_deriv
    simp only [Pi.mul_apply, id_eq, zero_mul, zero_add]
    field_simp [hA]
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (A * u)) volume
      (s - s) (s - (s - 1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num
  field_simp [hA]

set_option maxHeartbeats 800000 in

lemma lowerPhase_increment_ge {c s t : ℝ}
    (hc : 0 ≤ c) (hs : Real.exp 1 + 2 ≤ s)
    (ht : t ∈ Icc (s - 1) s) :
    xi (s - 1) * (s - t) + c / (s + Real.exp 1) * (s - t) ≤
      lowerPhase 1 c s - lowerPhase 1 c t := by
  have htpos : 0 < t + Real.exp 1 := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith [ht.1]
  have hlog := log_sub_log_ge_endpoint_slope htpos ht.2
  have hxiInt_t : IntervalIntegrable xi volume 1 t :=
    xi_continuous.intervalIntegrable 1 t
  have hxiInt_ts : IntervalIntegrable xi volume t s :=
    xi_continuous.intervalIntegrable t s
  have hadd := intervalIntegral.integral_add_adjacent_intervals hxiInt_t hxiInt_ts
  have hsplit :
      (∫ u in (1 : ℝ)..s, xi u) - (∫ u in (1 : ℝ)..t, xi u) =
        ∫ u in t..s, xi u := by linarith
  have hconstInt : IntervalIntegrable (fun _ : ℝ => xi (s - 1)) volume t s :=
    continuous_const.intervalIntegrable t s
  have hmono : (s - t) * xi (s - 1) ≤ ∫ u in t..s, xi u := by
    have hi := intervalIntegral.integral_mono_on ht.2 hconstInt hxiInt_ts (by
      intro u hu
      exact xi_monotone (le_trans ht.1 hu.1))
    simpa [intervalIntegral.integral_const, mul_comm] using hi
  simp only [lowerPhase, div_one]
  have hclog := mul_le_mul_of_nonneg_left hlog hc
  calc
    xi (s - 1) * (s - t) + c / (s + Real.exp 1) * (s - t)
        ≤ (∫ u in t..s, xi u) +
            c * (Real.log (s + Real.exp 1) - Real.log (t + Real.exp 1)) := by
              have hcoeff : c / (s + Real.exp 1) * (s - t) =
                  c * ((s - t) / (s + Real.exp 1)) := by ring
              rw [hcoeff]
              exact add_le_add (by simpa [mul_comm] using hmono) hclog
    _ = (∫ u in (1 : ℝ)..s, xi u) + c * Real.log (s + Real.exp 1) -
          ((∫ u in (1 : ℝ)..t, xi u) + c * Real.log (t + Real.exp 1)) := by
            rw [← hsplit]
            ring

set_option maxHeartbeats 800000 in

theorem canonicalKernelGrowth_one {E : ℝ} (hE : 1 ≤ E) :
    CanonicalKernelGrowth 1 E := by
  let c : ℝ := 4 * (E + 2)
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]
    linarith
  filter_upwards [eventually_ge_atTop
      (max E (Real.exp 9 + Real.exp 1 + 2))] with s hs
  have hsE : E ≤ s := le_trans (le_max_left _ _) hs
  have hsbig : Real.exp 9 + Real.exp 1 + 2 ≤ s :=
    le_trans (le_max_right _ _) hs
  have hsbase : Real.exp 1 + 2 ≤ s := by
    have he9 : 0 < Real.exp 9 := Real.exp_pos 9
    linarith
  have hspos : 0 < s := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hdenE : 0 < s + E := by linarith
  have hdene : 0 < s + Real.exp 1 := add_pos hspos (Real.exp_pos 1)
  have hcpos : 0 < c := by dsimp [c]; linarith
  let x : ℝ := xi (s - 1)
  let d : ℝ := c / (s + Real.exp 1)
  let A : ℝ := x + d
  have hsxm1 : Real.exp 9 ≤ s - 1 := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hsxm1one : 1 < s - 1 := by
    have he9one : 1 < Real.exp 9 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hx9 : 9 < x := by
    dsimp [x]
    have hlog := log_lt_xi
      ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 9)).trans hsxm1)
    have hlog9 : 9 ≤ Real.log (s - 1) := by
      have hp : 0 < s - 1 := lt_of_lt_of_le (Real.exp_pos 9) hsxm1
      rw [← Real.exp_log hp] at hsxm1
      exact Real.exp_le_exp.mp hsxm1
    linarith
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hApos : 0 < A := by dsimp [A]; linarith
  have hratioLower : (1 / 2 : ℝ) ≤ (s - 1) / (s + Real.exp 1) := by
    apply (le_div_iff₀ hdene).2
    linarith [hsbase]
  have hdsm1 : 2 * (E + 2) ≤ d * (s - 1) := by
    have hm := mul_le_mul_of_nonneg_left hratioLower hcpos.le
    have heq : c * ((s - 1) / (s + Real.exp 1)) = d * (s - 1) := by
      dsimp [d]
      field_simp [ne_of_gt hdene]
    rw [heq] at hm
    dsimp [c] at hm
    linarith
  have hratioUpper : (s + E - 1) / (s + Real.exp 1) ≤ 2 := by
    apply (div_le_iff₀ hdene).2
    linarith [hsE, Real.exp_pos 1]
  have hdterm : d * (s + E - 1) ≤ 2 * c := by
    have hm := mul_le_mul_of_nonneg_left hratioUpper hcpos.le
    have heq : c * ((s + E - 1) / (s + Real.exp 1)) = d * (s + E - 1) := by
      dsimp [d]
      field_simp [ne_of_gt hdene]
    rw [heq] at hm
    simpa [mul_comm] using hm
  let q : ℝ := d * (s - 1) - (E + 1)
  have hq : E + 3 ≤ q := by dsimp [q]; linarith
  have hqpos : 0 < q := by linarith
  have hxq : 9 * (E + 3) < x * q := by
    have h1 := mul_lt_mul_of_pos_right hx9 hqpos
    have h2 := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 9)
    nlinarith
  have hmain : (s + E) * A < (1 + d) * (1 + (s - 1) * x) - 1 := by
    have hgap : d * (s + E - 1) < x * q := by
      have hcval : 2 * c = 8 * (E + 2) := by dsimp [c]; ring
      rw [hcval] at hdterm
      nlinarith
    dsimp [A, q] at hgap ⊢
    nlinarith
  have hxEq : Real.exp x - 1 = (s - 1) * x := by
    dsimp [x]
    exact xi_equation hsxm1one
  have hexpLower : (1 + d) * Real.exp x ≤ Real.exp A := by
    have h := Real.add_one_le_exp d
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
    rw [mul_comm (Real.exp x), ← Real.exp_add] at hm
    simpa [A, add_comm] using hm
  have hnumerator : (s + E) * A < Real.exp A - 1 := by
    calc
      (s + E) * A < (1 + d) * (1 + (s - 1) * x) - 1 := hmain
      _ = (1 + d) * Real.exp x - 1 := by rw [← hxEq]; ring
      _ ≤ Real.exp A - 1 := by linarith
  have hquotient : s + E < (Real.exp A - 1) / A :=
    (lt_div_iff₀ hApos).2 (by simpa [mul_comm] using hnumerator)
  have hphaseInt :
      (Real.exp A - 1) / A ≤
        ∫ t in s - 1..s, Real.exp (lowerPhase 1 c s - lowerPhase 1 c t) := by
    rw [← integral_exp_endpoint A s (ne_of_gt hApos)]
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
    · have hpcont : ContinuousOn (lowerPhase 1 c) (Icc (s - 1) s) :=
        (lowerPhase_continuousOn (show 0 ≤ s - 1 by linarith)).mono
          (by intro t ht; exact ht.1)
      have hpcontU : ContinuousOn (lowerPhase 1 c) (uIcc (s - 1) s) := by
        simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using hpcont
      have hdiff : ContinuousOn
          (fun u : ℝ => lowerPhase 1 c s - lowerPhase 1 c u)
          (uIcc (s - 1) s) :=
        continuousOn_const.sub hpcontU
      have hccomp : ContinuousOn
          (fun u : ℝ => Real.exp (lowerPhase 1 c s - lowerPhase 1 c u))
          (uIcc (s - 1) s) := by
        change ContinuousOn
          (Real.exp ∘ fun u : ℝ => lowerPhase 1 c s - lowerPhase 1 c u)
          (uIcc (s - 1) s)
        exact Real.continuous_exp.comp_continuousOn hdiff
      exact hccomp.intervalIntegrable
    · intro t ht
      apply Real.exp_le_exp.mpr
      have hinc := lowerPhase_increment_ge hcpos.le hsbase ht
      simpa [A, x, d, add_mul] using hinc
  have hintgt : s + E <
      ∫ t in s - 1..s, Real.exp (lowerPhase 1 c s - lowerPhase 1 c t) :=
    lt_of_lt_of_le hquotient hphaseInt
  refine ⟨hdenE, ?_⟩
  rw [lowerKernel]
  norm_num only [one_div]
  simpa [div_eq_inv_mul] using (one_lt_div hdenE).2 hintgt

end Section10Lemma1022

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1022LowerBarrier

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Lemma1022

open Section10CanonicalXi

set_option maxHeartbeats 800000 in

lemma weighted_strict_growth
    {b E c s L : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hden : 0 < s + E)
    (hs : 0 ≤ s - 1)
    (hfcont : ContinuousOn f (Icc (s - 1) s))
    (hlocal : (s + E) * f s ≥ b * ∫ t in s - 1..s, f t)
    (hkernel : 1 < lowerKernel b E c s)
    (hfloor : ∀ t ∈ Icc (s - 1) s, L ≤ lowerWeighted f b c t)
    (hL : 0 < L) :
    L < lowerWeighted f b c s := by
  have hphasecont : ContinuousOn (lowerPhase b c) (Icc (s - 1) s) :=
    (lowerPhase_continuousOn hs).mono (by intro t ht; exact ht.1)
  have hintegrableF : IntervalIntegrable f volume (s - 1) s :=
    by
      rw [← uIcc_of_le (by linarith : s - 1 ≤ s)] at hfcont
      exact hfcont.intervalIntegrable
  have hminor : ∀ t ∈ Icc (s - 1) s,
      L * Real.exp (-lowerPhase b c t) ≤ f t := by
    intro t ht
    have hmul := mul_le_mul_of_nonneg_right (hfloor t ht)
      (Real.exp_pos (-lowerPhase b c t)).le
    simpa [lowerWeighted, mul_assoc, ← Real.exp_add] using hmul
  have hminorCont : ContinuousOn
      (fun t : ℝ => L * Real.exp (-lowerPhase b c t)) (Icc (s - 1) s) :=
    (continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn hphasecont.neg))
  have hminorIntegrable : IntervalIntegrable
      (fun t : ℝ => L * Real.exp (-lowerPhase b c t)) volume (s - 1) s := by
    rw [← uIcc_of_le (by linarith : s - 1 ≤ s)] at hminorCont
    exact hminorCont.intervalIntegrable
  have hminorInt := intervalIntegral.integral_mono_on (by linarith)
    hminorIntegrable hintegrableF hminor
  have hdiv : b * (∫ t in s - 1..s, f t) / (s + E) ≤ f s := by
    apply (div_le_iff₀ hden).2
    linarith
  have hweighted : lowerKernel b E c s * L ≤ lowerWeighted f b c s := by
    rw [lowerKernel, lowerWeighted]
    have hexpPos : 0 < Real.exp (lowerPhase b c s) := Real.exp_pos _
    have hfactor :
        (∫ t in s - 1..s, Real.exp (lowerPhase b c s - lowerPhase b c t)) =
          Real.exp (lowerPhase b c s) *
            ∫ t in s - 1..s, Real.exp (-lowerPhase b c t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← Real.exp_add]
      ring_nf
    rw [hfactor]
    calc
      (b / (s + E) *
          (Real.exp (lowerPhase b c s) *
            ∫ t in s - 1..s, Real.exp (-lowerPhase b c t))) * L
          = (b * (∫ t in s - 1..s,
              L * Real.exp (-lowerPhase b c t)) / (s + E)) *
              Real.exp (lowerPhase b c s) := by
                rw [intervalIntegral.integral_const_mul]
                ring
      _ ≤ (b * (∫ t in s - 1..s, f t) / (s + E)) *
              Real.exp (lowerPhase b c s) := by
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hminorInt hb.le)
                    hden.le) hexpPos.le
      _ ≤ f s * Real.exp (lowerPhase b c s) :=
        mul_le_mul_of_nonneg_right hdiv hexpPos.le
  nlinarith [mul_lt_mul_of_pos_right hkernel hL]

set_option maxHeartbeats 800000 in

theorem lemma10_22_lower_barrier_eventually_of_kernel
    {b E s₀ : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (_hE : 1 ≤ E)
    (hcanonical : CanonicalKernelGrowth b E) (hs₀ : 0 ≤ s₀)
    (hcont : ContinuousOn f (Ici s₀))
    (hpos : ∀ s, s₀ ≤ s → 0 < f s)
    (hlocal : ∀ᶠ s in atTop,
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
      Real.exp (-(∫ t in b..s, xi (t / b)) -
        c * Real.log (s + Real.exp 1)) < f s := by
  rcases hcanonical with ⟨c, hc, hk⟩
  have hfuture : ∀ᶠ s in atTop,
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t ∧
      (0 < s + E ∧ 1 < lowerKernel b E c s) := hlocal.and hk
  rcases (eventually_atTop.1 hfuture) with ⟨S₁, hS₁⟩
  let S : ℝ := max S₁ (max (s₀ + 1) 1)
  have hSfuture : ∀ s, S ≤ s →
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t ∧
      (0 < s + E ∧ 1 < lowerKernel b E c s) := by
    intro s hs
    exact hS₁ s (le_trans (le_max_left _ _) hs)
  have hSbig : max (s₀ + 1) 1 ≤ S := le_max_right _ _
  have hSm1 : s₀ ≤ S - 1 := by
    linarith [le_trans (le_max_left (s₀ + 1) 1) hSbig]
  let g : ℝ → ℝ := lowerWeighted f b c
  have hgcont : ContinuousOn g (Ici (S - 1)) := by
    exact (lowerWeighted_continuousOn hs₀ hcont).mono
      (by intro t ht; exact hSm1.trans ht)
  obtain ⟨u, hu, humin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : S - 1 ≤ S))
    (hgcont.mono (by intro t ht; exact ht.1))
  let L : ℝ := g u
  have hLpos : 0 < L := by
    dsimp only [L, g, lowerWeighted]
    exact mul_pos (hpos u (hSm1.trans hu.1)) (Real.exp_pos _)
  have hinit : ∀ t ∈ Icc (S - 1) S, L ≤ g t := by
    intro t ht
    exact humin ht
  have hboost : ∀ s, S ≤ s →
      (∀ t ∈ Icc (s - 1) s, L ≤ g t) → L < g s := by
    intro s hs hfloor
    have hsdata := hSfuture s hs
    have hs₀' : s₀ ≤ s - 1 := by linarith
    have hsnonneg : 0 ≤ s - 1 := hs₀.trans hs₀'
    exact weighted_strict_growth hb hsdata.2.1 hsnonneg
      (hcont.mono (by intro t ht; exact hs₀'.trans ht.1)) hsdata.1 hsdata.2.2
      hfloor hLpos
  have htail : ∀ s, S ≤ s → L < g s :=
    least_downward_crossing hgcont hinit hboost
  let d : ℝ := max 0 (-Real.log L / Real.log (S + Real.exp 1))
  refine ⟨c + d, by dsimp [d]; linarith [le_max_left 0 (-Real.log L / Real.log (S + Real.exp 1))], ?_⟩
  filter_upwards [eventually_ge_atTop S] with s hs
  have hlogpos : 0 < Real.log (s + Real.exp 1) := Real.log_pos (by
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith [le_trans (le_max_right (s₀ + 1) 1) hSbig])
  have hdnonneg : 0 ≤ d := le_max_left _ _
  have hbar := htail s hs
  dsimp only [g, lowerWeighted, lowerPhase] at hbar
  have hLlog : -d * Real.log (s + Real.exp 1) ≤ Real.log L := by
    have hSlog : 0 < Real.log (S + Real.exp 1) := Real.log_pos (by
      have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith [le_trans (le_max_right (s₀ + 1) 1) hSbig])
    have hlogs : Real.log (S + Real.exp 1) ≤ Real.log (s + Real.exp 1) :=
      Real.strictMonoOn_log.monotoneOn
        (by
          have hSone : 1 ≤ S := le_trans (le_max_right (s₀ + 1) 1) hSbig
          show 0 < S + Real.exp 1
          linarith [Real.exp_pos (1 : ℝ)])
        (by
          have hSone : 1 ≤ S := le_trans (le_max_right (s₀ + 1) 1) hSbig
          show 0 < s + Real.exp 1
          linarith [Real.exp_pos (1 : ℝ)])
        (by linarith)
    dsimp only [d]
    have hd : -Real.log L / Real.log (S + Real.exp 1) ≤ d := le_max_right _ _
    have hd' : -Real.log L ≤ d * Real.log (S + Real.exp 1) :=
      (div_le_iff₀ hSlog).mp hd
    have hmul := mul_le_mul_of_nonneg_left hlogs hdnonneg
    linarith
  have hrewrite :
      Real.exp (-(∫ t in b..s, xi (t / b)) - (c + d) * Real.log (s + Real.exp 1)) ≤
      L * Real.exp (-(∫ t in b..s, xi (t / b)) - c * Real.log (s + Real.exp 1)) := by
    rw [← Real.exp_log hLpos]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hfromWeighted :
      L * Real.exp (-(∫ t in b..s, xi (t / b)) - c * Real.log (s + Real.exp 1)) < f s := by
    have hepos := Real.exp_pos ((∫ t in b..s, xi (t / b)) + c * Real.log (s + Real.exp 1))
    have hmul :
        (L * Real.exp (-(∫ t in b..s, xi (t / b)) -
          c * Real.log (s + Real.exp 1))) *
            Real.exp ((∫ t in b..s, xi (t / b)) +
              c * Real.log (s + Real.exp 1)) <
          f s * Real.exp ((∫ t in b..s, xi (t / b)) +
            c * Real.log (s + Real.exp 1)) := by
      have hcancel :
          (L * Real.exp (-(∫ t in b..s, xi (t / b)) -
            c * Real.log (s + Real.exp 1))) *
              Real.exp ((∫ t in b..s, xi (t / b)) +
                c * Real.log (s + Real.exp 1)) = L := by
        let phase : ℝ := (∫ t in b..s, xi (t / b)) +
          c * Real.log (s + Real.exp 1)
        have hneg : -(∫ t in b..s, xi (t / b)) -
            c * Real.log (s + Real.exp 1) = -phase := by
          dsimp [phase]
          ring
        rw [hneg]
        change (L * Real.exp (-phase)) * Real.exp phase = L
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [hcancel]
      exact hbar
    exact lt_of_mul_lt_mul_right hmul hepos.le
  exact lt_of_le_of_lt hrewrite hfromWeighted

set_option maxHeartbeats 800000 in

theorem lemma10_22_lower_barrier_one
    {E s₀ : ℝ} {f : ℝ → ℝ}
    (hE : 1 ≤ E) (hs₀ : 0 ≤ s₀)
    (hcont : ContinuousOn f (Ici s₀))
    (hpos : ∀ s, s₀ ≤ s → 0 < f s)
    (hlocal : ∀ᶠ s in atTop,
      (s + E) * f s ≥ ∫ t in s - 1..s, f t) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
      Real.exp (-(∫ t in (1 : ℝ)..s, xi t) -
        c * Real.log (s + Real.exp 1)) < f s := by
  simpa using lemma10_22_lower_barrier_eventually_of_kernel
    (b := (1 : ℝ)) (E := E) (s₀ := s₀) (f := f)
    (by norm_num) hE (canonicalKernelGrowth_one hE) hs₀ hcont hpos (by simpa using hlocal)

end Section10Lemma1022

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1055UniformStationary

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Lemma1028PlusAssembly

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

open Section10Equation1053

open Section10Equation1053NonCircular

open Section10Equation1053KernelExpansion

open Section10CanonicalXi

set_option maxHeartbeats 1600000 in

noncomputable def phiPlus (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  xiPhase ξ s + c * s

set_option maxHeartbeats 1600000 in

noncomputable def psiPlus (r ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  phiPlus ξ c s - Real.log (r (s + 1))

set_option maxHeartbeats 1600000 in

noncomputable def envelopePlus (R ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  R s * Real.exp (phiPlus ξ c s)

set_option maxHeartbeats 1600000 in

noncomputable def logEnvelopePlus (R ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  Real.log (R s) + xiPhase ξ s + c * s

set_option maxHeartbeats 1600000 in

@[simp] lemma exp_neg_psiPlus
    {r ξ : ℝ → ℝ} {c t : ℝ} (hr : 0 < r (t + 1)) :
    Real.exp (-psiPlus r ξ c t) =
      r (t + 1) * Real.exp (-phiPlus ξ c t) := by
  rw [psiPlus, neg_sub, Real.exp_sub, Real.exp_log hr]
  rw [Real.exp_neg]
  rfl

set_option maxHeartbeats 1600000 in

theorem logEnvelopePlus_hasDerivAt
    {R ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {c s : ℝ}
    (hs : 0 < s) (hR : 0 < R s)
    (hDDE : HasDerivAt R (-(2 * R s + R (s - 1)) / s) s) :
    HasDerivAt (logEnvelopePlus R ξ c)
      (-R (s - 1) / (s * R s) + ξ s + c - 2 / s) s := by
  have hlog := hDDE.log (ne_of_gt hR)
  have hphase := xiPhase_hasDerivAt hξ s
  have hlin : HasDerivAt (fun u : ℝ => c * u) c s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c
  have hsum := (hlog.add hphase).add hlin
  have hcoeff :
      (-(2 * R s + R (s - 1)) / s) / R s + ξ s + c =
        -R (s - 1) / (s * R s) + ξ s + c - 2 / s := by
    field_simp [ne_of_gt hs, ne_of_gt hR]
    ring
  have hfun :
      ((fun y : ℝ => Real.log (R y)) + xiPhase ξ + fun u : ℝ => c * u) =
        logEnvelopePlus R ξ c := by
    funext u
    rfl
  rw [hfun] at hsum
  exact hsum.congr_deriv hcoeff

set_option maxHeartbeats 1600000 in

structure PlusFirstCrossing
    (R ξ : ℝ → ℝ) (c β s₀ : ℝ) where
  s : ℝ
  slope : ℝ → ℝ
  beta_lt_s₀ : β < s₀
  s₀_lt_s : s₀ < s
  beta_add_one_le_s : β + 1 ≤ s
  slope_continuousOn : ContinuousOn slope (Ioc β s)
  logEnvelope_continuousOn :
    ContinuousOn (logEnvelopePlus R ξ c) (Icc β s)
  hasDeriv : ∀ u ∈ Ioc β s,
    HasDerivAt (logEnvelopePlus R ξ c) (slope u) u
  initial_pos : ∀ u ∈ Icc β s₀, 0 < slope u
  before_crossing_pos : ∀ u, s₀ < u → u < s → 0 < slope u
  crossing_nonpos : slope s ≤ 0

set_option maxHeartbeats 1600000 in

lemma PlusFirstCrossing.slope_pos_before
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀)
    {u : ℝ} (hβu : β ≤ u) (hus : u < w.s) :
    0 < w.slope u := by
  by_cases hu : u ≤ s₀
  · exact w.initial_pos u ⟨hβu, hu⟩
  · exact w.before_crossing_pos u (lt_of_not_ge hu) hus

set_option maxHeartbeats 1600000 in

lemma PlusFirstCrossing.slope_at_crossing_eq_zero
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀) :
    w.slope w.s = 0 := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hsub : 𝓝[<] w.s ≤ 𝓝[Ioc β w.s] w.s := by
    rw [Filter.le_def]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU ⊢
    obtain ⟨V, hV, hVU⟩ := hU
    refine ⟨V ∩ Ioi β, inter_mem hV (Ioi_mem_nhds hβs), ?_⟩
    intro u hu
    exact hVU ⟨hu.1.1, ⟨hu.1.2, hu.2.le⟩⟩
  have hsI : w.s ∈ Ioc β w.s := ⟨hβs, le_rfl⟩
  have hlim : Tendsto w.slope (𝓝[<] w.s) (𝓝 (w.slope w.s)) :=
    (w.slope_continuousOn w.s hsI).mono_left hsub
  have hevent : ∀ᶠ u in 𝓝[<] w.s, 0 ≤ w.slope u := by
    filter_upwards [eventually_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hβs)] with u hus hβu
    exact (w.slope_pos_before hβu.le hus).le
  exact le_antisymm w.crossing_nonpos (ge_of_tendsto hlim hevent)

set_option maxHeartbeats 1600000 in

lemma PlusFirstCrossing.stationary
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀) :
    HasDerivAt (logEnvelopePlus R ξ c) 0 w.s := by
  have hsI : w.s ∈ Ioc β w.s :=
    ⟨w.beta_lt_s₀.trans w.s₀_lt_s, le_rfl⟩
  simpa [w.slope_at_crossing_eq_zero] using w.hasDeriv w.s hsI

set_option maxHeartbeats 1600000 in

lemma PlusFirstCrossing.stationary_equation
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hξ : Proposition1020Xi ξ)
    (w : PlusFirstCrossing R ξ c β s₀) :
    ξ w.s + c - 2 / w.s = R (w.s - 1) / (w.s * R w.s) := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hs0 : 0 < w.s := by linarith [h.beta_ge_one]
  have hRs : 0 < R w.s := h.positive w.s (by
    linarith [w.beta_add_one_le_s])
  have hd := logEnvelopePlus_hasDerivAt hξ (c := c) hs0 hRs
    (h.original_dde w.s hβs)
  have hz := w.stationary
  have heq := hz.unique hd
  have hneg :
      -R (w.s - 1) / (w.s * R w.s) =
        -(R (w.s - 1) / (w.s * R w.s)) := by ring
  rw [hneg] at heq
  linarith

set_option maxHeartbeats 1600000 in

lemma PlusFirstCrossing.log_monotoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀) :
    MonotoneOn (logEnvelopePlus R ξ c) (Icc β w.s) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc β w.s)
    w.logEnvelope_continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    exact (w.hasDeriv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (w.slope_pos_before hu.1.le hu.2).le

set_option maxHeartbeats 1600000 in

lemma envelopePlus_eq_exp_logEnvelopePlus_of_pos
    {R ξ : ℝ → ℝ} {c t : ℝ} (hRt : 0 < R t) :
    envelopePlus R ξ c t = Real.exp (logEnvelopePlus R ξ c t) := by
  rw [logEnvelopePlus, envelopePlus, phiPlus]
  calc
    R t * Real.exp (xiPhase ξ t + c * t) =
        Real.exp (Real.log (R t)) * Real.exp (xiPhase ξ t + c * t) := by
          rw [Real.exp_log hRt]
    _ = Real.exp (Real.log (R t) + (xiPhase ξ t + c * t)) := by
          rw [← Real.exp_add]
    _ = Real.exp (Real.log (R t) + xiPhase ξ t + c * t) := by
          congr 1
          ring

set_option maxHeartbeats 1600000 in

lemma PlusFirstCrossing.envelope_monotoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : PlusFirstCrossing R ξ c β s₀) :
    MonotoneOn (envelopePlus R ξ c) (Icc β w.s) := by
  intro x hx y hy hxy
  have hRx : 0 < R x := h.positive x (by linarith [hx.1])
  have hRy : 0 < R y := h.positive y (by linarith [hy.1])
  rw [envelopePlus_eq_exp_logEnvelopePlus_of_pos hRx,
    envelopePlus_eq_exp_logEnvelopePlus_of_pos hRy]
  exact Real.exp_le_exp.mpr (w.log_monotoneOn hx hy hxy)

set_option maxHeartbeats 1600000 in

theorem PlusFirstCrossing.window_order
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : PlusFirstCrossing R ξ c β s₀)
    {t : ℝ} (ht : t ∈ Icc (w.s - 1) w.s) :
    envelopePlus R ξ c (w.s - 1) ≤ envelopePlus R ξ c t ∧
      envelopePlus R ξ c t ≤ envelopePlus R ξ c w.s := by
  have hleftI : w.s - 1 ∈ Icc β w.s := by
    constructor <;> linarith [w.beta_add_one_le_s]
  have htI : t ∈ Icc β w.s :=
    ⟨by linarith [w.beta_add_one_le_s, ht.1], ht.2⟩
  have hsI : w.s ∈ Icc β w.s :=
    ⟨by linarith [w.beta_add_one_le_s], le_rfl⟩
  exact ⟨w.envelope_monotoneOn h hleftI htI ht.1,
    w.envelope_monotoneOn h htI hsI ht.2⟩

set_option maxHeartbeats 1600000 in

theorem plus_pairing_weighted_identity
    {R ξ : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (hβs : β < s) (hs2 : 2 ≤ s) :
    s * explicitKappaOneAdjointPlus s * R s =
      ∫ t in s - 1..s,
        envelopePlus R ξ c t *
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t) := by
  have hp := h.pairing_zero s hβs
  rw [hadj] at hp
  rw [hp]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (s - 1) s := by
    simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using ht
  have hr : 0 < explicitKappaOneAdjointPlus (t + 1) :=
    explicitKappaOneAdjointPlus_pos (by linarith [ht'.1])
  change explicitKappaOneAdjointPlus (t + 1) * R t =
    envelopePlus R ξ c t *
      Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)
  rw [exp_neg_psiPlus hr]
  dsimp [envelopePlus]
  have hexp : Real.exp (phiPlus ξ c t) * Real.exp (-phiPlus ξ c t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    explicitKappaOneAdjointPlus (t + 1) * R t =
        explicitKappaOneAdjointPlus (t + 1) * R t *
          (Real.exp (phiPlus ξ c t) * Real.exp (-phiPlus ξ c t)) := by
            rw [hexp, mul_one]
    _ = R t * Real.exp (phiPlus ξ c t) *
          (explicitKappaOneAdjointPlus (t + 1) *
            Real.exp (-phiPlus ξ c t)) := by ring

set_option maxHeartbeats 1600000 in

theorem plus_pairing_ge_leftEndpoint_kernel
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : PlusFirstCrossing R ξ c β s₀)
    (hs2 : 2 ≤ w.s)
    (hprodInt : IntervalIntegrable
      (fun t => envelopePlus R ξ c t *
        Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s)
    (hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s) :
    envelopePlus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)) ≤
      w.s * explicitKappaOneAdjointPlus w.s * R w.s := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  rw [plus_pairing_weighted_identity h hadj hβs hs2]
  calc
    envelopePlus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)) =
      ∫ t in w.s - 1..w.s,
        envelopePlus R ξ c (w.s - 1) *
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t) := by
            rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ t in w.s - 1..w.s,
        envelopePlus R ξ c t *
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t) := by
            apply intervalIntegral.integral_mono_on (by linarith)
            · exact hkernelInt.const_mul _
            · exact hprodInt
            · intro t ht
              exact mul_le_mul_of_nonneg_right
                ((w.window_order h ht).1) (Real.exp_pos _).le

set_option maxHeartbeats 1600000 in

noncomputable def plusPairingScalarRatio
    (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  (ξ s + c - 2 / s) *
    (∫ t in s - 1..s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)) /
    Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c (s - 1))

set_option maxHeartbeats 1600000 in

theorem plusFirstCrossing_scalarRatio_le_one
    {R : ℝ → ℝ} {β c s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : PlusFirstCrossing R xi c β s₀) :
    plusPairingScalarRatio xi c w.s ≤ 1 := by
  have hs2 : 2 ≤ w.s := by linarith [h.beta_ge_one, w.beta_add_one_le_s]
  have hs0 : 0 < w.s := by linarith
  have hRs : 0 < R w.s := h.positive w.s (by
    linarith [w.beta_add_one_le_s])
  have hadjs : 0 < explicitKappaOneAdjointPlus w.s :=
    explicitKappaOneAdjointPlus_pos hs2
  have hkernelCont : ContinuousOn
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hadjpos : 0 < explicitKappaOneAdjointPlus (t + 1) :=
      explicitKappaOneAdjointPlus_pos (by linarith [ht.1])
    have hadjcont : ContinuousAt
        (fun u : ℝ => explicitKappaOneAdjointPlus (u + 1)) t := by
      dsimp [explicitKappaOneAdjointPlus]
      fun_prop
    have hphase : ContinuousAt (phiPlus xi c) t := by
      exact ((xiPhase_hasDerivAt canonicalXi_proposition1020 t).add
        (by simpa only [id_eq, mul_one] using
          (hasDerivAt_id t).const_mul c)).continuousAt
    have hpsi : ContinuousAt (psiPlus explicitKappaOneAdjointPlus xi c) t :=
      hphase.sub (hadjcont.log (ne_of_gt hadjpos))
    exact (Real.continuous_exp.continuousAt.comp hpsi.neg).continuousWithinAt
  have hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hkernelCont.intervalIntegrable_of_Icc (by linarith)
  have hprodCont : ContinuousOn
      (fun t => envelopePlus R xi c t *
        Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hRt : 0 < R t := h.positive t (by
      linarith [w.beta_add_one_le_s, ht.1])
    have hRc : ContinuousAt R t :=
      h.continuous.continuousAt
        (Ioi_mem_nhds (by linarith [w.beta_add_one_le_s, ht.1]))
    have hphase : ContinuousAt (phiPlus xi c) t := by
      exact ((xiPhase_hasDerivAt canonicalXi_proposition1020 t).add
        (by simpa only [id_eq, mul_one] using
          (hasDerivAt_id t).const_mul c)).continuousAt
    have hadjpos : 0 < explicitKappaOneAdjointPlus (t + 1) :=
      explicitKappaOneAdjointPlus_pos (by linarith [ht.1])
    have hadjcont : ContinuousAt
        (fun u : ℝ => explicitKappaOneAdjointPlus (u + 1)) t := by
      dsimp [explicitKappaOneAdjointPlus]
      fun_prop
    have hpsi : ContinuousAt (psiPlus explicitKappaOneAdjointPlus xi c) t :=
      hphase.sub (hadjcont.log (ne_of_gt hadjpos))
    exact ((hRc.mul (Real.continuous_exp.continuousAt.comp hphase)).mul
      (Real.continuous_exp.continuousAt.comp hpsi.neg)).continuousWithinAt
  have hprodInt : IntervalIntegrable
      (fun t => envelopePlus R xi c t *
        Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hprodCont.intervalIntegrable_of_Icc (by linarith)
  have hpair := plus_pairing_ge_leftEndpoint_kernel h hadj w hs2 hprodInt hkernelInt
  have hAeq := w.stationary_equation h canonicalXi_proposition1020
  have hdenPos : 0 < w.s * explicitKappaOneAdjointPlus w.s * R w.s :=
    mul_pos (mul_pos hs0 hadjs) hRs
  have hratio : plusPairingScalarRatio xi c w.s =
      (envelopePlus R xi c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))) /
        (w.s * explicitKappaOneAdjointPlus w.s * R w.s) := by
    unfold plusPairingScalarRatio
    have hadjs' : 0 < explicitKappaOneAdjointPlus (w.s - 1 + 1) := by
      simpa only [sub_add_cancel] using hadjs
    rw [hAeq, exp_neg_psiPlus hadjs']
    simp only [sub_add_cancel]
    dsimp [envelopePlus]
    field_simp [ne_of_gt hs0, ne_of_gt hRs, ne_of_gt hadjs,
      Real.exp_ne_zero]
    have hcancel :
        Real.exp (-phiPlus xi c (w.s - 1)) *
          Real.exp (phiPlus xi c (w.s - 1)) = 1 := by
      rw [← Real.exp_add]
      simp
    let I : ℝ := R (w.s - 1) * (∫ t in w.s - 1..w.s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
    change I = I * Real.exp (-phiPlus xi c (w.s - 1)) *
      Real.exp (phiPlus xi c (w.s - 1))
    calc
      I = I * 1 := by ring
      _ = I * (Real.exp (-phiPlus xi c (w.s - 1)) *
            Real.exp (phiPlus xi c (w.s - 1))) := by rw [hcancel]
      _ = _ := by ring
  rw [hratio]
  exact (div_le_one hdenPos).2 hpair

set_option maxHeartbeats 1600000 in

def ProducesPlusFirstCrossing
    (R : ℝ → ℝ) (β c S : ℝ) : Prop :=
  ∀ v, S ≤ v → normalizedMinusBase R xi v + c ≤ 0 →
    ∃ w : PlusFirstCrossing R xi c β S, S ≤ w.s

set_option maxHeartbeats 1600000 in

lemma normalizedMinusBase_continuousAt
    {R : ℝ → ℝ} {β s : ℝ} (h : FirstCrossingDDEApparatus R β)
    (hβs : β < s) : ContinuousAt (normalizedMinusBase R xi) s := by
  have hsR : β - 1 < s := by linarith
  have hsmR : β - 1 < s - 1 := by linarith
  have hs0 : s ≠ 0 := by linarith [h.beta_ge_one]
  have hRs : 0 < R s := h.positive s hsR
  have hRc : ContinuousAt R s :=
    h.continuous.continuousAt (Ioi_mem_nhds hsR)
  have hRmc : ContinuousAt (fun u : ℝ => R (u - 1)) s :=
    (h.continuous.continuousAt (Ioi_mem_nhds hsmR)).comp_of_eq
      (continuousAt_id.sub continuousAt_const) (by simp)
  exact (((hRmc.neg.div (continuousAt_id.mul hRc)
    (mul_ne_zero hs0 (ne_of_gt hRs))).add xi_continuous.continuousAt).sub
      (continuousAt_const.div continuousAt_id hs0))

set_option maxHeartbeats 1600000 in

theorem plusFirstCrossing_of_reaches
    {R : ℝ → ℝ} {β c S v : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβS : β < S) (hβoneS : β + 1 ≤ S)
    (hinitial : ∀ u ∈ Icc β S, 0 < normalizedMinusBase R xi u + c)
    (hSv : S ≤ v) (hv : normalizedMinusBase R xi v + c ≤ 0) :
    ∃ w : PlusFirstCrossing R xi c β S, S ≤ w.s := by
  let f : ℝ → ℝ := fun u => normalizedMinusBase R xi u + c
  let K : Set ℝ := Icc S v ∩ f ⁻¹' Iic 0
  have hfcont : ContinuousOn f (Icc S v) := by
    intro u hu
    exact ((normalizedMinusBase_continuousAt h (hβS.trans_le hu.1)).add
      continuousAt_const).continuousWithinAt
  have hKclosed : IsClosed K :=
    hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hKcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hKclosed inter_subset_left
  have hvK : v ∈ K := ⟨⟨hSv, le_rfl⟩, hv⟩
  obtain ⟨s, hsK, hsleast⟩ := hKcompact.exists_isLeast ⟨v, hvK⟩
  have hSs : S ≤ s := hsK.1.1
  have hsv : s ≤ v := hsK.1.2
  have hcross : f s ≤ 0 := hsK.2
  have hSlt : S < s := by
    apply lt_of_le_of_ne hSs
    intro hEq
    have hfS : 0 < f S := hinitial S ⟨hβS.le, le_rfl⟩
    rw [← hEq] at hcross
    exact (not_le_of_gt hfS) hcross
  have hslopeCont : ContinuousOn f (Ioc β s) := by
    intro u hu
    exact ((normalizedMinusBase_continuousAt h hu.1).add
      continuousAt_const).continuousWithinAt
  have hlogCont : ContinuousOn (logEnvelopePlus R xi c) (Icc β s) := by
    intro u hu
    have huR : β - 1 < u := by linarith [hu.1]
    have hRu : 0 < R u := h.positive u huR
    have hRc : ContinuousAt R u :=
      h.continuous.continuousAt (Ioi_mem_nhds huR)
    have hphase : ContinuousAt (xiPhase xi) u :=
      (xiPhase_hasDerivAt canonicalXi_proposition1020 u).continuousAt
    exact ((hRc.log (ne_of_gt hRu)).add hphase |>.add
      ((hasDerivAt_id u).const_mul c).continuousAt).continuousWithinAt
  have hderiv : ∀ u ∈ Ioc β s,
      HasDerivAt (logEnvelopePlus R xi c) (f u) u := by
    intro u hu
    have hu0 : 0 < u := by linarith [h.beta_ge_one, hu.1]
    have hRu : 0 < R u := h.positive u (by linarith [hu.1])
    have hd := logEnvelopePlus_hasDerivAt canonicalXi_proposition1020
      (c := c) hu0 hRu (h.original_dde u hu.1)
    convert hd using 1
    dsimp [f, normalizedMinusBase]
    ring
  have hbefore : ∀ u, S < u → u < s → 0 < f u := by
    intro u hSu hus
    have huv : u ≤ v := le_trans hus.le hsv
    by_contra hn
    have hfu : f u ≤ 0 := le_of_not_gt hn
    have huK : u ∈ K := ⟨⟨hSu.le, huv⟩, hfu⟩
    exact (not_le_of_gt hus) (hsleast huK)
  let w : PlusFirstCrossing R xi c β S :=
    { s := s
      slope := f
      beta_lt_s₀ := hβS
      s₀_lt_s := hSlt
      beta_add_one_le_s := hβoneS.trans hSs
      slope_continuousOn := hslopeCont
      logEnvelope_continuousOn := hlogCont
      hasDeriv := hderiv
      initial_pos := hinitial
      before_crossing_pos := hbefore
      crossing_nonpos := hcross }
  exact ⟨w, hSs⟩

set_option maxHeartbeats 1600000 in

theorem producesPlusFirstCrossing
    {R : ℝ → ℝ} {β c S : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβS : β < S) (hβoneS : β + 1 ≤ S)
    (hinitial : ∀ u ∈ Icc β S, 0 < normalizedMinusBase R xi u + c) :
    ProducesPlusFirstCrossing R β c S := by
  intro v hSv hv
  exact plusFirstCrossing_of_reaches h hβS hβoneS hinitial hSv hv

set_option maxHeartbeats 1600000 in

structure Section10PlusCommonMajorant (R : ℝ → ℝ) where
  cPlus : ℝ
  cutoff : ℝ
  one_le_cPlus : 1 ≤ cPlus
  four_le_cutoff : 4 ≤ cutoff
  envelope_slope_nonneg : ∀ s, cutoff ≤ s →
    0 ≤ -(R (s - 1)) + s * (xi s + cPlus - 2 / s) * R s

end Section10Lemma1028PlusAssembly

namespace Section10Equation1055UniformStationary

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

open Section10Equation1053NonCircular

open Section10CanonicalXi

open Section10Lemma1028PlusAssembly

end Section10Equation1055UniformStationary

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1055SourceExpansion

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Equation1055SourceExpansion

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

open Section10Equation1053NonCircular

open Section10Equation1053KernelExpansion

open Section10CanonicalXi

open Section10Lemma1028PlusAssembly

open Section10Equation1055UniformStationary

open Section10Equation1056ScalarAbsorption

set_option maxHeartbeats 2400000 in

lemma psiPlus_kappaOne_hasDerivAt
    {c s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt (psiPlus explicitKappaOneAdjointPlus xi c)
      (xi s + c - kappaOneLogSlope s) s := by
  have hpos : 0 < explicitKappaOneAdjointPlus (s + 1) :=
    explicitKappaOneAdjointPlus_pos (by linarith)
  have hadj0 : HasDerivAt explicitKappaOneAdjointPlus
      (2 * (s + 1) - 2) (s + 1) := by
    have hp := ((hasDerivAt_pow 2 (s + 1)).sub
      ((hasDerivAt_id (s + 1)).const_mul 2) |>.add_const (1 / 2))
    exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))
      |>.congr_deriv (by norm_num)
  have hadj := hadj0.comp s ((hasDerivAt_id s).add_const 1)
  have hlog := hadj.log (ne_of_gt hpos)
  have hphase := (xiPhase_hasDerivAt canonicalXi_proposition1020 s).add
    (by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c)
  have hout := hphase.sub hlog
  have hden : 2 * s ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg s]
  have hadjNe : explicitKappaOneAdjointPlus (s + 1) ≠ 0 := ne_of_gt hpos
  have hslope : (2 * (s + 1) - 2) * 1 /
      (explicitKappaOneAdjointPlus ∘ fun x => id x + 1) s =
        kappaOneLogSlope s := by
    simp only [Function.comp_apply, id_eq]
    dsimp [explicitKappaOneAdjointPlus, kappaOneLogSlope]
    apply (div_eq_div_iff hadjNe hden).2
    dsimp [explicitKappaOneAdjointPlus]
    ring
  apply (hout.congr_deriv (by rw [hslope])).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun _ => rfl)

set_option maxHeartbeats 2400000 in

lemma one_div_le_xi_deriv {u : ℝ} (hu : 1 < u) :
    1 / u ≤ deriv xi u := by
  have hu0 : 0 < u := by linarith
  have hx0 : 0 < xi u := xi_pos hu
  have hB : 0 < u * (xi u - 1) + 1 := by
    have hD := xiSlope_pos hu
    rw [xiSlope_eq hu] at hD
    rcases div_pos_iff.mp hD with h | h
    · exact h.1
    · exfalso
      linarith [h.2, hx0]
  have hden : 0 < u * (u * (xi u - 1) + 1) := mul_pos hu0 hB
  have herr : 0 ≤ (u - 1) / (u * (u * (xi u - 1) + 1)) :=
    div_nonneg (by linarith) hden.le
  have heq := xi_deriv_sub_reciprocal_eq hu
  linarith

set_option maxHeartbeats 2400000 in

lemma xi_window_linear_lower {s t : ℝ}
    (hs : Real.exp 2 + 1 ≤ s) (ht : t ∈ Icc (s - 1) s) :
    xi t ≤ xi s - (s - t) / s := by
  let g : ℝ → ℝ := fun u => xi u - u / s
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hexpOne : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hcont : ContinuousOn g (Icc (s - 1) s) :=
    (xi_continuous.sub (continuous_id.div_const s)).continuousOn
  have hmono : MonotoneOn g (Icc (s - 1) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s - 1) s) hcont
    · intro u hu
      rw [interior_Icc] at hu
      have huExp : Real.exp 2 ≤ u := by linarith [hu.1]
      have hu1 : 1 < u := by linarith
      exact ((xi_hasDerivAt hu1).sub
        ((hasDerivAt_id u).div_const s)).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu1 : 1 < u := by linarith [hu.1]
      have hu0 : 0 < u := by linarith
      have hus : u ≤ s := hu.2.le
      have hrecip : 1 / s ≤ 1 / u := by
        exact one_div_le_one_div_of_le hu0 hus
      have hdx : 1 / u ≤ deriv xi u := one_div_le_xi_deriv hu1
      rw [← xi_deriv hu1]
      exact sub_nonneg.mpr (hrecip.trans hdx)
  have hm := hmono ht (by exact ⟨by linarith, le_rfl⟩) ht.2
  dsimp [g] at hm ⊢
  field_simp [ne_of_gt hs0] at hm ⊢
  linarith

set_option maxHeartbeats 2400000 in

lemma two_div_lt_kappaOneLogSlope {s : ℝ} (hs : 1 ≤ s) :
    2 / s < kappaOneLogSlope s := by
  have hs0 : 0 < s := by linarith
  have hden : 0 < 2 * s ^ 2 - 1 := by nlinarith [sq_nonneg s]
  dsimp [kappaOneLogSlope]
  apply (div_lt_div_iff₀ hs0 hden).2
  nlinarith

set_option maxHeartbeats 2400000 in

lemma psiPlus_secant_upper
    {c s t : ℝ} (hs : Real.exp 2 + 1 ≤ s)
    (ht : t ∈ Icc (s - 1) s) :
    psiPlus explicitKappaOneAdjointPlus xi c t -
        psiPlus explicitKappaOneAdjointPlus xi c (s - 1) ≤
      (xi s + c - 2 / s) * (t - (s - 1)) -
        ((t - (s - 1)) - (t - (s - 1)) ^ 2 / 2) / s := by
  let A : ℝ := xi s + c - 2 / s
  let model : ℝ → ℝ := fun u =>
    A * (u - (s - 1)) -
      ((u - (s - 1)) - (u - (s - 1)) ^ 2 / 2) / s
  let g : ℝ → ℝ := fun u => model u -
    (psiPlus explicitKappaOneAdjointPlus xi c u -
      psiPlus explicitKappaOneAdjointPlus xi c (s - 1))
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hexpOne : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexpTwo : 2 < Real.exp 2 := by
    nlinarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hcont : ContinuousOn g (Icc (s - 1) s) := by
    intro u hu
    have hp := (psiPlus_kappaOne_hasDerivAt
      (c := c) (s := u) (by linarith [hu.1])).continuousAt
    exact (by fun_prop : ContinuousAt model u) |>.sub
      (hp.sub continuousAt_const) |>.continuousWithinAt
  have hmono : MonotoneOn g (Icc (s - 1) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s - 1) s) hcont
    · intro u hu
      rw [interior_Icc] at hu
      have huI : u ∈ Icc (s - 1) s := ⟨hu.1.le, hu.2.le⟩
      have hu1 : 1 ≤ u := by linarith [hu.1]
      have hmodel : HasDerivAt model
          (A - (1 - (u - (s - 1))) / s) u := by
        dsimp [model]
        have hd := (((hasDerivAt_id u).sub_const (s - 1)).const_mul A).sub
          ((((hasDerivAt_id u).sub_const (s - 1)).sub
            (((((hasDerivAt_id u).sub_const (s - 1)).pow 2).div_const 2))).div_const s)
        apply hd.congr_deriv
        simp only [id_eq]
        field_simp [ne_of_gt hs0]
        ring
      exact (hmodel.sub ((psiPlus_kappaOne_hasDerivAt
        (c := c) (s := u) hu1).sub_const _)).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have huI : u ∈ Icc (s - 1) s := ⟨hu.1.le, hu.2.le⟩
      have hu1 : 1 ≤ u := by linarith [hu.1]
      have hxi := xi_window_linear_lower hs huI
      have hk := two_div_lt_kappaOneLogSlope hu1
      have hder := (psiPlus_kappaOne_hasDerivAt (c := c) (s := u) hu1).deriv
      change 0 ≤ (A - (1 - (u - (s - 1))) / s) -
        (xi u + c - kappaOneLogSlope u)
      dsimp [A]
      have htwo : 2 / s ≤ kappaOneLogSlope u := by
        have hks : kappaOneLogSlope s ≤ kappaOneLogSlope u :=
          kappaOneLogSlope_antitoneOn
            (show u ∈ Ici 2 by change 2 ≤ u; linarith [hu.1])
            (show s ∈ Ici 2 by change 2 ≤ s; linarith) hu.2.le
        exact (two_div_lt_kappaOneLogSlope (by linarith)).le.trans hks
      have hid : 1 - (u - (s - 1)) = s - u := by ring
      rw [hid]
      linarith
  have hout := hmono (by exact ⟨le_rfl, by linarith⟩) ht ht.1
  dsimp [g, model, A] at hout ⊢
  norm_num at hout
  linarith

set_option maxHeartbeats 2400000 in

lemma plus_expansion_integral
    {A s : ℝ} (hA : A ≠ 0) (hs : s ≠ 0) :
    (∫ t in s - 1..s,
      Real.exp (-A * (t - (s - 1))) *
        (1 + (t - (s - 1)) / (2 * s))) =
      (1 - Real.exp (-A)) / A +
        (1 - (A + 1) * Real.exp (-A)) / (2 * s * A ^ 2) := by
  let F : ℝ → ℝ := fun t =>
    -Real.exp (-A * (t - (s - 1))) / A -
      Real.exp (-A * (t - (s - 1))) *
        (A * (t - (s - 1)) + 1) / (2 * s * A ^ 2)
  have hder : ∀ t ∈ uIcc (s - 1) s,
      HasDerivAt F
        (Real.exp (-A * (t - (s - 1))) *
          (1 + (t - (s - 1)) / (2 * s))) t := by
    intro t _
    dsimp [F]
    have he := (((hasDerivAt_id t).sub_const (s - 1)).const_mul (-A)).exp
    have hd := (he.neg.div_const A).sub
      ((he.mul (((hasDerivAt_id t).sub_const (s - 1)).const_mul A |>.add_const 1)).div_const
        (2 * s * A ^ 2))
    apply hd.congr_deriv
    simp only [id_eq]
    field_simp [hA, hs]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · dsimp [F]
    rw [show s - (s - 1) = 1 by ring]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    field_simp [hA, hs]
    ring
  · exact ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul
        (continuous_const.add
          ((continuous_id.sub continuous_const).div_const (2 * s)))).intervalIntegrable _ _

set_option maxHeartbeats 2400000 in

theorem equation1055_internal_strict
    {c s : ℝ} (hc : 64 ≤ c) (hs : Real.exp 2 + 1 ≤ s) :
    1 < plusPairingScalarRatio xi c s := by
  let A : ℝ := xi s + c - 2 / s
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hexpOne : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hs1 : 1 < s := by linarith
  have hx2 : 2 < xi s := two_lt_xi (by linarith)
  have htwo : 2 / s ≤ 1 := (div_le_iff₀ hs0).2 (by linarith)
  have htwo0 : 0 ≤ 2 / s := div_nonneg (by norm_num) hs0.le
  have hA64 : 64 ≤ A := by dsimp [A]; linarith
  have hA : 0 < A := by linarith
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hphaseInt : IntervalIntegrable
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      volume (s - 1) s := by
    have hcont : ContinuousOn
        (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
        (Icc (s - 1) s) := by
      intro t ht
      exact (Real.continuous_exp.continuousAt.comp
        (psiPlus_kappaOne_hasDerivAt (c := c) (s := t)
          (by linarith [ht.1])).continuousAt.neg).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc (by linarith)
  have hnorm :
      (∫ t in s - 1..s,
        Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) /
          Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1)) =
      ∫ t in s - 1..s,
        Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
          psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) := by
    rw [div_eq_iff (Real.exp_ne_zero _)]
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hpoint : ∀ t ∈ Icc (s - 1) s,
      Real.exp (-A * (t - (s - 1))) *
          (1 + (t - (s - 1)) / (2 * s)) ≤
        Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
          psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) := by
    intro t ht
    let u := t - (s - 1)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [ht.1]
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [ht.2]
    have hquad : u / 2 ≤ u - u ^ 2 / 2 := by nlinarith
    have hcorr0 : 0 ≤ (u - u ^ 2 / 2) / s :=
      div_nonneg ((div_nonneg hu0 (by norm_num)).trans hquad) hs0.le
    have hsec := psiPlus_secant_upper (c := c) hs ht
    have hexpsec :
        Real.exp (-A * u + (u - u ^ 2 / 2) / s) ≤
          Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
            psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) := by
      apply Real.exp_le_exp.mpr
      dsimp [A, u] at hsec ⊢
      linarith
    have hexpcorr : 1 + u / (2 * s) ≤
        Real.exp ((u - u ^ 2 / 2) / s) := by
      have hlin := Real.add_one_le_exp ((u - u ^ 2 / 2) / s)
      have : u / (2 * s) ≤ (u - u ^ 2 / 2) / s := by
        rw [show u / (2 * s) = (u / 2) / s by ring]
        apply (div_le_div_iff_of_pos_right hs0).2
        exact hquad
      linarith
    calc
      Real.exp (-A * u) * (1 + u / (2 * s)) ≤
          Real.exp (-A * u) * Real.exp ((u - u ^ 2 / 2) / s) :=
        mul_le_mul_of_nonneg_left hexpcorr (Real.exp_pos _).le
      _ = Real.exp (-A * u + (u - u ^ 2 / 2) / s) := by rw [← Real.exp_add]
      _ ≤ _ := hexpsec
  have hleftInt : IntervalIntegrable
      (fun t => Real.exp (-A * (t - (s - 1))) *
        (1 + (t - (s - 1)) / (2 * s))) volume (s - 1) s :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul
        (continuous_const.add
          ((continuous_id.sub continuous_const).div_const (2 * s)))).intervalIntegrable _ _
  have hrightInt : IntervalIntegrable
      (fun t => Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
        psiPlus explicitKappaOneAdjointPlus xi c (s - 1)))) volume (s - 1) s := by
    convert hphaseInt.const_mul
      (Real.exp (psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) using 1
    ext t
    rw [← Real.exp_add]
    ring_nf
  have hint := intervalIntegral.integral_mono_on (by linarith)
    hleftInt hrightInt hpoint
  rw [plus_expansion_integral hA0 (ne_of_gt hs0)] at hint
  have hexpc : 4 * c < Real.exp (c - 1) := by
    have hz : 0 < (c - 1) / 2 := by linarith
    have he := Real.add_one_lt_exp (ne_of_gt hz)
    have hpoly : 4 * c < (1 + (c - 1) / 2) ^ 2 := by nlinarith
    calc
      4 * c < (1 + (c - 1) / 2) ^ 2 := hpoly
      _ < (Real.exp ((c - 1) / 2)) ^ 2 := by nlinarith [Real.exp_pos ((c - 1) / 2)]
      _ = Real.exp (c - 1) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hAupper : A ≤ c * xi s := by
    dsimp [A]
    have hsum : xi s + c ≤ c * xi s := by nlinarith
    linarith
  have hExpA : 2 * s * A + A + 1 < Real.exp A := by
    have hAs : A + 1 ≤ s * A := by nlinarith [hA64]
    have hlhs : 2 * s * A + A + 1 ≤ 3 * s * A := by linarith
    have hmid : 3 * s * A ≤ 3 * s * (c * xi s) :=
      mul_le_mul_of_nonneg_left hAupper (by positivity)
    have heqxi : Real.exp (xi s) = 1 + s * xi s := by
      linarith [xi_equation hs1]
    have hminus : -1 < -2 / s := by
      have : 2 / s < 1 := by
        apply (div_lt_iff₀ hs0).2
        linarith
      rw [show -2 / s = -(2 / s) by ring]
      exact neg_lt_neg this
    have hexpLower : Real.exp (c - 1) * Real.exp (xi s) < Real.exp A := by
      rw [← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      have hminus' : -1 < -(2 / s) := by
        calc
          -1 < -2 / s := hminus
          _ = -(2 / s) := by ring
      dsimp [A]
      linarith
    calc
      2 * s * A + A + 1 ≤ 3 * s * A := hlhs
      _ ≤ 3 * s * (c * xi s) := hmid
      _ < 4 * c * (1 + s * xi s) := by
        have hc0 : 0 < c := by linarith
        have hx0 : 0 < xi s := by linarith
        nlinarith
      _ < Real.exp (c - 1) * Real.exp (xi s) := by
        rw [heqxi]
        exact mul_lt_mul_of_pos_right hexpc (by positivity)
      _ < Real.exp A := hexpLower
  have htail :
      Real.exp (-A) <
        (1 - (A + 1) * Real.exp (-A)) / (2 * s * A) := by
    have hden : 0 < 2 * s * A := by positivity
    apply (lt_div_iff₀ hden).2
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    nlinarith
  unfold plusPairingScalarRatio
  change 1 < A * (∫ t in s - 1..s,
    Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) /
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1))
  rw [div_eq_mul_inv]
  rw [show A * (∫ t in s - 1..s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) *
      (Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1)))⁻¹ =
    A * ((∫ t in s - 1..s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) *
      (Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1)))⁻¹) by ring]
  rw [← div_eq_mul_inv, hnorm]
  have hmul := mul_le_mul_of_nonneg_left hint hA.le
  have htail' : Real.exp (-A) * (2 * s * A) <
      1 - (A + 1) * Real.exp (-A) :=
    (lt_div_iff₀ (by positivity : 0 < 2 * s * A)).mp htail
  calc
    1 < A * ((1 - Real.exp (-A)) / A +
        (1 - (A + 1) * Real.exp (-A)) / (2 * s * A ^ 2)) := by
      field_simp [hA0]
      nlinarith [htail']
    _ ≤ _ := hmul

set_option maxHeartbeats 2400000 in

noncomputable def section10_plus_commonMajorant_internal
    {R : ℝ → ℝ} {β S₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (hβ : β ≤ 3)
    (hS : Real.exp 2 + 1 ≤ S₀)
    (hcompact : ∃ B : ℝ, ∀ u ∈ Icc β S₀,
      -normalizedMinusBase R xi u ≤ B) :
    Section10PlusCommonMajorant R := by
  let B : ℝ := Classical.choose hcompact
  have hB := Classical.choose_spec hcompact
  let c : ℝ := max 64 (max 1 (B + 1))
  have hc64 : 64 ≤ c := le_max_left _ _
  have hc1 : 1 ≤ c := (le_max_left 1 (B + 1)).trans
    (le_max_right 64 (max 1 (B + 1)))
  have hBc : B + 1 ≤ c := (le_max_right 1 (B + 1)).trans
    (le_max_right 64 (max 1 (B + 1)))
  have hexpThree : 3 < Real.exp 2 :=
    by
      have hh := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      norm_num at hh ⊢
      exact hh
  have hβS : β < S₀ := by linarith
  have hβoneS : β + 1 ≤ S₀ := by linarith
  have hinitial : ∀ u ∈ Icc β S₀,
      0 < normalizedMinusBase R xi u + c := by
    intro u hu
    linarith [hB u hu]
  have hproducer : ProducesPlusFirstCrossing R β c S₀ :=
    producesPlusFirstCrossing h hβS hβoneS hinitial
  have hslope : ∀ s, S₀ ≤ s → 0 ≤ normalizedMinusBase R xi s + c := by
    intro v hvS
    by_cases hv : normalizedMinusBase R xi v + c < 0
    · obtain ⟨w, hSw⟩ := hproducer v hvS (le_of_lt hv)
      have hstrict := equation1055_internal_strict hc64 (hS.trans hSw)
      have hupper := plusFirstCrossing_scalarRatio_le_one h hadj w
      exact False.elim ((not_lt_of_ge hupper) hstrict)
    · exact le_of_not_gt hv
  refine ⟨c, S₀, hc1, ?_, ?_⟩
  · linarith
  · intro s hs
    have hs0 : 0 < s := by linarith [hS, Real.exp_pos 2]
    have hRs : 0 < R s := h.positive s (by linarith [hβ, hS, Real.exp_pos 2])
    have hn := hslope s hs
    have heq :
        -(R (s - 1)) + s * (xi s + c - 2 / s) * R s =
          (s * R s) * (normalizedMinusBase R xi s + c) := by
      dsimp [normalizedMinusBase]
      field_simp [ne_of_gt hs0, ne_of_gt hRs]
      ring
    rw [heq]
    exact mul_nonneg (mul_pos hs0 hRs).le hn

end Section10Equation1055SourceExpansion

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PrimitiveCharacters

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

open Classical

noncomputable section

abbrev PrimitiveCharacter (q : ℕ) :=
  {χ : DirichletCharacter ℂ q // χ.IsPrimitive}

noncomputable instance (q : ℕ) : Fintype (PrimitiveCharacter q) :=
  Fintype.ofFinite _

theorem primitiveCharacter_card_le_totient_basic (q : ℕ) (hq : 0 < q) :
    Fintype.card (PrimitiveCharacter q) ≤ q.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  calc
    Fintype.card (PrimitiveCharacter q) ≤
        Fintype.card (DirichletCharacter ℂ q) := Fintype.card_subtype_le _
    _ = q.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

noncomputable def primitiveCharacters (q : ℕ) :
    Finset (DirichletCharacter ℂ q) :=
  Finset.univ.filter DirichletCharacter.IsPrimitive

@[simp]
theorem mem_primitiveCharacters {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ primitiveCharacters q ↔ χ.IsPrimitive := by
  simp [primitiveCharacters]

@[simp]
theorem primitive_conductor {q : ℕ} (χ : PrimitiveCharacter q) :
    χ.1.conductor = q :=
  χ.2

noncomputable def conductorPrimitiveCharacter {q : ℕ}
    (χ : DirichletCharacter ℂ q) : PrimitiveCharacter χ.conductor :=
  ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩

@[simp]
theorem conductorPrimitiveCharacter_val {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    (conductorPrimitiveCharacter χ).1 = χ.primitiveCharacter :=
  rfl

theorem changeLevel_conductorPrimitiveCharacter {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    DirichletCharacter.changeLevel χ.conductor_dvd_level
      (conductorPrimitiveCharacter χ).1 = χ :=
  χ.changeLevel_primitiveCharacter

theorem sum_primitive_eq_filter {q : ℕ} {β : Type*} [AddCommMonoid β]
    (f : DirichletCharacter ℂ q → β) :
    (∑ χ : PrimitiveCharacter q, f χ.1) =
      ∑ χ ∈ primitiveCharacters q, f χ := by
  exact (Finset.sum_subtype (primitiveCharacters q)
    (fun χ => mem_primitiveCharacters) f).symm

theorem sum_primitive_le_sum_all {q : ℕ}
    (f : DirichletCharacter ℂ q → ℝ) (hf : ∀ χ, 0 ≤ f χ) :
    (∑ χ : PrimitiveCharacter q, f χ.1) ≤
      ∑ χ : DirichletCharacter ℂ q, f χ := by
  rw [sum_primitive_eq_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun χ _ _ => hf χ)

private def wu21_primitiveGaussRoot (q : ℕ) : ℂ := charReal (1 / (q : ℝ))

private lemma wu21_primitiveGaussRoot_isPrimitiveRoot (q : ℕ) (hq : q ≠ 0) :
    IsPrimitiveRoot (wu21_primitiveGaussRoot q) q := by
  have h := Complex.isPrimitiveRoot_exp_of_isCoprime (1 : ℤ) q hq isCoprime_one_left
  convert h using 1
  dsimp [wu21_primitiveGaussRoot, charReal]
  congr 1
  norm_num
  ring

private lemma wu21_primitiveGaussRoot_pow (q : ℕ) (hq : q ≠ 0) :
    wu21_primitiveGaussRoot q ^ q = 1 :=
  (IsPrimitiveRoot.iff_def (wu21_primitiveGaussRoot q) q).mp
    (wu21_primitiveGaussRoot_isPrimitiveRoot q hq) |>.1

noncomputable def primitiveGaussAddChar (q : ℕ) [NeZero q] : AddChar (ZMod q) ℂ :=
  AddChar.zmodChar q (wu21_primitiveGaussRoot_pow q (NeZero.ne q))

@[simp]
theorem primitiveGaussAddChar_apply (q : ℕ) [NeZero q] (a : ZMod q) :
    primitiveGaussAddChar q a = charReal ((a.val : ℝ) / (q : ℝ)) := by
  rw [primitiveGaussAddChar, AddChar.zmodChar_apply, wu21_primitiveGaussRoot]
  rw [← charReal_nat_mul a.val (1 / (q : ℝ))]
  congr 1
  field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast (NeZero.ne q)]

private theorem wu21_charReal_eq_of_int_modEq {q : ℕ} (hq : 0 < q) {m n : ℤ}
    (hmn : m ≡ n [ZMOD (q : ℤ)]) :
    charReal ((m : ℝ) / (q : ℝ)) = charReal ((n : ℝ) / (q : ℝ)) := by
  rcases (Int.modEq_iff_add_fac.mp hmn) with ⟨t, ht⟩
  have hm : m = n - (q : ℤ) * t := by omega
  calc
    charReal ((m : ℝ) / (q : ℝ)) =
        charReal (((n : ℝ) / (q : ℝ)) + (-(t : ℝ))) := by
      congr 1
      rw [hm]
      norm_num
      field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne']
      ring
    _ = charReal ((n : ℝ) / (q : ℝ)) := by
      simpa using charReal_periodic_int ((n : ℝ) / (q : ℝ)) (-t)

private theorem wu21_primitiveGaussAddChar_mulShift_apply (q : ℕ) [NeZero q]
    (n : ℤ) (x : ZMod q) :
    (primitiveGaussAddChar q).mulShift (n : ZMod q) x =
      charReal ((n : ℝ) * (x.val : ℝ) / (q : ℝ)) := by
  rw [AddChar.mulShift_apply, primitiveGaussAddChar_apply]
  have heq : ((n : ZMod q) * x : ZMod q) =
      ((n * (x.val : ℤ) : ℤ) : ZMod q) := by
    calc
      (n : ZMod q) * x = (n : ZMod q) * ((x.val : ℤ) : ZMod q) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      _ = ((n * (x.val : ℤ) : ℤ) : ZMod q) := by
        exact (Int.cast_mul (α := ZMod q) n (x.val : ℤ)).symm
  have hmod : (((n : ZMod q) * x).val : ℤ) ≡ n * (x.val : ℤ) [ZMOD (q : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ q).1
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact heq
  have hmain := wu21_charReal_eq_of_int_modEq (NeZero.pos q) hmod
  convert hmain using 1
  norm_num [Int.cast_mul]

theorem sum_zmod_eq_sum_range {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : ZMod q → M) :
    (∑ a : ZMod q, f a) = ∑ r ∈ Finset.range q, f (r : ZMod q) := by
  refine Finset.sum_bij (s := Finset.univ) (t := Finset.range q)
    (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro a₁ _ a₂ _ h
    rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂]
    exact congrArg (fun v : ℕ => (v : ZMod q)) h
  · intro r hr
    refine ⟨(r : ZMod q), Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
  · intro a _
    congr 1
    exact (ZMod.natCast_zmod_val a).symm

private lemma wu21_zmodParseval_sum_range {q a : ℕ} [NeZero q] (z : ZMod q → ℂ) :
    (∑ x : ZMod q, charReal ((a : ℝ) * (x.val : ℝ) / (q : ℝ)) * z x) =
      ∑ r ∈ Finset.range q, charReal ((a : ℝ) * (r : ℝ) / (q : ℝ)) * z (r : ZMod q) := by
  rw [sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]

private lemma wu21_zmodParseval_norm_sum_range {q : ℕ} [NeZero q] (z : ZMod q → ℂ) :
    (∑ a : ZMod q, ‖∑ x : ZMod q, charReal ((a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) * z x‖ ^ 2) =
      ∑ a ∈ Finset.range q, ‖∑ r ∈ Finset.range q,
        charReal ((a : ℝ) * (r : ℝ) / (q : ℝ)) * z (r : ZMod q)‖ ^ 2 := by
  rw [sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
  exact congrArg (fun x : ℂ => ‖x‖ ^ 2) (wu21_zmodParseval_sum_range z)

private lemma wu21_zmodParseval_range_real {q : ℕ} (hq : 0 < q) (z : ℕ → ℂ) :
    (∑ a ∈ Finset.range q, ‖∑ r ∈ Finset.range q,
      charReal ((a : ℝ) * (r : ℝ) / (q : ℝ)) * z r‖ ^ 2) =
      (q : ℝ) * ∑ r ∈ Finset.range q, ‖z r‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  simpa [map_sum] using zmodParseval hq z

theorem zmod_fourier_energy {q : ℕ} [NeZero q] (z : ZMod q → ℂ) :
    (∑ a : ZMod q,
        ‖∑ x : ZMod q,
          charReal ((a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) * z x‖ ^ 2) =
      (q : ℝ) * ∑ x : ZMod q, ‖z x‖ ^ 2 := by
  have hR := congrArg (fun t : ℝ => (q : ℝ) * t)
    (sum_zmod_eq_sum_range (fun x : ZMod q => ‖z x‖ ^ 2))
  exact (wu21_zmodParseval_norm_sum_range z).trans
    ((wu21_zmodParseval_range_real (NeZero.pos q) (fun r => z (r : ZMod q))).trans hR.symm)

theorem dirichletCharacter_sum_norm_sq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    (∑ a : ZMod q, ‖χ a‖ ^ 2) = (q.totient : ℝ) := by
  calc
    (∑ a : ZMod q, ‖χ a‖ ^ 2) =
        ∑ a : ZMod q, if IsUnit a then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : IsUnit a
      · have hnorm : ‖χ a‖ = 1 := DirichletCharacter.unit_norm_eq_one χ ha.unit
        simp [ha, hnorm]
      · simp [ha, χ.map_nonunit ha]
    _ = (q.totient : ℝ) := by
      rw [Finset.sum_boole]
      have hcard :
          (Finset.univ.filter (fun a : ZMod q => IsUnit a)).card = q.totient := by
        rw [← Fintype.card_subtype]
        refine (Fintype.card_congr ?_).trans (ZMod.card_units_eq_totient q)
        exact
          { toFun := fun x => x.2.unit
            invFun := fun u => ⟨(u : ZMod q), ⟨u, rfl⟩⟩
            left_inv := fun x => Subtype.ext x.2.unit_spec.symm
            right_inv := fun u => by ext; rfl }
      simp [hcard]

theorem gaussSum_primitiveGaussAddChar_mulShift {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    gaussSum χ ((primitiveGaussAddChar q).mulShift a) =
      ∑ x : ZMod q,
        χ x * charReal ((a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) := by
  unfold gaussSum
  apply Finset.sum_congr rfl
  intro x _
  have ha : ((a.val : ℤ) : ZMod q) = a := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [show (primitiveGaussAddChar q).mulShift a x =
      charReal ((a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) by
    have h := wu21_primitiveGaussAddChar_mulShift_apply q (a.val : ℤ) x
    rw [ha] at h
    exact h]

theorem primitive_gaussSum_norm_sq {q : ℕ} [NeZero q]
    (χ : PrimitiveCharacter q) :
    ‖gaussSum χ.1 (primitiveGaussAddChar q)‖ ^ 2 = (q : ℝ) := by
  have hP := zmod_fourier_energy (z := fun x => χ.1 x)
  have hL :
      (∑ a : ZMod q,
          ‖gaussSum χ.1 ((primitiveGaussAddChar q).mulShift a)‖ ^ 2) =
        (q : ℝ) * ∑ x : ZMod q, ‖χ.1 x‖ ^ 2 := by
    rw [← hP]
    apply Finset.sum_congr rfl
    intro a _
    rw [gaussSum_primitiveGaussAddChar_mulShift]
    congr 2
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_comm]
  have hR :
      (∑ a : ZMod q,
          ‖gaussSum χ.1 ((primitiveGaussAddChar q).mulShift a)‖ ^ 2) =
        ‖gaussSum χ.1 (primitiveGaussAddChar q)‖ ^ 2 * (q.totient : ℝ) := by
    calc
      _ = ∑ a : ZMod q,
          ‖χ.1⁻¹ a * gaussSum χ.1 (primitiveGaussAddChar q)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro a _
            rw [gaussSum_mulShift_of_isPrimitive
              (e := primitiveGaussAddChar q) χ.2 a]
      _ = ∑ a : ZMod q,
          ‖χ.1⁻¹ a‖ ^ 2 * ‖gaussSum χ.1 (primitiveGaussAddChar q)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro a _
            rw [norm_mul]
            ring
      _ = ‖gaussSum χ.1 (primitiveGaussAddChar q)‖ ^ 2 *
          (∑ a : ZMod q, ‖χ.1⁻¹ a‖ ^ 2) := by
            rw [← Finset.sum_mul]
            ring
      _ = _ := by rw [dirichletCharacter_sum_norm_sq]
  have hEq :
      ‖gaussSum χ.1 (primitiveGaussAddChar q)‖ ^ 2 * (q.totient : ℝ) =
        (q : ℝ) * (q.totient : ℝ) := by
    rw [← hR, hL, dirichletCharacter_sum_norm_sq]
  have hφ : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  exact mul_right_cancel₀ hφ hEq

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ReducedFareyGauss

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

open Classical

noncomputable section

def reducedResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter fun a => Nat.Coprime a q

@[simp]
theorem mem_reducedResidues {q a : ℕ} :
    a ∈ reducedResidues q ↔ a < q ∧ Nat.Coprime a q := by
  simp [reducedResidues]

theorem primitive_gaussSum_mulShift_eq_sum_reducedResidues {q : ℕ} [NeZero q]
    (χ : PrimitiveCharacter q) (n : ℤ) :
    gaussSum χ.1 ((primitiveGaussAddChar q).mulShift (n : ZMod q)) =
      ∑ a ∈ reducedResidues q,
        χ.1 (a : ZMod q) * charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) := by
  have hq : 0 < q := NeZero.pos q
  rw [gaussSum_primitiveGaussAddChar_mulShift]
  rw [sum_zmod_eq_sum_range]
  have hperiod : ∀ a ∈ Finset.range q,
      charReal ((((n : ZMod q).val : ℝ) * (((a : ZMod q).val : ℝ)) / (q : ℝ))) =
        charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) := by
    intro a ha
    have haval : (a : ZMod q).val = a := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
    rw [haval]
    exact (charReal_zmod_eq hq
      (m := n) (n := (n : ZMod q).val) (ZMod.natCast_zmod_val (n : ZMod q)).symm a).symm
  calc
    ∑ a ∈ Finset.range q,
        χ.1 (a : ZMod q) *
          charReal ((((n : ZMod q).val : ℝ) * (((a : ZMod q).val : ℝ)) / (q : ℝ))) =
        ∑ a ∈ Finset.range q,
          χ.1 (a : ZMod q) * charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [hperiod a ha]
    _ = ∑ a ∈ reducedResidues q,
          χ.1 (a : ZMod q) * charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) := by
            rw [reducedResidues, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro a ha
            by_cases hcop : Nat.Coprime a q
            · simp [hcop]
            · have hnonunit : ¬ IsUnit (a : ZMod q) := by
                simpa [ZMod.isUnit_iff_coprime] using hcop
              simp [hcop, χ.1.map_nonunit hnonunit]

theorem sum_reducedResidues_eq_invChar_mul_gaussSum {q : ℕ} [NeZero q]
    (χ : PrimitiveCharacter q) (n : ℤ) :
    (∑ a ∈ reducedResidues q,
        χ.1 (a : ZMod q) * charReal ((n : ℝ) * (a : ℝ) / (q : ℝ))) =
      χ.1⁻¹ (n : ZMod q) * gaussSum χ.1 (primitiveGaussAddChar q) := by
  rw [← primitive_gaussSum_mulShift_eq_sum_reducedResidues χ n]
  exact gaussSum_mulShift_of_isPrimitive (primitiveGaussAddChar q) χ.2 (n : ZMod q)

def reducedFareyIndices (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q).product (Finset.range Q)).filter fun qa =>
    qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1

@[simp]
theorem mem_reducedFareyIndices {Q q a : ℕ} :
    (q, a) ∈ reducedFareyIndices Q ↔
      1 ≤ q ∧ q ≤ Q ∧ a < q ∧ Nat.Coprime a q := by
  simp [reducedFareyIndices]
  omega

def reducedFareyPoint (qa : ℕ × ℕ) : ℝ :=
  (qa.2 : ℝ) / (qa.1 : ℝ)

@[simp]
theorem reducedFareyPoint_pair (q a : ℕ) :
    reducedFareyPoint (q, a) = (a : ℝ) / (q : ℝ) :=
  rfl

theorem reducedFareyPoint_mem_rationalPoints {Q : ℕ} {qa : ℕ × ℕ}
    (hqa : qa ∈ reducedFareyIndices Q) :
    reducedFareyPoint qa ∈ rationalPoints Q := by
  rcases qa with ⟨q, a⟩
  obtain ⟨hq, hqQ, haq, _⟩ := mem_reducedFareyIndices.mp hqa
  rw [reducedFareyPoint_pair]
  refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq, hqQ⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr haq, rfl⟩

theorem reducedFareyPoint_injOn (Q : ℕ) :
    Set.InjOn reducedFareyPoint (reducedFareyIndices Q : Set (ℕ × ℕ)) := by
  rintro ⟨q₁, a₁⟩ h₁ ⟨q₂, a₂⟩ h₂ hpoint
  change (q₁, a₁) ∈ reducedFareyIndices Q at h₁
  change (q₂, a₂) ∈ reducedFareyIndices Q at h₂
  obtain ⟨hq₁, _, _, hcop₁⟩ := mem_reducedFareyIndices.mp h₁
  obtain ⟨hq₂, _, _, hcop₂⟩ := mem_reducedFareyIndices.mp h₂
  have hq₁0 : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq₁)
  have hq₂0 : (q₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq₂)
  have hcrossR : (a₁ : ℝ) * (q₂ : ℝ) = (a₂ : ℝ) * (q₁ : ℝ) :=
    (div_eq_div_iff hq₁0 hq₂0).mp hpoint
  have hcross : a₁ * q₂ = a₂ * q₁ := by exact_mod_cast hcrossR

  have hq₁dvdq₂ : q₁ ∣ q₂ := by
    apply hcop₁.symm.dvd_of_dvd_mul_left
    refine ⟨a₂, ?_⟩
    calc
      a₁ * q₂ = a₂ * q₁ := hcross
      _ = q₁ * a₂ := Nat.mul_comm _ _
  have hq₂dvdq₁ : q₂ ∣ q₁ := by
    apply hcop₂.symm.dvd_of_dvd_mul_left
    refine ⟨a₁, ?_⟩
    calc
      a₂ * q₁ = a₁ * q₂ := hcross.symm
      _ = q₂ * a₁ := Nat.mul_comm _ _
  have hq : q₁ = q₂ := Nat.dvd_antisymm hq₁dvdq₂ hq₂dvdq₁
  subst q₂
  have ha : a₁ = a₂ :=
    Nat.mul_right_cancel hq₁ hcross
  subst a₂
  rfl

def reducedFareyPoints (Q : ℕ) : Finset ℝ :=
  (reducedFareyIndices Q).image reducedFareyPoint

theorem reducedFareyPoints_subset_rationalPoints (Q : ℕ) :
    reducedFareyPoints Q ⊆ rationalPoints Q := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨qa, hqa, rfl⟩
  exact reducedFareyPoint_mem_rationalPoints hqa

theorem sum_reducedFareyPoints_eq_sum_indices {Q : ℕ} {β : Type*}
    [AddCommMonoid β] (f : ℝ → β) :
    (∑ x ∈ reducedFareyPoints Q, f x) =
      ∑ qa ∈ reducedFareyIndices Q, f (reducedFareyPoint qa) := by
  exact Finset.sum_image (reducedFareyPoint_injOn Q)

theorem reducedFareyPoints_wellSpaced (Q : ℕ) (hQ : 0 < Q) :
    wellSpacedReal (reducedFareyPoints Q) (1 / (Q : ℝ) ^ 2) := by
  intro x hx y hy hxy
  exact rationalPoints_wellSpaced Q hQ
    (reducedFareyPoints_subset_rationalPoints Q hx)
    (reducedFareyPoints_subset_rationalPoints Q hy) hxy

theorem largeSieveReducedFareyIndices (M : ℤ) (N Q : ℕ) (hQ : 0 < Q)
    (b : ℤ → ℂ) :
    (∑ qa ∈ reducedFareyIndices Q,
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
          (charReal ((n : ℝ) * reducedFareyPoint qa) : ℂ) * b n‖ ^ 2)
      ≤ largeSieveBound N (1 / (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
  rw [← sum_reducedFareyPoints_eq_sum_indices (f := fun x =>
    ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
      (charReal ((n : ℝ) * x) : ℂ) * b n‖ ^ 2)]
  exact largeSievePrimal_wellSpaced M N (by positivity)
    (reducedFareyPoints Q) (reducedFareyPoints_wellSpaced Q hQ) b

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticPolyaVinogradov

open Complex Finset ZMod

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

theorem IsPrimitive.norm_gaussSum_stdAddChar
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (_hq : 1 < q) :
    ‖gaussSum χ stdAddChar‖ = Real.sqrt q := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hpow : (q : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt q : ℂ) := by
    calc
      (q : ℂ) ^ (1 / 2 : ℂ) = (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by norm_num
      _ = (((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
        (Complex.ofReal_cpow (le_of_lt hqpos) (1 / 2 : ℝ)).symm
      _ = (Real.sqrt q : ℂ) := by rw [Real.sqrt_eq_rpow]
  have hr := hχ.norm_rootNumber
  rw [rootNumber, norm_div, norm_div, norm_pow, Complex.norm_I, one_pow,
    hpow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hr
  have hsqrt : Real.sqrt (q : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hqpos
  field_simp [hsqrt] at hr
  exact hr

theorem IsPrimitive.sum_range_fourier_completion
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (M : ℕ) :
    (∑ n ∈ range M, χ (n : ZMod q)) =
      (q : ℂ)⁻¹ * gaussSum χ stdAddChar *
        ∑ j : ZMod q, χ⁻¹ (-j) *
          ∑ n ∈ range M, stdAddChar (j * (n : ZMod q)) := by
  have hinv (n : ℕ) :
      χ (n : ZMod q) = (q : ℂ)⁻¹ *
        ∑ j : ZMod q, stdAddChar (j * (n : ZMod q)) *
          (χ⁻¹ (-j) * gaussSum χ stdAddChar) := by
    have hdft (j : ZMod q) :
        ZMod.dft (χ : ZMod q → ℂ) j = χ⁻¹ (-j) * gaussSum χ stdAddChar :=
      hχ.fourierTransform_eq_inv_mul_gaussSum j
    have hi := congrArg (fun f : ZMod q → ℂ => f (n : ZMod q))
      (ZMod.dft.symm_apply_apply (χ : ZMod q → ℂ))
    rw [ZMod.invDFT_apply] at hi
    simp only [hdft, smul_eq_mul] at hi
    exact hi.symm
  simp_rw [hinv]
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc
    (q : ℂ)⁻¹ * ∑ j : ZMod q, ∑ n ∈ range M,
        stdAddChar (j * (n : ZMod q)) * (χ⁻¹ (-j) * gaussSum χ stdAddChar) =
        (q : ℂ)⁻¹ * gaussSum χ stdAddChar *
          ∑ j : ZMod q, χ⁻¹ (-j) *
            ∑ n ∈ range M, stdAddChar (j * (n : ZMod q)) := by
      rw [mul_assoc]
      apply congrArg ((q : ℂ)⁻¹ * ·)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring

end DirichletCharacter

end
