import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart031
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart032

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13BridgeAssembly

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace BridgeAssembly

open Section10Lemma1017Comparison

set_option maxHeartbeats 800000 in

def clampTwo (R : ℝ → ℝ) (s : ℝ) : ℝ := R (max s 2)

set_option maxHeartbeats 800000 in

lemma clampTwo_continuous {R : ℝ → ℝ} (hR : ContinuousOn R (Ioi 0)) :
    Continuous (clampTwo R) := by
  change Continuous (R ∘ fun s : ℝ => max s 2)
  exact hR.comp_continuous (continuous_id.max continuous_const)
    (fun s => lt_of_lt_of_le (show (0 : ℝ) < 2 by norm_num) (le_max_right s 2))

set_option maxHeartbeats 800000 in

lemma clampTwo_eq {R : ℝ → ℝ} {s : ℝ} (hs : 2 ≤ s) : clampTwo R s = R s := by
  simp [clampTwo, max_eq_left hs]

set_option maxHeartbeats 800000 in

lemma movingWindow_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun s => ∫ t in s - 1..s, f t) := by
  let A : ℝ → ℝ := fun s => ∫ t in 0..s, f t
  have hA : Continuous A :=
    intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => hf.intervalIntegrable a b) 0
  have heq : (fun s => ∫ t in s - 1..s, f t) =
      fun s => A s - A (s - 1) := by
    funext s
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 (s - 1)) (hf.intervalIntegrable (s - 1) s)
    dsimp [A]
    linarith
  rw [heq]
  exact hA.sub (hA.comp (continuous_id.sub continuous_const))

set_option maxHeartbeats 800000 in

lemma signedPairing_continuous {b : ℝ} {R q : ℝ → ℝ}
    (hR : Continuous R) (hq : Continuous q) :
    Continuous (section10SignedPairing b R q) := by
  have hf : Continuous (fun t => q (t + 1) * R t) :=
    (hq.comp (continuous_id.add continuous_const)).mul hR
  change Continuous (fun s => s * q s * R s -
    b * ∫ t in s - 1..s, q (t + 1) * R t)
  exact ((continuous_id.mul hq).mul hR).sub
    (continuous_const.mul (movingWindow_continuous hf))

set_option maxHeartbeats 800000 in

lemma continuous_zero_at_three {F : ℝ → ℝ} (hF : Continuous F)
    (hz : ∀ s, 3 < s → F s = 0) : F 3 = 0 := by
  have hlimF : Tendsto F (𝓝[Ioi (3 : ℝ)] 3) (𝓝 (F 3)) :=
    hF.continuousAt.mono_left inf_le_left
  have hlim0 : Tendsto F (𝓝[Ioi (3 : ℝ)] 3) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hz s hs).symm
  exact tendsto_nhds_unique hlimF hlim0

set_option maxHeartbeats 800000 in

lemma pairing_clampTwo {b s : ℝ} {R q : ℝ → ℝ} (hs : 3 ≤ s) :
    section10SignedPairing b (clampTwo R) q s = section10SignedPairing b R q s := by
  have hs2 : 2 ≤ s := by linarith
  simp only [section10SignedPairing, clampTwo_eq hs2]
  have hi : (∫ t in s - 1..s, q (t + 1) * clampTwo R t) =
      ∫ t in s - 1..s, q (t + 1) * R t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (s - 1) s := by
      simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using ht
    change q (t + 1) * clampTwo R t = q (t + 1) * R t
    rw [clampTwo_eq (by linarith [ht'.1] : 2 ≤ t)]
  rw [hi]

set_option maxHeartbeats 800000 in

lemma clampTwo_hasDerivAt_P {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (clampTwo (section13Phat H))
      (-(2 * clampTwo (section13Phat H) s - clampTwo (section13Phat H) (s - 1)) / s) s := by
  have hev : clampTwo (section13Phat H) =ᶠ[𝓝 s] section13Phat H := by
    filter_upwards [eventually_gt_nhds (by linarith : 2 < s)] with z hz
    exact clampTwo_eq hz.le
  have hd := (section13Phat_dde hH.toSection13HatContract hs).congr_of_eventuallyEq hev
  apply hd.congr_deriv
  rw [clampTwo_eq (by linarith : 2 ≤ s), clampTwo_eq (by linarith : 2 ≤ s - 1)]

set_option maxHeartbeats 800000 in

lemma clampTwo_hasDerivAt_Q {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (clampTwo (section13Qhat H))
      (-(2 * clampTwo (section13Qhat H) s + clampTwo (section13Qhat H) (s - 1)) / s) s := by
  have hev : clampTwo (section13Qhat H) =ᶠ[𝓝 s] section13Qhat H := by
    filter_upwards [eventually_gt_nhds (by linarith : 2 < s)] with z hz
    exact clampTwo_eq hz.le
  have hd := (section13Qhat_dde hH.toSection13HatContract hs).congr_of_eventuallyEq hev
  apply hd.congr_deriv
  rw [clampTwo_eq (by linarith : 2 ≤ s), clampTwo_eq (by linarith : 2 ≤ s - 1)]

set_option maxHeartbeats 800000 in

theorem section13_signedPQData {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SignedPQData (clampTwo (section13Phat H)) (clampTwo (section13Qhat H)) := by
  let P := clampTwo (section13Phat H)
  let Q := clampTwo (section13Qhat H)
  have hPc : Continuous P := clampTwo_continuous
    ((hH.continuous .plus).sub (hH.continuous .minus))
  have hQc : Continuous Q := clampTwo_continuous (section13Qhat_continuousOn hH.toSection13HatContract)
  refine ⟨hPc, hQc, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _
    change 0 < section13Qhat H (max s 2)
    exact section13Qhat_pos hH.toSection13HatContract
      (lt_of_lt_of_le (show (0 : ℝ) < 2 by norm_num) (le_max_right s 2))
  · intro s hs
    exact clampTwo_hasDerivAt_P hH hs
  · intro s hs
    exact clampTwo_hasDerivAt_Q hH hs
  · intro s hs
    have hz : ∀ u, 3 < u →
        section10SignedPairing (-1) P adjointMinus u = 0 := by
      intro u hu
      rw [pairing_clampTwo hu.le]
      change section10SignedPairing (-1) (section13Phat H) section13AdjointMinus u = 0
      exact section13Phat_pairing_zero hH hu
    have hzero : section10SignedPairing (-1) P adjointMinus 3 = 0 :=
      continuous_zero_at_three (signedPairing_continuous hPc continuous_const) hz
    have hall : section10SignedPairing (-1) P adjointMinus s = 0 := by
      rcases hs.eq_or_lt with rfl | hslt
      · exact hzero
      · exact hz s hslt
    simpa [section10SignedPairing] using hall
  · intro s hs
    have hqcont : Continuous adjointPlus :=
      (continuous_id.pow 2).sub (continuous_const.mul continuous_id) |>.add continuous_const
    have hz : ∀ u, 3 < u → section10SignedPairing 1 Q adjointPlus u = 0 := by
      intro u hu
      rw [pairing_clampTwo hu.le]
      change section10SignedPairing 1 (section13Qhat H) section13AdjointPlus u = 0
      exact section13Qhat_pairing_zero hH hu
    have hzero : section10SignedPairing 1 Q adjointPlus 3 = 0 :=
      continuous_zero_at_three (signedPairing_continuous hQc hqcont) hz
    have hall : section10SignedPairing 1 Q adjointPlus s = 0 := by
      rcases hs.eq_or_lt with rfl | hslt
      · exact hzero
      · exact hz s hslt
    simpa [section10SignedPairing] using hall

set_option maxHeartbeats 800000 in

theorem section13_global_uniform_eta {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s, 3 ≤ s →
      |section13Phat H s| ≤ η * section13Qhat H s := by
  let Tp := clampTwo (H.T .plus)
  let Tm := clampTwo (H.T .minus)
  let P := clampTwo (section13Phat H)
  let Q := clampTwo (section13Qhat H)
  have hP : P = fun s => Tp s - Tm s := by
    funext s
    simp [P, Tp, Tm, clampTwo, section13Phat]
  have hQ : Q = fun s => Tp s + Tm s := by
    funext s
    simp [Q, Tp, Tm, clampTwo, section13Qhat]
  obtain ⟨η, hη, hη1, hbound⟩ :=
    lemma10_17_global_uniform_eta (section13_signedPQData hH) hP hQ
      (fun s _ => hH.positive .plus (max s 2) (by
        exact lt_of_lt_of_le (show (0 : ℝ) < 2 by norm_num) (le_max_right s 2)))
      (fun s _ => hH.positive .minus (max s 2) (by
        exact lt_of_lt_of_le (show (0 : ℝ) < 2 by norm_num) (le_max_right s 2)))
  refine ⟨η, hη, hη1, ?_⟩
  intro s hs
  simpa [P, Q, clampTwo_eq (by linarith : 2 ≤ s)] using hbound s hs

set_option maxHeartbeats 800000 in

structure Section13HatSection10BridgeAtThree (H : Section13HatLayers) (sign : ErrorSign) where
  Qhat : ℝ → ℝ
  dde : Section10DDEApparatus Qhat 3
  K : ℝ
  one_le_K : 1 ≤ K
  hat_le : ∀ s, 3 ≤ s → H.T sign s ≤ K * Qhat s
  Q_le : ∀ s, 3 ≤ s → Qhat s ≤ K * H.T sign s

set_option maxHeartbeats 800000 in

noncomputable def section13_bridgeAtThree {H : Section13HatLayers}
    (hH : Section13HatSourceContract H) (sign : ErrorSign) :
    Section13HatSection10BridgeAtThree H sign := by
  let hex := section13_global_uniform_eta hH
  let η := Classical.choose hex
  have hspec := Classical.choose_spec hex
  have hη : 0 < η := hspec.1
  have hη1 : η < 1 := hspec.2.1
  have hbound : ∀ s, 3 ≤ s →
      |section13Phat H s| ≤ η * section13Qhat H s := hspec.2.2
  let K : ℝ := 2 / (1 - η)
  have hden : 0 < 1 - η := by linarith
  have hK1 : 1 ≤ K := by dsimp [K]; apply (le_div_iff₀ hden).2; linarith
  have hcmp := fun s (hs : 3 ≤ s) => section13_comparison_of_P_abs_le hη.le hη1 (hbound s hs)
  refine ⟨section13Qhat H, ?_, K, hK1, ?_, ?_⟩
  · refine ⟨section13AdjointPlus, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (section13Qhat_continuousOn hH.toSection13HatContract).mono
        (by intro s hs; norm_num at hs ⊢; linarith)
    · intro s hs; exact section13Qhat_pos hH.toSection13HatContract (by linarith)
    · intro s hs; dsimp [section13AdjointPlus]; nlinarith [sq_nonneg (s - 1)]
    · intro s hs; exact section13Qhat_dde hH.toSection13HatContract hs
    · intro s _; exact section13AdjointPlus_dde s
    · intro s hs
      simpa [section10Pairing, section10SignedPairing] using section13Qhat_pairing_zero hH hs
  · intro s hs
    have hc := hcmp s hs
    have hupperK : (1 + η) / 2 ≤ 2 / (1 - η) := by
      apply (le_div_iff₀ hden).2
      nlinarith [sq_nonneg η]
    cases sign with
    | plus =>
        have hQ := section13Qhat_pos hH.toSection13HatContract (by linarith : 0 < s)
        have hu := hc.2.1
        dsimp [K]
        apply hu.trans
        apply mul_le_mul_of_nonneg_right _ hQ.le
        exact hupperK
    | minus =>
        have hQ := section13Qhat_pos hH.toSection13HatContract (by linarith : 0 < s)
        have hu := hc.2.2.2
        dsimp [K]
        apply hu.trans
        apply mul_le_mul_of_nonneg_right _ hQ.le
        exact hupperK
  · intro s hs
    have hc := hcmp s hs
    cases sign with
    | plus =>
        have hl := hc.1
        dsimp [K]
        have := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 / (1 - η))
        field_simp [ne_of_gt hden] at this ⊢
        nlinarith
    | minus =>
        have hl := hc.2.2.1
        dsimp [K]
        have := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 / (1 - η))
        field_simp [ne_of_gt hden] at this ⊢
        nlinarith

end BridgeAssembly

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSourceClaim146AssemblyNext

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace SourceClaim146AssemblyNext

open BridgeAssembly

set_option maxHeartbeats 800000 in

def SourceCutoffLogDomination
    (K A d M : ℝ) : Prop :=
  0 < d ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧ ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * K ^ 2 * A *
          max 1 (Real.log (1 + t ^ d / Real.log D)) ≤
        Real.log (Real.exp 1 * t)

set_option maxHeartbeats 800000 in

def Proposition131MovingDelayedCurrentRatioOnSource
    (H : Section13HatLayers) (sign : ErrorSign) (d M : ℝ) : Prop :=
  0 < d ∧ 1 < M ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧
    ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
          weightedHat H sign t ≤ t * H.T sign.opposite (t - 1)

end SourceClaim146AssemblyNext

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection10CutoffCorrectedRatio

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly

namespace CutoffCorrectedRatio

set_option maxHeartbeats 800000 in

abbrev CutoffMajorant := Section10Lemma1028FirstCrossing.Section10CommonMajorant

set_option maxHeartbeats 800000 in

private lemma wu304_log_e_mul_pos {s : ℝ} (hs : 3 ≤ s) :
    0 < Real.log (Real.exp 1 * s) := by
  have hs1 : 1 ≤ s := by linarith
  have hsne : s ≠ 0 := by linarith
  rw [Real.log_mul (Real.exp_ne_zero 1) hsne, Real.log_exp]
  linarith [Real.log_nonneg hs1]

set_option maxHeartbeats 800000 in

theorem section10_unitShift_after_cutoff
    {R : ℝ → ℝ} (hDDE : Section10DDEApparatus R 3)
    (Q : CutoffMajorant R) {s : ℝ} (hs : Q.cutoff ≤ s) :
    R s ≤ Q.A / (s * Real.log (Real.exp 1 * s)) * R (s - 1) := by
  have hs4 : 4 ≤ s := Q.four_le_cutoff.trans hs
  have hs0 : 0 < s := by linarith
  have hR : 0 < R s := hDDE.positive s (by linarith)
  have hA : 0 < Q.A := zero_lt_one.trans_le Q.one_le_A
  have hlog : 0 < Real.log (Real.exp 1 * s) := wu304_log_e_mul_pos (by linarith)
  have hden : 0 < s * Real.log (Real.exp 1 * s) := mul_pos hs0 hlog
  have hmaj := Q.majorizes_log s hs
  have henv := Q.envelope_slope_nonpos s hs
  have hscaled :
      s * ((1 / Q.A) * Real.log (Real.exp 1 * s)) * R s ≤ R (s - 1) := by
    have hm := mul_le_mul_of_nonneg_left hmaj hs0.le
    have hm' := mul_le_mul_of_nonneg_right hm hR.le
    nlinarith
  have hraw : s * Real.log (Real.exp 1 * s) * R s ≤ Q.A * R (s - 1) := by
    calc
      s * Real.log (Real.exp 1 * s) * R s =
          Q.A * (s * ((1 / Q.A) * Real.log (Real.exp 1 * s)) * R s) := by
            field_simp [ne_of_gt hA]
      _ ≤ Q.A * R (s - 1) := mul_le_mul_of_nonneg_left hscaled hA.le
  calc
    R s ≤ (Q.A * R (s - 1)) / (s * Real.log (Real.exp 1 * s)) := by
      apply (le_div_iff₀ hden).2
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hraw
    _ = Q.A / (s * Real.log (Real.exp 1 * s)) * R (s - 1) := by ring

set_option maxHeartbeats 800000 in

theorem section13Hat_unitShift_after_cutoff
    {H : Section13HatLayers} (sign : ErrorSign)
    (B : Section13HatSection10BridgeAtThree H sign)
    (Q : CutoffMajorant B.Qhat) {s : ℝ} (hs : Q.cutoff ≤ s) :
    H.T sign s ≤
      (B.K ^ 2 * Q.A) / (s * Real.log (Real.exp 1 * s)) * H.T sign (s - 1) := by
  have hs4 : 4 ≤ s := Q.four_le_cutoff.trans hs
  have hs3 : 3 ≤ s := by linarith
  have hsm3 : 3 ≤ s - 1 := by linarith
  have hq := section10_unitShift_after_cutoff B.dde Q hs
  have hK0 : 0 ≤ B.K := zero_le_one.trans B.one_le_K
  have hcoef0 : 0 ≤ Q.A / (s * Real.log (Real.exp 1 * s)) :=
    div_nonneg (zero_le_one.trans Q.one_le_A)
      (mul_nonneg (by linarith) (wu304_log_e_mul_pos hs3).le)
  calc
    H.T sign s ≤ B.K * B.Qhat s := B.hat_le s hs3
    _ ≤ B.K * (Q.A / (s * Real.log (Real.exp 1 * s)) * B.Qhat (s - 1)) :=
      mul_le_mul_of_nonneg_left hq hK0
    _ ≤ B.K * (Q.A / (s * Real.log (Real.exp 1 * s)) *
        (B.K * H.T sign (s - 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (B.Q_le (s - 1) hsm3) hcoef0) hK0
    _ = (B.K ^ 2 * Q.A) / (s * Real.log (Real.exp 1 * s)) *
        H.T sign (s - 1) := by ring

set_option maxHeartbeats 800000 in

theorem section13Hat_twoStep_after_cutoff
    {H : Section13HatLayers} (sign : ErrorSign)
    (B : Section13HatSection10BridgeAtThree H sign)
    (Q : CutoffMajorant B.Qhat) {M : ℝ} (hM : Q.cutoff ≤ M + 1) :
    H.T sign (M + 2) ≤
      (B.K ^ 2 * Q.A) ^ 2 /
        (((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) * H.T sign M := by
  have hM4 : 4 ≤ M + 1 := Q.four_le_cutoff.trans hM
  have h1 := section13Hat_unitShift_after_cutoff sign B Q hM
  have h2 := section13Hat_unitShift_after_cutoff sign B Q
    (hM.trans (by linarith : M + 1 ≤ M + 2))
  have hd1 : 0 < (M + 1) * Real.log (Real.exp 1 * (M + 1)) :=
    mul_pos (by linarith) (wu304_log_e_mul_pos (by linarith))
  have hd2 : 0 < (M + 2) * Real.log (Real.exp 1 * (M + 2)) :=
    mul_pos (by linarith) (wu304_log_e_mul_pos (by linarith))
  have hc2 : 0 ≤ (B.K ^ 2 * Q.A) /
      ((M + 2) * Real.log (Real.exp 1 * (M + 2))) := by
    exact div_nonneg
      (mul_nonneg (sq_nonneg _) (zero_le_one.trans Q.one_le_A)) hd2.le
  have hchain : H.T sign (M + 2) ≤
      ((B.K ^ 2 * Q.A) / ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) *
        (((B.K ^ 2 * Q.A) / ((M + 1) * Real.log (Real.exp 1 * (M + 1)))) *
          H.T sign M) := by
    calc
      H.T sign (M + 2) ≤
          ((B.K ^ 2 * Q.A) / ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) *
            H.T sign (M + 1) := by
        convert h2 using 1
        ring_nf
      _ ≤ ((B.K ^ 2 * Q.A) / ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) *
          (((B.K ^ 2 * Q.A) / ((M + 1) * Real.log (Real.exp 1 * (M + 1)))) *
            H.T sign M) := by
        apply mul_le_mul_of_nonneg_left _ hc2
        simpa only [add_sub_cancel_right] using h1
  calc
    H.T sign (M + 2) ≤ _ := hchain
    _ = (B.K ^ 2 * Q.A) ^ 2 /
        (((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) * H.T sign M := by
      field_simp [ne_of_gt hd1, ne_of_gt hd2]

set_option maxHeartbeats 800000 in

private noncomputable def wu304_compactRatio
    (H : Section13HatLayers) (sign : ErrorSign) (M : ℝ) : ℝ :=
  weightedHat H sign (M + 2) *
      (M * Real.log (Real.exp 1 * M)) ^ 2 / weightedHat H sign M

set_option maxHeartbeats 800000 in

private lemma wu304_compactRatio_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ContinuousOn (wu304_compactRatio H sign) (Icc 3 S) := by
  have hT : ContinuousOn (H.T sign) (Ioi 0) := hH.continuous sign
  intro x hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx20 : 0 < x + 2 := by linarith [hx.1]
  have hTx : ContinuousAt (H.T sign) x :=
    hT.continuousAt (Ioi_mem_nhds hx0)
  have hTx2 : ContinuousAt (H.T sign) (x + 2) :=
    hT.continuousAt (Ioi_mem_nhds hx20)
  have hshift : ContinuousAt (fun y : ℝ => H.T sign (y + 2)) x :=
    hTx2.comp_of_eq (continuousAt_id.add continuousAt_const) rfl
  have harg : ContinuousAt (fun y : ℝ => Real.exp 1 * y) x :=
    continuousAt_const.mul continuousAt_id
  have hlog : ContinuousAt (fun y : ℝ => Real.log (Real.exp 1 * y)) x :=
    harg.log (mul_ne_zero (Real.exp_ne_zero 1) (ne_of_gt hx0))
  have hw0 : ContinuousAt (weightedHat H sign) x := by
    change ContinuousAt (fun y : ℝ => y ^ 2 * H.T sign y) x
    exact (continuousAt_id.pow 2).mul hTx
  have hw2 : ContinuousAt (fun y : ℝ => weightedHat H sign (y + 2)) x := by
    change ContinuousAt (fun y : ℝ => (y + 2) ^ 2 * H.T sign (y + 2)) x
    exact ((continuousAt_id.add continuousAt_const).pow 2).mul hshift
  have hden : weightedHat H sign x ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hx0))
      (ne_of_gt (hH.positive sign x hx0))
  exact ((hw2.mul ((continuousAt_id.mul hlog).pow 2)).div hw0 hden).continuousWithinAt

set_option maxHeartbeats 800000 in

private theorem wu304_compactRatio_bound
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ∃ B : ℝ, ∀ M, M ∈ Icc (3 : ℝ) S → wu304_compactRatio H sign M ≤ B := by
  have hb := isCompact_Icc.bddAbove_image (wu304_compactRatio_continuousOn hH sign S)
  rw [bddAbove_def] at hb
  obtain ⟨B, hB⟩ := hb
  refine ⟨B, ?_⟩
  intro M hM
  exact hB _ ⟨M, hM, rfl⟩

set_option maxHeartbeats 800000 in

theorem section13HatAsymptoticContract_of_atThree_cutoff
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (bridge : ∀ sign, Section13HatSection10BridgeAtThree H sign)
    (majorant : ∀ sign, CutoffMajorant (bridge sign).Qhat) :
    Section13HatAsymptoticContract H := by
  let bp := bridge ErrorSign.plus
  let bm := bridge ErrorSign.minus
  let qp := majorant ErrorSign.plus
  let qm := majorant ErrorSign.minus
  let S : ℝ := max qp.cutoff qm.cutoff
  have hS4 : 4 ≤ S := qp.four_le_cutoff.trans (le_max_left _ _)
  obtain ⟨Bp, hBp⟩ := wu304_compactRatio_bound hH ErrorSign.plus S
  obtain ⟨Bm, hBm⟩ := wu304_compactRatio_bound hH ErrorSign.minus S
  let Ap : ℝ := bp.K ^ 2 * qp.A
  let Am : ℝ := bm.K ^ 2 * qm.A
  let A : ℝ := max Ap Am
  let Ctail : ℝ := 3 * A ^ 2
  let Ccompact : ℝ := max 1 (max Bp Bm)
  let C : ℝ := max Ctail Ccompact
  have hAp1 : 1 ≤ Ap := by dsimp [Ap]; nlinarith [bp.one_le_K, qp.one_le_A]
  have hA1 : 1 ≤ A := hAp1.trans (le_max_left _ _)
  have hCtail0 : 0 < Ctail := by dsimp [Ctail]; positivity
  have hCpos : 0 < C := hCtail0.trans_le (le_max_left _ _)
  refine ⟨C, hCpos.le, ?_⟩
  intro sign M hM
  have hM0 : 0 < M := by linarith
  have hL : 0 < Real.log (Real.exp 1 * M) := wu304_log_e_mul_pos (by linarith)
  have hd0 : 0 < M * Real.log (Real.exp 1 * M) := mul_pos hM0 hL
  have hTM0 : 0 < H.T sign M := hH.positive sign M hM0
  have hW0 : 0 < weightedHat H sign M :=
    mul_pos (sq_pos_of_pos hM0) hTM0
  by_cases htail : S ≤ M + 1
  · let B := bridge sign
    let Q := majorant sign
    let E : ℝ := B.K ^ 2 * Q.A
    have hQS : Q.cutoff ≤ S := by
      cases sign with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    have hcut1 : Q.cutoff ≤ M + 1 := hQS.trans htail
    have hEA : E ≤ A := by
      cases sign with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    have hE0 : 0 ≤ E := mul_nonneg (sq_nonneg _) (zero_le_one.trans Q.one_le_A)
    have htwo := section13Hat_twoStep_after_cutoff sign B Q hcut1
    have hlog1 : Real.log (Real.exp 1 * M) ≤ Real.log (Real.exp 1 * (M + 1)) :=
      Real.log_le_log (by positivity) (by gcongr; linarith)
    have hlog2 : Real.log (Real.exp 1 * M) ≤ Real.log (Real.exp 1 * (M + 2)) :=
      Real.log_le_log (by positivity) (by gcongr; linarith)
    have hd1 : M * Real.log (Real.exp 1 * M) ≤
        (M + 1) * Real.log (Real.exp 1 * (M + 1)) :=
      mul_le_mul (by linarith) hlog1 hL.le (by linarith)
    have hd2 : M * Real.log (Real.exp 1 * M) ≤
        (M + 2) * Real.log (Real.exp 1 * (M + 2)) :=
      mul_le_mul (by linarith) hlog2 hL.le (by linarith)
    have hden : (M * Real.log (Real.exp 1 * M)) ^ 2 ≤
        ((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2))) := by
      simpa only [pow_two] using
        mul_le_mul hd1 hd2 hd0.le (hd0.le.trans hd1)
    have hsq : E ^ 2 ≤ A ^ 2 := by
      simpa only [pow_two] using mul_le_mul hEA hEA hE0 (hE0.trans hEA)
    have hcoeff : E ^ 2 /
        (((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) ≤
        (A / (M * Real.log (Real.exp 1 * M))) ^ 2 := by
      calc
        _ ≤ E ^ 2 / (M * Real.log (Real.exp 1 * M)) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg E) (sq_pos_of_pos hd0) hden
        _ ≤ A ^ 2 / (M * Real.log (Real.exp 1 * M)) ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
        _ = _ := (div_pow _ _ 2).symm
    have hchain : H.T sign (M + 2) ≤
        (A / (M * Real.log (Real.exp 1 * M))) ^ 2 * H.T sign M :=
      htwo.trans (mul_le_mul_of_nonneg_right hcoeff hTM0.le)
    have hratio : (M + 2) ^ 2 ≤ 3 * M ^ 2 := by nlinarith
    have hweighted := mul_le_mul_of_nonneg_left hchain (sq_nonneg (M + 2))
    have htailfinal : weightedHat H sign (M + 2) ≤
        (Ctail / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M := by
      calc
        weightedHat H sign (M + 2) ≤ (M + 2) ^ 2 *
            ((A / (M * Real.log (Real.exp 1 * M))) ^ 2 * H.T sign M) := by
          simpa only [weightedHat] using hweighted
        _ ≤ (3 * M ^ 2) * ((A / (M * Real.log (Real.exp 1 * M))) ^ 2 * H.T sign M) :=
          mul_le_mul_of_nonneg_right hratio (mul_nonneg (sq_nonneg _) hTM0.le)
        _ = (Ctail / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M := by
          dsimp [Ctail, weightedHat]
          field_simp [ne_of_gt hM0, ne_of_gt hL]
    exact htailfinal.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hW0.le)
  · have hMS : M ≤ S := by linarith
    have hlocal : wu304_compactRatio H sign M ≤ Ccompact := by
      cases sign with
      | plus => exact (hBp M ⟨by linarith, hMS⟩).trans ((le_max_left Bp Bm).trans (le_max_right 1 _))
      | minus => exact (hBm M ⟨by linarith, hMS⟩).trans ((le_max_right Bp Bm).trans (le_max_right 1 _))
    have hlocalC : wu304_compactRatio H sign M ≤ C := hlocal.trans (le_max_right _ _)
    change weightedHat H sign (M + 2) ≤
      (C / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M
    dsimp [wu304_compactRatio] at hlocalC
    have hmul : weightedHat H sign (M + 2) *
        (M * Real.log (Real.exp 1 * M)) ^ 2 ≤ C * weightedHat H sign M :=
      (div_le_iff₀ hW0).1 hlocalC
    calc
      weightedHat H sign (M + 2) =
          (weightedHat H sign (M + 2) * (M * Real.log (Real.exp 1 * M)) ^ 2) /
            (M * Real.log (Real.exp 1 * M)) ^ 2 := by
              apply (eq_div_iff (ne_of_gt (sq_pos_of_pos hd0))).2
              ring
      _ ≤ (C * weightedHat H sign M) / (M * Real.log (Real.exp 1 * M)) ^ 2 :=
        (div_le_div_iff_of_pos_right (sq_pos_of_pos hd0)).2 hmul
      _ = (C / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M := by ring

end CutoffCorrectedRatio

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingCertificateOnSource

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.SourceClaim146AssemblyNext

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

def MovingDDEAsymptoticCertificateOnSource
    (H : Section13HatLayers) (sign : ErrorSign) (d M : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧
    (∀ t, M ≤ t → t ≤ (Real.log D) ^ (1 / d) →
      t ≤ sourceSigma D d →
      weightedHat H sign t * perturbationSlope D d 0 t ≤
        t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D))) ∧
    (∀ t, (Real.log D) ^ (1 / d) < t → t ≤ sourceSigma D d →
      weightedHat H sign t * perturbationSlope D d 0 t ≤
        t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)))

set_option maxHeartbeats 800000 in

private lemma wu307_slope_le_log
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d) (ht : 0 < t) :
    perturbationSlope D d 0 t ≤
      (d + 1) * Real.log (1 + t ^ d / Real.log D) := by
  let z : ℝ := t ^ d / Real.log D
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
  have hb : 0 < 1 + z := by linarith
  have hzlog : z / (1 + z) ≤ Real.log (1 + z) := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at hi
    have heq : z / (1 + z) = 1 - (1 + z)⁻¹ := by
      field_simp [hb.ne']
      ring
    rw [heq]
    linarith
  have htpow : t * t ^ (d - 1) = t ^ d := by
    calc
      t * t ^ (d - 1) = t ^ (1 : ℝ) * t ^ (d - 1) := by rw [Real.rpow_one]
      _ = t ^ ((1 : ℝ) + (d - 1)) := (Real.rpow_add ht _ _).symm
      _ = t ^ d := by ring_nf
  have hterm : t * (d * t ^ (d - 1) / Real.log D) /
        (1 + t ^ d / Real.log D) = d * (z / (1 + z)) := by
    dsimp [z]
    rw [show t * (d * t ^ (d - 1) / Real.log D) =
      d * (t * t ^ (d - 1)) / Real.log D by ring, htpow]
    ring
  rw [perturbationSlope]
  simp only [add_zero]
  rw [hterm]
  calc
    Real.log (1 + z) + d * (z / (1 + z)) ≤
        Real.log (1 + z) + d * Real.log (1 + z) := by gcongr
    _ = (d + 1) * Real.log (1 + z) := by ring

set_option maxHeartbeats 800000 in

private lemma wu307_below_cutoff_z_le_one
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d) (ht : 0 < t)
    (hcut : t ≤ (Real.log D) ^ (1 / d)) :
    t ^ d / Real.log D ≤ 1 := by
  have hp := Real.rpow_le_rpow ht.le hcut hd.le
  have hc : ((Real.log D) ^ (1 / d)) ^ d = Real.log D := by
    rw [← Real.rpow_mul hlog.le]
    have : (1 / d) * d = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [hc] at hp
  exact (div_le_one hlog).2 hp

set_option maxHeartbeats 800000 in

private lemma wu307_above_cutoff_one_lt_z
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (hcut : (Real.log D) ^ (1 / d) < t) :
    1 < t ^ d / Real.log D := by
  have hp := Real.rpow_lt_rpow (Real.rpow_nonneg hlog.le _) hcut hd
  have hc : ((Real.log D) ^ (1 / d)) ^ d = Real.log D := by
    rw [← Real.rpow_mul hlog.le]
    have : (1 / d) * d = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [hc] at hp
  exact (one_lt_div hlog).2 hp

set_option maxHeartbeats 800000 in

theorem movingDDEAsymptoticCertificateOnSource_of_proposition131_ratioOnSource
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {d M : ℝ}
    (hratio : Proposition131MovingDelayedCurrentRatioOnSource H sign d M) :
    MovingDDEAsymptoticCertificateOnSource H sign d M := by
  rcases hratio with ⟨hd, hM, D₀, hD₀, hratio⟩
  let Dm : ℝ := Real.exp (M ^ d)
  have hDm : 1 < Dm := by
    dsimp [Dm]
    exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos (by linarith) _)
  let D₁ : ℝ := max D₀ Dm
  refine ⟨D₁, hD₀.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hD₀D : D₀ ≤ D := (le_max_left D₀ Dm).trans hD
  have hDmD : Dm ≤ D := (le_max_right D₀ Dm).trans hD
  have hD1 : 1 < D := hD₀.trans_le hD₀D
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hMdlog : M ^ d ≤ Real.log D := by
    have hm : Real.log (Real.exp (M ^ d)) ≤ Real.log D :=
      Real.strictMonoOn_log.monotoneOn (Real.exp_pos (M ^ d))
      (zero_lt_one.trans hD1) hDmD
    simpa only [Real.log_exp] using hm
  have hMcut : M ≤ (Real.log D) ^ (1 / d) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith : 0 ≤ M) d)
      hMdlog (by positivity : 0 ≤ 1 / d)
    have hc : (M ^ d) ^ (1 / d) = M := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ M)]
      have : d * (1 / d) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [hc] at hp
  rcases hratio D hD₀D with ⟨hMσ, hratioD⟩
  refine ⟨hMσ, ?_, ?_⟩
  · intro t hMt hcut htσ
    have ht : 0 < t := by linarith
    let z : ℝ := t ^ d / Real.log D
    let W : ℝ := weightedHat H sign t
    let A : ℝ := t * H.T sign.opposite (t - 1)
    have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
    have hz1 : z ≤ 1 := wu307_below_cutoff_z_le_one hlog hd ht hcut
    have hb : 0 < 1 + z := by linarith
    have hW0 : 0 ≤ W := by
      dsimp [W, weightedHat]
      exact mul_nonneg (sq_nonneg t) (hH.positive sign t ht).le
    have hratioRaw := hratioD t hMt htσ
    have hratioOne : 2 * ((d + 1) * W) ≤ A := by
      dsimp [z, W, A] at hratioRaw ⊢
      calc
        2 * ((d + 1) * weightedHat H sign t) =
            2 * (d + 1) * 1 * weightedHat H sign t := by ring
        _ ≤ 2 * (d + 1) * max 1
            (Real.log (1 + t ^ d / Real.log D)) * weightedHat H sign t := by
              gcongr
              exact le_max_left _ _
        _ ≤ t * H.T sign.opposite (t - 1) := hratioRaw
    have hden : (d + 1) * W * (1 + z) ≤ A := by
      have hx0 : 0 ≤ (d + 1) * W := mul_nonneg (by linarith) hW0
      nlinarith
    have hs := wu307_slope_le_log hlog hd.le ht
    have hlogz : Real.log (1 + z) ≤ z := by
      linarith [Real.log_le_sub_one_of_pos hb]
    have hsW : W * perturbationSlope D d 0 t ≤ (d + 1) * W * z := by
      calc
        W * perturbationSlope D d 0 t ≤
            W * ((d + 1) * Real.log (1 + z)) := by
              apply mul_le_mul_of_nonneg_left _ hW0
              simpa [z] using hs
        _ ≤ W * ((d + 1) * z) := by gcongr
        _ = (d + 1) * W * z := by ring
    calc
      weightedHat H sign t * perturbationSlope D d 0 t ≤
          (d + 1) * weightedHat H sign t * (t ^ d / Real.log D) := hsW
      _ ≤ t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
            change (d + 1) * W * z ≤ A * (z / (1 + z))
            rw [show A * (z / (1 + z)) = (A * z) / (1 + z) by ring]
            apply (le_div_iff₀ hb).2
            have hm := mul_le_mul_of_nonneg_right hden hz0
            nlinarith
  · intro t hcut htσ
    have ht : 0 < t := (Real.rpow_pos_of_pos hlog _).trans hcut
    have hMt : M ≤ t := hMcut.trans hcut.le
    let z : ℝ := t ^ d / Real.log D
    let W : ℝ := weightedHat H sign t
    let A : ℝ := t * H.T sign.opposite (t - 1)
    have hz1 : 1 < z := by dsimp [z]; exact wu307_above_cutoff_one_lt_z hlog hd hcut
    have hb : 0 < 1 + z := by linarith
    have hW0 : 0 ≤ W := by
      dsimp [W, weightedHat]
      exact mul_nonneg (sq_nonneg t) (hH.positive sign t ht).le
    have hA0 : 0 ≤ A := by
      dsimp [A]
      exact (mul_pos ht (hH.positive sign.opposite (t - 1) (by linarith))).le
    have hratioRaw := hratioD t hMt htσ
    have hratioLog : 2 * ((d + 1) * Real.log (1 + z) * W) ≤ A := by
      dsimp [z, W, A] at hratioRaw ⊢
      calc
        2 * ((d + 1) * Real.log (1 + t ^ d / Real.log D) * weightedHat H sign t) =
            2 * (d + 1) * Real.log (1 + t ^ d / Real.log D) * weightedHat H sign t := by ring
        _ ≤ 2 * (d + 1) * max 1
            (Real.log (1 + t ^ d / Real.log D)) * weightedHat H sign t := by
              gcongr
              exact le_max_right _ _
        _ ≤ t * H.T sign.opposite (t - 1) := hratioRaw
    have hhalf : (1 / 2 : ℝ) ≤ z / (1 + z) := by
      apply (le_div_iff₀ hb).2
      linarith
    have hs := wu307_slope_le_log hlog hd.le ht
    have hsW : W * perturbationSlope D d 0 t ≤
        (d + 1) * Real.log (1 + z) * W := by
      calc
        W * perturbationSlope D d 0 t ≤
            W * ((d + 1) * Real.log (1 + z)) := by
              apply mul_le_mul_of_nonneg_left _ hW0
              simpa [z] using hs
        _ = (d + 1) * Real.log (1 + z) * W := by ring
    dsimp [z, W, A] at hsW hratioLog hhalf ⊢
    calc
      weightedHat H sign t * perturbationSlope D d 0 t ≤
          (d + 1) * Real.log (1 + t ^ d / Real.log D) * weightedHat H sign t := hsW
      _ ≤ (1 / 2) * (t * H.T sign.opposite (t - 1)) := by linarith
      _ ≤ t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
            nlinarith

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCutoffClaim146iiiSanitized

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly CutoffCorrectedRatio SourceClaim146AssemblyNext

set_option maxHeartbeats 1200000 in

theorem exists_sourceSigma_fixed_lower_threshold
    (d L : ℝ) (hd : 0 ≤ d) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → L ≤ sourceSigma D d := by
  let X : ℝ := max 1 L
  have hX1 : 1 ≤ X := le_max_left _ _
  have hLX : L ≤ X := le_max_right _ _
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  let D₀ : ℝ := Real.exp (Real.exp X)
  have hD₀ : 1 < D₀ := Real.one_lt_exp_iff.mpr (Real.exp_pos X)
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos (Real.exp X)).trans_le hD
  have hlogD : Real.exp X ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hlogD1 : 1 ≤ Real.log D := (Real.one_le_exp hXpos.le).trans hlogD
  have hpow1 : 1 ≤ (Real.log D) ^ (1 / d) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hlogD1
        (by positivity : 0 ≤ 1 / d)
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner : Real.exp X ≤ Real.log (27 * D) := by
    rw [hlog27D]
    have hlog27 : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
    linarith
  have hll : X ≤ Real.log (Real.log (27 * D)) := by
    rw [← Real.log_exp X]
    exact Real.log_le_log (Real.exp_pos X) hinner
  unfold sourceSigma
  have hll0 : 0 ≤ Real.log (Real.log (27 * D)) := hXpos.le.trans hll
  calc
    L ≤ X := hLX
    _ ≤ Real.log (Real.log (27 * D)) := hll
    _ ≤ (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hpow1) hll0]

set_option maxHeartbeats 1200000 in

theorem fixedCompactPerturbationContract
    {d M : ℝ} (hd : 0 ≤ d) (hM : 4 ≤ M) :
    FixedCompactPerturbationContract d M := by
  have _ := hd
  have _ := hM
  have hev : ∀ᶠ D : ℝ in atTop, perturbation D d 0 (M + 2) < 2 :=
    (tendsto_order.1 (tendsto_fixed_perturbation d (M + 2))).2 2 (by norm_num)
  obtain ⟨D₁, hD₁⟩ := (eventually_atTop.1 hev)
  let D₀ : ℝ := max 2 D₁
  refine ⟨D₀, by dsimp [D₀]; linarith [le_max_left (2 : ℝ) D₁], ?_⟩
  intro D hD sign s hs hsM
  have hD₁D : D₁ ≤ D := (le_max_right (2 : ℝ) D₁).trans hD
  have hD1 : 1 < D := by dsimp [D₀] at hD; linarith [le_max_left (2 : ℝ) D₁]
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hspos : 0 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs ⊢ <;> linarith
  have hPs : 1 ≤ perturbation D d 0 s := by
    rw [perturbation]
    have hu : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hspos.le _) hlog.le
    apply Real.one_le_rpow
    · simpa using (show (1 : ℝ) ≤ 1 + s ^ d / Real.log D by linarith)
    · exact hspos.le
  calc
    perturbation D d 0 (M + 2) ≤ 2 := (hD₁ D hD₁D).le
    _ ≤ 2 * perturbation D d 0 s := by nlinarith

set_option maxHeartbeats 1200000 in

private lemma wu308_fixed_gap_rpow_margin
    {gap M : ℝ} (hgap0 : 0 < gap) (hgap1 : gap < 1) (hM : 4 ≤ M) :
    (1 - 1 / (M + 2)) ^ (gap / 2) < 1 - gap / (4 * M) := by
  let x : ℝ := 1 - 1 / (M + 2)
  let p : ℝ := gap / 2
  have hMpos : 0 < M := by linarith
  have hMp2 : 0 < M + 2 := by linarith
  have hx0 : 0 < x := by
    dsimp [x]
    exact sub_pos.mpr ((div_lt_one hMp2).mpr (by linarith))
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    hp0 (sub_nonneg.mpr hp1) hx0.le (by norm_num : (0 : ℝ) ≤ 1)
    (show p + (1 - p) = 1 by ring)
  have hlinear : x ^ p ≤ 1 - gap / (2 * (M + 2)) := by
    simp only [Real.one_rpow, mul_one] at hamgm
    dsimp [x, p] at hamgm ⊢
    convert hamgm using 1; field_simp [ne_of_gt hMp2]; ring
  have hstrict : 1 - gap / (2 * (M + 2)) < 1 - gap / (4 * M) := by
    rw [sub_lt_sub_iff_left]
    rw [div_lt_div_iff₀ (mul_pos (by norm_num) hMpos) (mul_pos (by norm_num) hMp2)]
    nlinarith
  simpa [x, p] using hlinear.trans_lt hstrict

set_option maxHeartbeats 1200000 in

theorem lemma133WeightedHeadContract_corrected
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {d Δ M : ℝ} (hd : 0 ≤ d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hM : 4 ≤ M) :
    Lemma133WeightedHeadContract H d Δ (1 - Δ) M := by
  let gap : ℝ := 1 - Δ
  let θ : ℝ := gap / 2
  let a : ℝ := (1 - 1 / (M + 2)) ^ θ
  let R : ℝ := 1 - gap / (4 * M)
  have hgap0 : 0 < gap := by dsimp [gap]; linarith
  have hgap1 : gap < 1 := by dsimp [gap]; linarith
  have ha0 : 0 < a := by
    dsimp [a, θ]
    apply Real.rpow_pos_of_pos
    have hMp2 : 0 < M + 2 := by linarith
    exact sub_pos.mpr ((div_lt_one hMp2).mpr (by linarith))
  have haR : a < R := by
    simpa [a, θ, R, gap] using wu308_fixed_gap_rpow_margin hgap0 hgap1 hM
  have hR0 : 0 < R := ha0.trans haR
  let q : ℝ := (R + a) / (2 * a)
  let k : ℝ := (R + a) / (2 * R)
  have hq1 : 1 < q := by
    dsimp [q]
    rw [lt_div_iff₀ (mul_pos (by norm_num) ha0)]
    nlinarith
  have hk1 : k < 1 := by
    dsimp [k]
    rw [div_lt_one (mul_pos (by norm_num) hR0)]
    nlinarith
  have hqa : q * a = (R + a) / 2 := by
    dsimp [q]
    field_simp [ne_of_gt ha0]
  have hkR : k * R = (R + a) / 2 := by
    dsimp [k]
    field_simp [ne_of_gt hR0]
  have hpertEv : ∀ᶠ D : ℝ in atTop, perturbation D d 0 (M + 2) < q :=
    (tendsto_order.1 (tendsto_fixed_perturbation d (M + 2))).2 q hq1
  obtain ⟨Dp, hDpEv⟩ := eventually_atTop.1 hpertEv
  have hweightEv : ∀ᶠ σ : ℝ in atTop, k < (1 - 1 / σ) ^ gap :=
    (tendsto_order.1 (tendsto_source_weight gap)).1 k hk1
  obtain ⟨S, hSEv⟩ := eventually_atTop.1 hweightEv
  obtain ⟨Ds, hDs1, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d S hd
  let D₀ : ℝ := max (max 2 Dp) Ds
  have hD₀1 : 1 < D₀ := by
    dsimp [D₀]
    have htwo : (2 : ℝ) ≤ max 2 Dp := le_max_left _ _
    have hinner : max 2 Dp ≤ max (max 2 Dp) Ds := le_max_left _ _
    linarith
  refine ⟨D₀, hD₀1, ?_⟩
  intro D hD sign s hs hsM
  have hDpD : Dp ≤ D :=
    (le_max_right (2 : ℝ) Dp).trans ((le_max_left (max 2 Dp) Ds).trans hD)
  have hDsD : Ds ≤ D := (le_max_right (max 2 Dp) Ds).trans hD
  have hD1 : 1 < D := by
    have : (2 : ℝ) ≤ D := (le_max_left (2 : ℝ) Dp).trans
      ((le_max_left (max 2 Dp) Ds).trans hD)
    linarith
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hσS : S ≤ sourceSigma D d := hsource D hDsD
  have hK : k < (1 - 1 / sourceSigma D d) ^ gap := hSEv _ hσS
  have hP : perturbation D d 0 (M + 2) < q := hDpEv D hDpD
  have hfactor : perturbation D d 0 (M + 2) * a <
      (1 - 1 / sourceSigma D d) ^ gap * R := by
    calc
      perturbation D d 0 (M + 2) * a < q * a :=
        mul_lt_mul_of_pos_right hP ha0
      _ = k * R := hqa.trans hkR.symm
      _ < (1 - 1 / sourceSigma D d) ^ gap * R :=
        mul_lt_mul_of_pos_right hK hR0
  have hspos : 0 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs ⊢ <;> linarith
  have hPs : 1 ≤ perturbation D d 0 s := by
    rw [perturbation]
    have hu : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hspos.le _) hlog.le
    apply Real.one_le_rpow
    · simpa using (show (1 : ℝ) ≤ 1 + s ^ d / Real.log D by linarith)
    · exact hspos.le
  have htail := lemma13_3_weightedTail_strict_closedRange hH sign
    (show 0 ≤ θ by dsimp [θ]; positivity) hs (show s ≤ M + 2 by linarith)
  have hqcont :
      ContinuousOn (qD H sign.opposite D d Δ) (Icc s (M + 2)) :=
    continuousOn_qD_Icc_of_contract (d := d) (Δ := Δ) (σ := M + 2)
      hH sign.opposite hD1 hs1
  have htailcont : ContinuousOn (hatTailIntegrand H sign) (Icc s (M + 2)) := by
    apply continuousOn_id.mul
    exact (hH.continuous sign.opposite).comp
      (continuousOn_id.sub continuousOn_const) (by
        intro t ht
        exact sub_pos.mpr (hs1.trans_le ht.1))
  have hratio : ContinuousOn (fun t : ℝ => (t - 1) / t) (Icc s (M + 2)) :=
    (continuousOn_id.sub continuousOn_const).div continuousOn_id (by
      intro t ht
      exact ne_of_gt (hspos.trans_le ht.1))
  have hwcont : ContinuousOn
      (fun t : ℝ => ((t - 1) / t) ^ θ * hatTailIntegrand H sign t)
      (Icc s (M + 2)) := by
    apply (hratio.rpow continuousOn_const _).mul htailcont
    intro t ht
    left
    exact ne_of_gt (div_pos (sub_pos.mpr (by linarith [ht.1])) (hspos.trans_le ht.1))
  let K : ℝ := (1 - 1 / sourceSigma D d) ^ gap
  let C : ℝ := K * R * perturbation D d 0 s
  have hKpos : 0 < K := by simpa [K] using ((show 0 < k from by positivity).trans hK)
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos hKpos hR0) (lt_of_lt_of_le zero_lt_one hPs)
  have hpoint : ∀ t ∈ Icc s (M + 2),
      qD H sign.opposite D d Δ t ≤
        C * (((t - 1) / t) ^ θ * hatTailIntegrand H sign t) := by
    intro t ht
    have ht1 : 1 < t := by linarith [hs, ht.1]
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have htm0 : 0 < t - 1 := sub_pos.mpr ht1
    have htd : t ^ d ≤ (M + 2) ^ d := Real.rpow_le_rpow ht0.le ht.2 hd
    have hbase : 1 + t ^ d / Real.log D ≤ 1 + (M + 2) ^ d / Real.log D := by gcongr
    have hbase0 : 1 ≤ 1 + t ^ d / Real.log D := by
      have : 0 ≤ t ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
      linarith
    have hbaseM0 : 0 ≤ 1 + (M + 2) ^ d / Real.log D := by
      have : 0 ≤ (M + 2) ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ M + 2) _) hlog.le
      linarith
    have houter : (1 + t ^ d / Real.log D) ^ (t - 1) ≤
        perturbation D d 0 (M + 2) := by
      have hexp : t - 1 ≤ M + 2 := by linarith [ht.2]
      calc
        (1 + t ^ d / Real.log D) ^ (t - 1) ≤
            (1 + (M + 2) ^ d / Real.log D) ^ (t - 1) :=
          Real.rpow_le_rpow (zero_le_one.trans hbase0) hbase (by linarith)
        _ ≤ (1 + (M + 2) ^ d / Real.log D) ^ (M + 2) :=
          Real.rpow_le_rpow_of_exponent_le (hbase0.trans hbase) hexp
        _ = perturbation D d 0 (M + 2) := by simp [perturbation]
    let b : ℝ := (t - 1) / t
    have hb0 : 0 < b := div_pos htm0 ht0
    have hbM : b ≤ 1 - 1 / (M + 2) := by
      dsimp [b]
      have hInv : 1 / (M + 2) ≤ 1 / t := by
        apply one_div_le_one_div_of_le ht0
        linarith [ht.2]
      calc
        (t - 1) / t = 1 - 1 / t := by field_simp [ne_of_gt ht0]
        _ ≤ 1 - 1 / (M + 2) := by linarith
    have hbpow : b ^ θ ≤ a := by
      dsimp [a]
      exact Real.rpow_le_rpow hb0.le hbM (by dsimp [θ]; positivity)
    have hsmall :
        (1 + t ^ d / Real.log D) ^ (t - 1) * b ^ θ ≤
          perturbation D d 0 (M + 2) * a :=
      mul_le_mul houter hbpow (Real.rpow_nonneg hb0.le _) (by
        rw [perturbation]
        simpa only [add_zero] using Real.rpow_nonneg hbaseM0 (M + 2))
    have hbudget : perturbation D d 0 (M + 2) * a < C := by
      dsimp [C]
      calc
        perturbation D d 0 (M + 2) * a < K * R := by simpa [K] using hfactor
        _ = K * R * 1 := by ring
        _ ≤ K * R * perturbation D d 0 s :=
          mul_le_mul_of_nonneg_left hPs (mul_nonneg hKpos.le hR0.le)
    have htail0 : 0 ≤ hatTailIntegrand H sign t :=
      (mul_pos ht0 (hH.positive sign.opposite (t - 1) htm0)).le
    have hfac :
        (1 + t ^ d / Real.log D) ^ (t - 1) * b ^ gap ≤ C * b ^ θ := by
      have hsplit : b ^ gap = b ^ θ * b ^ θ := by
        rw [← Real.rpow_add hb0]
        congr 1
        dsimp [θ]
        ring
      rw [hsplit]
      calc
        (1 + t ^ d / Real.log D) ^ (t - 1) * (b ^ θ * b ^ θ) =
            ((1 + t ^ d / Real.log D) ^ (t - 1) * b ^ θ) * b ^ θ := by ring
        _ ≤ (perturbation D d 0 (M + 2) * a) * b ^ θ :=
          mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hb0.le _)
        _ ≤ C * b ^ θ :=
          mul_le_mul_of_nonneg_right hbudget.le (Real.rpow_nonneg hb0.le _)
    calc
      qD H sign.opposite D d Δ t =
          ((1 + t ^ d / Real.log D) ^ (t - 1) * b ^ gap) *
            hatTailIntegrand H sign t := by
        simp only [qD, Section13HatLayers.kappaHat]
        norm_num [Real.rpow_one]
        dsimp [b, gap, hatTailIntegrand]
        rw [show t / (t - 1) = ((t - 1) / t)⁻¹ by rw [inv_div],
          Real.inv_rpow (div_pos htm0 ht0).le, ← Real.rpow_neg (div_pos htm0 ht0).le]
        rw [show 1 - Δ = 1 + (-Δ) by ring,
          Real.rpow_add (div_pos htm0 ht0), Real.rpow_one]
        field_simp [ne_of_gt ht0, ne_of_gt htm0]
      _ ≤ (C * b ^ θ) * hatTailIntegrand H sign t :=
        mul_le_mul_of_nonneg_right hfac htail0
      _ = C * (b ^ θ * hatTailIntegrand H sign t) := by ring
  have hmono : (∫ t in s..M + 2, qD H sign.opposite D d Δ t) ≤
      ∫ t in s..M + 2, C * (((t - 1) / t) ^ θ * hatTailIntegrand H sign t) := by
    exact intervalIntegral.integral_mono_on (by linarith)
      (hqcont.intervalIntegrable_of_Icc (by linarith))
      ((continuousOn_const.mul hwcont).intervalIntegrable_of_Icc (by linarith)) hpoint
  apply le_of_lt
  calc
    (∫ t in s..M + 2, qD H sign.opposite D d Δ t) ≤
        ∫ t in s..M + 2, C * (((t - 1) / t) ^ θ * hatTailIntegrand H sign t) := hmono
    _ = C * (∫ t in s..M + 2,
        ((t - 1) / t) ^ θ * hatTailIntegrand H sign t) := by
          rw [intervalIntegral.integral_const_mul]
    _ < C * weightedHat H sign s := mul_lt_mul_of_pos_left htail hCpos
    _ = (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
        (1 - (1 - Δ) / (4 * M)) * lambda H sign D d 0 s := by
          rw [lambda_eq_perturb_mul_weightedHat]
          dsimp [C, K, R, gap]
          unfold perturbation
          ring

set_option maxHeartbeats 1200000 in

def SourceCutoffLogDomination
    (K A d M : ℝ) : Prop :=
  0 < d ∧ 1 < M ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧ ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * K ^ 2 * A *
          max 1 (Real.log (1 + t ^ d / Real.log D)) ≤
        Real.log (Real.exp 1 * t)

set_option maxHeartbeats 1200000 in

private lemma wu308_source_bridge_K_opposite_rfl
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (sign : ErrorSign) :
    (section13_bridgeAtThree hH sign.opposite).K =
      (section13_bridgeAtThree hH sign).K := rfl

set_option maxHeartbeats 1200000 in

private lemma wu308_max_one_le_one_add (x : ℝ) (hx0 : 0 ≤ x) :
    max 1 x ≤ 1 + x := by
  by_cases hx : x ≤ 1
  · rw [max_eq_left hx]
    linarith
  · rw [max_eq_right (le_of_not_ge hx)]
    linarith

set_option maxHeartbeats 1200000 in

private lemma wu308_source_cutoff_case_one_bound
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (ht : 0 < t) (hcut : t ≤ (Real.log D) ^ (1 / d)) :
    t ^ d / Real.log D ≤ 1 := by
  have hp := Real.rpow_le_rpow ht.le hcut hd.le
  have hc : ((Real.log D) ^ (1 / d)) ^ d = Real.log D := by
    rw [← Real.rpow_mul hlog.le]
    have : (1 / d) * d = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [hc] at hp
  exact (div_le_one hlog).2 hp

set_option maxHeartbeats 1200000 in

theorem exists_sourceCutoffLogDomination
    {K A d : ℝ} (hd : 0 < d) (hK : 1 ≤ K) (hA : 1 ≤ A) :
    ∃ M : ℝ, SourceCutoffLogDomination K A d M := by
  let B : ℝ := 2 * (d + 1) * K ^ 2 * A
  let M : ℝ := max 2 (Real.exp B)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have hM1 : 1 < M := by
    dsimp [M]
    have : (1 : ℝ) < 2 := by norm_num
    exact this.trans_le (le_max_left _ _)
  obtain ⟨Ds, hDs, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d M hd.le
  let c₀ : ℝ := B * (1 + (d + 1) * Real.log 2)
  let c₁ : ℝ := B * d
  let Y : ℝ := max 1 (max (2 * d * c₀) ((4 * d * c₁) ^ 2))
  let X : ℝ := max 2 (max (Real.log 27) (Real.exp Y))
  let Dg : ℝ := Real.exp X
  let D₀ : ℝ := max Ds Dg
  have hDg : 1 < Dg := by
    dsimp [Dg, X]
    apply Real.one_lt_exp_iff.mpr
    have : (0 : ℝ) < 2 := by norm_num
    exact this.trans_le (le_max_left _ _)
  have hD₀ : 1 < D₀ := hDs.trans_le (le_max_left _ _)
  refine ⟨M, hd, hM1, D₀, hD₀, ?_⟩
  intro D hD
  have hDsD : Ds ≤ D := (le_max_left Ds Dg).trans hD
  have hDgD : Dg ≤ D := (le_max_right Ds Dg).trans hD
  have hMσ : M ≤ sourceSigma D d := hsource D hDsD
  refine ⟨hMσ, ?_⟩
  intro t hMt htσ
  let x : ℝ := Real.log D
  let y : ℝ := Real.log x
  let L : ℝ := Real.log (Real.log (27 * D))
  have hD1 : 1 < D := hD₀.trans_le hD
  have hx0 : 0 < x := by
    dsimp [x]
    exact Real.log_pos hD1
  have hXle : X ≤ x := by
    have hDpos : 0 < D := zero_lt_one.trans hD1
    have : Real.exp X ≤ D := by simpa [Dg] using hDgD
    exact (Real.le_log_iff_exp_le hDpos).2 this
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hXle
  have hlog27x : Real.log 27 ≤ x :=
    (le_max_left (Real.log 27) (Real.exp Y)).trans ((le_max_right 2 _).trans hXle)
  have hxy : Y ≤ y := by
    have hEy : Real.exp Y ≤ x :=
      (le_max_right (Real.log 27) (Real.exp Y)).trans ((le_max_right 2 _).trans hXle)
    dsimp [y]
    rw [← Real.log_exp Y]
    exact Real.log_le_log (Real.exp_pos Y) hEy
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hxy
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  have hL0 : 0 < L := by
    dsimp [L]
    apply Real.log_pos
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt (zero_lt_one.trans hD1))]
    have hlog27 : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have ht0 : 0 < t := zero_lt_one.trans hM1 |> fun h => h.trans_le hMt
  have hxp0 : 0 < x ^ (1 / d) := Real.rpow_pos_of_pos hx0 _
  have htσ' : t ≤ x ^ (1 / d) * L := by
    simpa [x, L, sourceSigma] using htσ
  by_cases hcut : t ≤ x ^ (1 / d)
  · have hz1 : t ^ d / x ≤ 1 := by
      simpa [x] using
        wu308_source_cutoff_case_one_bound (D := D) (Real.log_pos hD1) hd ht0 hcut
    have hlogu : Real.log (1 + t ^ d / x) ≤ 1 := by
      have hpos : 0 < 1 + t ^ d / x := by
        have : 0 ≤ t ^ d / x := div_nonneg (Real.rpow_nonneg ht0.le _) hx0.le
        linarith
      have hle : Real.log (1 + t ^ d / x) ≤ t ^ d / x := by
        linarith [Real.log_le_sub_one_of_pos hpos]
      exact hle.trans hz1
    have hmax : max 1 (Real.log (1 + t ^ d / x)) ≤ 1 := by
      exact (max_le_iff.2 ⟨le_rfl, hlogu⟩)
    have hBt : B ≤ Real.log (Real.exp 1 * t) := by
      have hExp : Real.exp B ≤ t := (le_max_right 2 (Real.exp B)).trans hMt
      have hlogt : B ≤ Real.log t := by
        rw [← Real.log_exp B]
        exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos B) ht0 hExp
      rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt ht0), Real.log_exp]
      linarith
    calc
      2 * (d + 1) * K ^ 2 * A * max 1 (Real.log (1 + t ^ d / Real.log D))
          = B * max 1 (Real.log (1 + t ^ d / x)) := by
              dsimp [B, x]
      _ ≤ B * 1 := by
        gcongr
      _ = B := by ring
      _ ≤ Real.log (Real.exp 1 * t) := hBt
  · have hcut' : x ^ (1 / d) < t := lt_of_not_ge hcut
    have hz1 : 1 ≤ t ^ d / x := by
      rw [one_le_div hx0]
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hcut'.le hd.le
      have hxpow : (x ^ (1 / d)) ^ d = x := by
        rw [← Real.rpow_mul hx0.le]
        have : (1 / d) * d = 1 := by field_simp
        rw [this, Real.rpow_one]
      rwa [hxpow] at hp
    have hbasePos : 0 < 1 + t ^ d / x := by
      have : 0 ≤ t ^ d / x := div_nonneg (Real.rpow_nonneg ht0.le _) hx0.le
      linarith
    have huz : 0 < t ^ d / x := lt_of_lt_of_le zero_lt_one hz1
    have hlogUpper : Real.log (1 + t ^ d / x) ≤
        Real.log 2 + Real.log (t ^ d / x) := by
      have h2z : 1 + t ^ d / x ≤ 2 * (t ^ d / x) := by linarith
      have h2zpos : 0 < 2 * (t ^ d / x) := by positivity
      have hmono : Real.log (1 + t ^ d / x) ≤ Real.log (2 * (t ^ d / x)) :=
        Real.strictMonoOn_log.monotoneOn hbasePos h2zpos h2z
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt huz)] at hmono
      exact hmono
    have hLpow : t ^ d / x ≤ L ^ d := by
      rw [div_le_iff₀ hx0]
      have htd : t ^ d ≤ (x ^ (1 / d) * L) ^ d :=
        Real.rpow_le_rpow ht0.le htσ' hd.le
      calc
        t ^ d ≤ (x ^ (1 / d) * L) ^ d := htd
        _ = x * L ^ d := by
          rw [Real.mul_rpow (Real.rpow_nonneg hx0.le _) hL0.le]
          rw [← Real.rpow_mul hx0.le]
          have : (1 / d) * d = 1 := by field_simp
          rw [this, Real.rpow_one]
        _ = L ^ d * x := by ring
    have hlogRatio : Real.log (t ^ d / x) ≤ d * Real.log L := by
      have hmono : Real.log (t ^ d / x) ≤ Real.log (L ^ d) :=
        Real.strictMonoOn_log.monotoneOn huz
        (Real.rpow_pos_of_pos hL0 d) hLpow
      rwa [Real.log_rpow hL0] at hmono
    have hlog27D : Real.log (27 * D) = Real.log 27 + x := by
      dsimp [x]
      rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt (zero_lt_one.trans hD1))]
    have hinnerLe : Real.log (27 * D) ≤ 2 * x := by
      rw [hlog27D]
      linarith
    have hLle : L ≤ Real.log (2 * x) := by
      dsimp [L]
      have hleft : 0 < Real.log (27 * D) := by
        rw [hlog27D]
        have hlog27 : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
        linarith
      have hright : 0 < 2 * x := by positivity
      exact Real.strictMonoOn_log.monotoneOn hleft hright hinnerLe
    have hlog2le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    have hlog2x : Real.log (2 * x) = Real.log 2 + y := by
      dsimp [y]
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx0)]
    have hLle2y : L ≤ 2 * y := by
      rw [hlog2x] at hLle
      linarith
    have hlogL : Real.log L ≤ Real.log 2 + Real.log y := by
      have h2ypos : 0 < 2 * y := by positivity
      have hmono : Real.log L ≤ Real.log (2 * y) :=
        Real.strictMonoOn_log.monotoneOn hL0 h2ypos hLle2y
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hy0)] at hmono
      exact hmono
    have hylog : Real.log y ≤ 2 * y ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_rpow_div hy0.le (by positivity : 0 < (1 / 2 : ℝ))
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hc₀bound : c₀ ≤ y / (2 * d) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * d)).2
      have hYc₀ : 2 * d * c₀ ≤ y := by
        exact (le_max_left (2 * d * c₀) ((4 * d * c₁) ^ 2)).trans
          ((le_max_right 1 (max (2 * d * c₀) ((4 * d * c₁) ^ 2))).trans hxy)
      linarith
    have hc₁sqrt : 2 * c₁ * y ^ (1 / 2 : ℝ) ≤ y / (2 * d) := by
      have hYc₁ : (4 * d * c₁) ^ 2 ≤ y := by
        exact (le_max_right (2 * d * c₀) ((4 * d * c₁) ^ 2)).trans
          ((le_max_right 1 (max (2 * d * c₀) ((4 * d * c₁) ^ 2))).trans hxy)
      have hroot : 4 * d * c₁ ≤ y ^ (1 / 2 : ℝ) := by
        have hnonneg : 0 ≤ 4 * d * c₁ := by
          dsimp [c₁, B]
          positivity
        have hyroot0 : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
        have hsquare : (4 * d * c₁) ^ 2 ≤ (y ^ (1 / 2 : ℝ)) ^ 2 := by
          calc
            (4 * d * c₁) ^ 2 ≤ y := hYc₁
            _ = (y ^ (1 / 2 : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
              norm_num
        nlinarith
      have hmul : (4 * d * c₁) * y ^ (1 / 2 : ℝ) ≤ y := by
        have hyroot0 : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
        calc
          (4 * d * c₁) * y ^ (1 / 2 : ℝ) ≤
              y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := by
                exact mul_le_mul_of_nonneg_right hroot hyroot0
          _ = y := by
            rw [← Real.rpow_add hy0]
            norm_num
      apply (le_div_iff₀ (by positivity : 0 < 2 * d)).2
      have : (2 * c₁ * y ^ (1 / 2 : ℝ)) * (2 * d) ≤ y := by
        calc
          (2 * c₁ * y ^ (1 / 2 : ℝ)) * (2 * d) =
              (4 * d * c₁) * y ^ (1 / 2 : ℝ) := by ring
          _ ≤ y := hmul
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    have hc₁bound : c₁ * Real.log y ≤ y / (2 * d) := by
      calc
        c₁ * Real.log y ≤ c₁ * (2 * y ^ (1 / 2 : ℝ)) := by
          gcongr
        _ = 2 * c₁ * y ^ (1 / 2 : ℝ) := by ring
        _ ≤ y / (2 * d) := hc₁sqrt
    have hmainY : B * (1 + Real.log 2 + d * Real.log L) ≤ y / d := by
      have hstep :
          B * (1 + Real.log 2 + d * Real.log L) ≤ c₀ + c₁ * Real.log y := by
        calc
          B * (1 + Real.log 2 + d * Real.log L) ≤
              B * (1 + Real.log 2 + d * (Real.log 2 + Real.log y)) := by
                gcongr
          _ = c₀ + c₁ * Real.log y := by
                dsimp [c₀, c₁]
                ring
      calc
        B * (1 + Real.log 2 + d * Real.log L) ≤ c₀ + c₁ * Real.log y := hstep
        _ ≤ y / (2 * d) + y / (2 * d) := add_le_add hc₀bound hc₁bound
        _ = y / d := by
          ring_nf
    have hlogtLower : y / d ≤ Real.log t := by
      have hmono : Real.log (x ^ (1 / d)) ≤ Real.log t :=
        Real.strictMonoOn_log.monotoneOn hxp0 ht0 hcut'.le
      rw [Real.log_rpow hx0] at hmono
      simpa [y, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmono
    have hmax :
        max 1 (Real.log (1 + t ^ d / x)) ≤ 1 + Real.log 2 + d * Real.log L := by
      calc
        max 1 (Real.log (1 + t ^ d / x)) ≤ 1 + Real.log (1 + t ^ d / x) :=
          wu308_max_one_le_one_add _ (by
            have : 1 ≤ 1 + t ^ d / x := by
              have hz0 : 0 ≤ t ^ d / x :=
                div_nonneg (Real.rpow_nonneg ht0.le _) hx0.le
              linarith
            exact Real.log_nonneg this)
        _ ≤ 1 + (Real.log 2 + Real.log (t ^ d / x)) := by
          linarith [hlogUpper]
        _ ≤ 1 + (Real.log 2 + d * Real.log L) := by
          nlinarith [hlogRatio]
        _ = 1 + Real.log 2 + d * Real.log L := by ring
    calc
      2 * (d + 1) * K ^ 2 * A * max 1 (Real.log (1 + t ^ d / Real.log D))
          = B * max 1 (Real.log (1 + t ^ d / x)) := by
              dsimp [B, x]
      _ ≤ B * (1 + Real.log 2 + d * Real.log L) := by
        gcongr
      _ ≤ y / d := hmainY
      _ ≤ Real.log t := hlogtLower
      _ ≤ Real.log (Real.exp 1 * t) := by
        rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt ht0), Real.log_exp]
        linarith

set_option maxHeartbeats 1200000 in

theorem proposition131MovingDelayedCurrentRatioOnSource_mono
    {H : Section13HatLayers} (sign : ErrorSign) {d M₀ M : ℝ} (hd : 0 < d)
    (hM : M₀ ≤ M)
    (hratio : Proposition131MovingDelayedCurrentRatioOnSource H sign d M₀) :
    Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  rcases hratio with ⟨hd', hM₀1, D₀, hD₀, hratio⟩
  obtain ⟨Ds, hDs, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d M hd.le
  refine ⟨hd', lt_of_lt_of_le hM₀1 hM, max D₀ Ds, hD₀.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hD₀D : D₀ ≤ D := (le_max_left D₀ Ds).trans hD
  have hDsD : Ds ≤ D := (le_max_right D₀ Ds).trans hD
  rcases hratio D hD₀D with ⟨hM₀σ, hratioD⟩
  refine ⟨hsource D hDsD, ?_⟩
  intro t hMt htσ
  exact hratioD t (hM.trans hMt) htσ

set_option maxHeartbeats 1200000 in

theorem exists_ratioOnSource_of_cutoffMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (sign : ErrorSign) {d : ℝ} (hd : 0 < d)
    (majorant : CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ M : ℝ, Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  let B := section13_bridgeAtThree hH sign
  let Bopp := section13_bridgeAtThree hH sign.opposite
  obtain ⟨Mlog, hlog⟩ :=
    exists_sourceCutoffLogDomination hd B.one_le_K majorant.one_le_A
  rcases hlog with ⟨_, hMlog, Dlog, hDlog, hlogD⟩
  let M : ℝ := max majorant.cutoff Mlog
  obtain ⟨Ds, hDs, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d M hd.le
  let D₀ : ℝ := max Dlog Ds
  have hM1 : 1 < M := lt_of_lt_of_le hMlog (le_max_right _ _)
  refine ⟨M, hd, hM1, D₀, hDlog.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDlogD : Dlog ≤ D := (le_max_left Dlog Ds).trans hD
  have hDsD : Ds ≤ D := (le_max_right Dlog Ds).trans hD
  refine ⟨hsource D hDsD, ?_⟩
  intro t hMt htσ
  rcases hlogD D hDlogD with ⟨_, hlogt⟩
  have hcut : majorant.cutoff ≤ t := (le_max_left _ _).trans hMt
  have hMlogt : Mlog ≤ t := (le_max_right _ _).trans hMt
  have ht3 : 3 ≤ t := by
    linarith [majorant.four_le_cutoff, hcut]
  have htm13 : 3 ≤ t - 1 := by
    nlinarith [majorant.four_le_cutoff, hcut]
  have ht0 : 0 < t := by linarith
  have hloget : 0 < Real.log (Real.exp 1 * t) := by
    have ht1 : 1 ≤ t := by linarith
    have htne : t ≠ 0 := ne_of_gt ht0
    rw [Real.log_mul (Real.exp_ne_zero 1) htne, Real.log_exp]
    linarith [Real.log_nonneg ht1]
  have hTopp0 : 0 ≤ H.T sign.opposite (t - 1) := by
    exact (hH.toSection13HatContract.positive sign.opposite (t - 1) (by linarith)).le
  have hratioT :
      H.T sign t ≤
        (B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t)) *
          H.T sign.opposite (t - 1) := by
    calc
      H.T sign t ≤ B.K * B.Qhat t := B.hat_le t ht3
      _ ≤ B.K *
            (majorant.A / (t * Real.log (Real.exp 1 * t)) * B.Qhat (t - 1)) := by
              exact mul_le_mul_of_nonneg_left
                (section10_unitShift_after_cutoff B.dde majorant hcut)
                (zero_le_one.trans B.one_le_K)
      _ ≤ B.K *
            (majorant.A / (t * Real.log (Real.exp 1 * t)) *
              (Bopp.K * H.T sign.opposite (t - 1))) := by
              apply mul_le_mul_of_nonneg_left
              exact mul_le_mul_of_nonneg_left
                (Bopp.Q_le (t - 1) htm13)
                (div_nonneg (zero_le_one.trans majorant.one_le_A)
                  (mul_nonneg ht0.le hloget.le))
              exact zero_le_one.trans B.one_le_K
      _ =
          (B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t)) *
            H.T sign.opposite (t - 1) := by
              rw [wu308_source_bridge_K_opposite_rfl hH sign]
              ring
  have hWbound :
      weightedHat H sign t ≤
        ((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
          (t * H.T sign.opposite (t - 1)) := by
    calc
      weightedHat H sign t =
          t ^ 2 * H.T sign t := by rfl
      _ ≤ t ^ 2 *
            (((B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t))) *
              H.T sign.opposite (t - 1)) := by
              exact mul_le_mul_of_nonneg_left hratioT (sq_nonneg t)
      _ =
          ((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
            (t * H.T sign.opposite (t - 1)) := by
              field_simp [ne_of_gt ht0, ne_of_gt hloget]
  have hcoef0 :
      0 ≤ 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
    have : 0 ≤ max 1 (Real.log (1 + t ^ d / Real.log D)) := by
      linarith [le_max_left (1 : ℝ) (Real.log (1 + t ^ d / Real.log D))]
    nlinarith
  have hlogcoef :
      (2 * (d + 1) * B.K ^ 2 * majorant.A *
          max 1 (Real.log (1 + t ^ d / Real.log D))) /
        Real.log (Real.exp 1 * t) ≤ 1 := by
    apply (div_le_iff₀ hloget).2
    simpa using hlogt t hMlogt htσ
  calc
    2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
        weightedHat H sign t
        ≤
          2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
            (((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
              (t * H.T sign.opposite (t - 1))) := by
                exact mul_le_mul_of_nonneg_left hWbound hcoef0
    _ =
        (((2 * (d + 1) * B.K ^ 2 * majorant.A *
              max 1 (Real.log (1 + t ^ d / Real.log D))) /
            Real.log (Real.exp 1 * t))) *
          (t * H.T sign.opposite (t - 1)) := by ring
    _ ≤ 1 * (t * H.T sign.opposite (t - 1)) := by
      exact mul_le_mul_of_nonneg_right hlogcoef (mul_nonneg ht0.le hTopp0)
    _ = t * H.T sign.opposite (t - 1) := by ring

set_option maxHeartbeats 1200000 in

theorem exists_common_ratioOnSource_of_cutoffMajorants
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d : ℝ} (hd : 0 < d)
    (majorant : ∀ sign, CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ M : ℝ, 1 < M ∧ ∀ sign,
      Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  obtain ⟨Mplus, hplus⟩ :=
    exists_ratioOnSource_of_cutoffMajorant hH ErrorSign.plus hd (majorant ErrorSign.plus)
  obtain ⟨Mminus, hminus⟩ :=
    exists_ratioOnSource_of_cutoffMajorant hH ErrorSign.minus hd (majorant ErrorSign.minus)
  let M : ℝ := max Mplus Mminus
  have hM1 : 1 < M := by
    rcases hplus with ⟨_, hplus1, _⟩
    exact lt_of_lt_of_le hplus1 (le_max_left _ _)
  refine ⟨M, hM1, ?_⟩
  intro sign
  cases sign with
  | plus =>
      exact proposition131MovingDelayedCurrentRatioOnSource_mono ErrorSign.plus hd
        (le_max_left _ _) hplus
  | minus =>
      exact proposition131MovingDelayedCurrentRatioOnSource_mono ErrorSign.minus hd
        (le_max_right _ _) hminus

set_option maxHeartbeats 1200000 in

private noncomputable def wu308_lambdaNegDerivStrict
    (H : Section13HatLayers) (sign : ErrorSign) (D d t : ℝ) : ℝ :=
  perturbation D d 0 t *
    (t * H.T sign.opposite (t - 1) -
      weightedHat H sign t * perturbationSlope D d 0 t)

set_option maxHeartbeats 1200000 in

private lemma wu308_hasDerivAt_lambdaNegStrict
    {H : Section13HatLayers} {β D d t : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht0 : 0 < t)
    (ht : β + sign.epsilon < t) :
    HasDerivAt (-lambda H sign D d 0)
      (wu308_lambdaNegDerivStrict H sign D d t) t := by
  have h := (hasDerivAt_lambda_of_contract (d := d) hH sign hlog
    (show 0 < t + 0 by linarith) ht).neg
  have heq : wu308_lambdaNegDerivStrict H sign D d t =
      -(perturbation D d 0 t *
        (weightedHat H sign t * perturbationSlope D d 0 t -
          t * H.T sign.opposite (t - 1))) := by
    unfold wu308_lambdaNegDerivStrict
    ring
  rw [heq]
  simpa only [Pi.neg_apply, perturbationSlope] using h

set_option maxHeartbeats 1200000 in

private lemma wu308_qD_eq_dde_mainStrict
    {H : Section13HatLayers} {D d Δ t : ℝ} (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht : 1 < t) :
    qD H sign.opposite D d Δ t =
      (perturbation D d 0 t * (t * H.T sign.opposite (t - 1)) /
          (1 + t ^ d / Real.log D)) *
        ((t - 1) / t) ^ (1 - Δ) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hbase : 0 < 1 + t ^ d / Real.log D := by
    have : 0 ≤ t ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
    linarith
  simp only [qD, Section13HatLayers.kappaHat, perturbation]
  norm_num [Real.rpow_one]
  rw [show t / (t - 1) = ((t - 1) / t)⁻¹ by rw [inv_div],
      Real.inv_rpow (div_pos htm0 ht0).le, ← Real.rpow_neg (div_pos htm0 ht0).le]
  rw [Real.rpow_sub_one hbase.ne']
  rw [show 1 - Δ = 1 + (-Δ) by ring,
      Real.rpow_add (div_pos htm0 ht0), Real.rpow_one]
  field_simp [hbase.ne', ne_of_gt ht0, ne_of_gt htm0]

set_option maxHeartbeats 1200000 in

private lemma wu308_qD_le_lambdaNegDeriv_mul_weightStrict
    {H : Section13HatLayers} {β D d Δ t : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht : 1 < t)
    (hasymp : weightedHat H sign t * perturbationSlope D d 0 t ≤
      t * H.T sign.opposite (t - 1) *
        ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D))) :
    qD H sign.opposite D d Δ t ≤
      wu308_lambdaNegDerivStrict H sign D d t * ((t - 1) / t) ^ (1 - Δ) := by
  have _ := hH
  have ht0 : 0 < t := zero_lt_one.trans ht
  let z : ℝ := t ^ d / Real.log D
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
  have hb : 0 < 1 + z := by linarith
  have hmain : t * H.T sign.opposite (t - 1) / (1 + z) ≤
      t * H.T sign.opposite (t - 1) -
        weightedHat H sign t * perturbationSlope D d 0 t := by
    dsimp [z] at hasymp ⊢
    calc
      t * H.T sign.opposite (t - 1) / (1 + t ^ d / Real.log D) =
          t * H.T sign.opposite (t - 1) -
            t * H.T sign.opposite (t - 1) *
              ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
            field_simp [hb.ne']
            ring
      _ ≤ t * H.T sign.opposite (t - 1) -
            weightedHat H sign t * perturbationSlope D d 0 t := by
              exact sub_le_sub_left hasymp _
  have hp0 : 0 ≤ perturbation D d 0 t := by
    rw [perturbation]
    simpa [z] using Real.rpow_nonneg hb.le t
  have hw0 : 0 ≤ ((t - 1) / t) ^ (1 - Δ) :=
    Real.rpow_nonneg (div_pos (sub_pos.mpr ht) ht0).le _
  rw [wu308_qD_eq_dde_mainStrict sign hlog ht]
  dsimp [wu308_lambdaNegDerivStrict]
  apply mul_le_mul_of_nonneg_right _ hw0
  convert mul_le_mul_of_nonneg_left hmain hp0 using 1; ring

set_option maxHeartbeats 1200000 in

private lemma wu308_continuousOn_lambdaNegDerivStrict
    {H : Section13HatLayers} {β D d a b : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ha : β + sign.epsilon < a) :
    ContinuousOn (wu308_lambdaNegDerivStrict H sign D d) (Icc a b) := by
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have ha0 : 0 < a := by linarith [hH.beta_gt_one]
  have hp : ContinuousOn (perturbation D d 0) (Icc a b) := by
    intro t ht
    exact (hasDerivAt_perturbation (d := d) hlog
      (by simpa using ha0.trans_le ht.1)).continuousAt.continuousWithinAt
  have hT : ContinuousOn (fun t => t * H.T sign.opposite (t - 1)) (Icc a b) :=
    continuousOn_id.mul ((hH.continuous sign.opposite).comp
      (continuousOn_id.sub continuousOn_const) (by
        intro t ht
        have : 1 < t := by linarith [hH.beta_gt_one, heps, ha, ht.1]
        exact sub_pos.mpr this))
  have hw : ContinuousOn (weightedHat H sign) (Icc a b) :=
    (continuousOn_id.pow 2).mul ((hH.continuous sign).mono (by
      intro t ht
      exact ha0.trans_le ht.1))
  have hs : ContinuousOn (perturbationSlope D d 0) (Icc a b) := by
    intro t ht
    have ht0 : 0 < t := ha0.trans_le ht.1
    have hden : 0 < 1 + (t + 0) ^ d / Real.log D := by
      have : 0 ≤ (t + 0) ^ d / Real.log D :=
        div_nonneg (by simpa [add_zero] using Real.rpow_nonneg (ha0.trans_le ht.1).le d) hlog.le
      linarith
    unfold perturbationSlope
    fun_prop (disch := aesop)
  exact hp.mul (hT.sub (hw.mul hs))

set_option maxHeartbeats 1200000 in

private lemma wu308_continuousOn_qD_tailStrict
    {H : Section13HatLayers} {β D d Δ s σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hD : 1 < D) (hs : 1 < s) :
    ContinuousOn (qD H sign D d Δ) (Icc s σ) := by
  unfold qD
  have hlog : 0 < Real.log D := Real.log_pos hD
  have htpos : ∀ t ∈ Icc s σ, 0 < t :=
    fun t ht => (zero_lt_one.trans hs).trans_le ht.1
  have htmpos : ∀ t ∈ Icc s σ, 0 < t - 1 :=
    fun t ht => sub_pos.mpr (hs.trans_le ht.1)
  have htpow : ContinuousOn (fun t : ℝ => t ^ d) (Icc s σ) :=
    continuousOn_id.rpow continuousOn_const
      (fun t ht => Or.inl (ne_of_gt (htpos t ht)))
  have hbase : ContinuousOn (fun t : ℝ => 1 + t ^ d / Real.log D) (Icc s σ) :=
    continuousOn_const.add (htpow.div_const _)
  have hbasePos : ∀ t ∈ Icc s σ, 0 < 1 + t ^ d / Real.log D := by
    intro t ht
    have : 0 ≤ t ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (htpos t ht).le _) hlog.le
    linarith
  have houter : ContinuousOn
      (fun t : ℝ => (1 + t ^ d / Real.log D) ^ (t - 1)) (Icc s σ) :=
    hbase.rpow (continuousOn_id.sub continuousOn_const)
      (fun t ht => Or.inl (ne_of_gt (hbasePos t ht)))
  have hshift : ContinuousOn (fun t : ℝ => (t - 1) ^ (H.kappaHat - 1 + 1))
      (Icc s σ) :=
    (continuousOn_id.sub continuousOn_const).rpow continuousOn_const
      (fun t ht => Or.inl (ne_of_gt (htmpos t ht)))
  have hratio : ContinuousOn (fun t : ℝ => t / (t - 1)) (Icc s σ) :=
    continuousOn_id.div (continuousOn_id.sub continuousOn_const)
      (fun t ht => ne_of_gt (htmpos t ht))
  have hratioPow : ContinuousOn (fun t : ℝ => (t / (t - 1)) ^ Δ) (Icc s σ) :=
    hratio.rpow continuousOn_const
      (fun t ht => Or.inl (ne_of_gt (div_pos (htpos t ht) (htmpos t ht))))
  have hTshift : ContinuousOn (fun t : ℝ => H.T sign (t - 1)) (Icc s σ) :=
    (hH.continuous sign).comp (continuousOn_id.sub continuousOn_const) (by
      intro t ht
      exact sub_pos.mpr (hs.trans_le ht.1))
  exact ((houter.mul hshift).mul hTshift).mul hratioPow

set_option maxHeartbeats 1200000 in

theorem eventually_movingSigma_large_s_differential_tail_onSource_strict
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {d Δ M : ℝ}
    (hM : 4 ≤ M) (hΔ : Δ < 1)
    (hcert : MovingDDEAsymptoticCertificateOnSource H sign d M) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      M ≤ sourceSigma D d ∧
      ∀ s : ℝ, M ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s := by
  rcases hcert with ⟨D₀, hD₀, hcert⟩
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD
  rcases hcert D hD with ⟨hMσ, hlo, hhi⟩
  refine ⟨hMσ, ?_⟩
  intro s hs hssigma
  let σ := sourceSigma D d
  have hD1 : 1 < D := hD₀.trans_le hD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hs2 : 2 < s := by linarith
  have hs0 : 0 < s := by linarith
  have hσ2 : 2 < σ := hs2.trans_le hssigma
  have hσ0 : 0 < σ := by linarith
  let c : ℝ := (1 - 1 / σ) ^ (1 - Δ)
  have hc0 : 0 < c := by
    apply Real.rpow_pos_of_pos
    exact sub_pos.mpr ((div_lt_one hσ0).mpr (by linarith : 1 < σ))
  have hp : 0 < 1 - Δ := sub_pos.mpr hΔ
  have hweight : ∀ t ∈ Icc s σ,
      ((t - 1) / t) ^ (1 - Δ) ≤ c := by
    intro t ht
    have ht0 : 0 < t := hs0.trans_le ht.1
    have ht1 : 1 < t := by linarith [hs2, ht.1]
    have hb0 : 0 ≤ (t - 1) / t := (div_pos (sub_pos.mpr ht1) ht0).le
    have hinv : 1 / σ ≤ 1 / t := one_div_le_one_div_of_le ht0 ht.2
    have hbase : (t - 1) / t ≤ 1 - 1 / σ := by
      calc
        (t - 1) / t = 1 - 1 / t := by field_simp [ne_of_gt ht0]
        _ ≤ 1 - 1 / σ := sub_le_sub_left hinv 1
    dsimp [c]
    exact Real.rpow_le_rpow hb0 hbase hp.le
  have hasymp : ∀ t ∈ Icc s σ,
      weightedHat H sign t * perturbationSlope D d 0 t ≤
        t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
    intro t ht
    by_cases hr : t ≤ (Real.log D) ^ (1 / d)
    · exact hlo t (hs.trans ht.1) hr ht.2
    · exact hhi t (lt_of_not_ge hr) ht.2
  have hpoint : ∀ t ∈ Icc s σ,
      qD H sign.opposite D d Δ t ≤
        c * wu308_lambdaNegDerivStrict H sign D d t := by
    intro t ht
    have ht1 : 1 < t := by linarith [hs2, ht.1]
    have hd0 :=
      wu308_qD_le_lambdaNegDeriv_mul_weightStrict (Δ := Δ) hH sign hlog ht1 (hasymp t ht)
    have hneg0 : 0 ≤ wu308_lambdaNegDerivStrict H sign D d t := by
      have hp0 : 0 ≤ perturbation D d 0 t := by
        rw [perturbation]
        apply Real.rpow_nonneg
        have : 0 ≤ t ^ d / Real.log D :=
          div_nonneg (Real.rpow_nonneg (by linarith) _) hlog.le
        have : 0 ≤ (t + 0) ^ d / Real.log D := by simpa using this
        linarith
      unfold wu308_lambdaNegDerivStrict
      apply mul_nonneg hp0
      have hzfrac : (t ^ d / Real.log D) / (1 + t ^ d / Real.log D) ≤ 1 := by
        apply (div_le_one (by
          have : 0 ≤ t ^ d / Real.log D :=
            div_nonneg (Real.rpow_nonneg (by linarith) _) hlog.le
          linarith)).2
        linarith
      have hmain0 : 0 ≤ t * H.T sign.opposite (t - 1) :=
        (mul_pos (by linarith)
          (hH.positive sign.opposite (t - 1) (by linarith))).le
      rw [sub_nonneg]
      calc
        weightedHat H sign t * perturbationSlope D d 0 t ≤
            t * H.T sign.opposite (t - 1) *
              ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := hasymp t ht
        _ ≤ t * H.T sign.opposite (t - 1) := by
          exact mul_le_of_le_one_right hmain0 hzfrac
    exact hd0.trans (by
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hweight t ht) hneg0)
  have hqcont : ContinuousOn (qD H sign.opposite D d Δ) (Icc s σ) :=
    wu308_continuousOn_qD_tailStrict hH sign.opposite hD1 (by linarith)
  have hdcont : ContinuousOn (wu308_lambdaNegDerivStrict H sign D d) (Icc s σ) :=
    wu308_continuousOn_lambdaNegDerivStrict (a := s) (b := σ) hH sign hlog (by
      cases sign <;> simp [ErrorSign.epsilon] <;> linarith [hs2])
  have hmono : (∫ t in s..σ, qD H sign.opposite D d Δ t) ≤
      ∫ t in s..σ, c * wu308_lambdaNegDerivStrict H sign D d t := by
    exact intervalIntegral.integral_mono_on hssigma
      (hqcont.intervalIntegrable_of_Icc hssigma)
      ((continuousOn_const.mul hdcont).intervalIntegrable_of_Icc hssigma) hpoint
  have hFTC : (∫ t in s..σ, wu308_lambdaNegDerivStrict H sign D d t) =
      lambda H sign D d 0 s - lambda H sign D d 0 σ := by
    have hderiv : ∀ t ∈ Ioo s σ,
        HasDerivAt (-lambda H sign D d 0)
          (wu308_lambdaNegDerivStrict H sign D d t) t := by
      intro t ht
      apply wu308_hasDerivAt_lambdaNegStrict hH sign hlog (by linarith [hs0, ht.1])
      cases sign <;> simp [ErrorSign.epsilon] <;> linarith [hs2, ht.1]
    have hfcont : ContinuousOn (-lambda H sign D d 0) (Icc s σ) := by
      intro t ht
      exact (wu308_hasDerivAt_lambdaNegStrict hH sign hlog (by linarith [hs0, ht.1]) (by
        cases sign <;> simp [ErrorSign.epsilon] <;> linarith [hs2, ht.1])).continuousAt.continuousWithinAt
    have hraw := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hssigma
      hfcont hderiv (hdcont.intervalIntegrable_of_Icc hssigma)
    simpa [σ, lambda_eq_perturb_mul_weightedHat, perturbation, sub_eq_add_neg, add_comm] using hraw
  have hlamσ : 0 < lambda H sign D d 0 σ := by
    exact lambda_pos H sign hD1 (by norm_num) hσ0 (hH.positive sign σ hσ0)
  calc
    (∫ t in s..σ, qD H sign.opposite D d Δ t) ≤
        ∫ t in s..σ, c * wu308_lambdaNegDerivStrict H sign D d t := hmono
    _ = c * (lambda H sign D d 0 s - lambda H sign D d 0 σ) := by
      rw [intervalIntegral.integral_const_mul, hFTC]
    _ < c * lambda H sign D d 0 s := by
      nlinarith [hc0, hlamσ]
    _ = (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
          lambda H sign D d 0 s := by
            rfl

set_option maxHeartbeats 1200000 in

private lemma wu308_qD_split_at_fixed_source_point
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {D d Δ M s : ℝ} (hD : 1 < D)
    (hs : 2 + sign.epsilon ≤ s) (hsM : s ≤ M)
    (hMσ : M + 2 ≤ sourceSigma D d) :
    (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) =
      (∫ t in s..M + 2, qD H sign.opposite D d Δ t) +
      (∫ t in M + 2..sourceSigma D d, qD H sign.opposite D d Δ t) := by
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs ⊢ <;> linarith
  have hcont : ContinuousOn (qD H sign.opposite D d Δ)
      (Icc s (sourceSigma D d)) :=
    continuousOn_qD_Icc_of_contract hH sign.opposite hD hs1
  have hintLeft :
      IntervalIntegrable (qD H sign.opposite D d Δ) volume s (M + 2) :=
    (hcont.mono (Icc_subset_Icc_right hMσ)).intervalIntegrable_of_Icc (by linarith)
  have hintRight :
      IntervalIntegrable (qD H sign.opposite D d Δ) volume (M + 2) (sourceSigma D d) :=
    (hcont.mono (Icc_subset_Icc_left (by linarith : s ≤ M + 2))).intervalIntegrable_of_Icc hMσ
  exact (intervalIntegral.integral_add_adjacent_intervals hintLeft hintRight).symm

set_option maxHeartbeats 1200000 in

private lemma wu308_claim146iii_margin_of_le
    {C gap M : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap)
    (hM : claim146iiiFixedM C gap ≤ M) :
    4 ≤ M ∧ 2 * C / M ^ 2 < gap / (4 * M) := by
  have hM4 : 4 ≤ M := (le_max_left 4 (16 * C / gap + 1)).trans hM
  have hMpos : 0 < M := by linarith
  have hMlower : 16 * C / gap + 1 ≤ M := (le_max_right 4 (16 * C / gap + 1)).trans hM
  have hcross : 16 * C < gap * M := by
    have hscaled := mul_le_mul_of_nonneg_left hMlower hgap.le
    have hident : gap * (16 * C / gap + 1) = 16 * C + gap := by
      field_simp [ne_of_gt hgap]
    rw [hident] at hscaled
    linarith
  refine ⟨hM4, ?_⟩
  rw [div_lt_div_iff₀ (sq_pos_of_pos hMpos) (mul_pos (by norm_num) hMpos)]
  nlinarith [sq_nonneg M]

set_option maxHeartbeats 1200000 in

theorem moving_claim14_6_iii_of_source_contract_and_cutoffMajorants
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (majorant : ∀ sign,
      CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (sign : ErrorSign) (s : ℝ),
        2 + sign.epsilon ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s := by
  let hAsymp :=
    CutoffCorrectedRatio.section13HatAsymptoticContract_of_atThree_cutoff
      hH.toSection13HatContract (section13_bridgeAtThree hH) majorant
  let h131 :=
    section13HatAsymptoticContract_implies_proposition131TailDecay
      hH.toSection13HatContract hAsymp
  obtain ⟨C, hC, h131C⟩ := h131
  let gap : ℝ := 1 - Δ
  have hgap : 0 < gap := sub_pos.mpr hΔ1
  obtain ⟨Mratio, hMratio1, hratioBase⟩ :=
    exists_common_ratioOnSource_of_cutoffMajorants hH hd majorant
  let Mcore : ℝ := claim146iiiFixedM C gap
  let M : ℝ := max Mcore Mratio
  have hMMcore : Mcore ≤ M := le_max_left _ _
  have hMMratio : Mratio ≤ M := le_max_right _ _
  have hM4 : 4 ≤ M := (wu308_claim146iii_margin_of_le hC hgap hMMcore).1
  have hcoef : 2 * C / M ^ 2 < gap / (4 * M) :=
    (wu308_claim146iii_margin_of_le hC hgap hMMcore).2
  have hratio : ∀ sign, Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
    intro sign
    exact proposition131MovingDelayedCurrentRatioOnSource_mono sign hd hMMratio
      (hratioBase sign)
  obtain ⟨Dp, hDp, hpert⟩ :=
    fixedCompactPerturbationContract (d := d) (M := M) hd.le hM4
  obtain ⟨Dh, hDh, hhead⟩ :=
    lemma133WeightedHeadContract_corrected hH.toSection13HatContract
      (d := d) (Δ := Δ) (M := M) hd.le hΔ0 hΔ1 hM4
  obtain ⟨DtPlus, hDtPlus, htailPlus⟩ :=
    eventually_movingSigma_large_s_differential_tail_onSource_strict
      hH.toSection13HatContract ErrorSign.plus hM4 hΔ1
      (movingDDEAsymptoticCertificateOnSource_of_proposition131_ratioOnSource
        hH.toSection13HatContract ErrorSign.plus (hratio ErrorSign.plus))
  obtain ⟨DtMinus, hDtMinus, htailMinus⟩ :=
    eventually_movingSigma_large_s_differential_tail_onSource_strict
      hH.toSection13HatContract ErrorSign.minus hM4 hΔ1
      (movingDDEAsymptoticCertificateOnSource_of_proposition131_ratioOnSource
        hH.toSection13HatContract ErrorSign.minus (hratio ErrorSign.minus))
  obtain ⟨Dσ, hDσ, hsourceσ⟩ :=
    exists_sourceSigma_fixed_lower_threshold d (M + 2) hd.le
  let D₀ : ℝ := max Dp (max Dh (max DtPlus (max DtMinus Dσ)))
  refine ⟨D₀, hDp.trans_le (le_max_left _ _), ?_⟩
  intro D hD sign s hs hsσ
  have hDpD : Dp ≤ D := (le_max_left Dp _).trans hD
  have hDhD : Dh ≤ D :=
    (le_max_left Dh _).trans ((le_max_right Dp _).trans hD)
  have hDtPlusD : DtPlus ≤ D :=
    (le_max_left DtPlus _).trans ((le_max_right Dh _).trans ((le_max_right Dp _).trans hD))
  have hDtMinusD : DtMinus ≤ D := by
    exact (le_max_left DtMinus Dσ).trans
      ((le_max_right DtPlus (max DtMinus Dσ)).trans
        ((le_max_right Dh _).trans ((le_max_right Dp _).trans hD)))
  have hDσD : Dσ ≤ D := by
    exact (le_max_right DtMinus Dσ).trans
      ((le_max_right DtPlus (max DtMinus Dσ)).trans
        ((le_max_right Dh _).trans ((le_max_right Dp _).trans hD)))
  have hD1 : 1 < D := hDp.trans_le hDpD
  have hM2σ : M + 2 ≤ sourceSigma D d := hsourceσ D hDσD
  have hlarge :
      ∀ sign : ErrorSign, ∀ s : ℝ, M ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s := by
    intro sign s hsM hsσ'
    cases sign with
    | plus =>
        exact htailPlus D hDtPlusD |>.2 s hsM hsσ'
    | minus =>
        exact htailMinus D hDtMinusD |>.2 s hsM hsσ'
  by_cases hMs : M ≤ s
  · exact hlarge sign s hMs hsσ
  · have hsM : s ≤ M := (lt_of_not_ge hMs).le
    have hheadD := hhead D hDhD sign s hs hsM
    have hpertD := hpert D hDpD sign s hs hsM
    have hlambdaDecay :
        lambda H sign D d 0 (M + 2) ≤
          (2 * C / M ^ 2) * lambda H sign D d 0 s :=
      lambda_fixed_endpoint_decay sign hM4 hD1 hs
        (h131C sign M s hM4 hs hsM) hpertD hH.toSection13HatContract.positive
    have htailD := hlarge sign (M + 2) (by linarith) hM2σ
    have hsplitD :
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) =
          (∫ t in s..M + 2, qD H sign.opposite D d Δ t) +
          (∫ t in M + 2..sourceSigma D d, qD H sign.opposite D d Δ t) :=
      wu308_qD_split_at_fixed_source_point (Δ := Δ) hH.toSection13HatContract
        sign hD1 hs hsM hM2σ
    let K : ℝ := (1 - 1 / sourceSigma D d) ^ (1 - Δ)
    let L : ℝ := lambda H sign D d 0 s
    have hKpos : 0 < K := by
      dsimp [K]
      apply Real.rpow_pos_of_pos
      have hσ1 : 1 < sourceSigma D d := by linarith [hM4, hM2σ]
      have hσ0 : 0 < sourceSigma D d := zero_lt_one.trans hσ1
      exact sub_pos.mpr ((div_lt_one hσ0).mpr hσ1)
    have hL : 0 < L := by
      dsimp [L]
      exact lambda_pos_of_source_range hH.toSection13HatContract sign hD1 hs
    have htailBound :
        (∫ t in M + 2..sourceSigma D d,
            qD H sign.opposite D d Δ t) <
          K * ((2 * C / M ^ 2) * L) := by
      exact htailD.trans_le (mul_le_mul_of_nonneg_left hlambdaDecay hKpos.le)
    rw [hsplitD]
    have hsum :
        K * (1 - gap / (4 * M)) * L +
            K * ((2 * C / M ^ 2) * L) < K * L := by
      have hcoefsum : 1 - gap / (4 * M) + 2 * C / M ^ 2 < 1 := by
        linarith
      calc
        K * (1 - gap / (4 * M)) * L + K * ((2 * C / M ^ 2) * L) =
            (K * L) * (1 - gap / (4 * M) + 2 * C / M ^ 2) := by ring
        _ < (K * L) * 1 := by
          exact mul_lt_mul_of_pos_left hcoefsum (mul_pos hKpos hL)
        _ = K * L := by ring
    change (∫ t in s..M + 2, qD H sign.opposite D d Δ t) +
        (∫ t in M + 2..sourceSigma D d, qD H sign.opposite D d Δ t) < K * L
    exact (add_lt_add_of_le_of_lt (by simpa [K, L, gap, mul_assoc] using hheadD)
      htailBound).trans hsum

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13MajorantsFinal

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly CutoffCorrectedRatio

namespace Section13MajorantsFinal

def MovingClaim146iiiConclusion
    (H : Section13HatLayers) (d Δ : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    ∀ (sign : ErrorSign) (s : ℝ),
      2 + sign.epsilon ≤ s → s ≤ sourceSigma D d →
      (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
        (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
          lambda H sign D d 0 s

noncomputable def duplicateQhatMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (Q : CutoffMajorant (section13Qhat H)) :
    ∀ sign, CutoffMajorant (section13_bridgeAtThree hH sign).Qhat :=
  fun _ => Q

theorem moving_claim14_6_iii_of_singleQhatMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (Q : CutoffMajorant (section13Qhat H)) :
    MovingClaim146iiiConclusion H d Δ := by
  exact moving_claim14_6_iii_of_source_contract_and_cutoffMajorants
    hH hd hΔ0 hΔ1 (duplicateQhatMajorant hH Q)

end Section13MajorantsFinal

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13QhatMajorantClosure

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly CutoffCorrectedRatio

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

open Section10CanonicalXi

namespace Section13QhatMajorantClosure

set_option maxHeartbeats 1200000 in

noncomputable def section13QhatFirstCrossingData
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    FirstCrossingDDEApparatus (section13Qhat H) 3 where
  adjoint := section13AdjointPlus
  beta_ge_one := by norm_num
  continuous := (section13Qhat_continuousOn hH.toSection13HatContract).mono (by
    intro s hs
    norm_num at hs ⊢
    linarith)
  positive := by
    intro s hs
    exact section13Qhat_pos hH.toSection13HatContract (by linarith)
  original_dde := by
    intro s hs
    exact section13Qhat_dde hH.toSection13HatContract hs
  adjoint_positive := by
    intro s hs
    dsimp [section13AdjointPlus]
    nlinarith [sq_nonneg (s - 1)]
  adjoint_dde := by
    intro s _hs
    exact section13AdjointPlus_dde s
  pairing_zero := by
    intro s hs
    have hz := section13Qhat_pairing_zero hH hs
    have heq := sub_eq_zero.mp hz
    simpa [section10SignedPairing, section13AdjointPlus] using heq

end Section13QhatMajorantClosure

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131iiQhatLocal

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

lemma section13AdjointPlus_window_lower
    {s t : ℝ} (hs : 4 ≤ s) (ht : t ∈ Icc (s - 1) s) :
    section13AdjointPlus s ≤ section13AdjointPlus (t + 1) := by
  dsimp [section13AdjointPlus]
  have hprod : 0 ≤ (t - (s - 1)) * (t + (s - 1)) :=
    mul_nonneg (by linarith [ht.1]) (by linarith [ht.1, hs])
  nlinarith

set_option maxHeartbeats 1200000 in

theorem section13Qhat_lemma1022_local_premise
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∀ᶠ s : ℝ in atTop,
      (s + 1) * section13Qhat H s ≥
        ∫ t in s - 1..s, section13Qhat H t := by
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
  have hab : s - 1 ≤ s := by linarith
  have hqpos : 0 < section13AdjointPlus s := by
    dsimp [section13AdjointPlus]
    nlinarith [sq_nonneg (s - 1)]
  have hQcont : ContinuousOn (section13Qhat H) (Icc (s - 1) s) :=
    (section13Qhat_continuousOn hH.toSection13HatContract).mono (by
      intro t ht
      exact (by linarith [ht.1] : 0 < t))
  have hleftInt : IntervalIntegrable
      (fun t => section13AdjointPlus s * section13Qhat H t) volume (s - 1) s :=
    by
      have hc : ContinuousOn
          (fun t : ℝ => section13AdjointPlus s * section13Qhat H t)
          (Icc (s - 1) s) :=
        (continuousOn_const : ContinuousOn
          (fun _t : ℝ => section13AdjointPlus s) (Icc (s - 1) s)).mul hQcont
      rw [← uIcc_of_le hab] at hc
      exact hc.intervalIntegrable
  have hrightInt : IntervalIntegrable
      (fun t => section13AdjointPlus (t + 1) * section13Qhat H t) volume (s - 1) s := by
    have hqcont : ContinuousOn (fun t : ℝ => section13AdjointPlus (t + 1))
        (Icc (s - 1) s) :=
      ((continuous_id.add continuous_const).pow 2 |>.sub
        (continuous_const.mul (continuous_id.add continuous_const)) |>.add
        continuous_const).continuousOn
    have hc := hqcont.mul hQcont
    rw [← uIcc_of_le hab] at hc
    exact hc.intervalIntegrable
  have hweighted :
      section13AdjointPlus s *
          (∫ t in s - 1..s, section13Qhat H t) ≤
        ∫ t in s - 1..s,
          section13AdjointPlus (t + 1) * section13Qhat H t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hleftInt hrightInt
    intro t ht
    exact mul_le_mul_of_nonneg_right
      (section13AdjointPlus_window_lower hs ht)
      (section13Qhat_pos hH.toSection13HatContract (by linarith [ht.1])).le
  have hpair := section13Qhat_pairing_zero hH (by linarith : 3 < s)
  simp only [section10SignedPairing, one_mul, sub_eq_zero] at hpair
  have hsQ :
      (∫ t in s - 1..s, section13Qhat H t) ≤ s * section13Qhat H s := by
    apply (mul_le_mul_iff_of_pos_left hqpos).mp
    calc
      section13AdjointPlus s *
          (∫ t in s - 1..s, section13Qhat H t) ≤
          ∫ t in s - 1..s,
            section13AdjointPlus (t + 1) * section13Qhat H t := hweighted
      _ = section13AdjointPlus s * (s * section13Qhat H s) := by
        rw [← hpair]
        ring
  have hQpos := section13Qhat_pos hH.toSection13HatContract (by linarith : 0 < s)
  nlinarith

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1027ExplicitAdjoint

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open Section10Lemma1028FirstCrossing

open Section13QhatMajorantClosure

open Section10Equation1056UniformStationary

set_option maxHeartbeats 1200000 in

noncomputable def explicitLemma1027AdjointPlus (s : ℝ) : ℝ :=
  s ^ 2 - 2 * s + 1 / 2

set_option maxHeartbeats 1200000 in

lemma explicitLemma1027AdjointPlus_pos {s : ℝ} (hs : 2 ≤ s) :
    0 < explicitLemma1027AdjointPlus s := by
  dsimp [explicitLemma1027AdjointPlus]
  nlinarith [sq_nonneg (s - 1)]

set_option maxHeartbeats 1200000 in

noncomputable def lemma1027AdjointRComparison_of_firstCrossingDDEApparatus
    {R : ℝ → ℝ} (h : FirstCrossingDDEApparatus R 3)
    (hadj : h.adjoint = explicitLemma1027AdjointPlus) :
    Lemma1027AdjointRComparison R := by
  refine
    { K := 2
      cutoff := 5
      K_nonneg := by norm_num
      comparison := ?_ }
  intro s hs
  have hs0 : 0 < s := by linarith
  have hsm1 : 3 < s - 1 := by linarith
  have hab : s - 1 ≤ s := by linarith
  have hRanti : AntitoneOn R (Icc (s - 1) s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (s - 1) s)
    · exact h.continuous.mono (by
        intro u hu
        norm_num at hu ⊢
        linarith [hu.1])
    · intro u hu
      rw [interior_Icc] at hu
      exact (h.original_dde u (by linarith [hu.1])).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hRu : 0 < R u := h.positive u (by linarith [hu.1])
      have hRum : 0 < R (u - 1) := h.positive (u - 1) (by linarith [hu.1])
      have hnum : 0 < 2 * R u + R (u - 1) := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum.le) hu0.le
  have hqcont : Continuous explicitLemma1027AdjointPlus := by
    unfold explicitLemma1027AdjointPlus
    fun_prop
  have hRcont : ContinuousOn R (Icc (s - 1) s) :=
    h.continuous.mono (by
      intro u hu
      norm_num at hu ⊢
      linarith [hu.1])
  have hint : IntervalIntegrable
      (fun t => explicitLemma1027AdjointPlus (t + 1) * R t)
      volume (s - 1) s := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hab)
    exact (hqcont.comp (continuous_id.add continuous_const)).continuousOn.mul hRcont
  have hconstInt : IntervalIntegrable
      (fun _t : ℝ => explicitLemma1027AdjointPlus (s + 1) * R (s - 1))
      volume (s - 1) s := intervalIntegrable_const
  have hpairBound :
      s * explicitLemma1027AdjointPlus s * R s ≤
        explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := by
    have hp := h.pairing_zero s (by linarith)
    rw [hadj] at hp
    rw [hp]
    calc
      (∫ t in s - 1..s, explicitLemma1027AdjointPlus (t + 1) * R t) ≤
          ∫ _t in s - 1..s,
            explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := by
        apply intervalIntegral.integral_mono_on hab hint hconstInt
        intro t ht
        have htI : t ∈ Icc (s - 1) s := ht
        have hRt : R t ≤ R (s - 1) :=
          hRanti ⟨le_rfl, hab⟩ htI htI.1
        have hqt : explicitLemma1027AdjointPlus (t + 1) ≤
            explicitLemma1027AdjointPlus (s + 1) := by
          dsimp [explicitLemma1027AdjointPlus]
          nlinarith [htI.1, htI.2]
        have hqt0 : 0 ≤ explicitLemma1027AdjointPlus (t + 1) :=
          (explicitLemma1027AdjointPlus_pos (by linarith [htI.1])).le
        have hqnext0 : 0 ≤ explicitLemma1027AdjointPlus (s + 1) :=
          (explicitLemma1027AdjointPlus_pos (by linarith)).le
        exact mul_le_mul hqt hRt (h.positive t (by linarith [htI.1])).le hqnext0
      _ = explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := by
        simp
  have hqnext : 0 < explicitLemma1027AdjointPlus (s + 1) :=
    explicitLemma1027AdjointPlus_pos (by linarith)
  have hRs : 0 < R s := h.positive s (by linarith)
  have hfactor :
      (1 - 2 / s) * explicitLemma1027AdjointPlus (s + 1) ≤
        explicitLemma1027AdjointPlus s := by
    dsimp [explicitLemma1027AdjointPlus]
    field_simp [ne_of_gt hs0]
    nlinarith
  apply le_of_mul_le_mul_left ?_ hqnext
  calc
    explicitLemma1027AdjointPlus (s + 1) * ((1 - 2 / s) * (s * R s)) =
        ((1 - 2 / s) * explicitLemma1027AdjointPlus (s + 1)) * (s * R s) := by ring
    _ ≤ explicitLemma1027AdjointPlus s * (s * R s) :=
      mul_le_mul_of_nonneg_right hfactor (mul_nonneg hs0.le hRs.le)
    _ = s * explicitLemma1027AdjointPlus s * R s := by ring
    _ ≤ explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := hpairBound

set_option maxHeartbeats 1200000 in

noncomputable def section13Qhat_lemma1027AdjointRComparison
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Lemma1027AdjointRComparison (section13Qhat H) := by
  apply lemma1027AdjointRComparison_of_firstCrossingDDEApparatus
    (section13QhatFirstCrossingData hH)
  rfl

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13QhatMajorantInternal

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly CutoffCorrectedRatio

open Section10Lemma1028FirstCrossing

open Section10CanonicalXi

open Section10Equation1056UniformStationary

open Section13QhatMajorantClosure

open Section13MajorantsFinal

set_option maxHeartbeats 1200000 in

lemma section13Qhat_normalizedMinusBase_continuousOn_compact
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) (S : ℝ) :
    ContinuousOn (normalizedMinusBase (section13Qhat H) xi) (Icc 3 S) := by
  intro s hs
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have hs0 : s ≠ 0 := ne_of_gt hspos
  have hsm0 : 0 < s - 1 := by linarith [hs.1]
  have hQs : 0 < section13Qhat H s :=
    section13Qhat_pos hH.toSection13HatContract hspos
  have hQc : ContinuousAt (section13Qhat H) s :=
    (section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
      (Ioi_mem_nhds hspos)
  have hQmc : ContinuousAt (fun u : ℝ => section13Qhat H (u - 1)) s :=
    ((section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
      (Ioi_mem_nhds hsm0)).comp_of_eq
        (continuousAt_id.sub continuousAt_const) (by simp)
  exact (((hQmc.neg.div (continuousAt_id.mul hQc)
    (mul_ne_zero hs0 (ne_of_gt hQs))).add xi_continuous.continuousAt).sub
      (continuousAt_const.div continuousAt_id hs0)).continuousWithinAt

set_option maxHeartbeats 1200000 in

noncomputable def section13Qhat_minusMajorant_internal
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    QhatMinusMajorant (section13Qhat H) := by
  let h := section13QhatFirstCrossingData hH
  let h27 := section13Qhat_lemma1027AdjointRComparison hH
  exact qhatMinusMajorant_of_uniform_stationary h rfl h27 (by norm_num)
    (section13Qhat_normalizedMinusBase_continuousOn_compact hH (stationaryCutoff h27))

set_option maxHeartbeats 1200000 in

noncomputable def section13Qhat_cutoffMajorant_internal
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    CutoffMajorant (section13Qhat H) := by
  let Q := section13Qhat_minusMajorant_internal hH
  exact
    { xi := xi
      cMinus := Q.cMinus
      cutoff := Q.cutoff
      A := Q.A
      four_le_cutoff := Q.four_le_cutoff
      one_le_A := Q.one_le_A
      majorizes_log := Q.majorizes_log
      envelope_slope_nonpos := Q.envelope_slope_nonpos }

set_option maxHeartbeats 1200000 in

theorem moving_claim14_6_iii_of_section13HatSourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    Section13MajorantsFinal.MovingClaim146iiiConclusion H d Δ := by
  exact moving_claim14_6_iii_of_singleQhatMajorant hH hd hΔ0 hΔ1
    (section13Qhat_cutoffMajorant_internal hH)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingSigmaClaim146iII

open Set Filter Topology

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

theorem claim14_6_i_of_explicit_derivative_domination
    {H : Section13HatLayers} {β D d σ : ℝ}
    (hH : Section13HatContract H β)
    (hlog : 0 < Real.log D)
    (hdom : ∀ (sign : ErrorSign) (ε t : ℝ),
      (ε = 0 ∨ ε = 1) → β + sign.epsilon < t → t < σ →
      weightedHat H sign t * perturbationSlope D d ε t ≤
        t * H.T sign.opposite (t - 1)) :
    Claim14_6_MonotoneLambdaPremise H D d σ := by
  unfold Claim14_6_MonotoneLambdaPremise
  rw [hH.betaHat_eq]
  intro sign ε hε
  have hε0 : 0 ≤ ε := by rcases hε with rfl | rfl <;> norm_num
  have hleft : 1 < β + sign.epsilon := by
    have he : 0 ≤ sign.epsilon := by cases sign <;> simp [ErrorSign.epsilon]
    linarith [hH.beta_gt_one]
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · have hp : ContinuousOn (perturbation D d ε)
        (Icc (β + sign.epsilon) σ) := by
      intro t ht
      have ht0 : 0 < t := (zero_lt_one.trans hleft).trans_le ht.1
      exact (hasDerivAt_perturbation (d := d) hlog
        (add_pos_of_pos_of_nonneg ht0 hε0)).continuousAt.continuousWithinAt
    have hw : ContinuousOn (weightedHat H sign)
        (Icc (β + sign.epsilon) σ) :=
      (continuousOn_id.pow 2).mul ((hH.continuous sign).mono (by
        intro t ht
        exact (zero_lt_one.trans hleft).trans_le ht.1))
    have hfun : lambda H sign D d ε =
        fun x => perturbation D d ε x * weightedHat H sign x := by
      funext x
      exact lambda_eq_perturb_mul_weightedHat H sign D d ε x
    rw [hfun]
    exact hp.mul hw
  · intro t ht
    have htI : t ∈ Icc (β + sign.epsilon) σ := interior_subset ht
    have htstrict : β + sign.epsilon < t := by
      rw [interior_Icc] at ht
      exact ht.1
    have ht0 : 0 < t := (zero_lt_one.trans hleft).trans htstrict
    exact (hasDerivAt_lambda_of_contract hH sign hlog
      (add_pos_of_pos_of_nonneg ht0 hε0) htstrict).differentiableAt.differentiableWithinAt
  · intro t ht
    have htstrict : β + sign.epsilon < t := by
      rw [interior_Icc] at ht
      exact ht.1
    have htupper : t < σ := by
      rw [interior_Icc] at ht
      exact ht.2
    have ht0 : 0 < t := (zero_lt_one.trans hleft).trans htstrict
    have hte : 0 < t + ε := add_pos_of_pos_of_nonneg ht0 hε0
    have hp0 : 0 ≤ perturbation D d ε t := by
      apply Real.rpow_nonneg
      have hu : 0 ≤ (t + ε) ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg hte.le _) hlog.le
      linarith
    rw [(hasDerivAt_lambda_of_contract hH sign hlog hte htstrict).deriv]
    change perturbation D d ε t *
      (weightedHat H sign t * perturbationSlope D d ε t -
        t * H.T sign.opposite (t - 1)) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hp0 (sub_nonpos.mpr
      (hdom sign ε t hε htstrict htupper))

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIISourceContractionGap

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem rpow_contraction_gap
    {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 1 < σ) :
    (1 - Δ) / σ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hbase0 : 0 ≤ 1 - 1 / σ := by
    rw [sub_nonneg, div_le_one hσ0]
    exact hσ.le
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ 1 - Δ by linarith) hΔ0.le hbase0 (show 0 ≤ (1 : ℝ) by norm_num)
    (show (1 - Δ) + Δ = 1 by ring)
  rw [Real.one_rpow, mul_one] at hamgm
  calc
    (1 - Δ) / σ = 1 - ((1 - Δ) * (1 - 1 / σ) + Δ * 1) := by
      field_simp [ne_of_gt hσ0]
      ring
    _ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := sub_le_sub_left hamgm 1

theorem sourceSigma_gt_one_of_large
    {D d : ℝ} (hd : 0 < d) (hD : Real.exp (Real.exp 1) ≤ D) :
    1 < sourceSigma D d := by
  have hDpos : 0 < D := (Real.exp_pos (Real.exp 1)).trans_le hD
  have hlogExp : Real.exp 1 ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlog1 : 1 ≤ Real.log D := (le_of_lt hexp1).trans hlogExp
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hlog27pos : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
  have hinnerpos : 0 < Real.log (27 * D) := by
    rw [hlog27D]
    positivity
  have hinnerexp : Real.exp 1 < Real.log (27 * D) := by
    rw [hlog27D]
    linarith
  have hll1 : 1 < Real.log (Real.log (27 * D)) :=
    (Real.lt_log_iff_exp_lt hinnerpos).2 hinnerexp
  have hfirst1 : 1 ≤ (Real.log D) ^ (1 / d) :=
    Real.one_le_rpow hlog1 (one_div_nonneg.mpr hd.le)
  have hfirstpos : 0 < (Real.log D) ^ (1 / d) := by positivity
  rw [sourceSigma]
  calc
    1 ≤ (Real.log D) ^ (1 / d) := hfirst1
    _ < (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hll1 hfirstpos

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma143UniformTailCore

open scoped Classical BigOperators

open Finset Set

namespace MathlibNt.SieveTheory

noncomputable def suzukiExponentialTail (L : ℝ) (M : ℕ) : ℝ :=
  ∑' n : ℕ, if M ≤ n then L ^ n / (n.factorial : ℝ) else 0

def SuzukiLemma141Majorant (S : BoundingSieve) (D z : ℕ) (L : ℝ) : Prop :=
  ∀ n : ℕ, suzukiSourceV S n D z ≤ L ^ n / (n.factorial : ℝ)

theorem suzukiActualT_le_exponentialTail_of_support
    (S : BoundingSieve) {N D z M : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hzero : ∀ n : ℕ, n < M → suzukiSourceV S n D z = 0)
    (h141 : SuzukiLemma141Majorant S D z L) :
    suzukiActualT S N D z ≤ suzukiExponentialTail L M := by
  rw [suzukiActualT_eq_parity_sum]
  let f : ℕ → ℝ := fun n =>
    if M ≤ n then L ^ n / (n.factorial : ℝ) else 0
  have hf : Summable f := by
    have hfull : Summable (fun n : ℕ => L ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial L
    have hi := hfull.indicator (Set.Ici M)
    apply hi.congr
    intro n
    by_cases hMn : M ≤ n
    · have hnmem : n ∈ Set.Ici M := hMn
      simp [f, Set.indicator, hnmem, hMn]
    · have hnmem : n ∉ Set.Ici M := by simpa using hMn
      simp [f, Set.indicator, hnmem, hMn]
  calc
    (∑ n ∈ suzukiActualParityCarrier N, suzukiSourceV S n D z) =
        ∑ n ∈ suzukiActualParityCarrier N,
          (if M ≤ n then suzukiSourceV S n D z else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hMn : M ≤ n
      · simp [hMn]
      · rw [ite_eq_right hMn, hzero n (Nat.lt_of_not_ge hMn)]
    _ ≤ ∑ n ∈ suzukiActualParityCarrier N, f n := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hMn : M ≤ n
      · simpa [f, hMn] using h141 n
      · simp [f, hMn]
    _ ≤ ∑' n : ℕ, f n := by
      apply hf.sum_le_tsum (suzukiActualParityCarrier N)
      intro n hn
      by_cases hMn : M ≤ n
      · simp only [f, ite_eq_left hMn]
        exact div_nonneg (pow_nonneg hL n) (by positivity)
      · simp [f, hMn]
    _ = suzukiExponentialTail L M := by
      simp only [suzukiExponentialTail, f]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIPositiveEndpointPacket

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

noncomputable def caseIIPositiveDeltaIntegralPart
    (H : Section13HatLayers) (N : ℕ)
    (D y d Δ σ C K s : ℝ) : ℝ :=
  (3 / s) * (1 + K / Real.log y) *
    (C * Real.exp (Real.sqrt K) * (Real.log D) ^ (-Δ) *
      ((1 / 3) * (∫ t in (3 : ℝ)..σ,
        qD H (ErrorSign.ofDepth N).opposite D d Δ t)))

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseISuccessor

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in

structure Lemma144StrictFactor where
  ρ : ℝ
  nonneg : 0 ≤ ρ
  lt_one : ρ < 1

end MathlibNt.SieveTheory

end
