import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart035
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart036
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart037
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart038

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma143LogExponent

open scoped Classical BigOperators

namespace MathlibNt.SieveTheory

theorem exp_nat_mul_log_sub_nat_le_factorial
    (m : ℕ) (hm : 0 < m) :
    Real.exp ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ≤
      (m.factorial : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_nonneg
    have hpi := Real.pi_gt_three
    linarith
  have hmain :
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤
        Real.log (m.factorial : ℝ) := by
    calc
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤
          (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) +
            Real.log (m : ℝ) / 2 + Real.log (2 * Real.pi) / 2 := by
        linarith
      _ ≤ Real.log (m.factorial : ℝ) :=
        Stirling.le_log_factorial_stirling (Nat.ne_of_gt hm)
  rw [← Real.exp_log (show (0 : ℝ) < (m.factorial : ℝ) by positivity)]
  exact Real.exp_le_exp.mpr hmain

theorem pow_div_factorial_mul_exp_le_logExponent
    {L T : ℝ} {M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (hT : T ≤ L ^ M / (M.factorial : ℝ) * Real.exp L) :
    T ≤ Real.exp
      (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
  have hfac := exp_nat_mul_log_sub_nat_le_factorial M hM
  have hpow0 : 0 ≤ L ^ M := pow_nonneg hL.le M
  have hquot :
      L ^ M / (M.factorial : ℝ) ≤
        L ^ M /
          Real.exp ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) :=
    div_le_div_of_nonneg_left hpow0 (Real.exp_pos _) hfac
  have hmul := mul_le_mul_of_nonneg_right hquot (Real.exp_pos L).le
  calc
    T ≤ L ^ M / (M.factorial : ℝ) * Real.exp L := hT
    _ ≤ L ^ M /
          Real.exp ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) *
        Real.exp L := hmul
    _ = Real.exp
          (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
      have hpowexp : L ^ M = Real.exp ((M : ℝ) * Real.log L) := by
        calc
          L ^ M = Real.exp (Real.log L) ^ M := by rw [Real.exp_log hL]
          _ = Real.exp ((M : ℝ) * Real.log L) :=
            (Real.exp_nat_mul (Real.log L) M).symm
      rw [hpowexp, ← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring

theorem floorTail_le_claim145_logExponent
    {s L T : ℝ} (hL : 0 < L)
    (hlarge : Real.exp 1 * L ≤ s - 2)
    (hT : T ≤
      L ^ (⌊s - 2⌋₊ + 1) /
          (((⌊s - 2⌋₊ + 1).factorial : ℕ) : ℝ) * Real.exp L) :
    T ≤ Real.exp
      (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) := by
  let M : ℕ := ⌊s - 2⌋₊ + 1
  have hM : 0 < M := by simp [M]
  have hbasePos : 0 < Real.exp 1 * L := mul_pos (Real.exp_pos _) hL
  have hx : 0 < s - 2 := hbasePos.trans_le hlarge
  have hfloorNonneg : 0 ≤ s - 2 := hx.le
  have hxM : s - 2 < (M : ℝ) := by
    simpa [M, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one (s - 2))
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlogxM : Real.log (s - 2) ≤ Real.log (M : ℝ) := by
    exact (Real.strictMonoOn_log hx hMreal hxM).le
  have hprodPos : 0 < Real.exp 1 * L := hbasePos
  have hlogLarge :
      Real.log (Real.exp 1 * L) ≤ Real.log (s - 2) :=
    Real.strictMonoOn_log.monotoneOn hprodPos hx hlarge
  have hlogProd :
      Real.log (Real.exp 1 * L) = 1 + Real.log L := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hL), Real.log_exp]
  have hcoef : 1 + Real.log L - Real.log (s - 2) ≤ 0 := by
    rw [hlogProd] at hlogLarge
    linarith
  have hMlog :
      (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ)) ≤
        (M : ℝ) * (1 + Real.log L - Real.log (s - 2)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hlogxM _) hMreal.le
  have hfloorError :
      (M : ℝ) * (1 + Real.log L - Real.log (s - 2)) ≤
        (s - 2) * (1 + Real.log L - Real.log (s - 2)) :=
    mul_le_mul_of_nonpos_right hxM.le hcoef
  have hexact :
      T ≤ Real.exp
        (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
    apply pow_div_factorial_mul_exp_le_logExponent hL hM
    simpa [M] using hT
  exact hexact.trans (Real.exp_le_exp.mpr
    (add_le_add le_rfl (hMlog.trans hfloorError)))

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIEndpointCoefficientUniform

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem caseII_endpoint_source_layers_uniform
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ L3 L2 : ℝ, 0 ≤ L3 ∧ 0 ≤ L2 ∧
      ∀ N : ℕ, Odd N → 3 ≤ N →
        finiteSourceLayer 1 2 N 3 ≤ L3 ∧
        finiteSourceLayer 1 2 (N - 1) 2 ≤ L2 := by
  obtain ⟨C, hC, hfinite⟩ :=
    finiteSourceLayer_le_uniform_mul_hat (lemma132_finiteLayerHatUniform_slack hH)
  let L3 : ℝ := C * (3 * max (H.T .plus 3) (H.T .minus 3))
  let L2 : ℝ := C * (2 * max (H.T .plus 2) (H.T .minus 2))
  have hT3p : 0 ≤ H.T .plus 3 := (hH.positive .plus 3 (by norm_num)).le
  have hT3m : 0 ≤ H.T .minus 3 := (hH.positive .minus 3 (by norm_num)).le
  have hT2p : 0 ≤ H.T .plus 2 := (hH.positive .plus 2 (by norm_num)).le
  have hT2m : 0 ≤ H.T .minus 2 := (hH.positive .minus 2 (by norm_num)).le
  refine ⟨L3, L2, ?_, ?_, ?_⟩
  · dsimp [L3]
    positivity
  · dsimp [L2]
    positivity
  · intro N hN hN3
    have hNmod : N % 2 = 1 := Nat.odd_iff.mp hN
    have hpredmod : (N - 1) % 2 = 0 := by omega
    have h3dom : (3 : ℝ) ∈ KappaOneModel.parityDomain 2 N := by
      rw [KappaOneModel.parityDomain, ite_eq_left hNmod]
      norm_num
    have h2dom : (2 : ℝ) ∈ KappaOneModel.parityDomain 2 (N - 1) := by
      rw [KappaOneModel.parityDomain, ite_eq_right (by omega : (N - 1) % 2 ≠ 1)]
      norm_num
    have h3 := hfinite N 3 (by omega) (by norm_num) h3dom
    have h2 := hfinite (N - 1) 2 (by omega) (by norm_num) h2dom
    have hsign3 :
        H.T (ErrorSign.ofDepth N) 3 ≤ max (H.T .plus 3) (H.T .minus 3) := by
      cases ErrorSign.ofDepth N with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    have hsign2 :
        H.T (ErrorSign.ofDepth (N - 1)) 2 ≤
          max (H.T .plus 2) (H.T .minus 2) := by
      cases ErrorSign.ofDepth (N - 1) with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    constructor
    · calc
        finiteSourceLayer 1 2 N 3 ≤ C * (3 * H.T (ErrorSign.ofDepth N) 3) := h3
        _ ≤ L3 := by
          dsimp [L3]
          gcongr
    · calc
        finiteSourceLayer 1 2 (N - 1) 2 ≤
            C * (2 * H.T (ErrorSign.ofDepth (N - 1)) 2) := h2
        _ ≤ L2 := by
          dsimp [L2]
          gcongr

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIExactRatioCoefficients

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def caseIIAlgebraicEndpointCoeffSourceLarge
    (N : ℕ) (D σ K : ℝ) : ℝ :=
  9 * K * finiteSourceLayer 1 2 N 3 +
    18 * K ^ 2 * σ * (1 + 3 * K / Real.log D) *
      finiteSourceLayer 1 2 (N - 1) 2

noncomputable def caseIIQDRelativeEndpointCoeffSourceLarge
    (D Δ K : ℝ) : ℝ :=
  216 * K ^ 2 * (1 + 3 * K / Real.log D) * ((3 : ℝ) / 2) ^ Δ

noncomputable def caseIIEndpointRelativeCoeffSourceLarge
    (N : ℕ) (D Δ σ K : ℝ) : ℝ :=
  caseIIAlgebraicEndpointCoeffSourceLarge N D σ K * (Real.log D) ^ (Δ - 1) +
    σ * caseIIQDRelativeEndpointCoeffSourceLarge D Δ K / Real.log D +
    27 * K * (Real.log D) ^ (Δ - 1)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131iiiReverseRatio

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly

open Section10CanonicalXi

set_option maxHeartbeats 1200000 in

def Section10Lemma1028ReverseEnvelopeEdge (R : ℝ → ℝ) : Prop :=
  ∃ c S : ℝ, 1 ≤ c ∧ Real.exp 2 ≤ S ∧ 4 ≤ S ∧ ∀ s : ℝ, S ≤ s →
    0 ≤ -R (s - 1) + s * (xi s + c - 2 / s) * R s

set_option maxHeartbeats 1200000 in

private lemma wu363_xi_sub_two_log_antitone_exp_two :
    AntitoneOn (fun s : ℝ => xi s - 2 * Real.log s) (Ici (Real.exp 2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 2))
  · apply xi_continuous.continuousOn.sub
    intro s hs
    exact (Real.continuousAt_log (ne_of_gt ((Real.exp_pos 2).trans_le hs))).const_mul 2
      |>.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hspos : 0 < s := (Real.exp_pos 2).trans hs
    have hs1 : 1 < s :=
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans hs
    exact ((xi_hasDerivAt hs1).differentiableAt.sub
      ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2).differentiableAt).differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs' : Real.exp 2 ≤ s := hs.le
    have hspos : 0 < s := (Real.exp_pos 2).trans_le hs'
    have hs1 : 1 < s :=
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hs'
    have hderiv : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
        deriv xi s - 2 / s := by
      simpa only [Pi.sub_def, xi_deriv hs1, div_eq_mul_inv] using
        ((xi_hasDerivAt hs1).sub
          ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2)).deriv
    rw [hderiv]
    exact sub_nonpos.mpr (xi_deriv_le_two_div hs')

set_option maxHeartbeats 1200000 in

private lemma wu363_xi_le_two_log_add_exp_two {s : ℝ} (hs : Real.exp 2 ≤ s) :
    xi s ≤ xi (Real.exp 2) + 2 * Real.log s := by
  have h := wu363_xi_sub_two_log_antitone_exp_two
    (show Real.exp 2 ∈ Ici (Real.exp 2) by simp)
    (show s ∈ Ici (Real.exp 2) from hs) hs
  dsimp at h
  rw [Real.log_exp] at h
  linarith

set_option maxHeartbeats 1200000 in

lemma canonicalXi_add_const_le_log_e_mul (c : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℝ, Real.exp 2 ≤ s →
      xi s + c - 2 / s ≤ A * Real.log (Real.exp 1 * s) := by
  let A : ℝ := 2 + |xi (Real.exp 2) + c|
  have hA : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg (xi (Real.exp 2) + c)]
  refine ⟨A, hA, ?_⟩
  intro s hs
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hs
  have hs1 : 1 ≤ s := by
    exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).le.trans hs
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hxi : xi s ≤ xi (Real.exp 2) + 2 * Real.log s := by
    exact wu363_xi_le_two_log_add_exp_two hs
  have habs : xi (Real.exp 2) + c ≤ |xi (Real.exp 2) + c| := le_abs_self _
  have hlogeq : Real.log (Real.exp 1 * s) = 1 + Real.log s := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
  rw [hlogeq]
  dsimp [A]
  have hdiv : 0 ≤ 2 / s := div_nonneg (by norm_num) hspos.le
  nlinarith [abs_nonneg (xi (Real.exp 2) + c)]

set_option maxHeartbeats 1200000 in

theorem section10_reverse_unitShift_after_cutoff
    {R : ℝ → ℝ} (hpos : ∀ s, 0 < s → 0 < R s)
    (hedge : Section10Lemma1028ReverseEnvelopeEdge R) :
    ∃ A S : ℝ, 1 ≤ A ∧ Real.exp 2 ≤ S ∧ 4 ≤ S ∧ ∀ s : ℝ, S ≤ s →
      R (s - 1) ≤ A * (s * Real.log (Real.exp 1 * s)) * R s := by
  rcases hedge with ⟨c, S, hc, hS, hS4, hedge⟩
  obtain ⟨A, hA, hxi⟩ := canonicalXi_add_const_le_log_e_mul c
  refine ⟨A, S, hA, hS, hS4, ?_⟩
  intro s hs
  have hsphase := hS.trans hs
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hsphase
  have hRs : 0 ≤ R s := (hpos s hspos).le
  have hcoeff := hxi s hsphase
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoeff hspos.le) hRs
  have henv := hedge s hs
  nlinarith

set_option maxHeartbeats 1200000 in

noncomputable def proposition131iiiReverseRatio
    (H : Section13HatLayers) (sign : ErrorSign) (s : ℝ) : ℝ :=
  H.T sign.opposite (s - 1) / H.T sign s

set_option maxHeartbeats 1200000 in

private lemma wu363_reverseRatio_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ContinuousOn (proposition131iiiReverseRatio H sign) (Icc 2 S) := by
  intro s hs
  have hspos : 0 < s := by linarith [hs.1]
  have hsmpos : 0 < s - 1 := by linarith [hs.1]
  have hnumAt : ContinuousAt (H.T sign.opposite) (s - 1) :=
    (hH.continuous sign.opposite).continuousAt (Ioi_mem_nhds hsmpos)
  have hnum : ContinuousAt (fun t : ℝ => H.T sign.opposite (t - 1)) s :=
    hnumAt.comp_of_eq (continuousAt_id.sub continuousAt_const) rfl
  have hden : ContinuousAt (H.T sign) s :=
    (hH.continuous sign).continuousAt (Ioi_mem_nhds hspos)
  exact (hnum.div hden (ne_of_gt (hH.positive sign s hspos))).continuousWithinAt

set_option maxHeartbeats 1200000 in

private theorem wu363_reverseRatio_compact_bound
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ∃ B : ℝ, ∀ s, s ∈ Icc (2 : ℝ) S →
      proposition131iiiReverseRatio H sign s ≤ B := by
  have hb := isCompact_Icc.bddAbove_image (wu363_reverseRatio_continuousOn hH sign S)
  rw [bddAbove_def] at hb
  obtain ⟨B, hB⟩ := hb
  exact ⟨B, fun s hs => hB _ ⟨s, hs, rfl⟩⟩

set_option maxHeartbeats 1200000 in

theorem proposition131iii_uniform_reverse_adjacent_ratio
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (hedge : Section10Lemma1028ReverseEnvelopeEdge (section13Qhat H)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (sign : ErrorSign) (s σ : ℝ),
      2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        C * (σ * Real.log (Real.exp 1 * σ)) := by
  obtain ⟨A, S, hA, hS, hS4, hshift⟩ :=
    section10_reverse_unitShift_after_cutoff
      (fun s hs => section13Qhat_pos hH.toSection13HatContract hs) hedge
  obtain ⟨Bp, hBp⟩ := wu363_reverseRatio_compact_bound hH.toSection13HatContract ErrorSign.plus S
  obtain ⟨Bm, hBm⟩ := wu363_reverseRatio_compact_bound hH.toSection13HatContract ErrorSign.minus S
  let K : ℝ := (section13_bridgeAtThree hH ErrorSign.plus).K
  let Ctail : ℝ := K ^ 2 * A
  let Ccompact : ℝ := max 1 (max Bp Bm)
  let C : ℝ := max Ctail Ccompact
  have hK1 : 1 ≤ K := (section13_bridgeAtThree hH ErrorSign.plus).one_le_K
  have hCtail1 : 1 ≤ Ctail := by
    dsimp [Ctail]
    nlinarith [sq_nonneg K]
  have hC1 : 1 ≤ C := hCtail1.trans (le_max_left _ _)
  refine ⟨C, hC1, ?_⟩
  intro sign s σ hs hsσ
  have hspos : 0 < s := by linarith
  have hσpos : 0 < σ := hspos.trans_le hsσ
  have hlogs : 0 < Real.log (Real.exp 1 * s) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
    have : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    linarith
  have hlogσ : 0 < Real.log (Real.exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσpos), Real.log_exp]
    have : 0 ≤ Real.log σ := Real.log_nonneg (by linarith)
    linarith
  have hlogmono : Real.log (Real.exp 1 * s) ≤ Real.log (Real.exp 1 * σ) :=
    Real.log_le_log (mul_pos (Real.exp_pos 1) hspos)
      (mul_le_mul_of_nonneg_left hsσ (Real.exp_pos 1).le)
  have hprodmono : s * Real.log (Real.exp 1 * s) ≤
      σ * Real.log (Real.exp 1 * σ) :=
    mul_le_mul hsσ hlogmono hlogs.le hσpos.le
  by_cases htail : S ≤ s
  · let B := section13_bridgeAtThree hH sign
    let Bopp := section13_bridgeAtThree hH sign.opposite
    have hs4 : 4 ≤ s := hS4.trans htail
    have hs3 : 3 ≤ s := by linarith
    have hsm3 : 3 ≤ s - 1 := by linarith
    have hQshift := hshift s htail
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    have hfactor0 : 0 ≤ A * (s * Real.log (Real.exp 1 * s)) :=
      mul_nonneg hA0 (mul_nonneg hspos.le hlogs.le)
    have hraw : H.T sign.opposite (s - 1) ≤
        Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := by
      calc
        H.T sign.opposite (s - 1) ≤ Bopp.K * Bopp.Qhat (s - 1) := Bopp.hat_le (s - 1) hsm3
        _ ≤ Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) * B.Qhat s) := by
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans Bopp.one_le_K)
          change section13Qhat H (s - 1) ≤
            A * (s * Real.log (Real.exp 1 * s)) * section13Qhat H s
          exact hQshift
        _ ≤ Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) *
            (B.K * H.T sign s)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left (B.Q_le s hs3) hfactor0
          · exact zero_le_one.trans Bopp.one_le_K
        _ = Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := by
          change Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) *
            (B.K * H.T sign s)) = K ^ 2 * A *
              (s * Real.log (Real.exp 1 * s)) * H.T sign s
          have hKB : B.K = K := by cases sign <;> rfl
          have hKBopp : Bopp.K = K := by cases sign <;> rfl
          rw [hKB, hKBopp]
          ring
    have hTpos : 0 < H.T sign s := hH.positive sign s hspos
    apply (div_le_iff₀ hTpos).2
    calc
      H.T sign.opposite (s - 1) ≤
          Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := hraw
      _ ≤ C * (σ * Real.log (Real.exp 1 * σ)) * H.T sign s := by
        apply mul_le_mul_of_nonneg_right _ hTpos.le
        exact mul_le_mul (le_max_left _ _) hprodmono
          (mul_nonneg hspos.le hlogs.le) (by positivity)
  · have hsS : s ≤ S := (lt_of_not_ge htail).le
    have hlocal : proposition131iiiReverseRatio H sign s ≤ Ccompact := by
      cases sign with
      | plus =>
          calc
            proposition131iiiReverseRatio H ErrorSign.plus s ≤ Bp := hBp s ⟨hs, hsS⟩
            _ ≤ max Bp Bm := le_max_left _ _
            _ ≤ Ccompact := le_max_right _ _
      | minus =>
          calc
            proposition131iiiReverseRatio H ErrorSign.minus s ≤ Bm := hBm s ⟨hs, hsS⟩
            _ ≤ max Bp Bm := le_max_right _ _
            _ ≤ Ccompact := le_max_right _ _
    have hσfactor : 1 ≤ σ * Real.log (Real.exp 1 * σ) := by
      have hlogge : 1 ≤ Real.log (Real.exp 1 * σ) := by
        rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσpos), Real.log_exp]
        exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))
      nlinarith
    calc
      proposition131iiiReverseRatio H sign s ≤ Ccompact := hlocal
      _ ≤ Ccompact * (σ * Real.log (Real.exp 1 * σ)) := by
        exact le_mul_of_one_le_right (by dsimp [Ccompact]; positivity) hσfactor
      _ ≤ C * (σ * Real.log (Real.exp 1 * σ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1028ReverseEnvelope

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

open Section10CanonicalXi

open Section10Lemma1028PlusAssembly

open Section10Equation1053NonCircular

open Section10Equation1055SourceExpansion

set_option maxHeartbeats 2400000 in

lemma section13Qhat_normalizedPlusSlope_bddBelow
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ B : ℝ, ∀ u ∈ Icc (3 : ℝ) (Real.exp 2 + 1),
      -normalizedMinusBase (section13Qhat H) xi u ≤ B := by
  let f : ℝ → ℝ := fun u => -normalizedMinusBase (section13Qhat H) xi u
  have hf : ContinuousOn f (Icc (3 : ℝ) (Real.exp 2 + 1)) := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hum0 : 0 < u - 1 := by linarith [hu.1]
    have hQu : 0 < section13Qhat H u :=
      section13Qhat_pos hH.toSection13HatContract hu0
    have hQc : ContinuousAt (section13Qhat H) u :=
      (section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
        (Ioi_mem_nhds hu0)
    have hQmc : ContinuousAt (fun v : ℝ => section13Qhat H (v - 1)) u :=
      ((section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
        (Ioi_mem_nhds hum0)).comp_of_eq
          (continuousAt_id.sub continuousAt_const) (by simp)
    have hbase : ContinuousAt (normalizedMinusBase (section13Qhat H) xi) u := by
      exact (((hQmc.neg.div (continuousAt_id.mul hQc)
        (mul_ne_zero (ne_of_gt hu0) (ne_of_gt hQu))).add
          xi_continuous.continuousAt).sub
            (continuousAt_const.div continuousAt_id (ne_of_gt hu0)))
    exact hbase.neg.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hf
  refine ⟨B, ?_⟩
  intro u hu
  exact hB ⟨u, hu, rfl⟩

set_option maxHeartbeats 2400000 in

theorem section13Qhat_reverseEnvelopeEdge
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Section10Lemma1028ReverseEnvelopeEdge (section13Qhat H) := by
  let h : FirstCrossingDDEApparatus (section13Qhat H) 3 :=
    { adjoint := section13AdjointPlus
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
        simpa [section10SignedPairing, section13AdjointPlus] using heq }
  have hadj : h.adjoint = explicitKappaOneAdjointPlus := by
    funext s
    rfl
  let M := section10_plus_commonMajorant_internal h hadj (by norm_num)
    (le_rfl : Real.exp 2 + 1 ≤ Real.exp 2 + 1)
    (section13Qhat_normalizedPlusSlope_bddBelow hH)
  refine ⟨M.cPlus, M.cutoff, M.one_le_cPlus, ?_, M.four_le_cutoff, M.envelope_slope_nonneg⟩
  have : Real.exp 2 + 1 ≤ M.cutoff := by
    dsimp [M]
    exact le_rfl
  linarith

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131iiiReverseFinal

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2400000 in

theorem proposition131iii_uniform_reverse_adjacent_ratio_of_source
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (sign : ErrorSign) (s σ : ℝ),
      2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        C * (σ * Real.log (Real.exp 1 * σ)) := by
  exact proposition131iii_uniform_reverse_adjacent_ratio hH
    (section13Qhat_reverseEnvelopeEdge hH)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVLowSiegelWalfiszProducer

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

def NonprincipalPrimitivePsiSiegelWalfiszSource : Prop :=
  ∀ C D : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N →
      ∀ d ∈ Finset.Icc 2 (logConductorThreshold N C),
        ∀ ψ : PrimitiveCharacter d, ψ.1 ≠ 1 →
          primitivePrefixAmplitude vonMangoldtIntegerCoeff N d ψ ≤
            K * (N : ℝ) / Real.log (N : ℝ) ^ D

lemma primitiveCharacter_ne_one_of_two_le
    {d : ℕ} (hd : 2 ≤ d) (ψ : PrimitiveCharacter d) : ψ.1 ≠ 1 := by
  let : NeZero d := ⟨by omega⟩
  intro h
  have hc : ψ.1.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  rw [primitive_conductor ψ] at hc
  omega

theorem lowConductorArithmeticMass_le_explicit (N Q C : ℕ) :
    lowConductorArithmeticMass N Q C ≤
      (logConductorThreshold N C : ℝ) * conductorHarmonicFactor Q ^ 2 := by
  unfold lowConductorArithmeticMass
  have hterm : ∀ d ∈ lowConductorSet N Q C,
      directConductorWeight Q d * Fintype.card (PrimitiveCharacter d) ≤
        conductorHarmonicFactor Q ^ 2 := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hφ : (0 : ℝ) < d.totient := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
    have hcard : (Fintype.card (PrimitiveCharacter d) : ℝ) ≤ d.totient := by
      exact_mod_cast card_primitiveCharacter_le_totient d (by omega : 0 < d)
    calc
      directConductorWeight Q d * Fintype.card (PrimitiveCharacter d) ≤
          (conductorHarmonicFactor Q ^ 2 / (d.totient : ℝ)) *
            Fintype.card (PrimitiveCharacter d) := by
              gcongr
              exact directConductorWeight_le Q d
      _ ≤ conductorHarmonicFactor Q ^ 2 := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hφ).2 (by
          nlinarith [sq_nonneg (conductorHarmonicFactor Q)])
  calc
    (∑ d ∈ lowConductorSet N Q C,
      directConductorWeight Q d * Fintype.card (PrimitiveCharacter d)) ≤
        ∑ _d ∈ lowConductorSet N Q C, conductorHarmonicFactor Q ^ 2 :=
          Finset.sum_le_sum hterm
    _ = (lowConductorSet N Q C).card * conductorHarmonicFactor Q ^ 2 := by simp
    _ ≤ (logConductorThreshold N C : ℝ) * conductorHarmonicFactor Q ^ 2 := by
      gcongr
      refine (Finset.card_le_card (show lowConductorSet N Q C ⊆
        Finset.Icc 1 (logConductorThreshold N C) from ?_)).trans ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdI, hdR⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hdI).1.trans' (by omega), hdR⟩
      · simp

private lemma wu140_one_le_log_of_eight_le {N : ℕ} (hN : 8 ≤ N) :
    1 ≤ Real.log (N : ℝ) := by
  have h8 : (1 : ℝ) < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    nlinarith [Real.log_two_gt_d9]
  exact h8.le.trans (Real.strictMonoOn_log.monotoneOn
    (show (8 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (N : ℝ) ∈ Set.Ioi 0 by
      change 0 < (N : ℝ)
      exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hN))

private lemma wu140_principalLambdaPrefixMaxError_one_nonneg (N : ℕ) :
    0 ≤ principalLambdaPrefixMaxError N 1 := by
  unfold principalLambdaPrefixMaxError
  exact (norm_nonneg (principalLambdaMainError 0 1)).trans
    (Finset.le_max'
      ((Finset.range (N + 1)).image (fun y => ‖principalLambdaMainError y 1‖)) _
      (Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), rfl⟩))

private lemma wu140_globalChebyshevToLiSourcePrefixMaxError_nonneg (N : ℕ) :
    0 ≤ globalChebyshevToLiSourcePrefixMaxError N := by
  unfold globalChebyshevToLiSourcePrefixMaxError
  have hsource0 : 0 ≤ globalChebyshevToLiSourceError 0 := by
    unfold globalChebyshevToLiSourceError
    exact abs_nonneg _
  exact hsource0.trans
    (Finset.le_max'
      ((Finset.range (N + 1)).image globalChebyshevToLiSourceError) _
      (Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), rfl⟩))

theorem principalGlobal_add_chebyshevToLi_le_qOne
    (N Q : ℕ) :
    discreteAbelAmplifierPrefixMax N * principalGlobalPhysical N Q +
        chebyshevToLiPhysical N Q ≤
      conductorHarmonicFactor Q ^ 2 * globalPartialSummationSource N := by
  unfold principalGlobalPhysical chebyshevToLiPhysical globalPartialSummationSource
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hsum := sum_inv_totient_le_harmonic_sq Q
  have hprincipal := wu140_principalLambdaPrefixMaxError_one_nonneg N
  have hcheb := wu140_globalChebyshevToLiSourcePrefixMaxError_nonneg N
  have habel := discreteAbelAmplifierPrefixMax_nonneg N
  nlinarith [mul_nonneg habel hprincipal]

private theorem wu140_panModulusCutoff_le_self_eventually (B : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ) ≤ N := by
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with N hN
  have hlog : 1 ≤ Real.log (N : ℝ) := wu140_one_le_log_of_eight_le hN
  have hden : 1 ≤ Real.log (N : ℝ) ^ (B : ℝ) :=
    Real.one_le_rpow hlog (by positivity)
  have hsqrt : Real.sqrt (N : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith⟩
  unfold MathlibNt.SieveTheory.LiuWeight.panModulusCutoff
  apply Nat.floor_le_of_le
  calc
    (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) ^ (B : ℝ) ≤
        (N : ℝ) ^ (1 / 2 : ℝ) := div_le_self (Real.rpow_nonneg (by positivity) _) hden
    _ = Real.sqrt (N : ℝ) := by rw [Real.sqrt_eq_rpow]
    _ ≤ N := hsqrt

private theorem wu140_low_scalar_envelopes (C B : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
      lowConductorArithmeticMass N Q C ≤ 4 * Real.log N ^ (C + 2) ∧
      conductorHarmonicFactor Q ^ 2 ≤ 4 * Real.log N ^ 2 := by
  filter_upwards [wu140_panModulusCutoff_le_self_eventually B,
    eventually_ge_atTop (8 : ℕ)] with N hQN hN
  let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
  have hlog : 1 ≤ Real.log (N : ℝ) := wu140_one_le_log_of_eight_le hN
  have hlogQ : Real.log (Q : ℝ) ≤ Real.log (N : ℝ) := by
    by_cases hQ : Q = 0
    · rw [hQ, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg
        (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))
    · exact Real.log_le_log (by positivity) (by exact_mod_cast hQN)
  have hH : conductorHarmonicFactor Q ≤ 2 * Real.log N :=
    (conductorHarmonicFactor_le Q).trans (by linarith)
  have hH0 := conductorHarmonicFactor_nonneg Q
  have hR : (logConductorThreshold N C : ℝ) ≤ Real.log N ^ C := by
    unfold logConductorThreshold
    exact_mod_cast Nat.floor_le (pow_nonneg (by positivity) C)
  have hpow0 : 0 ≤ Real.log N ^ C := pow_nonneg (by positivity) C
  constructor
  · refine (lowConductorArithmeticMass_le_explicit N Q C).trans ?_
    calc
      (logConductorThreshold N C : ℝ) * conductorHarmonicFactor Q ^ 2 ≤
          Real.log N ^ C * (2 * Real.log N) ^ 2 := by gcongr
      _ = 4 * Real.log N ^ (C + 2) := by rw [pow_add]; ring
  · nlinarith

theorem standardBVLowSiegelWalfiszSource_of_nonprincipalPrimitivePsi
    (hSW : NonprincipalPrimitivePsiSiegelWalfiszSource)
    (hPNT : GlobalChebyshevToLiPrincipalPNTSourceContract) :
    StandardBVLowSiegelWalfiszSource := by
  intro A C B
  obtain ⟨KS, hKS, hSN⟩ := hSW C (A + C + 5)
  obtain ⟨KP, hKP, hPN⟩ := hPNT (A + 3) (by positivity)
  refine ⟨32 * KS + 4 * KP, by positivity, ?_⟩
  filter_upwards [hSN, hPN, wu140_low_scalar_envelopes C B,
    eventually_ge_atTop (8 : ℕ)] with N hS hP henv hN
  dsimp only at henv ⊢
  let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
  have hlog : 1 ≤ Real.log (N : ℝ) := wu140_one_le_log_of_eight_le hN
  have hlog0 : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlog
  have hX0 : 0 ≤ KS * (N : ℝ) / Real.log N ^ (A + C + 5) := by positivity
  have hlowPoint : ∀ d ∈ lowConductorSet N Q C, ∀ ψ : PrimitiveCharacter d,
      primitivePrefixAmplitude vonMangoldtIntegerCoeff N d ψ ≤
        KS * (N : ℝ) / Real.log N ^ (A + C + 5) := by
    intro d hd ψ
    apply hS (by omega) d
    · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1,
        (Finset.mem_filter.mp hd).2⟩
    · exact primitiveCharacter_ne_one_of_two_le
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1 ψ
  have hlow := lowConductorPhysical_le_of_primitivePrefix N Q C _ hX0 hlowPoint
  have hglobal := principalGlobal_add_chebyshevToLi_le_qOne N Q
  have hP' : globalPartialSummationSource N ≤
      KP * (N : ℝ) / Real.log N ^ (A + 3) := by
    convert hP (by omega) using 1
    rw [← Real.rpow_natCast]
    norm_num
  have hglobal0 : 0 ≤ globalPartialSummationSource N := by
    exact add_nonneg
      (mul_nonneg (discreteAbelAmplifierPrefixMax_nonneg N)
        (wu140_principalLambdaPrefixMaxError_one_nonneg N))
      (wu140_globalChebyshevToLiSourcePrefixMaxError_nonneg N)
  have habel4 : discreteAbelAmplifierPrefixMax N ≤ 4 := by
    refine (discreteAbelAmplifierPrefixMax_le_two_inv_log_two N).trans ?_
    have hlt : (1 / 2 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    have hinv : (Real.log 2)⁻¹ < 2 := by
      rw [inv_eq_one_div, one_div_lt (Real.log_pos (by norm_num)) (by norm_num)]
      norm_num
      exact hlt
    linarith
  have hlowPay :
      2 * discreteAbelAmplifierPrefixMax N * lowConductorPhysical N Q C ≤
        32 * KS * (N : ℝ) / Real.log N ^ A := by
    have hlow0 : 0 ≤ lowConductorPhysical N Q C := by
      unfold lowConductorPhysical directConductorMeanOn
      apply Finset.sum_nonneg
      intro d hd
      apply mul_nonneg
      · unfold directConductorWeight
        positivity
      · exact Finset.sum_nonneg fun ψ _ =>
          primitivePrefixAmplitude_nonneg vonMangoldtIntegerCoeff N d ψ
    calc
      _ ≤ 2 * 4 * lowConductorPhysical N Q C := by gcongr
      _ ≤ 2 * 4 *
          (4 * Real.log N ^ (C + 2) *
            (KS * (N : ℝ) / Real.log N ^ (A + C + 5))) := by
              gcongr
              exact hlow.trans (mul_le_mul_of_nonneg_right henv.1 hX0)
      _ ≤ 32 * KS * (N : ℝ) / Real.log N ^ A := by
        rw [pow_add, pow_add]
        field_simp
        have hpowAC : 0 ≤ Real.log (N : ℝ) ^ (A + C) := by positivity
        have hlog3 : 1 ≤ Real.log (N : ℝ) ^ 3 := by
          exact one_le_pow₀ hlog
        have hpowmul : Real.log (N : ℝ) ^ C * Real.log (N : ℝ) ^ A =
            Real.log (N : ℝ) ^ (A + C) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          2 * 4 ^ 2 * Real.log (N : ℝ) ^ C * Real.log (N : ℝ) ^ A =
              32 * (Real.log (N : ℝ) ^ C * Real.log (N : ℝ) ^ A) := by ring
          _ = 32 * Real.log (N : ℝ) ^ (A + C) := by rw [hpowmul]
          _ ≤ 32 * (Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) ^ (A + C)) := by
            have hh : Real.log (N : ℝ) ^ (A + C) ≤
                Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) ^ (A + C) := by
              simpa using mul_le_mul_of_nonneg_right hlog3 hpowAC
            exact mul_le_mul_of_nonneg_left hh (by norm_num)
          _ = Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) ^ (A + C) * 32 := by ring
  have hglobalPay :
      discreteAbelAmplifierPrefixMax N * principalGlobalPhysical N Q +
          chebyshevToLiPhysical N Q ≤
        4 * KP * (N : ℝ) / Real.log N ^ A := by
    calc
      _ ≤ conductorHarmonicFactor Q ^ 2 * globalPartialSummationSource N := hglobal
      _ ≤ (4 * Real.log N ^ 2) *
          (KP * (N : ℝ) / Real.log N ^ (A + 3)) := by
            exact mul_le_mul henv.2 hP' hglobal0 (by positivity)
      _ ≤ 4 * KP * (N : ℝ) / Real.log N ^ A := by
        rw [pow_add]
        field_simp
        exact hlog
  change 2 * discreteAbelAmplifierPrefixMax N * lowConductorPhysical N Q C +
      discreteAbelAmplifierPrefixMax N * principalGlobalPhysical N Q +
      chebyshevToLiPhysical N Q ≤ _
  calc
    _ = (2 * discreteAbelAmplifierPrefixMax N * lowConductorPhysical N Q C) +
        (discreteAbelAmplifierPrefixMax N * principalGlobalPhysical N Q +
          chebyshevToLiPhysical N Q) := by ring
    _ ≤ 32 * KS * (N : ℝ) / Real.log N ^ A +
        4 * KP * (N : ℝ) / Real.log N ^ A := add_le_add hlowPay hglobalPay
    _ = (32 * KS + 4 * KP) * (N : ℝ) / Real.log N ^ A := by ring

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PointwisePrimitivePrefixAmplitudeBridge

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

theorem primitivePrefixAmplitude_le_of_pointwise_integerPrefix
    (a : ℤ → ℂ) (N q : ℕ) (ψ : PrimitiveCharacter q) (B : ℝ)
    (hpointwise : ∀ y : ℕ, y ≤ N →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) (y : ℤ),
        a n * ψ.1 (n : ZMod q)‖ ≤ B) :
    primitivePrefixAmplitude a N q ψ ≤ B := by
  have hB : 0 ≤ B := by
    have h0 := hpointwise 0 (Nat.zero_le N)
    simpa using h0
  have hmax : primitiveCharacterPrefixMaxSquare a 0 N q ψ ≤ B ^ 2 := by
    unfold primitiveCharacterPrefixMaxSquare
    apply Finset.max'_le
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hyN : y ≤ N := by
      simpa [Finset.mem_range] using hy
    unfold primitiveCharacterPrefixSquare
    simp only [zero_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpointwise y hyN) 2
  exact (sq_le_sq₀ (primitivePrefixAmplitude_nonneg a N q ψ) hB).mp
    ((primitivePrefixAmplitude_sq a N q ψ).trans_le hmax)

theorem primitivePrefixAmplitude_vonMangoldt_le_of_pointwise_lambdaCharacterPrefix
    (N q : ℕ) (ψ : PrimitiveCharacter q) (B : ℝ)
    (hpointwise : ∀ y : ℕ, y ≤ N →
      ‖lambdaCharacterPrefix y q ψ.1‖ ≤ B) :
    primitivePrefixAmplitude vonMangoldtIntegerCoeff N q ψ ≤ B := by
  apply primitivePrefixAmplitude_le_of_pointwise_integerPrefix
  intro y hy
  rw [← lambdaCharacterPrefix_eq_integerInterval]
  exact hpointwise y hy

theorem nonprincipalPrimitivePsiSiegelWalfiszSource_of_pointwise_lambdaCharacterPrefix
    (hpointwise :
      ∀ C D : ℕ, ∃ K : ℝ, 0 < K ∧
        ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N →
          ∀ d ∈ Finset.Icc 2 (logConductorThreshold N C),
            ∀ ψ : PrimitiveCharacter d, ψ.1 ≠ 1 →
              ∀ y : ℕ, y ≤ N →
                ‖lambdaCharacterPrefix y d ψ.1‖ ≤
                  K * (N : ℝ) / Real.log (N : ℝ) ^ D) :
    NonprincipalPrimitivePsiSiegelWalfiszSource := by
  intro C D
  obtain ⟨K, hK, hN⟩ := hpointwise C D
  refine ⟨K, hK, ?_⟩
  filter_upwards [hN] with N hN
  intro hN2 d hd ψ hψ
  exact primitivePrefixAmplitude_vonMangoldt_le_of_pointwise_lambdaCharacterPrefix
    N d ψ (K * (N : ℝ) / Real.log (N : ℝ) ^ D)
    (hN hN2 d hd ψ hψ)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVChosenSmallSquare

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

def standardBVBalancedSmallCutoff (N : ℕ) : ℕ :=
  Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ))

lemma standardBVBalancedSmallCutoff_le (N : ℕ) :
    standardBVBalancedSmallCutoff N ≤ N := by
  rcases N with _ | N
  · simp [standardBVBalancedSmallCutoff]
  · have hbase : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ N + 1 by omega)
    have hrpow : ((N + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      simpa using (Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (1 / 3 : ℝ) ≤ 1))
    have hfloor : (standardBVBalancedSmallCutoff (N + 1) : ℝ) ≤
        ((N + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
      exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    exact_mod_cast (hfloor.trans hrpow)

lemma standardBVBalancedSmallCutoff_cast_le_sqrt (N : ℕ) :
    (standardBVBalancedSmallCutoff N : ℝ) ≤ Real.sqrt N := by
  rcases N with _ | N
  · simp [standardBVBalancedSmallCutoff]
  · have hbase : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ N + 1 by omega)
    have hrpow : ((N + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
        ((N + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      exact Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ))
    have hfloor : (standardBVBalancedSmallCutoff (N + 1) : ℝ) ≤
        ((N + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
      exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    calc
      (standardBVBalancedSmallCutoff (N + 1) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := hfloor
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := hrpow
      _ = Real.sqrt (N + 1 : ℕ) := by rw [Real.sqrt_eq_rpow]

lemma highConductorSet_subset_Icc_one (N Q C : ℕ) :
    highConductorSet N Q C ⊆ Finset.Icc 1 Q := by
  intro d hd
  have hd' := (Finset.mem_filter.mp hd).1
  have hd2 := (Finset.mem_Icc.mp hd').1
  exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hd').2⟩

theorem standardBVSmall_squareLedger_energy_le (N Q C v : ℕ) (hQ : 0 < Q) :
    primitivePrefixSquareLedgerOn
        (vaughanSmallCoeff vaughanUnitIntegerCoeff v) N
        (highConductorSet N Q C) ≤
      (((Nat.log2 N + 1 : ℕ) : ℝ) ^ 2) * primitiveLargeSieveConstant N Q *
        ((v : ℝ) * Real.log ((v + 1 : ℕ) : ℝ) ^ 2) := by
  have hledger : primitivePrefixSquareLedgerOn
      (vaughanSmallCoeff vaughanUnitIntegerCoeff v) N (highConductorSet N Q C) ≤
      (((Nat.log2 N + 1 : ℕ) : ℝ) ^ 2) * primitiveLargeSieveConstant N Q *
        ∑ n ∈ Finset.Icc (1 : ℤ) N,
          ‖vaughanSmallCoeff vaughanUnitIntegerCoeff v n‖ ^ 2 := by
    unfold primitivePrefixSquareLedgerOn
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (highConductorSet_subset_Icc_one N Q C) ?_).trans ?_
    · intro d hd hnot
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ψ hψ =>
        primitiveCharacterPrefixMaxSquare_nonneg _ _ _ _ _)
    · simpa using weighted_primitive_prefix_maximal
        (vaughanSmallCoeff vaughanUnitIntegerCoeff v) 0 N Q hQ
  refine hledger.trans ?_
  apply mul_le_mul_of_nonneg_left
  · simpa using vaughanSmallCoeff_energy_le_v_mul_log_sq
      vaughanUnitIntegerCoeff N v 1 (by norm_num) (by
        intro n hn
        simp [vaughanUnitIntegerCoeff])
  · unfold primitiveLargeSieveConstant
    positivity

theorem standardBVSmall_weightedSquareLedger_le_log
    (N Q R C v : ℕ) (hN : 8 ≤ N) (hQpos : 0 < Q) (hQsq : Q ^ 2 ≤ N)
    (hvN : v ≤ N) (hvSqrt : (v : ℝ) ≤ Real.sqrt N) :
    (4 * discreteAbelAmplifierPrefixMax N * conductorHarmonicFactor Q ^ 2) ^ 2 *
        (3 * highConductorHarmonicFactor Q R *
          primitivePrefixSquareLedgerOn
            (vaughanSmallCoeff vaughanUnitIntegerCoeff v) N (highConductorSet N Q C)) ≤
      497664 * (15 + 4 / Real.log 2) * (N : ℝ) * Real.sqrt N *
        Real.log (N : ℝ) ^ 10 := by
  let cLS : ℝ := 15 + 4 / Real.log 2
  let P := 4 * discreteAbelAmplifierPrefixMax N * conductorHarmonicFactor Q ^ 2
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    have he1 : Real.exp 1 < (3 : ℝ) :=
      Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < N)).2
      (he1.trans_le (by exact_mod_cast (show 3 ≤ N by omega))) |>.le
  have hlogPos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le zero_lt_one hlog
  have hQone : 1 ≤ Q := hQpos
  have hQle : Q ≤ N := by
    calc
      Q = Q * 1 := by simp
      _ ≤ Q * Q := Nat.mul_le_mul_left Q (Nat.succ_le_iff.mpr hQpos)
      _ = Q ^ 2 := by ring
      _ ≤ N := hQsq
  have hH : conductorHarmonicFactor Q ≤ 2 * Real.log (N : ℝ) := by
    have hlogQ : Real.log (Q : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hQpos) (by exact_mod_cast hQle)
    exact (conductorHarmonicFactor_le Q).trans (by linarith)
  have hH0 : 0 ≤ conductorHarmonicFactor Q := conductorHarmonicFactor_nonneg Q
  have hHH : highConductorHarmonicFactor Q R ≤ 2 * Real.log (N : ℝ) :=
    (highConductorHarmonicFactor_le Q R).trans hH
  have hHH0 : 0 ≤ highConductorHarmonicFactor Q R := by
    unfold highConductorHarmonicFactor
    positivity
  have habel : discreteAbelAmplifierPrefixMax N ≤ 3 := by
    refine (discreteAbelAmplifierPrefixMax_le_two_inv_log_two N).trans ?_
    have htwo : (2 / 3 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    rw [mul_inv_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith
  have hP : P ^ 2 ≤ 144 * conductorHarmonicFactor Q ^ 4 := by
    have hP1 : P ≤ 12 * conductorHarmonicFactor Q ^ 2 := by
      dsimp [P]
      nlinarith [habel, sq_nonneg (conductorHarmonicFactor Q)]
    have hP0 : 0 ≤ P := by
      dsimp [P]
      exact mul_nonneg
        (mul_nonneg (by norm_num) (discreteAbelAmplifierPrefixMax_nonneg N))
        (sq_nonneg _)
    calc
      P ^ 2 ≤ (12 * conductorHarmonicFactor Q ^ 2) ^ 2 :=
        pow_le_pow_left₀ hP0 hP1 2
      _ = 144 * conductorHarmonicFactor Q ^ 4 := by ring
  have hHpow4 : conductorHarmonicFactor Q ^ 4 ≤ (2 * Real.log (N : ℝ)) ^ 4 := by
    exact pow_le_pow_left₀ (conductorHarmonicFactor_nonneg Q) hH 4
  have hlog2N : (Nat.log2 N : ℝ) ≤ 2 * Real.log (N : ℝ) :=
    natLog2_cast_le_two_log (by omega)
  have hlog2N1 : ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    push_cast
    linarith only [hlog2N, hlog]
  have hlog2Sq : (((Nat.log2 N + 1 : ℕ) : ℝ) ^ 2) ≤ 9 * Real.log (N : ℝ) ^ 2 := by
    calc
      (((Nat.log2 N + 1 : ℕ) : ℝ) ^ 2) ≤ (3 * Real.log (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlog2N1 2
      _ = 9 * Real.log (N : ℝ) ^ 2 := by ring
  have hlogv : Real.log ((v + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hv1 : v + 1 ≤ N + 1 := Nat.succ_le_succ hvN
    have hlogvN1 : Real.log ((v + 1 : ℕ) : ℝ) ≤ Real.log (N + 1 : ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hv1)
    have hN1 : N + 1 ≤ N * N := by
      have hN2 : 2 ≤ N := by omega
      calc
        N + 1 ≤ 2 * N := by omega
        _ ≤ N * N := by nlinarith
    have hlogN1 : Real.log (N + 1 : ℕ) ≤ 2 * Real.log (N : ℝ) := by
      calc
        Real.log (N + 1 : ℕ) ≤ Real.log (N * N : ℕ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hN1)
        _ = 2 * Real.log (N : ℝ) := by
          rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
          ring
    exact hlogvN1.trans hlogN1
  have hvLogSq : (v : ℝ) * Real.log ((v + 1 : ℕ) : ℝ) ^ 2 ≤
      4 * Real.sqrt N * Real.log (N : ℝ) ^ 2 := by
    have hlogvSq : Real.log ((v + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * Real.log (N : ℝ) ^ 2 := by
      have hlogv0 : 0 ≤ Real.log ((v + 1 : ℕ) : ℝ) := by
        exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ v + 1 by omega))
      calc
        Real.log ((v + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlogv0 hlogv 2
        _ = 4 * Real.log (N : ℝ) ^ 2 := by ring
    calc
      (v : ℝ) * Real.log ((v + 1 : ℕ) : ℝ) ^ 2 ≤
          Real.sqrt N * Real.log ((v + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hvSqrt (sq_nonneg _)
      _ ≤ Real.sqrt N * (4 * Real.log (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hlogvSq (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt N * Real.log (N : ℝ) ^ 2 := by ring
  have hPLC : primitiveLargeSieveConstant N Q ≤ cLS * (N : ℝ) * Real.log (N : ℝ) := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hQsqR : (Q : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hQsq
    have hQsq1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast (one_le_pow₀ hQone)
    have hceil := (Nat.ceil_lt_add_one
      (div_nonneg (Real.log_nonneg hQsq1) hlog2.le)).le
    have hlogQ := Real.log_le_log (by positivity : (0 : ℝ) < (Q : ℝ) ^ 2) hQsqR
    have hcoef :
        2 * (Nat.ceil (Real.log ((Q : ℝ) ^ 2) / Real.log 2) : ℝ) + 12 ≤
          (4 / Real.log 2) * Real.log (N : ℝ) + 14 := by
      have hquot := (div_le_div_iff_of_pos_right hlog2).2 hlogQ
      have hquot0 : 0 ≤ Real.log (N : ℝ) / Real.log 2 := by positivity
      calc
        _ ≤ 4 * (Real.log (N : ℝ) / Real.log 2) + 14 := by
          linarith only [hceil, hquot, hquot0]
        _ = _ := by ring
    unfold primitiveLargeSieveConstant
    calc
      (N : ℝ) +
          (2 * (Nat.ceil (Real.log ((Q : ℝ) ^ 2) / Real.log 2) : ℝ) + 12) * (Q : ℝ) ^ 2
          ≤ (N : ℝ) + ((4 / Real.log 2) * Real.log (N : ℝ) + 14) * N := by
            gcongr
      _ ≤ cLS * (N : ℝ) * Real.log (N : ℝ) := by
        dsimp [cLS]
        nlinarith only [mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hlog)]
  have hPLC0 : 0 ≤ primitiveLargeSieveConstant N Q := by
    unfold primitiveLargeSieveConstant
    positivity
  have hledger := standardBVSmall_squareLedger_energy_le N Q C v hQpos
  calc
    P ^ 2 * (3 * highConductorHarmonicFactor Q R *
        primitivePrefixSquareLedgerOn
          (vaughanSmallCoeff vaughanUnitIntegerCoeff v) N (highConductorSet N Q C))
        ≤ P ^ 2 * (3 * highConductorHarmonicFactor Q R *
          ((((Nat.log2 N + 1 : ℕ) : ℝ) ^ 2) * primitiveLargeSieveConstant N Q *
            ((v : ℝ) * Real.log ((v + 1 : ℕ) : ℝ) ^ 2))) := by
              gcongr
    _ ≤ (144 * (2 * Real.log (N : ℝ)) ^ 4) *
        (3 * (2 * Real.log (N : ℝ)) *
          (9 * Real.log (N : ℝ) ^ 2 * (cLS * (N : ℝ) * Real.log (N : ℝ)) *
            (4 * Real.sqrt N * Real.log (N : ℝ) ^ 2))) := by
              have hPlog := hP.trans (mul_le_mul_of_nonneg_left hHpow4 (by norm_num))
              gcongr
    _ = 497664 * cLS * (N : ℝ) * Real.sqrt N * Real.log (N : ℝ) ^ 10 := by ring

theorem standardBVSmall_weightedSquareLedger_payable
    (cutoff : ℕ → ℕ)
    (hcutoff : ∀ᶠ N : ℕ in Filter.atTop,
      cutoff N ≤ standardBVBalancedSmallCutoff N)
    (A κ B C : ℕ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
        let R := logConductorThreshold N C
        let P := 4 * discreteAbelAmplifierPrefixMax N * conductorHarmonicFactor Q ^ 2
        let X := (N : ℝ) / Real.log N ^ (A + κ)
        P ^ 2 * (3 * highConductorHarmonicFactor Q R *
            primitivePrefixSquareLedgerOn
              (vaughanSmallCoeff vaughanUnitIntegerCoeff
                (cutoff N)) N
              (highConductorSet N Q C)) ≤ (K₀ * X) ^ 2 := by
  let M : ℝ := 497664 * (15 + 4 / Real.log 2)
  let K₀ : ℝ := Real.sqrt M + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : M ≤ K₀ ^ 2 := by
    dsimp [K₀]
    nlinarith only [Real.sq_sqrt hM, Real.sqrt_nonneg M]
  refine ⟨K₀, by positivity, ?_⟩
  filter_upwards [hcutoff, eventually_ge_atTop (8 : ℕ),
    log_pow_le_sqrt_eventually (10 + 2 * (A + κ)),
    log_pow_le_sqrt_eventually B] with N hcut hN hlogPay hcutGrow
  dsimp only
  let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
  have hlogPos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hQone : 1 ≤ Q := by
    dsimp [Q, MathlibNt.SieveTheory.LiuWeight.panModulusCutoff]
    have hdenPos : 0 < Real.log (N : ℝ) ^ (B : ℝ) := by
      simpa [Real.rpow_natCast] using pow_pos hlogPos B
    have hcutGrow' : Real.log (N : ℝ) ^ (B : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      simpa [Real.sqrt_eq_rpow, Real.rpow_natCast] using hcutGrow
    apply Nat.le_floor
    simpa only [Nat.cast_one] using (one_le_div₀ hdenPos).2 hcutGrow'
  have hQpos : 0 < Q := by omega
  have hQsq : Q ^ 2 ≤ N := by
    simpa [Q] using MathlibNt.SieveTheory.LiuWeight.panModulusCutoff_sq_le
      N (B : ℝ) (by omega) (by positivity : 0 ≤ (B : ℝ))
  have hvN := hcut.trans (standardBVBalancedSmallCutoff_le N)
  have hvSqrt : (cutoff N : ℝ) ≤ Real.sqrt N :=
    (Nat.cast_le.mpr hcut).trans (standardBVBalancedSmallCutoff_cast_le_sqrt N)
  have htop := standardBVSmall_weightedSquareLedger_le_log N Q
    (logConductorThreshold N C) C (cutoff N) hN hQpos hQsq hvN hvSqrt
  have hlogDiv : Real.log (N : ℝ) ^ 10 ≤
      Real.sqrt N / Real.log N ^ (2 * (A + κ)) := by
    apply (le_div_iff₀ (pow_pos hlogPos _)).2
    simpa only [pow_add] using hlogPay
  refine htop.trans ?_
  calc
    M * (N : ℝ) * Real.sqrt N * Real.log (N : ℝ) ^ 10
        ≤ M * (N : ℝ) * Real.sqrt N *
          (Real.sqrt N / Real.log N ^ (2 * (A + κ))) := by gcongr
    _ = M * ((N : ℝ) ^ 2 / Real.log N ^ (2 * (A + κ))) := by
      calc
        _ = M * ((N : ℝ) * (Real.sqrt N * Real.sqrt N) /
            Real.log N ^ (2 * (A + κ))) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]; ring
    _ ≤ K₀ ^ 2 * ((N : ℝ) ^ 2 / Real.log N ^ (2 * (A + κ))) := by gcongr
    _ = (K₀ * ((N : ℝ) / Real.log N ^ (A + κ))) ^ 2 := by ring

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.StandardBVHighActualVaughanRows

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

lemma highConductorSet_eq_interval (N Q C : ℕ)
    (hR : 1 ≤ logConductorThreshold N C) :
    highConductorSet N Q C =
      Finset.Icc (logConductorThreshold N C + 1) Q := by
  ext d
  simp only [highConductorSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, hdQ⟩, hRd⟩
    exact ⟨Nat.add_one_le_iff.mpr hRd, hdQ⟩
  · rintro ⟨hRd, hdQ⟩
    exact ⟨⟨by omega, hdQ⟩, Nat.add_one_le_iff.mp hRd⟩

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVBlockL1WeightedPrimitive

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

theorem apNormalizedPrimitiveMeanOn_high_le_of_square_payment
    (a : ℤ → ℂ) (N Q C : ℕ) (P Z : ℝ)
    (hR : 1 ≤ logConductorThreshold N C) (hZ : 0 ≤ Z)
    (hpay : P ^ 2 * (3 * highConductorHarmonicFactor Q
        (logConductorThreshold N C) *
        primitivePrefixSquareLedgerOn a N (highConductorSet N Q C)) ≤ Z ^ 2) :
    P * apNormalizedPrimitiveMeanOn a N (highConductorSet N Q C) ≤ Z := by
  have hcard : ∀ d ∈ Finset.Icc (logConductorThreshold N C + 1) Q,
      Fintype.card (PrimitiveCharacter d) ≤ d.totient := by
    intro d hd
    exact card_primitiveCharacter_le_totient d (by
      have hdR := (Finset.mem_Icc.mp hd).1
      omega)
  have hc := apNormalizedPrimitiveMeanOn_high_sq_le a N Q
    (logConductorThreshold N C) hcard
  rw [← highConductorSet_eq_interval N Q C hR] at hc
  have hw := mul_le_mul_of_nonneg_left hc (sq_nonneg P)
  apply le_of_sq_le_sq _ hZ
  nlinarith only [hw, hpay,
    sq_nonneg (P * apNormalizedPrimitiveMeanOn a N (highConductorSet N Q C))]

theorem productionAbelConductorEnvelope_le_logPow_two (B N : ℕ) (hN : 3 ≤ N) :
    let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
    4 * discreteAbelAmplifierPrefixMax N * conductorHarmonicFactor Q ^ 2 ≤
      48 * Real.log (N : ℝ) ^ 2 := by
  dsimp only
  let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    have he1 : Real.exp 1 < (3 : ℝ) :=
      Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < N)).2
      (he1.trans_le (by exact_mod_cast hN)) |>.le
  have habel : discreteAbelAmplifierPrefixMax N ≤ 3 := by
    refine (discreteAbelAmplifierPrefixMax_le_two_inv_log_two N).trans ?_
    have htwo : (2 / 3 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    rw [mul_inv_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith
  by_cases hQ0 : Q = 0
  · simp [Q, hQ0, conductorHarmonicFactor]
    exact pow_nonneg (zero_le_one.trans hlog) 2
  · have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ0
    have hQsq : Q ^ 2 ≤ N := by
      simpa [Q] using MathlibNt.SieveTheory.LiuWeight.panModulusCutoff_sq_le
        N (B : ℝ) (by omega) (by positivity : 0 ≤ (B : ℝ))
    have hQle : Q ≤ N := by
      calc
        Q = Q * 1 := by simp
        _ ≤ Q * Q := Nat.mul_le_mul_left Q (Nat.succ_le_iff.mpr hQpos)
        _ = Q ^ 2 := by ring
        _ ≤ N := hQsq
    have hlogQ : Real.log (Q : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hQpos) (by exact_mod_cast hQle)
    have hH : conductorHarmonicFactor Q ≤ 2 * Real.log (N : ℝ) :=
      (conductorHarmonicFactor_le Q).trans (by linarith)
    have hH0 : 0 ≤ conductorHarmonicFactor Q := conductorHarmonicFactor_nonneg Q
    calc
      _ ≤ 4 * 3 * (2 * Real.log (N : ℝ)) ^ 2 := by gcongr
      _ = 48 * Real.log (N : ℝ) ^ 2 := by ring

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVAdaptiveSmallCutoff

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

set_option maxHeartbeats 3000000 in

theorem standardBVSmall_squareLedger_payable_of_le_balanced
    (cutoff : ℕ → ℕ)
    (hcutoff : ∀ᶠ N : ℕ in Filter.atTop,
      cutoff N ≤ standardBVBalancedSmallCutoff N)
    (A κ B C : ℕ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        let Q := MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N (B : ℝ)
        let R := logConductorThreshold N C
        let P := 4 * discreteAbelAmplifierPrefixMax N * conductorHarmonicFactor Q ^ 2
        let X := (N : ℝ) / Real.log N ^ (A + κ)
        P ^ 2 * (3 * highConductorHarmonicFactor Q R *
            primitivePrefixSquareLedgerOn
              (vaughanSmallCoeff vaughanUnitIntegerCoeff
                (cutoff N)) N
              (highConductorSet N Q C)) ≤ (K₀ * X) ^ 2 := by
  exact standardBVSmall_weightedSquareLedger_payable cutoff hcutoff A κ B C

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.ProductionVaughanTypeIIAspectSafeBlockL1

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def apNormalizedVaughanActualCollectedShellMeanOn
    (N u v k l : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, ((q.totient : ℝ)⁻¹) *
    ∑ χ : PrimitiveCharacter q,
      Real.sqrt (vaughanCanonicalCollectedPrefixMaxSquare N u v k l q χ)

theorem apNormalizedVaughanActualCollectedShellMeanOn_le_inv_mul_weightedMean
    (N u v k l i : ℕ) (S : Finset ℕ) (hi : 0 < i)
    (hlevels : ∀ q ∈ S, i ≤ q) :
    apNormalizedVaughanActualCollectedShellMeanOn N u v k l S ≤
      (1 / (i : ℝ)) *
        vaughanActualCanonicalCollectedShellWeightedMean N u v k l S := by
  unfold apNormalizedVaughanActualCollectedShellMeanOn
    vaughanActualCanonicalCollectedShellWeightedMean
    vaughanActualCanonicalCollectedShellAmplitude
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hq0 : 0 < q := hi.trans_le (hlevels q hq)
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq0
  have hsum : 0 ≤ ∑ χ : PrimitiveCharacter q,
      Real.sqrt (vaughanCanonicalCollectedPrefixMaxSquare N u v k l q χ) := by
    positivity
  have hinv : (1 / (q : ℝ)) ≤ 1 / (i : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hi)
      (by exact_mod_cast hlevels q hq)
  calc
    ((q.totient : ℝ)⁻¹) *
        (∑ χ : PrimitiveCharacter q,
          Real.sqrt (vaughanCanonicalCollectedPrefixMaxSquare N u v k l q χ)) =
      (1 / (q : ℝ)) *
        (((q : ℝ) / (q.totient : ℝ)) *
          (∑ χ : PrimitiveCharacter q,
            Real.sqrt (vaughanCanonicalCollectedPrefixMaxSquare N u v k l q χ))) := by
        field_simp
    _ ≤ (1 / (i : ℝ)) *
        (((q : ℝ) / (q.totient : ℝ)) *
          (∑ χ : PrimitiveCharacter q,
            Real.sqrt (vaughanCanonicalCollectedPrefixMaxSquare N u v k l q χ))) := by
      exact mul_le_mul_of_nonneg_right hinv
        (mul_nonneg (div_nonneg (by positivity) (by positivity)) hsum)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.ProductionVaughanTypeIIAllAspectBlockScalar

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

set_option maxHeartbeats 1600000 in

private lemma wu174_allAspect_log_ge_two (N : ℕ) (hN : 9 ≤ N) :
    2 ≤ Real.log (4 * N + 4 : ℕ) := by
  have harg : (16 : ℝ) ≤ (4 * N + 4 : ℕ) := by
    exact_mod_cast (show 16 ≤ 4 * N + 4 by omega)
  have hlog : Real.log (16 : ℝ) ≤ Real.log (4 * N + 4 : ℕ) :=
    Real.log_le_log (by norm_num) harg
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [hlog16] at hlog
  nlinarith [Real.log_two_gt_d9]

set_option maxHeartbeats 1600000 in

private lemma wu174_allAspect_qFactor_le
    (N i : ℕ) (hN : 9 ≤ N) (hi : 0 < i) (h2i : 2 * i ≤ N) :
    primitiveBilinearQFactor (2 * i) ≤ 15 * Real.log (4 * N + 4 : ℕ) := by
  let L := Real.log (4 * N + 4 : ℕ)
  have hQ : 0 < 2 * i := Nat.mul_pos (by omega) hi
  have hQ1 : 1 ≤ 2 * i := hQ
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogpow : Real.log (((2 * i : ℕ) : ℝ) ^ 2) =
      2 * Real.log ((2 * i : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogpow0 : 0 ≤ Real.log (((2 * i : ℕ) : ℝ) ^ 2) := by
    rw [hlogpow]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hQ1))
  have harg0 : 0 ≤ Real.log (((2 * i : ℕ) : ℝ) ^ 2) / Real.log 2 :=
    div_nonneg hlogpow0 hlog2pos.le
  have hceil := (Nat.ceil_lt_add_one harg0).le
  have hratio : Real.log (((2 * i : ℕ) : ℝ) ^ 2) / Real.log 2 ≤
      2 * Real.log (((2 * i : ℕ) : ℝ) ^ 2) := by
    apply (div_le_iff₀ hlog2pos).2
    nlinarith
  have hlogQL : Real.log ((2 * i : ℕ) : ℝ) ≤ L := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (h2i.trans (show N ≤ 4 * N + 4 by omega))
  have hlogpowL : Real.log (((2 * i : ℕ) : ℝ) ^ 2) ≤ 2 * L := by
    rw [hlogpow]
    linarith
  have hceilL :
      (Nat.ceil (Real.log (((2 * i : ℕ) : ℝ) ^ 2) / Real.log 2) : ℝ) ≤
        4 * L + 1 := hceil.trans (by linarith)
  have hL2 : 2 ≤ L := wu174_allAspect_log_ge_two N hN
  unfold primitiveBilinearQFactor
  linarith

set_option maxHeartbeats 1600000 in

private lemma wu174_allAspect_active_geometry
    (N u v k l : ℕ)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    1 ≤ vaughanTypeIIRectangularX N k ∧
    vaughanTypeIIRectangularT N k l ≤ vaughanTypeIIRectangularX N k ∧
    vaughanTypeIIRectangularD k * vaughanTypeIIRectangularX N k ≤ N := by
  have hcorner := (mem_vaughanTypeIIActiveCanonicalRectangles.mp hactive).2
  have hl : 2 ^ l ≤ N / 2 ^ k :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ k)).2
      (by simpa [mul_comm] using hcorner)
  constructor
  · simpa [vaughanTypeIIRectangularX] using
      (show 1 ≤ N / 2 ^ k from
        (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))).trans hl)
  constructor
  · unfold vaughanTypeIIRectangularT vaughanTypeIIRectangularX
    have hlone : 1 ≤ 2 ^ l :=
      Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    omega
  · simpa [vaughanTypeIIRectangularD, vaughanTypeIIRectangularX] using
      Nat.mul_div_le N (2 ^ k)

set_option maxHeartbeats 1600000 in

private lemma wu174_allAspect_shell_lower_bounds
    (N u v k l : ℕ)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    u + 1 ≤ 2 * vaughanTypeIIRectangularD k ∧
    v + 1 ≤ 2 * 2 ^ l := by
  have hrect := (mem_vaughanTypeIIActiveCanonicalRectangles.mp hactive).1
  rw [vaughanCanonicalDyadicRectangles, Finset.mem_product] at hrect
  have hk := hrect.1
  have hl := hrect.2
  rw [mem_vaughanCanonicalDyadicBases_iff] at hk hl
  obtain ⟨d, hd, -⟩ := hk
  obtain ⟨e, he, -⟩ := hl
  have hdmem := mem_vaughanCanonicalDyadicBlock.mp hd
  have hemel := mem_vaughanCanonicalDyadicBlock.mp he
  have hdpow := (vaughanCanonicalDyadicBlock_pow_bounds hd).2
  have hepow := (vaughanCanonicalDyadicBlock_pow_bounds he).2
  constructor
  · unfold vaughanTypeIIRectangularD
    rw [pow_succ] at hdpow
    have hu' : u + 1 ≤ d := by omega
    exact hu'.trans (by simpa [mul_comm] using hdpow.le)
  · rw [pow_succ] at hepow
    have hv' : v + 1 ≤ e := by omega
    exact hv'.trans (by simpa [mul_comm] using hepow.le)

set_option maxHeartbeats 1600000 in

private lemma wu174_allAspect_smoothing_le (N : ℕ) (hN : 9 ≤ N) :
    1 / 2 + (14 * Real.log ((2 * N : ℕ) : ℝ) + 4) / Real.pi ≤
      8 * Real.log (4 * N + 4 : ℕ) := by
  let L := Real.log (4 * N + 4 : ℕ)
  have hL2 : 2 ≤ L := wu174_allAspect_log_ge_two N hN
  have hlog0 : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
  have hlogL : Real.log ((2 * N : ℕ) : ℝ) ≤ L := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2 * N ≤ 4 * N + 4 by omega)
  have hdiv : (14 * Real.log ((2 * N : ℕ) : ℝ) + 4) / Real.pi ≤
      (14 * L + 4) / 3 := by
    apply (div_le_iff₀ Real.pi_pos).2
    have hnum : 0 ≤ 14 * L + 4 := by positivity
    nlinarith [Real.pi_gt_three]
  linarith

set_option maxHeartbeats 1600000 in

theorem vaughanTypeIIRectangularRexp_le_expanded_allAspect
    (N Q u v k l : ℕ) (hQ : 0 < Q)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    vaughanTypeIIRectangularRexp N k l Q ≤
      Real.sqrt (27 * Real.log (vaughanTypeIIRectangularX N k + 1 : ℕ) ^ 5) *
        ((vaughanTypeIIRectangularD k : ℝ) * vaughanTypeIIRectangularX N k +
          primitiveBilinearQFactor Q * Q *
            ((vaughanTypeIIRectangularD k : ℝ) *
                Real.sqrt (vaughanTypeIIRectangularX N k) +
              (vaughanTypeIIRectangularX N k : ℝ) *
                Real.sqrt (vaughanTypeIIRectangularD k)) +
          primitiveBilinearQFactor Q ^ 2 * (Q : ℝ) ^ 2 *
            Real.sqrt (vaughanTypeIIRectangularD k) *
            Real.sqrt (vaughanTypeIIRectangularX N k)) := by
  let d : ℝ := vaughanTypeIIRectangularD k
  let x : ℝ := vaughanTypeIIRectangularX N k
  let t : ℝ := vaughanTypeIIRectangularT N k l
  let q : ℝ := Q
  let c : ℝ := primitiveBilinearQFactor Q
  let z : ℝ := Real.log (vaughanTypeIIRectangularX N k + 1 : ℕ) ^ 5
  let rd := Real.sqrt d
  let rx := Real.sqrt x
  have hd : 0 ≤ d := by positivity
  have hx : 0 ≤ x := by positivity
  have ht : 0 ≤ t := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hc : 1 ≤ c := by simpa [c] using one_le_primitiveBilinearQFactor Q
  have hc0 : 0 ≤ c := by linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have htx : t ≤ x := by
    dsimp [t, x]
    exact_mod_cast (wu174_allAspect_active_geometry N u v k l hactive).2.1
  have hrd : 0 ≤ rd := Real.sqrt_nonneg _
  have hrx : 0 ≤ rx := Real.sqrt_nonneg _
  have hrd2 : rd ^ 2 = d := Real.sq_sqrt hd
  have hrx2 : rx ^ 2 = x := Real.sq_sqrt hx
  have hLSD : largeSieveBound (vaughanTypeIIRectangularD k)
      (1 / (Q : ℝ) ^ 2) = d + c * q ^ 2 := by
    simpa only [vaughanBilinearLargeSieveConstant, d, q, c,
      primitiveBilinearQFactor] using
      vaughanBilinearLargeSieveConstant_eq_explicit
        (vaughanTypeIIRectangularD k) Q hQ
  have hLST : largeSieveBound (vaughanTypeIIRectangularT N k l)
      (1 / (Q : ℝ) ^ 2) = t + c * q ^ 2 := by
    simpa only [vaughanBilinearLargeSieveConstant, t, q, c,
      primitiveBilinearQFactor] using
      vaughanBilinearLargeSieveConstant_eq_explicit
        (vaughanTypeIIRectangularT N k l) Q hQ
  let B : ℝ := d * x + c * q * (d * rx + x * rd) + c ^ 2 * q ^ 2 * rd * rx
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hdmaj : d + c * q ^ 2 ≤ (rd + c * q) ^ 2 := by
    rw [show d = rd ^ 2 by rw [hrd2]]
    nlinarith [mul_nonneg hc0 hq0, sq_nonneg (c - 1)]
  have hxmaj : x + c * q ^ 2 ≤ (rx + c * q) ^ 2 := by
    rw [show x = rx ^ 2 by rw [hrx2]]
    nlinarith [mul_nonneg hc0 hq0, sq_nonneg (c - 1)]
  have hcore : d * x * (d + c * q ^ 2) * (t + c * q ^ 2) ≤ B ^ 2 := by
    have htmaj : t + c * q ^ 2 ≤ x + c * q ^ 2 := add_le_add htx le_rfl
    calc
      _ ≤ d * x * (d + c * q ^ 2) * (x + c * q ^ 2) := by gcongr
      _ ≤ d * x * (rd + c * q) ^ 2 * (rx + c * q) ^ 2 := by gcongr
      _ = B ^ 2 := by dsimp [B]; rw [← hrd2, ← hrx2]; ring
  have hrad1 : 0 ≤ (d + c * q ^ 2) * d := by positivity
  have hrad2 : 0 ≤ (t + c * q ^ 2) * (27 * x * z) := by positivity
  have hradZ : 0 ≤ 27 * z := by positivity
  unfold vaughanTypeIIRectangularRexp vaughanTypeIIRectangularEright at ⊢
  rw [hLSD, hLST]
  change Real.sqrt ((d + c * q ^ 2) * d) *
      Real.sqrt ((t + c * q ^ 2) * (27 * x * z)) ≤ Real.sqrt (27 * z) * B
  have hlhs : 0 ≤ Real.sqrt ((d + c * q ^ 2) * d) *
      Real.sqrt ((t + c * q ^ 2) * (27 * x * z)) := by positivity
  have hrhs : 0 ≤ Real.sqrt (27 * z) * B := by positivity
  have hsq :
      (Real.sqrt ((d + c * q ^ 2) * d) *
        Real.sqrt ((t + c * q ^ 2) * (27 * x * z))) ^ 2 ≤
      (Real.sqrt (27 * z) * B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad1, Real.sq_sqrt hrad2,
      mul_pow, Real.sq_sqrt hradZ]
    calc
      _ = 27 * z * (d * x * (d + c * q ^ 2) * (t + c * q ^ 2)) := by ring
      _ ≤ 27 * z * B ^ 2 := mul_le_mul_of_nonneg_left hcore (by positivity)
  exact le_of_sq_le_sq hsq hrhs

set_option maxHeartbeats 1600000 in

private lemma wu174_allAspect_root_log_le
    (N u v k l : ℕ) (hN : 9 ≤ N)
    (_hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    Real.sqrt (27 * Real.log (vaughanTypeIIRectangularX N k + 1 : ℕ) ^ 5) ≤
      6 * Real.log (4 * N + 4 : ℕ) ^ 3 := by
  let L := Real.log (4 * N + 4 : ℕ)
  let LX := Real.log (vaughanTypeIIRectangularX N k + 1 : ℕ)
  have hLX0 : 0 ≤ LX := by
    exact Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ vaughanTypeIIRectangularX N k + 1 by omega))
  have hXL : vaughanTypeIIRectangularX N k + 1 ≤ 4 * N + 4 := by
    calc
      vaughanTypeIIRectangularX N k + 1 ≤ N + 1 :=
        Nat.add_le_add_right (by
          unfold vaughanTypeIIRectangularX
          exact Nat.div_le_self N (2 ^ k)) 1
      _ ≤ 4 * N + 4 := by omega
  have hLXL : LX ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hXL)
  have hL2 : 2 ≤ L := wu174_allAspect_log_ge_two N hN
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · calc
      27 * LX ^ 5 ≤ 27 * L ^ 5 := by gcongr
      _ ≤ (6 * L ^ 3) ^ 2 := by
        have hL0 : 0 ≤ L := by linarith
        nlinarith [mul_nonneg (pow_nonneg hL0 5) (sub_nonneg.mpr hL2)]

set_option maxHeartbeats 1600000 in

private lemma wu174_allAspect_L1exp_le
    (N u v k l : ℕ) (hN : 9 ≤ N)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    vaughanTypeIIRectangularL1exp N k l ≤
      8 * (N : ℝ) * Real.log (4 * N + 4 : ℕ) ^ 3 := by
  let L := Real.log (4 * N + 4 : ℕ)
  let X := vaughanTypeIIRectangularX N k
  let D := vaughanTypeIIRectangularD k
  let T := vaughanTypeIIRectangularT N k l
  have hg := wu174_allAspect_active_geometry N u v k l hactive
  have hTX : (T : ℝ) ≤ X := by exact_mod_cast hg.2.1
  have hDX : (D : ℝ) * X ≤ N := by exact_mod_cast hg.2.2
  have hlog0 : 0 ≤ Real.log (X + 1 : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ X + 1 by omega))
  have hlogL : Real.log (X + 1 : ℕ) ≤ L := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show X + 1 ≤ 4 * N + 4 by
      calc
        X + 1 ≤ N + 1 := Nat.add_le_add_right (by
          dsimp [X]
          unfold vaughanTypeIIRectangularX
          exact Nat.div_le_self N (2 ^ k)) 1
        _ ≤ 4 * N + 4 := by omega)
  have hL2 : 2 ≤ L := wu174_allAspect_log_ge_two N hN
  have hsqrtD : Real.sqrt ((D : ℝ) * D) = D := by
    rw [show (D : ℝ) * D = (D : ℝ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  unfold vaughanTypeIIRectangularL1exp vaughanTypeIIRectangularEright
  change Real.sqrt ((D : ℝ) * D) *
      Real.sqrt ((T : ℝ) * (27 * (X : ℝ) * Real.log (X + 1 : ℕ) ^ 5)) ≤ _
  rw [hsqrtD]
  have hroot : Real.sqrt ((T : ℝ) *
      (27 * (X : ℝ) * Real.log (X + 1 : ℕ) ^ 5)) ≤ 8 * X * L ^ 3 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · calc
        _ ≤ (X : ℝ) * (27 * X * L ^ 5) := by gcongr
        _ ≤ (8 * X * L ^ 3) ^ 2 := by
          have hL0 : 0 ≤ L := by linarith
          nlinarith [mul_nonneg (sq_nonneg (X : ℝ)) (pow_nonneg hL0 5)]
  calc
    _ ≤ D * (8 * X * L ^ 3) := mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = (8 * L ^ 3) * (D * X) := by ring
    _ ≤ (8 * L ^ 3) * N := mul_le_mul_of_nonneg_left hDX (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in

private lemma wu174_allAspect_sharpTerm_le
    (N Q C u v k l i : ℕ) (G : ProductionConductorBlockGeometry N Q C)
    (hN : 9 ≤ N) (hi : 0 < i)
    (hcell : G.cell i ⊆ Finset.Ioc i (2 * i))
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    (1 / (i : ℝ)) * ((8 / (Real.pi * ((2 * N : ℕ) : ℝ))) *
      vaughanTypeIIRectangularL1exp N k l * weightedPrimitiveFamilyMass (G.cell i)) ≤
      32 * (i : ℝ) * Real.log (4 * N + 4 : ℕ) ^ 3 := by
  let L := Real.log (4 * N + 4 : ℕ)
  have hS : G.cell i ⊆ Finset.Icc 1 (2 * i) := by
    intro q hq
    have h := Finset.mem_Ioc.mp (hcell hq)
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have hm := weightedPrimitiveFamilyMass_le_triangular (2 * i) (G.cell i) hS
  have hm' : weightedPrimitiveFamilyMass (G.cell i) ≤ 3 * (i : ℝ) ^ 2 := by
    calc
      _ ≤ ((2 * i : ℕ) : ℝ) * (((2 * i : ℕ) : ℝ) + 1) / 2 := hm
      _ ≤ 3 * (i : ℝ) ^ 2 := by
        push_cast
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
        nlinarith
  have hL1 := wu174_allAspect_L1exp_le N u v k l hN hactive
  have hcoef : 8 / (Real.pi * ((2 * N : ℕ) : ℝ)) ≤ 4 / (3 * (N : ℝ)) := by
    push_cast
    apply (div_le_div_iff₀ (mul_pos Real.pi_pos (by positivity))
      (mul_pos (by norm_num) (by exact_mod_cast (show 0 < N by omega)))).2
    nlinarith [Real.pi_gt_three]
  calc
    _ ≤ (1 / (i : ℝ)) * ((4 / (3 * (N : ℝ))) *
        (8 * (N : ℝ) * L ^ 3) * (3 * (i : ℝ) ^ 2)) := by
      have hm0 : 0 ≤ weightedPrimitiveFamilyMass (G.cell i) := by
        unfold weightedPrimitiveFamilyMass
        positivity
      have hL10 : 0 ≤ vaughanTypeIIRectangularL1exp N k l := by
        unfold vaughanTypeIIRectangularL1exp
        positivity
      gcongr
    _ = _ := by field_simp; ring

set_option maxHeartbeats 1600000 in

theorem apNormalizedVaughanActualCollectedShellMeanOn_cell_le_allAspect_scalar
    (N Q C u v k l i : ℕ) (G : ProductionConductorBlockGeometry N Q C)
    (_hiG : i ∈ G.index) (hcell : G.cell i ⊆ Finset.Ioc i (2 * i))
    (hN : 9 ≤ N) (hi : 0 < i) (h2i : 2 * i ≤ N)
    (_hu : u < N) (_hv : v < N)
    (hactive : (k, l) ∈ vaughanTypeIIActiveCanonicalRectangles N u v) :
    apNormalizedVaughanActualCollectedShellMeanOn N u v k l (G.cell i) ≤
      1000000 * Real.log (4 * N + 4 : ℕ) ^ 15 *
        ((N : ℝ) / i + (N : ℝ) / Real.sqrt (u + 1 : ℕ) +
          (N : ℝ) / Real.sqrt (v + 1 : ℕ) + (i : ℝ) * Real.sqrt N) := by
  classical
  let L : ℝ := Real.log (4 * N + 4 : ℕ)
  let D : ℝ := vaughanTypeIIRectangularD k
  let X : ℝ := vaughanTypeIIRectangularX N k
  let A : ℝ := (N : ℝ) / i + (N : ℝ) / Real.sqrt (u + 1 : ℕ) +
    (N : ℝ) / Real.sqrt (v + 1 : ℕ) + (i : ℝ) * Real.sqrt N
  have hL : 1 ≤ L := le_trans (by norm_num) (wu174_allAspect_log_ge_two N hN)
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hDX : D * X ≤ N := by
    dsimp [D, X]
    exact_mod_cast (wu174_allAspect_active_geometry N u v k l hactive).2.2
  have hcorner : 2 ^ l ≤ vaughanTypeIIRectangularX N k := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ k)).2
    simpa [mul_comm] using (mem_vaughanTypeIIActiveCanonicalRectangles.mp hactive).2
  obtain ⟨huD, hvX⟩ := wu174_allAspect_shell_lower_bounds N u v k l hactive
  have hvX' : (v + 1 : ℕ) ≤ 2 * vaughanTypeIIRectangularX N k :=
    hvX.trans (Nat.mul_le_mul_left 2 hcorner)

  have cross (a b w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 < w)
      (hab : a * b ≤ N) (hwb : w ≤ 2 * b) :
      a * Real.sqrt b ≤ 2 * (N : ℝ) / Real.sqrt w := by
    have hs : Real.sqrt b * Real.sqrt w ≤ 2 * b := by
      calc
        Real.sqrt b * Real.sqrt w = Real.sqrt (b * w) := (Real.sqrt_mul hb w).symm
        _ ≤ Real.sqrt ((2 * b) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [mul_le_mul_of_nonneg_left hwb hb]
        _ = 2 * b := Real.sqrt_sq (by positivity)
    apply (le_div_iff₀ (Real.sqrt_pos.2 hw)).2
    nlinarith [mul_le_mul_of_nonneg_left hs ha]
  have hcrossX : D * Real.sqrt X ≤ 2 * (N : ℝ) / Real.sqrt (v + 1 : ℕ) :=
    cross D X (v + 1 : ℕ) hD hX (by positivity) hDX (by dsimp [X]; exact_mod_cast hvX')
  have hcrossD : X * Real.sqrt D ≤ 2 * (N : ℝ) / Real.sqrt (u + 1 : ℕ) :=
    cross X D (u + 1 : ℕ) hX hD (by positivity)
      (by simpa [mul_comm] using hDX) (by dsimp [D]; exact_mod_cast huD)
  have hroots : Real.sqrt D * Real.sqrt X ≤ Real.sqrt N := by
    rw [← Real.sqrt_mul hD]
    exact Real.sqrt_le_sqrt hDX
  have hparts : (N : ℝ) / i ≤ A ∧
      (N : ℝ) / Real.sqrt (u + 1 : ℕ) ≤ A ∧
      (N : ℝ) / Real.sqrt (v + 1 : ℕ) ≤ A ∧
      (i : ℝ) * Real.sqrt N ≤ A := by
    have h0 : (0 : ℝ) ≤ (N : ℝ) / i := by positivity
    have h1 : (0 : ℝ) ≤ (N : ℝ) / Real.sqrt (u + 1 : ℕ) := by positivity
    have h2 : (0 : ℝ) ≤ (N : ℝ) / Real.sqrt (v + 1 : ℕ) := by positivity
    have h3 : (0 : ℝ) ≤ (i : ℝ) * Real.sqrt N := by positivity
    dsimp [A]
    constructor; linarith
    constructor; linarith
    constructor <;> linarith
  have hNA : (N : ℝ) ≤ (i : ℝ) * A := by
    simpa [mul_comm] using (div_le_iff₀ hiR).1 hparts.1
  have huA : (N : ℝ) / Real.sqrt (u + 1 : ℕ) ≤ A := hparts.2.1
  have hvA : (N : ℝ) / Real.sqrt (v + 1 : ℕ) ≤ A := hparts.2.2.1
  have hiA : (i : ℝ) * Real.sqrt N ≤ A := hparts.2.2.2
  have hiA' : (i : ℝ) ≤ A := by
    have hs : 1 ≤ Real.sqrt (N : ℝ) := by
      exact Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ N by omega))
    nlinarith
  have hq := wu174_allAspect_qFactor_le N i hN hi h2i
  have hq0 : 0 ≤ primitiveBilinearQFactor (2 * i) := by
    unfold primitiveBilinearQFactor
    positivity
  have hR : vaughanTypeIIRectangularRexp N k l (2 * i) ≤
      12000 * L ^ 5 * (i : ℝ) * A := by
    refine (vaughanTypeIIRectangularRexp_le_expanded_allAspect
      N (2 * i) u v k l (by omega) hactive).trans ?_
    have hroot := wu174_allAspect_root_log_le N u v k l hN hactive
    change _ ≤ 12000 * L ^ 5 * (i : ℝ) * A
    have hsum : D * Real.sqrt X + X * Real.sqrt D ≤ 4 * A := by
      simp only [mul_div_assoc] at hcrossX hcrossD
      nlinarith
    have hbody : D * X + primitiveBilinearQFactor (2 * i) * (2 * i : ℕ) *
        (D * Real.sqrt X + X * Real.sqrt D) +
        primitiveBilinearQFactor (2 * i) ^ 2 * (2 * i : ℕ) ^ 2 *
          Real.sqrt D * Real.sqrt X ≤ 2000 * L ^ 2 * (i : ℝ) * A := by
      calc
        _ ≤ (i : ℝ) * A + (15 * L) * (2 * i : ℕ) * (4 * A) +
            (15 * L) ^ 2 * (2 * i : ℕ) ^ 2 * Real.sqrt N := by
          rw [mul_assoc (_ ^ 2 * _ ^ 2)]
          apply add_le_add
          · apply add_le_add (hDX.trans hNA)
            gcongr
          · gcongr
        _ ≤ 2000 * L ^ 2 * (i : ℝ) * A := by
          push_cast
          have hlast := mul_le_mul_of_nonneg_left hiA
            (show 0 ≤ 900 * L ^ 2 * (i : ℝ) by positivity)
          have hL2 : L ≤ L ^ 2 := by nlinarith
          nlinarith [mul_nonneg (show 0 ≤ L ^ 2 - 1 by nlinarith)
            (show 0 ≤ (i : ℝ) * A by positivity),
            mul_nonneg (show 0 ≤ L ^ 2 - L by nlinarith)
            (show 0 ≤ (i : ℝ) * A by positivity)]
    calc
      _ ≤ (6 * L ^ 3) * (2000 * L ^ 2 * (i : ℝ) * A) := by
        exact mul_le_mul hroot hbody (by positivity) (by positivity)
      _ = _ := by ring
  have hS : G.cell i ⊆ Finset.Icc 1 (2 * i) := by
    intro q hqS
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (hcell hqS)
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hn := apNormalizedVaughanActualCollectedShellMeanOn_le_inv_mul_weightedMean
    N u v k l i (G.cell i) hi (fun q hqS => (Finset.mem_Ioc.mp (hcell hqS)).1.le)
  have he := vaughanActualCanonicalCollectedShellWeightedMean_le_explicit
    N (2 * i) u v k l (by omega) (by omega) (G.cell i) hS hactive
  have hs := wu174_allAspect_smoothing_le N hN
  have hsharp := wu174_allAspect_sharpTerm_le N Q C u v k l i G hN hi hcell hactive
  have hLP : L ^ 6 ≤ L ^ 15 := pow_le_pow_right₀ hL (by omega)
  have hLP3 : L ^ 3 ≤ L ^ 15 := pow_le_pow_right₀ hL (by omega)
  have hmain : (1 / (i : ℝ)) *
      ((1 / 2 + (14 * Real.log (2 * N : ℕ) + 4) / Real.pi) *
        vaughanTypeIIRectangularRexp N k l (2 * i)) ≤ 96000 * L ^ 6 * A := by
    calc
      _ ≤ (1 / (i : ℝ)) * ((8 * L) * (12000 * L ^ 5 * (i : ℝ) * A)) := by
        have hR0 : 0 ≤ vaughanTypeIIRectangularRexp N k l (2 * i) := by
          unfold vaughanTypeIIRectangularRexp
          positivity
        gcongr
      _ = _ := by field_simp; ring
  have htotal := hn.trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 / (i : ℝ)))
  rw [mul_add] at htotal
  change _ ≤ 1000000 * L ^ 15 * A
  have hpay := mul_le_mul_of_nonneg_right hLP hA
  have hpay3 := mul_le_mul_of_nonneg_right hLP3 hA
  have hsharp' := mul_le_mul_of_nonneg_right hiA' (show 0 ≤ L ^ 3 by positivity)
  nlinarith

set_option maxHeartbeats 1600000 in

theorem sum_activeRectangles_cell_le_card_mul_allAspect_scalar
    (N Q C u v i : ℕ) (G : ProductionConductorBlockGeometry N Q C)
    (hiG : i ∈ G.index) (hcell : G.cell i ⊆ Finset.Ioc i (2 * i))
    (hN : 9 ≤ N) (hi : 0 < i) (h2i : 2 * i ≤ N) (hu : u < N) (hv : v < N) :
    (∑ kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v,
      apNormalizedVaughanActualCollectedShellMeanOn N u v kl.1 kl.2 (G.cell i)) ≤
      ((vaughanTypeIIActiveCanonicalRectangles N u v).card : ℝ) *
        (1000000 * Real.log (4 * N + 4 : ℕ) ^ 15 *
          ((N : ℝ) / i + (N : ℝ) / Real.sqrt (u + 1 : ℕ) +
            (N : ℝ) / Real.sqrt (v + 1 : ℕ) + (i : ℝ) * Real.sqrt N)) := by
  calc
    _ ≤ ∑ _kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v,
        1000000 * Real.log (4 * N + 4 : ℕ) ^ 15 *
          ((N : ℝ) / i + (N : ℝ) / Real.sqrt (u + 1 : ℕ) +
            (N : ℝ) / Real.sqrt (v + 1 : ℕ) + (i : ℝ) * Real.sqrt N) := by
      apply Finset.sum_le_sum
      intro kl hkl
      exact apNormalizedVaughanActualCollectedShellMeanOn_cell_le_allAspect_scalar
        N Q C u v kl.1 kl.2 i G hiG hcell hN hi h2i hu hv hkl
    _ = _ := by simp

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.ProductionVaughanTypeIIHighConductorAllAspect

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

set_option maxHeartbeats 1600000 in

def apNormalizedVaughanTypeIIMeanOn
    (N u v : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, ((q.totient : ℝ)⁻¹) *
    ∑ χ : PrimitiveCharacter q,
      primitivePrefixAmplitude
        (vaughanTypeIICoeff vaughanUnitIntegerCoeff u v) N q χ

set_option maxHeartbeats 1600000 in

theorem apNormalizedVaughanTypeIIMeanOn_le_active_collected_shells
    (N u v : ℕ) (S : Finset ℕ) :
    apNormalizedVaughanTypeIIMeanOn N u v S ≤
      ∑ kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v,
        apNormalizedVaughanActualCollectedShellMeanOn
          N u v kl.1 kl.2 S := by
  unfold apNormalizedVaughanTypeIIMeanOn
    apNormalizedVaughanActualCollectedShellMeanOn
  calc
    _ ≤ ∑ q ∈ S, ((q.totient : ℝ)⁻¹) *
        ∑ χ : PrimitiveCharacter q,
          ∑ kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v,
            Real.sqrt (vaughanCanonicalCollectedPrefixMaxSquare
              N u v kl.1 kl.2 q χ) := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum fun χ _ =>
          primitivePrefixAmplitude_vaughanTypeII_le_active_collected_shells
            N u v q χ
      · positivity
    _ = ∑ q ∈ S,
        ∑ kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v,
          ((q.totient : ℝ)⁻¹) *
            ∑ χ : PrimitiveCharacter q,
              Real.sqrt (vaughanCanonicalCollectedPrefixMaxSquare
                N u v kl.1 kl.2 q χ) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = _ := by rw [Finset.sum_comm]

set_option maxHeartbeats 1600000 in

theorem apNormalizedVaughanTypeIIMeanOn_productionCell_le_allAspect
    (N Q C u v i : ℕ) (G : ProductionConductorBlockGeometry N Q C)
    (hiG : i ∈ G.index) (hcell : G.cell i ⊆ Finset.Ioc i (2 * i))
    (hN : 9 ≤ N) (hi : 0 < i) (h2i : 2 * i ≤ N)
    (hu : u < N) (hv : v < N) :
    apNormalizedVaughanTypeIIMeanOn N u v (G.cell i) ≤
      ((vaughanTypeIIActiveCanonicalRectangles N u v).card : ℝ) *
        (1000000 * Real.log (4 * N + 4 : ℕ) ^ 15 *
          ((N : ℝ) / i + (N : ℝ) / Real.sqrt (u + 1 : ℕ) +
            (N : ℝ) / Real.sqrt (v + 1 : ℕ) +
            (i : ℝ) * Real.sqrt N)) := by
  exact (apNormalizedVaughanTypeIIMeanOn_le_active_collected_shells
    N u v (G.cell i)).trans
      (sum_activeRectangles_cell_le_card_mul_allAspect_scalar
        N Q C u v i G hiG hcell hN hi h2i hu hv)

set_option maxHeartbeats 1600000 in

theorem apNormalizedVaughanTypeIIMeanOn_highConductor_le_allAspect_aggregate
    (N Q C u v : ℕ)
    (hN : 9 ≤ N)
    (hR : 0 < logConductorThreshold N C)
    (hQ : Q ≤ N / 2)
    (hu : u < N) (hv : v < N) :
    apNormalizedVaughanTypeIIMeanOn N u v (highConductorSet N Q C) ≤
      ((vaughanTypeIIActiveCanonicalRectangles N u v).card : ℝ) *
        (1000000 * Real.log (4 * N + 4 : ℕ) ^ 15) *
          (2 * (N : ℝ) / logConductorThreshold N C +
            (((productionConductorBlockGeometry N Q C hR).index.card : ℕ) : ℝ) *
              ((N : ℝ) / Real.sqrt (u + 1 : ℕ) +
                (N : ℝ) / Real.sqrt (v + 1 : ℕ)) +
            2 * (Q : ℝ) * Real.sqrt N) := by
  let G := productionConductorBlockGeometry N Q C hR
  let A : ℝ := ((vaughanTypeIIActiveCanonicalRectangles N u v).card : ℝ)
  let K : ℝ := 1000000 * Real.log (4 * N + 4 : ℕ) ^ 15
  let U : ℝ := (N : ℝ) / Real.sqrt (u + 1 : ℕ)
  let V : ℝ := (N : ℝ) / Real.sqrt (v + 1 : ℕ)
  let R : ℝ := logConductorThreshold N C
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hAK0 : 0 ≤ A * K := mul_nonneg hA0 hK0
  have hQ2 : 2 * Q ≤ N := by omega

  have hcell (i : ℕ) (hi : i ∈ G.index) :
      apNormalizedVaughanTypeIIMeanOn N u v (G.cell i) ≤
        A * K * ((N : ℝ) / i + U + V + (i : ℝ) * Real.sqrt N) := by
    by_cases hempty : G.cell i = ∅
    · simp only [hempty, apNormalizedVaughanTypeIIMeanOn, Finset.sum_empty]
      exact mul_nonneg hAK0 (by positivity)
    · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hIoc : G.cell i ⊆ Finset.Ioc i (2 * i) := by
        dsimp [G]
        exact productionConductorBlockGeometry_cell_subset_Ioc N Q C hR i
      have hiq : i < q := (Finset.mem_Ioc.mp (hIoc hq)).1
      have hqHigh : q ∈ highConductorSet N Q C := by
        rw [← G.cover]
        exact Finset.mem_biUnion.mpr ⟨i, hi, hq⟩
      have hqQ : q ≤ Q :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hqHigh).1).2
      have h2i : 2 * i ≤ N := by omega
      convert
        apNormalizedVaughanTypeIIMeanOn_productionCell_le_allAspect
          N Q C u v i G hi hIoc hN (G.lower_pos i hi) h2i hu hv using 1;
        dsimp [A, K, U, V]; ring

  have hreindex :
      apNormalizedVaughanTypeIIMeanOn N u v (highConductorSet N Q C) =
        ∑ i ∈ G.index,
          apNormalizedVaughanTypeIIMeanOn N u v (G.cell i) := by
    unfold apNormalizedVaughanTypeIIMeanOn
    rw [← G.cover, Finset.sum_biUnion G.pairwise]
  rw [hreindex]
  calc
    _ ≤ ∑ i ∈ G.index,
        A * K * ((N : ℝ) / i + U + V + (i : ℝ) * Real.sqrt N) := by
      exact Finset.sum_le_sum fun i hi => hcell i hi
    _ = A * K *
        ((N : ℝ) * (∑ i ∈ G.index, ((i : ℝ)⁻¹)) +
          (G.index.card : ℝ) * (U + V) +
          (∑ i ∈ G.index, (i : ℝ)) * Real.sqrt N) := by
      calc
        _ = A * K * (∑ i ∈ G.index,
            ((N : ℝ) / i + U + V + (i : ℝ) * Real.sqrt N)) := by
              rw [Finset.mul_sum]
        _ = _ := by
          simp only [div_eq_mul_inv, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
    _ ≤ A * K *
        ((N : ℝ) * (2 / R) + (G.index.card : ℝ) * (U + V) +
          (2 * (Q : ℝ)) * Real.sqrt N) := by
      apply mul_le_mul_of_nonneg_left _ hAK0
      have hinv : (∑ i ∈ G.index, ((i : ℝ)⁻¹)) ≤ 2 / R := by
        simpa [G, R] using G.inv_lower_sum_le
      have hsum : (∑ i ∈ G.index, (i : ℝ)) ≤ 2 * (Q : ℝ) := G.lower_sum_le

      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg N)) le_rfl)
        (mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg N))
    _ = ((vaughanTypeIIActiveCanonicalRectangles N u v).card : ℝ) *
        (1000000 * Real.log (4 * N + 4 : ℕ) ^ 15) *
          (2 * (N : ℝ) / logConductorThreshold N C +
            (((productionConductorBlockGeometry N Q C hR).index.card : ℕ) : ℝ) *
              ((N : ℝ) / Real.sqrt (u + 1 : ℕ) +
                (N : ℝ) / Real.sqrt (v + 1 : ℕ)) +
            2 * (Q : ℝ) * Real.sqrt N) := by
      dsimp [A, K, U, V, R, G]
      ring

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryAnalyticPrefix

open LiLiuPrereqFouvry


noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry



def wAnalyticBoxLo (j : Fin 5 → ℕ) : Fin 5 → ℕ := fun i => 2 ^ j i

def wAnalyticBoxHi (j : Fin 5 → ℕ) : Fin 5 → ℕ := fun i => 2 * 2 ^ j i

def wAnalyticGridWeight (K : WExtractedKey) (j : Fin 5 → ℕ)
    (positive : Bool) (a : ℤ) (u : ℝ) (v : Fin 5 → ℕ) : ℂ :=
  SlowFactor.normalizedWeight (wBlockPhaseA K j positive u)
    (wBlockPhaseB K j positive a) (fun i => (v i : ℝ) / (2 : ℝ) ^ j i)

def wAnalyticBlockPrefixMax (B : Finset (WExtractedTuple × ℤ)) (j : Fin 5 → ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) : ℝ :=
  Rectangle.coordinatePrefixMax (wAnalyticBoxLo j) (wAnalyticBoxHi j) B
    wAnalyticCoordinates
    (fun t => (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
      wExtractedArithmeticPhase a t.2 t.1)

theorem wAnalyticBlockPrefixMax_nonneg (B : Finset (WExtractedTuple × ℤ))
    (j : Fin 5 → ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) :
    0 ≤ wAnalyticBlockPrefixMax B j β c₁ γ ζ a :=
  Rectangle.coordinatePrefixMax_nonneg _ _ _ _ _

theorem wAnalyticPrefixSum_eq_coordinatePrefix
    (B : Finset (WExtractedTuple × ℤ)) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ)
    (cap : Fin 5 → ℕ) :
    wAnalyticPrefixSum B β c₁ γ ζ a cap =
      Rectangle.coordinatePrefix B wAnalyticCoordinates
        (fun t => (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
          wExtractedArithmeticPhase a t.2 t.1) cap := by
  unfold wAnalyticPrefixSum wAnalyticPrefix Rectangle.coordinatePrefix
  apply sum_congr
  · ext t
    simp only [mem_filter]
  · intro t _
    rfl

theorem wAnalyticPrefixSum_norm_le_max (B : Finset (WExtractedTuple × ℤ))
    (j : Fin 5 → ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (cap : Fin 5 → ℕ)
    (hcap : cap ∈ Rectangle.box (wAnalyticBoxLo j) (wAnalyticBoxHi j)) :
    ‖wAnalyticPrefixSum B β c₁ γ ζ a cap‖ ≤
      wAnalyticBlockPrefixMax B j β c₁ γ ζ a := by
  rw [wAnalyticPrefixSum_eq_coordinatePrefix]
  exact Rectangle.coordinatePrefix_norm_le_max (wAnalyticBoxLo j) (wAnalyticBoxHi j)
    B wAnalyticCoordinates
    (fun t => (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
      wExtractedArithmeticPhase a t.2 t.1) cap hcap

theorem wAnalyticBlockPrefixMax_attained (B : Finset (WExtractedTuple × ℤ))
    (j : Fin 5 → ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) :
    ∃ cap ∈ Rectangle.box (wAnalyticBoxLo j) (wAnalyticBoxHi j),
      wAnalyticBlockPrefixMax B j β c₁ γ ζ a =
        ‖wAnalyticPrefixSum B β c₁ γ ζ a cap‖ := by
  let f := fun cap => ‖Rectangle.coordinatePrefix B wAnalyticCoordinates
    (fun t => (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
      wExtractedArithmeticPhase a t.2 t.1) cap‖₊
  have hn : (Rectangle.box (wAnalyticBoxLo j) (wAnalyticBoxHi j)).Nonempty := by
    refine ⟨wAnalyticBoxLo j, (Rectangle.mem_box _ _ _).mpr (fun i => ⟨le_rfl, ?_⟩)⟩
    dsimp [wAnalyticBoxLo, wAnalyticBoxHi]
    omega
  obtain ⟨cap, hcap, hmax⟩ := exists_max_image
    (Rectangle.box (wAnalyticBoxLo j) (wAnalyticBoxHi j)) f hn
  have he : (Rectangle.box (wAnalyticBoxLo j) (wAnalyticBoxHi j)).sup f = f cap :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := f) hcap)
  refine ⟨cap, hcap, ?_⟩
  rw [wAnalyticPrefixSum_eq_coordinatePrefix]
  change (((Rectangle.box (wAnalyticBoxLo j) (wAnalyticBoxHi j)).sup f : NNReal) : ℝ) =
    (f cap : ℝ)
  exact congrArg (fun z : NNReal => (z : ℝ)) he

def wAnalyticDyadicWeightedBlock (U : Finset (WExtractedTuple × ℤ))
    (K : WExtractedKey) (j : Fin 5 → ℕ) (positive : Bool)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (u : ℝ) : ℂ :=
  ∑ t ∈ wAnalyticDyadicBlock U j positive,
    let v := wGCDTuple (wExtractedOriginal t.1)
    (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
      wExtractedArithmeticPhase a t.2 t.1 *
      wAnalyticWeight K.D K.D' a u t.2 v.k₁ v.n₁ t.1.1.2.1 t.1.1.2.2

theorem wAnalyticDyadicWeightedBlock_eq_normalized
    (U : Finset (WExtractedTuple × ℤ)) (K : WExtractedKey)
    (j : Fin 5 → ℕ) (positive : Bool) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (u : ℝ) :
    wAnalyticDyadicWeightedBlock U K j positive β c₁ γ ζ a u =
      (wBlockAmplitude K j : ℂ) *
        ∑ t ∈ wAnalyticDyadicBlock U j positive,
          wAnalyticGridWeight K j positive a u (wAnalyticCoordinates t) *
            ((wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
              wExtractedArithmeticPhase a t.2 t.1) := by
  unfold wAnalyticDyadicWeightedBlock
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro t ht
  dsimp only
  rw [wAnalyticWeight_eq_normalized_block ht]
  change _ = (wBlockAmplitude K j : ℂ) *
    (SlowFactor.normalizedWeight _ _ (wAnalyticUnitCoordinates j t) * _)
  ring

theorem wExtractedKeyExponential_eq_dyadicWeightedBlocks
    {N Q : Finset ℕ} (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    (H : ℕ → ℕ → ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (R S ξ : ℝ) (b : ℕ) (K : WExtractedKey) (u : ℝ) :
    let U := wExtractedKeyFiber H N Q a P R S ξ b K
    wExtractedKeyExponential H N Q β c₁ γ ζ a P R S ξ b K u =
      ∑ j ∈ U.image wAnalyticDyadicKey,
        (wAnalyticDyadicWeightedBlock U K j true β c₁ γ ζ a u +
          wAnalyticDyadicWeightedBlock U K j false β c₁ γ ζ a u) := by
  rw [wExtractedKeyExponential_eq_fixedWeight hN hQ]
  exact sum_wAnalyticDyadicBlocks _ _

theorem wAnalyticDyadicBlock_coordinates_mem
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {j : Fin 5 → ℕ} {positive : Bool}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock (wExtractedKeyFiber H N Q a P R S ξ b K)
      j positive) :
    wAnalyticCoordinates t ∈ Rectangle.box (wAnalyticBoxLo j) (wAnalyticBoxHi j) := by
  apply (Rectangle.mem_box _ _ _).mpr
  intro i
  have hb := wAnalyticDyadicBlock_bounds hN hQ ht i
  constructor
  · exact_mod_cast hb.1
  · exact_mod_cast hb.2.le

theorem wAnalyticDyadicWeightedBlock_norm_le_variation
    {N Q : Finset ℕ} (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    (H : ℕ → ℕ → ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (R S ξ : ℝ) (b : ℕ) (K : WExtractedKey)
    (j : Fin 5 → ℕ) (positive : Bool) (u : ℝ) :
    let U := wExtractedKeyFiber H N Q a P R S ξ b K
    ‖wAnalyticDyadicWeightedBlock U K j positive β c₁ γ ζ a u‖ ≤
      wBlockAmplitude K j *
        Rectangle.variation (wAnalyticBoxLo j) (wAnalyticBoxHi j)
          (wAnalyticGridWeight K j positive a u) *
        wAnalyticBlockPrefixMax (wAnalyticDyadicBlock U j positive) j β c₁ γ ζ a := by
  dsimp only
  rw [wAnalyticDyadicWeightedBlock_eq_normalized, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by unfold wBlockAmplitude; positivity)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold wBlockAmplitude; positivity)
  exact Rectangle.norm_coordinate_sum_le_variation_mul_max _ _ _ _ _ _
    (fun _ ht => wAnalyticDyadicBlock_coordinates_mem hN hQ ht)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryActualCoprimePartition

open LiLiuPrereqFouvry.CoprimePartition


noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry



def wCoprimePair (z : WExtractedTuple) : ℕ × ℕ :=
  ((wGCDTuple (wExtractedOriginal z)).n₂,
    (wGCDTuple (wExtractedOriginal z)).n₁ * z.1.2.2)

def wCoprimePairBound (N : Finset ℕ) (S : ℝ) : ℕ :=
  max 2 (max (N.sup id) (N.sup id * ⌊S⌋₊))

def wCoprimeOrder (x : ℝ) : ℕ := ⌊2 * highOmegaCutoff x⌋₊

theorem wCoprimePair_admissible {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {x η R S : ℝ} {z : WExtractedTuple}
    (hz : z ∈ wFactorExtractionTuples N Q a (c2FiveSmallMask x η)
      R S (highOmegaCutoff x)) :
    wCoprimePair z ∈ admissiblePairs (wCoprimePairBound N S) (wCoprimeOrder x) := by
  obtain ⟨hv, hc⟩ := wExtractedOriginal_valid hN hQ hz
  obtain ⟨_, hΔ', _, hs', _, _, _, hN₁, hN₂, _, _, hP, hωs, _, _⟩ :=
    mem_wFactorExtractionTuples_iff.mp hz
  have hd₁ : (wGCDTuple (wExtractedOriginal z)).n₁ ∣ z.2.2.1 := by
    change _ ∣ (wExtractedOriginal z).2.1
    rw [hv.N₁_eq]
    exact dvd_mul_left _ _
  have hd₂ : (wGCDTuple (wExtractedOriginal z)).n₂ ∣ z.2.2.2 := by
    change _ ∣ (wExtractedOriginal z).2.2
    rw [hv.N₂_eq]
    exact dvd_mul_left _ _
  have hds : z.1.2.2 ∣ z.1.1.2 * z.1.2.2 := dvd_mul_left _ _
  have hdq : z.1.2.2 ∣ (wExtractedOriginal z).1.2 := by
    exact dvd_mul_of_dvd_right hds _
  have hns : (wGCDTuple (wExtractedOriginal z)).n₂.Coprime z.1.2.2 :=
    hc.2.1.of_dvd hd₂ hdq
  have hn₁ : (wGCDTuple (wExtractedOriginal z)).n₁ ≤ N.sup id :=
    (Nat.le_of_dvd (hN _ hN₁) hd₁).trans (le_sup (f := id) hN₁)
  have hn₂ : (wGCDTuple (wExtractedOriginal z)).n₂ ≤ N.sup id :=
    (Nat.le_of_dvd (hN _ hN₂) hd₂).trans (le_sup (f := id) hN₂)
  have hω₁ : ((wGCDTuple (wExtractedOriginal z)).n₁.primeFactors.card : ℝ) ≤
      highOmegaCutoff x :=
    (Nat.cast_le.mpr (card_le_card (Nat.primeFactors_mono hd₁
      (hN _ hN₁).ne'))).trans hP.1.1.1.2.1
  have hω₂ : ((wGCDTuple (wExtractedOriginal z)).n₂.primeFactors.card : ℝ) ≤
      highOmegaCutoff x :=
    (Nat.cast_le.mpr (card_le_card (Nat.primeFactors_mono hd₂
      (hN _ hN₂).ne'))).trans hP.1.1.1.2.2
  have hωs' : (z.1.2.2.primeFactors.card : ℝ) ≤ highOmegaCutoff x :=
    (Nat.cast_le.mpr (card_le_card (Nat.primeFactors_mono hds
      (Nat.mul_pos (mem_Ioc.mp hΔ').1 (mem_Ioc.mp hs').1).ne'))).trans hωs
  have hωprod :
      (((wGCDTuple (wExtractedOriginal z)).n₁ * z.1.2.2).primeFactors.card : ℝ) ≤
        2 * highOmegaCutoff x := by
    rw [Nat.primeFactors_mul hv.n₁_pos.ne' (mem_Ioc.mp hs').1.ne']
    have hu := Nat.cast_le (α := ℝ).mpr (card_union_le
      (wGCDTuple (wExtractedOriginal z)).n₁.primeFactors z.1.2.2.primeFactors)
    push_cast at hu
    linarith
  have hξ : 0 ≤ highOmegaCutoff x := (Nat.cast_nonneg _).trans hω₂
  apply mem_admissiblePairs.mpr
  dsimp only [wCoprimePair]
  refine ⟨⟨hv.n₂_pos, hn₂.trans ?_⟩,
    ⟨Nat.mul_pos hv.n₁_pos (mem_Ioc.mp hs').1, ?_⟩,
    hv.n₁_n₂.symm.mul_right hns, Nat.le_floor ?_, Nat.le_floor hωprod⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (Nat.mul_le_mul hn₁ (mem_Ioc.mp hs').2).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · linarith

def wCoprimeLabel (x : ℝ) (N : Finset ℕ) (S : ℝ) (t : WExtractedTuple × ℤ) :
    Finset (ℕ × ℕ) :=
  cell (wCoprimePairBound N S) (wCoprimeOrder x)
    (matrixColor (wCoprimePairBound N S) (wCoprimeOrder x) (wCoprimePair t.1))

def wCoprimeFiber (x : ℝ) (N : Finset ℕ) (S : ℝ)
    (U : Finset (WExtractedTuple × ℤ)) (c : Finset (ℕ × ℕ)) :
    Finset (WExtractedTuple × ℤ) :=
  U.filter (fun t => wCoprimeLabel x N S t = c)

theorem wCoprimeLabel_mem_partition {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {x η R S : ℝ} {b : ℕ} {K : WExtractedKey}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
      R S (highOmegaCutoff x) b K) :
    wCoprimeLabel x N S t ∈ partition (wCoprimePairBound N S) (wCoprimeOrder x) ∧
      wCoprimePair t.1 ∈ wCoprimeLabel x N S t := by
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  have hp := wCoprimePair_admissible hN hQ hz
  exact ⟨mem_partition.mpr ⟨_, hp, rfl⟩, mem_cell.mpr ⟨hp, rfl⟩⟩

theorem wCoprimeFiber_cross_coprime {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {x η R S : ℝ} {b : ℕ} {K : WExtractedKey}
    {U : Finset (WExtractedTuple × ℤ)}
    (hU : U ⊆ wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
      R S (highOmegaCutoff x) b K)
    {c : Finset (ℕ × ℕ)} {t u : WExtractedTuple × ℤ}
    (ht : t ∈ wCoprimeFiber x N S U c) (hu : u ∈ wCoprimeFiber x N S U c) :
    (wCoprimePair t.1).1.Coprime (wCoprimePair u.1).2 ∧
      (wCoprimePair u.1).1.Coprime (wCoprimePair t.1).2 := by
  obtain ⟨ht, htc⟩ := mem_filter.mp ht
  obtain ⟨hu, huc⟩ := mem_filter.mp hu
  obtain ⟨hp, htp⟩ := wCoprimeLabel_mem_partition hN hQ (hU ht)
  have hup := (wCoprimeLabel_mem_partition hN hQ (hU hu)).2
  rw [htc] at hp htp
  rw [huc] at hup
  exact ⟨partition_cross_coprime hp htp hup, partition_cross_coprime hp hup htp⟩

theorem wCoprimeLabel_image_card_le {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {x η R S : ℝ} {b : ℕ} {K : WExtractedKey}
    {U : Finset (WExtractedTuple × ℤ)}
    (hU : U ⊆ wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
      R S (highOmegaCutoff x) b K) :
    (U.image (wCoprimeLabel x N S)).card ≤
      (partition (wCoprimePairBound N S) (wCoprimeOrder x)).card := by
  apply card_le_card
  intro c hc
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
  exact (wCoprimeLabel_mem_partition hN hQ (hU ht)).1

theorem eventually_wCoprimeLabel_image_card_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
      (a : ℤ) (η R S : ℝ) (b : ℕ) (K : WExtractedKey)
      (U : Finset (WExtractedTuple × ℤ)),
      (∀ n ∈ N, 0 < n) → (∀ q ∈ Q, 0 < q) →
      (wCoprimePairBound N S : ℝ) ≤ x →
      U ⊆ wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
        R S (highOmegaCutoff x) b K →
      ((U.image (wCoprimeLabel x N S)).card : ℝ) ≤ x ^ ε := by
  filter_upwards [eventually_card_realPartition_le_rpow_of_factor
    (C := 2) (by norm_num) hε, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  intro H N Q a η R S b K U hN hQ hB hU
  have hξ : 0 ≤ highOmegaCutoff x := by
    exact Real.rpow_nonneg (Real.log_nonneg hx₁) _
  have hω : (wCoprimeOrder x : ℝ) ≤ 2 * Real.log x ^ (1 / 5 : ℝ) :=
    Nat.floor_le (mul_nonneg (by norm_num) hξ)
  have hcount := hx (wCoprimePairBound N S) (by
    exact_mod_cast le_max_left 2 (max (N.sup id) (N.sup id * ⌊S⌋₊))) hB
    (wCoprimeOrder x) hω
  simp only [realPartition, Nat.floor_natCast] at hcount
  exact (Nat.cast_le.mpr (wCoprimeLabel_image_card_le hN hQ hU)).trans hcount

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryAnalyticPartialSummation

open LiLiuPrereqFouvry


noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry



def wAnalyticVariationConstant (Z : ℝ) : ℝ :=
  2048 * (6 + 2 * Real.pi) ^ 5 * (1 + 112 * Z) ^ 5

theorem wAnalyticVariationConstant_nonneg {Z : ℝ} (hZ : 0 ≤ Z) :
    0 ≤ wAnalyticVariationConstant Z := by
  unfold wAnalyticVariationConstant
  positivity

def wAnalyticKeyPrefixMajorant (U : Finset (WExtractedTuple × ℤ))
    (K : WExtractedKey) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ j ∈ U.image wAnalyticDyadicKey, wBlockAmplitude K j *
    (wAnalyticBlockPrefixMax (wAnalyticDyadicBlock U j true) j β c₁ γ ζ a +
      wAnalyticBlockPrefixMax (wAnalyticDyadicBlock U j false) j β c₁ γ ζ a)

theorem wAnalyticKeyPrefixMajorant_nonneg (U : Finset (WExtractedTuple × ℤ))
    (K : WExtractedKey) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) :
    0 ≤ wAnalyticKeyPrefixMajorant U K β c₁ γ ζ a := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (by unfold wBlockAmplitude; positivity)
    (add_nonneg (wAnalyticBlockPrefixMax_nonneg _ _ _ _ _ _ _)
      (wAnalyticBlockPrefixMax_nonneg _ _ _ _ _ _ _))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimePrefix

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wAnalyticPrefixSum_eq_coprimeFibers
    (x : ℝ) (N : Finset ℕ) (S : ℝ) (B : Finset (WExtractedTuple × ℤ))
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (cap : Fin 5 → ℕ) :
    wAnalyticPrefixSum B β c₁ γ ζ a cap =
      ∑ c ∈ B.image (wCoprimeLabel x N S),
        wAnalyticPrefixSum (wCoprimeFiber x N S B c) β c₁ γ ζ a cap := by
  have he := sum_fiberwise_of_maps_to
    (s := wAnalyticPrefix B cap) (t := B.image (wCoprimeLabel x N S))
    (g := wCoprimeLabel x N S)
    (fun t ht => mem_image.mpr ⟨t, (mem_filter.mp ht).1, rfl⟩)
    (fun t => (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
      wExtractedArithmeticPhase a t.2 t.1)
  unfold wAnalyticPrefixSum
  rw [← he]
  apply sum_congr rfl
  intro c _
  apply sum_congr
  · ext t
    simp only [wAnalyticPrefix, wCoprimeFiber, mem_filter]
    tauto
  · intro _ _
    rfl

def wCoprimeBlockPrefixMajorant (x : ℝ) (N : Finset ℕ) (S : ℝ)
    (B : Finset (WExtractedTuple × ℤ)) (j : Fin 5 → ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ c ∈ B.image (wCoprimeLabel x N S),
    wAnalyticBlockPrefixMax (wCoprimeFiber x N S B c) j β c₁ γ ζ a

theorem wAnalyticBlockPrefixMax_le_coprime
    (x : ℝ) (N : Finset ℕ) (S : ℝ) (B : Finset (WExtractedTuple × ℤ))
    (j : Fin 5 → ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) :
    wAnalyticBlockPrefixMax B j β c₁ γ ζ a ≤
      wCoprimeBlockPrefixMajorant x N S B j β c₁ γ ζ a := by
  obtain ⟨cap, hcap, he⟩ := wAnalyticBlockPrefixMax_attained B j β c₁ γ ζ a
  rw [he, wAnalyticPrefixSum_eq_coprimeFibers x N S]
  exact (norm_sum_le _ _).trans
    (sum_le_sum (fun c _ => wAnalyticPrefixSum_norm_le_max
      (wCoprimeFiber x N S B c) j β c₁ γ ζ a cap hcap))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryExtendedPair

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wCoprimePairBound_extended_le {x ν ε : ℝ} (hx : 4 ≤ x)
    (hε : 0 < ε) (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10+ε/10)
    {N : Finset ℕ} (hN : ∀ n ∈ N, (n : ℝ) ≤ 2 * x ^ ν) :
    (wCoprimePairBound N (x ^ c2SExponent ν ε) : ℝ) ≤ x := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hS : 1 ≤ x ^ c2SExponent ν ε :=
    (c2_extended_factor_levels hx₁ hε hεν hν).2.1
  have hs := c2_extended_short_add_S_le_half hε hεν hν
  have hp : x ^ ν * x ^ c2SExponent ν ε ≤ Real.sqrt x := by
    rw [← Real.rpow_add hx₀, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ hs
  have hsup : ((N.sup id : ℕ) : ℝ) ≤ 2 * x ^ ν :=
    (Nat.cast_le.mpr (Finset.sup_le (fun n hn => Nat.le_floor (hN n hn)))).trans
      (Nat.floor_le (by positivity))
  have hprod : ((N.sup id : ℕ) : ℝ) * ⌊x ^ c2SExponent ν ε⌋₊ ≤ x := by
    have he : ((N.sup id : ℕ) : ℝ) * ⌊x ^ c2SExponent ν ε⌋₊ ≤
        2 * Real.sqrt x := by
      calc
        _ ≤ (2 * x ^ ν) * x ^ c2SExponent ν ε :=
          mul_le_mul hsup (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
        _ ≤ 2 * Real.sqrt x := by nlinarith
    have hsqrt := Real.sq_sqrt hx₀.le
    have hsqrt₀ := Real.sqrt_nonneg x
    nlinarith
  have hf : (1 : ℝ) ≤ ⌊x ^ c2SExponent ν ε⌋₊ := by
    exact_mod_cast (Nat.le_floor (by simpa using hS) : 1 ≤ ⌊x ^ c2SExponent ν ε⌋₊)
  have hn : ((N.sup id : ℕ) : ℝ) ≤ x :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hf).trans hprod
  simpa only [wCoprimePairBound, Nat.cast_max, Nat.cast_ofNat, Nat.cast_mul] using
    max_le (by linarith : (2 : ℝ) ≤ x) (max_le hn hprod)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
