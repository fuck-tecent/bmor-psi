import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1028CommonMajorant (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1028

set_option maxHeartbeats 800000 in
structure Proposition1020Xi (ξ : ℝ → ℝ) : Prop where
  continuous : Continuous ξ
  positive : ∀ s, 1 < s → 0 < ξ s
  equation : ∀ s, 1 < s → Real.exp (ξ s) - 1 = s * ξ s
  differentiableAt : ∀ s, 1 < s → DifferentiableAt ℝ ξ s
  etaSlopeLower : ∀ s, 1 < s → (1 / 2 : ℝ) < s - (s - 1) / ξ s

set_option maxHeartbeats 800000 in
theorem Proposition1020Xi.hasDerivAt
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt ξ (1 / (s - (s - 1) / ξ s)) s := by
  have hpos : 0 < ξ s := hξ.positive s hs
  have hne : ξ s ≠ 0 := ne_of_gt hpos
  have hqpos : 0 < s - (s - 1) / ξ s :=
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hξ.etaSlopeLower s hs)
  have hqne : s - (s - 1) / ξ s ≠ 0 := ne_of_gt hqpos
  have hd : HasDerivAt ξ (deriv ξ s) s := (hξ.differentiableAt s hs).hasDerivAt
  have heq :
      (fun u : ℝ => Real.exp (ξ u) - 1) =ᶠ[𝓝 s]
        (fun u : ℝ => u * ξ u) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact hξ.equation u hu
  have hleft : HasDerivAt (fun u : ℝ => Real.exp (ξ u) - 1)
      (Real.exp (ξ s) * deriv ξ s) s :=
    hd.exp.sub_const 1
  have hright : HasDerivAt (fun u : ℝ => u * ξ u)
      (ξ s + s * deriv ξ s) s := by
    simpa only [Pi.mul_def, id_eq, one_mul] using
      (hasDerivAt_id s).mul hd
  have hderivEq : Real.exp (ξ s) * deriv ξ s = ξ s + s * deriv ξ s := by
    exact hleft.unique (hright.congr_of_eventuallyEq heq)
  have hsourceEq := hξ.equation s hs
  have hexp : Real.exp (ξ s) = s * ξ s + 1 := by linarith
  have hmul : (deriv ξ s) * (s * ξ s - (s - 1)) = ξ s := by
    rw [hexp] at hderivEq
    linear_combination hderivEq
  have hdenEq : s * ξ s - (s - 1) = ξ s * (s - (s - 1) / ξ s) := by
    field_simp [hne]
  have hdenNe : s * ξ s - (s - 1) ≠ 0 := by
    rw [hdenEq]
    exact mul_ne_zero hne hqne
  have hdform : deriv ξ s = ξ s / (s * ξ s - (s - 1)) := by
    apply (eq_div_iff hdenNe).2
    simpa only [mul_comm] using hmul
  apply hd.congr_deriv
  rw [hdform]
  field_simp [hne, hqne, hdenNe]

set_option maxHeartbeats 800000 in
theorem Proposition1020Xi.deriv_pos
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {s : ℝ} (hs : 1 < s) :
    0 < deriv ξ s := by
  rw [(hξ.hasDerivAt hs).deriv]
  exact one_div_pos.mpr
    (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hξ.etaSlopeLower s hs))

set_option maxHeartbeats 800000 in
theorem proposition1020_secant_nonneg
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {t s : ℝ}
    (ht : 2 ≤ t) (hts : t ≤ s) :
    0 ≤ ξ s - ξ t := by
  rcases hts.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hcderiv⟩ := exists_hasDerivAt_eq_slope
      ξ (deriv ξ) hlt hξ.continuous.continuousOn
      (fun u hu => (hξ.differentiableAt u (by linarith [hu.1, ht])).hasDerivAt)
    have hcPos : 0 < deriv ξ c := hξ.deriv_pos (by linarith [hc.1, ht])
    rw [hcderiv] at hcPos
    exact ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hcPos).le

set_option maxHeartbeats 800000 in
noncomputable def xiPhase (ξ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..s, ξ t

set_option maxHeartbeats 800000 in
theorem xiPhase_hasDerivAt
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) (s : ℝ) :
    HasDerivAt (xiPhase ξ) (ξ s) s := by
  exact (hξ.continuous.integral_hasStrictDerivAt 1 s).hasDerivAt

set_option maxHeartbeats 800000 in
noncomputable def logEnvelopeMinus
    (R ξ : ℝ → ℝ) (c : ℝ) (s : ℝ) : ℝ :=
  Real.log (R s) + xiPhase ξ s - c * s

set_option maxHeartbeats 800000 in
theorem lemma1028_logEnvelopeMinus_hasDerivAt
    {R ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {c s : ℝ}
    (hs : 0 < s) (hR : 0 < R s)
    (hDDE : HasDerivAt R (-(2 * R s + R (s - 1)) / s) s) :
    HasDerivAt (logEnvelopeMinus R ξ c)
      (-R (s - 1) / (s * R s) + ξ s - c - 2 / s) s := by
  have hlog := hDDE.log (ne_of_gt hR)
  have hphase := xiPhase_hasDerivAt hξ s
  have hlin : HasDerivAt (fun u : ℝ => c * u) c s :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c
  have hsum := hlog.add hphase |>.sub hlin
  have hcoeff :
      (-(2 * R s + R (s - 1)) / s) / R s + ξ s - c =
        -R (s - 1) / (s * R s) + ξ s - c - 2 / s := by
    field_simp [ne_of_gt hs, ne_of_gt hR]
    ring
  exact hsum.congr_deriv hcoeff

end Section10Lemma1028
