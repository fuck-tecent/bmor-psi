import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiMovingSigmaClaim146SourceAssembly

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131TailDecay (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 400000 in
def Section13HatAsymptoticContract (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M : ℝ), 4 ≤ M →
    weightedHat H sign (M + 2) ≤
      (C / (M * Real.log (Real.exp 1 * M)) ^ 2) *
        weightedHat H sign M

set_option maxHeartbeats 400000 in
theorem weightedHat_antitoneOn_Icc_closed
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {s M : ℝ}
    (hs : 2 + sign.epsilon ≤ s) :
    AntitoneOn (weightedHat H sign) (Icc s M) := by
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have hs0 : 0 < s := by linarith
  apply antitoneOn_of_deriv_nonpos (convex_Icc s M)
  · exact (continuousOn_id.pow 2).mul
      ((hH.continuous sign).mono (by
        intro x hx
        exact hs0.trans_le hx.1))
  · intro x hx
    have hx' : x ∈ Ioo s M := by simpa only [interior_Icc] using hx
    exact (hH.dde sign x (lt_of_le_of_lt hs hx'.1)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ioo s M := by simpa only [interior_Icc] using hx
    rw [(hH.dde sign x (lt_of_le_of_lt hs hx'.1)).deriv]
    have hx0 : 0 ≤ x := (hs0.trans hx'.1).le
    have hs2 : 2 ≤ s := by linarith
    have hxm1 : 0 < x - 1 := by linarith [hs2, hx'.1]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0)
      (le_of_lt (hH.positive sign.opposite (x - 1) hxm1))

set_option maxHeartbeats 400000 in
private lemma log_e_mul_ge_one {M : ℝ} (hM : 4 ≤ M) :
    1 ≤ Real.log (Real.exp 1 * M) := by
  have hM1 : 1 ≤ M := by linarith
  have hMne : M ≠ 0 := by linarith
  rw [Real.log_mul (Real.exp_ne_zero 1) hMne, Real.log_exp]
  linarith [Real.log_nonneg hM1]

set_option maxHeartbeats 400000 in
theorem proposition131_source_strength_tail_decay
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (hAsymp : Section13HatAsymptoticContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M s : ℝ),
      4 ≤ M → 2 + sign.epsilon ≤ s → s ≤ M →
      weightedHat H sign (M + 2) ≤
        (C / (M * Real.log (Real.exp 1 * M)) ^ 2) *
          weightedHat H sign s := by
  obtain ⟨C, hC, hAdjacent⟩ := hAsymp
  refine ⟨C, hC, ?_⟩
  intro sign M s hM hs hsM
  have hmono : weightedHat H sign M ≤ weightedHat H sign s :=
    weightedHat_antitoneOn_Icc_closed hH sign hs
      (show s ∈ Icc s M by exact ⟨le_rfl, hsM⟩)
      (show M ∈ Icc s M by exact ⟨hsM, le_rfl⟩) hsM
  have hMpos : 0 < M := by linarith
  have hlog : 0 < Real.log (Real.exp 1 * M) :=
    lt_of_lt_of_le zero_lt_one (log_e_mul_ge_one hM)
  have hcoef : 0 ≤ C /
      (M * Real.log (Real.exp 1 * M)) ^ 2 :=
    div_nonneg hC (sq_nonneg _)
  exact (hAdjacent sign M hM).trans
    (mul_le_mul_of_nonneg_left hmono hcoef)

set_option maxHeartbeats 400000 in
theorem section13HatAsymptoticContract_implies_proposition131TailDecay
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (hAsymp : Section13HatAsymptoticContract H) :
    Proposition131TailDecayContract H := by
  obtain ⟨C, hC, hstrong⟩ :=
    proposition131_source_strength_tail_decay hH hAsymp
  refine ⟨C, hC, ?_⟩
  intro sign M s hM hs hsM
  have hMpos : 0 < M := by linarith
  have hL : 1 ≤ Real.log (Real.exp 1 * M) := log_e_mul_ge_one hM
  have hML : M ≤ M * Real.log (Real.exp 1 * M) := by
    nlinarith
  have hsq : M ^ 2 ≤ (M * Real.log (Real.exp 1 * M)) ^ 2 :=
    (sq_le_sq₀ hMpos.le (mul_nonneg hMpos.le (zero_le_one.trans hL))).2 hML
  have hcoef : C / (M * Real.log (Real.exp 1 * M)) ^ 2 ≤ C / M ^ 2 :=
    div_le_div_of_nonneg_left hC (sq_pos_of_pos hMpos) hsq
  have hWs : 0 ≤ weightedHat H sign s := by
    have hs0 : 0 < s := by
      have heps : 0 ≤ sign.epsilon := by
        cases sign <;> simp [ErrorSign.epsilon]
      linarith
    exact (mul_pos (sq_pos_of_pos hs0) (hH.positive sign s hs0)).le
  exact (hstrong sign M s hM hs hsM).trans
    (mul_le_mul_of_nonneg_right hcoef hWs)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
