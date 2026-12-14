import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget_P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedRemainder
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.MellinDirichletIdentity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical Topology

open Complex MeasureTheory Set Filter ArithmeticFunction

noncomputable section

theorem zeroCount_le_of_validIntervalCoeff
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α span centre coeff shiftLog : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hspan : 0 ≤ span) (hcentre : 0 ≤ centre)
    (hval : ValidZeroIntervalCoeff α span centre coeff shiftLog)
    (t : ℝ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 ∧
      (t + sgn * centre) - span / 2 ≤ ρ.im ∧ ρ.im ≤ (t + sgn * centre) + span / 2) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      coeff * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + shiftLog) := by
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ f)
  have hbase_nn : 0 ≤ Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) := add_nonneg (add_nonneg (Real.log_nonneg hf1) (clampedGAlpha_nonneg α))
      (Real.log_nonneg (by linarith [abs_nonneg t]))
  have hshift_c : |sgn * centre| = centre := by
    rw [abs_mul, abs_of_nonneg hcentre]
    rcases hsgn with rfl | rfl <;> simp
  rcases hval with ⟨hc, hs⟩ | ⟨E, hE, hker, hc, hs⟩
  · have hpt := zeroIntervalCount_pointwise hGRH ψ hprim hψ hα1 hα2 (t + sgn * centre) hspan S hS
    have hlog := log_four_add_shift_le t (sgn * centre)
    rw [hshift_c] at hlog
    have hfac_nn : 0 ≤ (α ^ 2 + (span / 2) ^ 2) / (2 * α) := by positivity
    have hsh_nn : 0 ≤ shiftLog := (Real.log_nonneg (by linarith)).trans hs
    refine hpt.trans ?_
    calc ((α ^ 2 + (span / 2) ^ 2) / (2 * α)) *
            (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t + sgn * centre|))
        ≤ ((α ^ 2 + (span / 2) ^ 2) / (2 * α)) *
            (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + shiftLog) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac_nn
      _ ≤ coeff * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + shiftLog) :=
          mul_le_mul_of_nonneg_right hc (by linarith)
  · have harc := zeroIntervalCount_arctan hGRH ψ hprim hψ hα1 hα2 (t + sgn * centre) hspan hE hker S hS
    have hlog : Real.log (4 + |t + sgn * centre| + span / 2 + E) ≤
        Real.log (4 + |t|) + Real.log (1 + (centre + span / 2 + E) / 4) := by
      have h1 : 4 + |t + sgn * centre| + span / 2 + E ≤
          (4 + |t|) * (1 + (centre + span / 2 + E) / 4) := by
        have htri : |t + sgn * centre| ≤ |t| + centre := by
          calc |t + sgn * centre| ≤ |t| + |sgn * centre| := abs_add_le _ _
            _ = |t| + centre := by rw [hshift_c]
        nlinarith [abs_nonneg t]
      have hpos1 : 0 < 4 + |t + sgn * centre| + span / 2 + E := by linarith [abs_nonneg (t + sgn * centre)]
      have hpos2 : 0 < 4 + |t| := by linarith [abs_nonneg t]
      have hpos3 : 0 < 1 + (centre + span / 2 + E) / 4 := by linarith
      exact (Real.log_le_log hpos1 h1).trans_eq (Real.log_mul hpos2.ne' hpos3.ne')
    have hfac_nn : 0 ≤ (span + 2 * E) / (2 * ((314 / 100 : ℝ) - α / E - α / (span + E))) :=
      div_nonneg (by linarith) (by linarith)
    have hsh_nn : 0 ≤ shiftLog := (Real.log_nonneg (by linarith)).trans hs
    refine harc.trans ?_
    calc ((span + 2 * E) / (2 * ((314 / 100 : ℝ) - α / E - α / (span + E)))) *
            (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t + sgn * centre| + span / 2 + E))
        ≤ ((span + 2 * E) / (2 * ((314 / 100 : ℝ) - α / E - α / (span + E)))) *
            (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + shiftLog) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac_nn
      _ ≤ coeff * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + shiftLog) :=
          mul_le_mul_of_nonneg_right hc (by linarith)

theorem trapezoidZeroSum_le_of_binPartition
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {a b wLo wHi α r E w : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hr : 0 ≤ r) (hE : 1 ≤ E) (hw : 0 < w)
    (bins : List (ℝ × ℝ × ℝ × ℝ))
    (hbins_valid : ∀ b4 ∈ bins,
      0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
      ValidZeroIntervalCoeff α (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2)
    (hbins_cover : ∀ ξ : ℝ, r < ξ → ξ < E + w → ∃ b4 ∈ bins, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1)
    (t : ℝ) (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let second := jumps + variation
    let factor := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
    let tailScale := (2 * factor / w) * second
    let A := windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α)) +
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum +
      tailScale / E
    let B :=
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum +
      tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖ ≤
      A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B := by
  intro lo hi jumps variation second factor tailScale A B
  set L : ℝ := Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ f)
  have hL_nn : 0 ≤ L := add_nonneg (add_nonneg (Real.log_nonneg hf1) (clampedGAlpha_nonneg α))
    (Real.log_nonneg (by linarith [abs_nonneg t]))

  let S_cen := S.filter (fun ρ => |ρ.im - t| ≤ r)
  let S_mid := S.filter (fun ρ => r < |ρ.im - t| ∧ |ρ.im - t| < E + w)
  let S_tail := S.filter (fun ρ => E + w ≤ |ρ.im - t|)
  let g : ℂ → ℝ := fun ρ =>
    (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
      ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖
  have hpart : ∑ ρ ∈ S, g ρ ≤ (∑ ρ ∈ S_cen, g ρ) + (∑ ρ ∈ S_mid, g ρ) + (∑ ρ ∈ S_tail, g ρ) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun ρ => |ρ.im - t| ≤ r) g).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun ρ => ¬ |ρ.im - t| ≤ r))
      (fun ρ => |ρ.im - t| < E + w) g).symm
    have hm_eq : (S.filter (fun ρ => ¬ |ρ.im - t| ≤ r)).filter (fun ρ => |ρ.im - t| < E + w) = S_mid := by
      ext ρ; simp [S_mid, not_le, and_assoc]
    have ht_eq : (S.filter (fun ρ => ¬ |ρ.im - t| ≤ r)).filter (fun ρ => ¬ |ρ.im - t| < E + w) ⊆ S_tail := by
      intro ρ hρ; simp only [S_tail, Finset.mem_filter, not_lt] at hρ ⊢; exact ⟨hρ.1.1, hρ.2⟩
    rw [h1, h2, hm_eq]
    have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := g) ht_eq
      (fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    linarith

  have hcen : ∑ ρ ∈ S_cen, g ρ ≤ (windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α))) * L := by
    have hcnt := zeroIntervalCount_pointwise hGRH ψ hprim hψ hα1 hα2 t (by linarith : 0 ≤ 2 * r) S_cen
      (fun ρ hρ => by
        obtain ⟨hρS, habs⟩ := Finset.mem_filter.mp hρ
        have hlr := abs_le.mp habs
        exact ⟨(hS ρ hρS).1, (hS ρ hρS).2, by linarith, by linarith⟩)
    rw [show 2 * r / 2 = r by ring] at hcnt
    have hwin_nn : 0 ≤ windowIntegral a b wLo wHi :=
      (norm_nonneg _).trans (norm_trapezoidFourier_le_windowIntegral hwLo hwHi hlo hab 0)
    calc ∑ ρ ∈ S_cen, g ρ
        ≤ ∑ ρ ∈ S_cen, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            windowIntegral a b wLo wHi :=
          Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
            (norm_trapezoidFourier_le_windowIntegral hwLo hwHi hlo hab _) (Nat.cast_nonneg _)
      _ = windowIntegral a b wLo wHi * ∑ ρ ∈ S_cen, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ windowIntegral a b wLo wHi * (((α ^ 2 + r ^ 2) / (2 * α)) * L) :=
          mul_le_mul_of_nonneg_left hcnt hwin_nn
      _ = (windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α))) * L := by ring

  have hsec_nn : 0 ≤ second := by
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hhi_pos : 0 < b + wHi := by linarith
    have h1 : 1 / a ^ 2 ≤ 1 / lo ^ 2 := one_div_le_one_div_of_le (pow_pos hlo 2) (pow_le_pow_left₀ hlo.le (by linarith) 2)
    have h2 : 1 / b ^ 2 ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (pow_pos ha_pos 2) (pow_le_pow_left₀ ha_pos.le hab 2)
    have h3 : 1 / hi ^ 2 ≤ 1 / b ^ 2 := one_div_le_one_div_of_le (pow_pos hb_pos 2) (pow_le_pow_left₀ hb_pos.le (by linarith) 2)
    have hA : 0 ≤ jumps := by dsimp [jumps]; positivity
    have hB : 0 ≤ lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo := div_nonneg (mul_nonneg hlo.le (by linarith)) hwLo.le
    have hC : 0 ≤ hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi := div_nonneg (mul_nonneg hhi_pos.le (by linarith)) hwHi.le
    dsimp [second, variation]; linarith
  have htail : ∑ ρ ∈ S_tail, g ρ ≤
      (tailScale / E) * L + tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) := by
    have hwb := wideZeroBin_tail_bound hGRH ψ hprim hψ hα1 hα2 hE hw hsec_nn t S_tail
      (fun ρ hρ => by
        obtain ⟨hρS, hge⟩ := Finset.mem_filter.mp hρ
        exact ⟨(hS ρ hρS).1, (hS ρ hρS).2, hge⟩)
    refine (Finset.sum_le_sum fun ρ hρ => ?_).trans hwb
    have hge := (Finset.mem_filter.mp hρ).2
    have hne : ρ.im - t ≠ 0 := by intro h0; rw [h0, abs_zero] at hge; linarith
    exact mul_le_mul_of_nonneg_left
      (norm_trapezoidFourier_le_second hwLo hwHi hlo hab hne) (Nat.cast_nonneg _)

  have hmid : ∑ ρ ∈ S_mid, g ρ ≤
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum * L +
      (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum := by

    have hbin_bd : ∀ b4 ∈ bins,
        ∑ ρ ∈ S_mid.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1), g ρ ≤
          (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * (L + b4.2.2.2) := by
      intro b4 hb4
      obtain ⟨hb_lo, hb_le, hval⟩ := hbins_valid b4 hb4
      let S_bin := S_mid.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1)
      let S_pos := S_bin.filter (fun ρ => 0 ≤ ρ.im - t)
      let S_neg := S_bin.filter (fun ρ => ¬ 0 ≤ ρ.im - t)
      have hsp := (Finset.sum_filter_add_sum_filter_not S_bin (fun ρ => 0 ≤ ρ.im - t) g).symm
      rw [hsp]
      have henv_nn := trapezoidFourierEnvelope_nonneg hwLo hwHi hlo hab b4.1
      have hcnt_pos : ∑ ρ ∈ S_pos, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
          b4.2.2.1 * (L + b4.2.2.2) :=
        zeroCount_le_of_validIntervalCoeff hGRH ψ hprim hψ hα1 hα2 (by linarith) (by linarith) hval
          t 1 (Or.inl rfl) S_pos fun ρ hρ => by
            obtain ⟨hbin, hpos⟩ := Finset.mem_filter.mp hρ
            obtain ⟨hmid_m, h1, h2⟩ := Finset.mem_filter.mp hbin
            rw [abs_of_nonneg hpos] at h1 h2
            exact ⟨(hS ρ (Finset.mem_filter.mp hmid_m).1).1, (hS ρ (Finset.mem_filter.mp hmid_m).1).2,
              by linarith, by linarith⟩
      have hcnt_neg : ∑ ρ ∈ S_neg, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
          b4.2.2.1 * (L + b4.2.2.2) :=
        zeroCount_le_of_validIntervalCoeff hGRH ψ hprim hψ hα1 hα2 (by linarith) (by linarith) hval
          t (-1) (Or.inr rfl) S_neg fun ρ hρ => by
            obtain ⟨hbin, hneg⟩ := Finset.mem_filter.mp hρ
            obtain ⟨hmid_m, h1, h2⟩ := Finset.mem_filter.mp hbin
            rw [abs_of_neg (not_le.mp hneg)] at h1 h2
            exact ⟨(hS ρ (Finset.mem_filter.mp hmid_m).1).1, (hS ρ (Finset.mem_filter.mp hmid_m).1).2,
              by linarith, by linarith⟩
      have hbound_side : ∀ T : Finset ℂ, T ⊆ S_bin →
          ∑ ρ ∈ T, g ρ ≤ trapezoidFourierEnvelope a b wLo wHi b4.1 *
            ∑ ρ ∈ T, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
        intro T hT
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have h1 : b4.1 ≤ |ρ.im - t| := (Finset.mem_filter.mp (hT hρ)).2.1
        have henv := (norm_trapezoidFourier_le_envelope hwLo hwHi hlo hab (ρ.im - t)).trans
          (trapezoidFourierEnvelope_antitone hwLo hwHi hlo hab hb_lo h1)
        rw [mul_comm (trapezoidFourierEnvelope a b wLo wHi b4.1)]
        exact mul_le_mul_of_nonneg_left henv (Nat.cast_nonneg _)
      have hp_le := (hbound_side S_pos (Finset.filter_subset _ _)).trans
        (mul_le_mul_of_nonneg_left hcnt_pos henv_nn)
      have hn_le := (hbound_side S_neg (Finset.filter_subset _ _)).trans
        (mul_le_mul_of_nonneg_left hcnt_neg henv_nn)
      linarith

    have hcov_sum :
        ∑ ρ ∈ S_mid, g ρ ≤
          (bins.map fun b4 => ∑ ρ ∈ S_mid.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1), g ρ).sum := by
      have haux : ∀ (l : List (ℝ × ℝ × ℝ × ℝ)) (T : Finset ℂ),
          (∀ ρ ∈ T, ∃ b4 ∈ l, b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1) →
          ∑ ρ ∈ T, g ρ ≤
            (l.map fun b4 => ∑ ρ ∈ T.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1), g ρ).sum := by
        intro l
        induction l with
        | nil =>
          intro T hcov
          have hT : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ => by
            obtain ⟨_, hb, _⟩ := hcov ρ hρ; simp at hb
          simp [hT]
        | cons b4 rest ih =>
          intro T hcov
          simp only [List.map_cons, List.sum_cons]
          let T1 := T.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1)
          let T2 := T.filter (fun ρ => ¬ (b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1))
          rw [← Finset.sum_filter_add_sum_filter_not T (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1) g]
          refine add_le_add le_rfl ?_
          have hT2 := ih T2 fun ρ hρ => by
            obtain ⟨hρT, hnot⟩ := Finset.mem_filter.mp hρ
            obtain ⟨b4', hb4', hbounds⟩ := hcov ρ hρT
            rcases List.mem_cons.mp hb4' with rfl | hrest
            · exact absurd hbounds hnot
            · exact ⟨b4', hrest, hbounds⟩
          refine hT2.trans ?_
          clear hT2 ih hcov
          induction rest with
          | nil => simp
          | cons b5 tl iht =>
            simp only [List.map_cons, List.sum_cons]
            refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => by
              simp only [T2, Finset.mem_filter] at hρ ⊢; exact ⟨hρ.1.1, hρ.2⟩)
              (fun _ _ _ => by dsimp [g]; positivity)) iht
      exact haux bins S_mid fun ρ hρ =>
        hbins_cover |ρ.im - t| (Finset.mem_filter.mp hρ).2.1 (Finset.mem_filter.mp hρ).2.2
    have hlist_le :
        (bins.map fun b4 => ∑ ρ ∈ S_mid.filter (fun ρ => b4.1 ≤ |ρ.im - t| ∧ |ρ.im - t| ≤ b4.2.1), g ρ).sum ≤
        (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * (L + b4.2.2.2)).sum := by
      clear hcov_sum hbins_cover
      induction bins with
      | nil => simp
      | cons b4 tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hbin_bd b4 (by simp))
          (ih (fun b5 hb5 => hbins_valid b5 (List.mem_cons_of_mem _ hb5))
            (fun b5 hb5 => hbin_bd b5 (List.mem_cons_of_mem _ hb5)))
    have hlist_split :
        (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * (L + b4.2.2.2)).sum =
        (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum * L +
        (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum := by
      clear hlist_le hcov_sum hbin_bd hbins_valid hbins_cover
      induction bins with
      | nil => simp
      | cons b4 tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]; ring
    exact hcov_sum.trans (hlist_le.trans_eq hlist_split)
  have htot :
      (windowIntegral a b wLo wHi * ((α ^ 2 + r ^ 2) / (2 * α))) * L +
      ((bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1).sum * L +
       (bins.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b wLo wHi b4.1 * b4.2.2.2).sum) +
      ((tailScale / E) * L + tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))) =
      A * L + B := by
    dsimp [A, B]; ring
  linarith

theorem trapezoidZeroSum_le_of_cumulativeBins
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {a b wLo wHi α E w : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hE : 1 ≤ E) (hw : 0 < w)
    (n : ℕ) (hn : 1 ≤ n)
    (edges : Fin (n + 1) → ℝ)
    (hedge0 : edges 0 = 0)
    (hedge_mono : Monotone edges)
    (hedge_end : E + w ≤ edges (Fin.last n))
    (coeff shift : Fin n → ℝ)
    (hvalid : ∀ i : Fin n,
      ValidZeroIntervalCoeff α (2 * edges i.succ) 0 (coeff i) (shift i))
    (t : ℝ) (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let second := jumps + variation
    let factor := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
    let tailScale := (2 * factor / w) * second
    let h_val : Fin (n + 1) → ℝ := fun j =>
      if j.val < n then trapezoidFourierEnvelope a b wLo wHi (edges j) else 0
    let A := (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i) + tailScale / E
    let B := (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i * shift i) +
      tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖ ≤
      A * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) + B := by
  intro lo hi jumps variation second factor tailScale h_val A B
  set L : ℝ := Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)
  let g : ℂ → ℝ := fun ρ =>
    (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
      ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖
  let S_in := S.filter (fun ρ => |ρ.im - t| < E + w)
  let S_tail := S.filter (fun ρ => E + w ≤ |ρ.im - t|)
  have hpart : ∑ ρ ∈ S, g ρ = (∑ ρ ∈ S_in, g ρ) + (∑ ρ ∈ S_tail, g ρ) := by
    have h := (Finset.sum_filter_add_sum_filter_not S (fun ρ => |ρ.im - t| < E + w) g).symm
    rw [h]; congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ρ; simp only [S_tail, Finset.mem_filter, not_lt]

  have hdiff_nn : ∀ i : Fin n, 0 ≤ h_val i.castSucc - h_val i.succ := by
    intro i
    dsimp only [h_val]
    have hi_lt : (i.castSucc : ℕ) < n := i.isLt
    simp only [hi_lt, ↓reduceIte]
    by_cases hsucc : (i.succ : ℕ) < n
    · simp only [hsucc, ↓reduceIte]
      have h0 : 0 ≤ edges i.castSucc := by
        rw [← hedge0]; exact hedge_mono (Fin.zero_le _)
      have hle : edges i.castSucc ≤ edges i.succ := hedge_mono (Fin.le_of_lt i.castSucc_lt_succ)
      linarith [trapezoidFourierEnvelope_antitone hwLo hwHi hlo hab h0 hle]
    · simp only [hsucc, ↓reduceIte, sub_zero]
      exact trapezoidFourierEnvelope_nonneg hwLo hwHi hlo hab (edges i.castSucc)

  have hpt_abel : ∀ ρ ∈ S_in,
      ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖ ≤
        ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) *
          (if |ρ.im - t| ≤ edges i.succ then (1 : ℝ) else 0) := by
    intro ρ hρ
    have hlt_end : |ρ.im - t| < edges (Fin.last n) := lt_of_lt_of_le (Finset.mem_filter.mp hρ).2 hedge_end

    have hex : ∃ k : ℕ, ∃ hk : k < n, |ρ.im - t| ≤ edges ⟨k + 1, Nat.succ_lt_succ hk⟩ :=
      ⟨n - 1, by lia, by
        have hlast : (⟨n - 1 + 1, Nat.succ_lt_succ (by lia : n - 1 < n)⟩ : Fin (n + 1)) = Fin.last n := by
          ext; simp; lia
        rw [hlast]; exact hlt_end.le⟩
    let k₀ : ℕ := Nat.find hex
    have hk₀_spec := Nat.find_spec hex
    obtain ⟨hk₀_lt, hk₀_le⟩ := hk₀_spec
    let i₀ : Fin n := ⟨k₀, hk₀_lt⟩

    have hge_prev : edges i₀.castSucc ≤ |ρ.im - t| := by
      by_cases hk0 : k₀ = 0
      · have : i₀.castSucc = 0 := by ext; simp [i₀, hk0]
        rw [this, hedge0]; exact abs_nonneg _
      · have hprev_lt : k₀ - 1 < k₀ := by lia
        have hnot := Nat.find_min hex hprev_lt
        push Not at hnot
        have h1 := hnot (by lia)
        have heq : (⟨k₀ - 1 + 1, Nat.succ_lt_succ (by lia : k₀ - 1 < n)⟩ : Fin (n + 1)) = i₀.castSucc := by
          ext; simp [i₀]; lia
        rw [heq] at h1
        exact h1.le

    have hge_h : h_val i₀.castSucc ≤
        ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) *
          (if |ρ.im - t| ≤ edges i.succ then (1 : ℝ) else 0) := by
      have htel :
          ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i₀ ≤ i),
            (h_val i.castSucc - h_val i.succ) = h_val i₀.castSucc := by
        let Hseq : ℕ → ℝ := fun j => if hj : k₀ + j < n + 1 then h_val ⟨k₀ + j, hj⟩ else 0
        have hrew :
            ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i₀ ≤ i),
              (h_val i.castSucc - h_val i.succ) =
            ∑ m ∈ Finset.range (n - k₀), (Hseq m - Hseq (m + 1)) := by
          refine Finset.sum_nbij (fun i => i.val - k₀) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (by have := i.isLt; lia)
          · intro a ha b hb h
            have ha' : k₀ ≤ a.val := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
            have hb' : k₀ ≤ b.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
            ext; lia
          · intro m hm
            have hm' := Finset.mem_range.mp (Finset.mem_coe.mp hm)
            exact ⟨⟨k₀ + m, by lia⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i₀]⟩),
              by simp⟩
          · intro i hi
            have hi' : k₀ ≤ i.val := (Finset.mem_filter.mp hi).2
            have h1 : k₀ + (i.val - k₀) < n + 1 := by have := i.isLt; lia
            have h2 : k₀ + (i.val - k₀ + 1) < n + 1 := by have := i.isLt; lia
            dsimp [Hseq]
            simp only [h1, h2, ↓reduceDIte]
            have he1 : (⟨k₀ + (i.val - k₀), h1⟩ : Fin (n + 1)) = i.castSucc := by ext; simp; lia
            have he2 : (⟨k₀ + (i.val - k₀ + 1), h2⟩ : Fin (n + 1)) = i.succ := by ext; simp; lia
            rw [he1, he2]
        rw [hrew]
        have hsum_neg :
            ∑ m ∈ Finset.range (n - k₀), (Hseq m - Hseq (m + 1)) =
            -(∑ m ∈ Finset.range (n - k₀), (Hseq (m + 1) - Hseq m)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hsum_neg, Finset.sum_range_sub Hseq (n - k₀)]
        have h2 : k₀ + (n - k₀) < n + 1 := by lia
        have h1 : k₀ < n + 1 := by lia
        dsimp [Hseq]
        simp only [h2, h1, ↓reduceDIte]
        have hlast_z : h_val ⟨k₀ + (n - k₀), h2⟩ = 0 := by
          dsimp [h_val]; have hnot : ¬ (k₀ + (n - k₀) < n) := by lia
          simp [hnot]
        have hfirst_eq : (⟨k₀, h1⟩ : Fin (n + 1)) = i₀.castSucc := by ext; simp [i₀]
        rw [hlast_z, hfirst_eq]; ring
      rw [← htel]
      calc ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i₀ ≤ i),
              (h_val i.castSucc - h_val i.succ)
          = ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i₀ ≤ i),
              (h_val i.castSucc - h_val i.succ) *
                (if |ρ.im - t| ≤ edges i.succ then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi_ge : i₀ ≤ i := (Finset.mem_filter.mp hi).2
            have hle_i : |ρ.im - t| ≤ edges i.succ := hk₀_le.trans (hedge_mono (Fin.succ_le_succ_iff.mpr hi_ge))
            simp [hle_i]
        _ ≤ ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) *
              (if |ρ.im - t| ≤ edges i.succ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => mul_nonneg (hdiff_nn i) (by split_ifs <;> linarith))
    have h0_prev : 0 ≤ edges i₀.castSucc := by rw [← hedge0]; exact hedge_mono (Fin.zero_le _)
    have hhi₀ : h_val i₀.castSucc = trapezoidFourierEnvelope a b wLo wHi (edges i₀.castSucc) := by
      dsimp [h_val]; simp [i₀.isLt]
    calc ‖trapezoidFourier a b wLo wHi (ρ.im - t)‖
        ≤ trapezoidFourierEnvelope a b wLo wHi |ρ.im - t| :=
          norm_trapezoidFourier_le_envelope hwLo hwHi hlo hab (ρ.im - t)
      _ ≤ trapezoidFourierEnvelope a b wLo wHi (edges i₀.castSucc) :=
          trapezoidFourierEnvelope_antitone hwLo hwHi hlo hab h0_prev hge_prev
      _ = h_val i₀.castSucc := hhi₀.symm
      _ ≤ _ := hge_h

  have hin : ∑ ρ ∈ S_in, g ρ ≤
      (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i) * L +
      (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i * shift i) := by
    calc ∑ ρ ∈ S_in, g ρ
        ≤ ∑ ρ ∈ S_in, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) *
              (if |ρ.im - t| ≤ edges i.succ then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hpt_abel ρ hρ) (Nat.cast_nonneg _)
      _ = ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) *
            ∑ ρ ∈ S_in.filter (fun ρ => |ρ.im - t| ≤ edges i.succ),
              (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
      _ ≤ ∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * (coeff i * (L + shift i)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hdiff_nn i)
          have h0_succ : 0 ≤ edges i.succ := by rw [← hedge0]; exact hedge_mono (Fin.zero_le _)
          exact zeroCount_le_of_validIntervalCoeff hGRH ψ hprim hψ hα1 hα2 (by linarith) le_rfl
            (hvalid i) t 1 (Or.inl rfl) (S_in.filter (fun ρ => |ρ.im - t| ≤ edges i.succ))
            fun ρ hρ => by
              obtain ⟨hρin, habs⟩ := Finset.mem_filter.mp hρ
              have hρS := (Finset.mem_filter.mp hρin).1
              have hlr := abs_le.mp habs
              exact ⟨(hS ρ hρS).1, (hS ρ hρS).2, by linarith, by linarith⟩
      _ = (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i) * L +
          (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i * shift i) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring

  have hsec_nn : 0 ≤ second := by
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hhi_pos : 0 < b + wHi := by linarith
    have h1 : 1 / a ^ 2 ≤ 1 / lo ^ 2 := one_div_le_one_div_of_le (pow_pos hlo 2) (pow_le_pow_left₀ hlo.le (by linarith) 2)
    have h2 : 1 / b ^ 2 ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (pow_pos ha_pos 2) (pow_le_pow_left₀ ha_pos.le hab 2)
    have h3 : 1 / hi ^ 2 ≤ 1 / b ^ 2 := one_div_le_one_div_of_le (pow_pos hb_pos 2) (pow_le_pow_left₀ hb_pos.le (by linarith) 2)
    have hA : 0 ≤ jumps := by dsimp [jumps]; positivity
    have hB : 0 ≤ lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo := div_nonneg (mul_nonneg hlo.le (by linarith)) hwLo.le
    have hC : 0 ≤ hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi := div_nonneg (mul_nonneg hhi_pos.le (by linarith)) hwHi.le
    dsimp [second, variation]; linarith
  have htail : ∑ ρ ∈ S_tail, g ρ ≤
      (tailScale / E) * L + tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) := by
    have hwb := wideZeroBin_tail_bound hGRH ψ hprim hψ hα1 hα2 hE hw hsec_nn t S_tail
      (fun ρ hρ => by
        obtain ⟨hρS, hge⟩ := Finset.mem_filter.mp hρ
        exact ⟨(hS ρ hρS).1, (hS ρ hρS).2, hge⟩)
    refine (Finset.sum_le_sum fun ρ hρ => ?_).trans hwb
    have hge := (Finset.mem_filter.mp hρ).2
    have hne : ρ.im - t ≠ 0 := by intro h0; rw [h0, abs_zero] at hge; linarith
    exact mul_le_mul_of_nonneg_left
      (norm_trapezoidFourier_le_second hwLo hwHi hlo hab hne) (Nat.cast_nonneg _)
  have htot :
      ((∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i) * L +
       (∑ i : Fin n, (h_val i.castSucc - h_val i.succ) * coeff i * shift i)) +
      ((tailScale / E) * L + tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2))) =
      A * L + B := by
    dsimp [A, B]; ring
  rw [hpart]; linarith

def trapezoidLaplace (a b wLo wHi : ℝ) (z : ℂ) : ℂ :=
  ∫ u in (a - wLo)..(b + wHi),
    ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))

theorem trapezoidLaplace_I_mul (a b wLo wHi ξ : ℝ) :
    trapezoidLaplace a b wLo wHi (I * (ξ : ℂ)) = trapezoidFourier a b wLo wHi ξ := rfl

theorem norm_trapezoidLaplace_le_zero {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (z : ℂ) :
    ‖trapezoidLaplace a b wLo wHi z‖ ≤
      windowIntegral a b wLo wHi * Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))) := by
  have hle : a - wLo ≤ b + wHi := by linarith
  have hint_win : IntervalIntegrable (fun u : ℝ => trapezoidWindow a b wLo wHi u / u) volume (a - wLo) (b + wHi) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => ?_
    rw [Set.uIcc_of_le hle] at hu
    linarith [hu.1]
  have hbound : ∀ u ∈ Set.Ioc (a - wLo) (b + wHi),
      ‖((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
        (trapezoidWindow a b wLo wHi u / u) * Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))) := by
    intro u hu
    have hu_pos : 0 < u := lt_trans hlo hu.1
    have hnn : 0 ≤ trapezoidWindow a b wLo wHi u / u :=
      div_nonneg (trapezoidWindow_nonneg _ _ _ _ _) hu_pos.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.norm_exp]
    have hre : (z * (u : ℂ)).re = z.re * u := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hnn
    by_cases hzr : 0 ≤ z.re
    · exact (mul_le_mul_of_nonneg_left hu.2 hzr).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hu.1.le (le_of_not_ge hzr)).trans (le_max_left _ _)
  have hcont_w : ContinuousOn (fun u : ℝ => trapezoidWindow a b wLo wHi u / u)
      (Set.uIcc (a - wLo) (b + wHi)) :=
    (continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => by
      rw [Set.uIcc_of_le hle] at hu; linarith [hu.1]
  have hcont_int : ContinuousOn
      (fun u : ℝ => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)))
      (Set.uIcc (a - wLo) (b + wHi)) :=
    (Complex.continuous_ofReal.comp_continuousOn hcont_w).mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ => (trapezoidWindow a b wLo wHi u / u) * Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))))
      volume (a - wLo) (b + wHi) := hint_win.mul_const _
  calc ‖trapezoidLaplace a b wLo wHi z‖
      ≤ ∫ u in (a - wLo)..(b + wHi),
          ‖((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ u in (a - wLo)..(b + wHi),
          (trapezoidWindow a b wLo wHi u / u) * Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))) := by
        refine intervalIntegral.integral_mono_on hle hcont_int.norm.intervalIntegrable hint_rhs fun u hu => ?_
        by_cases hu_eq : u = a - wLo
        · subst hu_eq; simp [trapezoidWindow_eq_zero_of_le le_rfl]
        · exact hbound u ⟨lt_of_le_of_ne hu.1 (Ne.symm hu_eq), hu.2⟩
    _ = (∫ u in (a - wLo)..(b + wHi), trapezoidWindow a b wLo wHi u / u) *
          Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))) :=
        intervalIntegral.integral_mul_const _ _
    _ = windowIntegral a b wLo wHi * Real.exp (max (z.re * (a - wLo)) (z.re * (b + wHi))) := by
        rw [integral_trapezoidWindow_div_eq hwLo hwHi hlo hab]

private lemma ibp_exp_complex {p q : ℝ} (_hpq : p ≤ q) {z : ℂ} (hz : z ≠ 0)
    (f f' : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.uIcc p q, HasDerivAt f (f' u) u)
    (hcont' : ContinuousOn f' (Set.uIcc p q)) :
    ∫ u in p..q, (f u : ℂ) * Complex.exp (z * (u : ℂ)) =
      (((f q : ℂ) * Complex.exp (z * (q : ℂ)) - (f p : ℂ) * Complex.exp (z * (p : ℂ))) -
        ∫ u in p..q, (f' u : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
  have hprod : ∀ u ∈ Set.uIcc p q,
      HasDerivAt (fun t : ℝ => (f t : ℂ) * Complex.exp (z * (t : ℂ)))
        ((f' u : ℂ) * Complex.exp (z * (u : ℂ)) +
          z * ((f u : ℂ) * Complex.exp (z * (u : ℂ)))) u := by
    intro u hu
    have hfC : HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' u : ℂ) u := (hderiv u hu).ofReal_comp
    have hzu : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)))
        (Complex.exp (z * (u : ℂ)) * z) u := hzu.cexp
    refine (hfC.fun_mul hexp).congr_deriv ?_
    ring
  have hcont_f : ContinuousOn (fun t : ℝ => (f t : ℂ)) (Set.uIcc p q) :=
    Complex.continuous_ofReal.comp_continuousOn (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
  have hcont_f' : ContinuousOn (fun t : ℝ => (f' t : ℂ)) (Set.uIcc p q) :=
    Complex.continuous_ofReal.comp_continuousOn hcont'
  have hcont_exp : ContinuousOn (fun t : ℝ => Complex.exp (z * (t : ℂ))) (Set.uIcc p q) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hi1 : IntervalIntegrable (fun u : ℝ => (f' u : ℂ) * Complex.exp (z * (u : ℂ))) volume p q :=
    (hcont_f'.mul hcont_exp).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u : ℝ => (f u : ℂ) * Complex.exp (z * (u : ℂ))) volume p q :=
    (hcont_f.mul hcont_exp).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add (hi2.const_mul z))
  rw [intervalIntegral.integral_add hi1 (hi2.const_mul z), intervalIntegral.integral_const_mul] at hftc
  have hsolve : z * ∫ u in p..q, (f u : ℂ) * Complex.exp (z * (u : ℂ)) =
      ((f q : ℂ) * Complex.exp (z * (q : ℂ)) - (f p : ℂ) * Complex.exp (z * (p : ℂ))) -
        ∫ u in p..q, (f' u : ℂ) * Complex.exp (z * (u : ℂ)) := by
    linear_combination hftc
  exact eq_div_of_mul_eq hz (by rw [mul_comm]; exact hsolve)

private lemma trapezoidLaplace_ibp_one {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {z : ℂ} (hz : z ≠ 0) :
    trapezoidLaplace a b wLo wHi z =
      -((∫ u in (a - wLo)..a, (((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) +
        (∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) +
        (∫ u in b..(b + wHi), ((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)))) / z := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hle1 : a - wLo ≤ a := by linarith
  have hle3 : b ≤ b + wHi := by linarith
  have hcont_int : ∀ p q : ℝ, a - wLo ≤ p → p ≤ q →
      IntervalIntegrable
        (fun u : ℝ => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)))
        volume p q := fun p q hp hpq => by
    refine ((Complex.continuous_ofReal.comp_continuousOn
      ((continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => by
        rw [Set.uIcc_of_le hpq] at hu; dsimp only [id]; linarith [hu.1])).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).intervalIntegrable
  unfold trapezoidLaplace
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont_int (a - wLo) a le_rfl hle1)
      (hcont_int a (b + wHi) hle1 (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont_int a b hle1 hab)
      (hcont_int b (b + wHi) (by linarith) hle3)]

  have hP1 : ∫ u in (a - wLo)..a,
      ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      (((1 / a : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
        ∫ u in (a - wLo)..a, (((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    have hcongr : ∫ u in (a - wLo)..a,
        ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
        ∫ u in (a - wLo)..a, (((u - (a - wLo)) / (wLo * u) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hle1] at hu
      rw [trapezoidWindow_eq_left_ramp hwLo hab hu.1 hu.2]; congr 2; ring
    rw [hcongr]
    have hibp := ibp_exp_complex hle1 hz (fun u => (u - (a - wLo)) / (wLo * u))
      (fun u => (a - wLo) / (wLo * u ^ 2))
      (fun u hu => by
        rw [Set.uIcc_of_le hle1] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        have hd := ((hasDerivAt_id u).sub_const (a - wLo)).fun_div
          ((hasDerivAt_id u).const_mul wLo) (mul_ne_zero hwLo.ne' hu0)
        refine hd.congr_deriv ?_
        simp only [id_eq]; field_simp [hwLo.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hle1] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero hwLo.ne' (pow_ne_zero 2 hu0))).continuousWithinAt)
    rw [hibp]
    have ha_val : (a - (a - wLo)) / (wLo * a) = 1 / a := by field_simp [hwLo.ne', ha_pos.ne']; ring
    have hlo_val : (a - wLo - (a - wLo)) / (wLo * (a - wLo)) = 0 := by simp
    rw [ha_val, hlo_val, Complex.ofReal_zero, zero_mul, sub_zero]

  have hP2 : ∫ u in a..b,
      ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      ((((1 / b : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) - ((1 / a : ℝ) : ℂ) * Complex.exp (z * (a : ℂ))) -
        ∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    have hcongr : ∫ u in a..b,
        ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
        ∫ u in a..b, ((1 / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hab] at hu
      rw [trapezoidWindow_eq_one_of_mem_Icc hwLo hu.1 hu.2]
    rw [hcongr]
    exact ibp_exp_complex hab hz (fun u => 1 / u) (fun u => -(1 / u ^ 2))
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        simpa [one_div] using hasDerivAt_inv hu0)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).neg.continuousWithinAt)

  have hP3 : ∫ u in b..(b + wHi),
      ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      (-(((1 / b : ℝ) : ℂ) * Complex.exp (z * (b : ℂ))) -
        ∫ u in b..(b + wHi), ((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    have hcongr : ∫ u in b..(b + wHi),
        ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
        ∫ u in b..(b + wHi), (((b + wHi - u) / (wHi * u) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hle3] at hu
      rw [trapezoidWindow_eq_right_ramp hwLo hwHi hab hu.1 hu.2]; congr 2; ring
    rw [hcongr]
    have hibp := ibp_exp_complex hle3 hz (fun u => (b + wHi - u) / (wHi * u))
      (fun u => -((b + wHi) / (wHi * u ^ 2)))
      (fun u hu => by
        rw [Set.uIcc_of_le hle3] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        have hd := ((hasDerivAt_const u (b + wHi)).fun_sub (hasDerivAt_id u)).fun_div
          ((hasDerivAt_id u).const_mul wHi) (mul_ne_zero hwHi.ne' hu0)
        refine hd.congr_deriv ?_
        simp only [id_eq]; field_simp [hwHi.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hle3] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero hwHi.ne' (pow_ne_zero 2 hu0))).neg.continuousWithinAt)
    rw [hibp]
    have hb_val : (b + wHi - b) / (wHi * b) = 1 / b := by field_simp [hwHi.ne', hb_pos.ne']; ring
    have hhi_val : (b + wHi - (b + wHi)) / (wHi * (b + wHi)) = 0 := by simp
    rw [hb_val, hhi_val, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [hP1, hP2, hP3]; ring

private lemma integral_inv_cube_Icc_sw {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫ u in p..q, (2 : ℝ) / u ^ 3 = 1 / p ^ 2 - 1 / q ^ 2 := by
  have hd : ∀ u ∈ Set.uIcc p q, HasDerivAt (fun t : ℝ => -(1 / t ^ 2)) ((2 : ℝ) / u ^ 3) u := by
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le hp hu.1).ne'
    have h := (hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
    refine h.neg.congr_deriv ?_
    field_simp [hu0]; ring
  have hint : IntervalIntegrable (fun u : ℝ => (2 : ℝ) / u ^ 3) volume p q := by
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hpq] at hu
    exact (continuousAt_const.div (continuousAt_id.pow 3)
      (pow_ne_zero 3 (lt_of_lt_of_le hp hu.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring

theorem norm_trapezoidLaplace_le_inv_sq {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {z : ℂ} (hz : z ≠ 0) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    ‖trapezoidLaplace a b wLo wHi z‖ ≤
      (jumps + variation) * Real.exp (max (z.re * lo) (z.re * hi)) / ‖z‖ ^ 2 := by
  intro lo hi jumps variation
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hhi_pos : 0 < hi := by dsimp [hi]; linarith
  set E : ℝ := Real.exp (max (z.re * lo) (z.re * hi))
  have hE_pos : 0 < E := Real.exp_pos _
  have hexp_le : ∀ u : ℝ, lo ≤ u → u ≤ hi → ‖Complex.exp (z * (u : ℂ))‖ ≤ E := by
    intro u h1 h2
    rw [Complex.norm_exp]
    have hre : (z * (u : ℂ)).re = z.re * u := by simp
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    by_cases hzr : 0 ≤ z.re
    · exact (mul_le_mul_of_nonneg_left h2 hzr).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left h1 (le_of_not_ge hzr)).trans (le_max_left _ _)
  have hI1 : ∫ u in lo..a, ((lo / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      ((((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
        ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ))) -
        ∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    have hibp := ibp_exp_complex (by dsimp [lo]; linarith : lo ≤ a) hz
      (fun u => lo / (wLo * u ^ 2)) (fun u => -(2 * lo / (wLo * u ^ 3)))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        have hd := (hasDerivAt_const u lo).fun_div ((hasDerivAt_pow 2 u).const_mul wLo)
          (mul_ne_zero hwLo.ne' (pow_ne_zero 2 hu0))
        refine hd.congr_deriv ?_; field_simp [hwLo.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwLo.ne' (pow_ne_zero 3 hu0))).neg.continuousWithinAt)
    have hlo_simp : lo / (wLo * lo ^ 2) = 1 / (wLo * lo) := by field_simp [hwLo.ne', hlo.ne']
    simpa [hlo_simp] using hibp
  have hI2 : ∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      (((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) -
        ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
        ∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    exact ibp_exp_complex hab hz (fun u => -(1 / u ^ 2)) (fun u => 2 / u ^ 3)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        have hd := (hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
        refine hd.neg.congr_deriv ?_; field_simp [hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hu0)).continuousWithinAt)
  have hI3 : ∫ u in b..hi, ((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ)) -
        ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ))) -
        ∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) / z := by
    have hibp := ibp_exp_complex (by dsimp [hi]; linarith : b ≤ hi) hz
      (fun u => -(hi / (wHi * u ^ 2))) (fun u => 2 * hi / (wHi * u ^ 3))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        have hd := (hasDerivAt_const u hi).fun_div ((hasDerivAt_pow 2 u).const_mul wHi)
          (mul_ne_zero hwHi.ne' (pow_ne_zero 2 hu0))
        refine hd.neg.congr_deriv ?_; field_simp [hwHi.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwHi.ne' (pow_ne_zero 3 hu0))).continuousWithinAt)
    have hhi_simp : -(hi / (wHi * hi ^ 2)) = -(1 / (wHi * hi)) := by field_simp [hwHi.ne', hhi_pos.ne']
    simpa [hhi_simp] using hibp
  have hjump_a : lo / (wLo * a ^ 2) + 1 / a ^ 2 = 1 / (wLo * a) := by
    dsimp [lo]; field_simp [hwLo.ne', ha_pos.ne']; ring
  have hjump_b : -(1 / b ^ 2) + hi / (wHi * b ^ 2) = 1 / (wHi * b) := by
    dsimp [hi]; field_simp [hwHi.ne', hb_pos.ne']; ring
  have htot := trapezoidLaplace_ibp_one hwLo hwHi hlo hab hz
  rw [htot, hI1, hI2, hI3]
  set J1 : ℂ := ∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
  set J2 : ℂ := ∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
  set J3 : ℂ := ∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
  have hcomb :
      -(((((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
          ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ))) - J1) / z +
        ((((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) -
          ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ))) - J2) / z +
        ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ)) -
          ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ))) - J3) / z) / z =
      -(((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
        ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ)) +
        ((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) -
        ((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ)) - J1 - J2 - J3) / z ^ 2 := by
    have hca : (((lo / (wLo * a ^ 2) : ℝ) : ℂ) - ((-(1 / a ^ 2) : ℝ) : ℂ)) = ((1 / (wLo * a) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; linarith [hjump_a]
    have hcb : (((-(1 / b ^ 2) : ℝ) : ℂ) - ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ)) = ((1 / (wHi * b) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; linarith [hjump_b]
    have hdiv' : ∀ A B C : ℂ, -(A / z + B / z + C / z) / z = -(A + B + C) / z ^ 2 := fun A B C => by
      field_simp [hz]
    have hneg_hi : (((-(1 / (wHi * hi)) : ℝ) : ℂ)) = -((1 / (wHi * hi) : ℝ) : ℂ) := Complex.ofReal_neg _
    have hnum :
        ((((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
          ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ))) - J1) +
        ((((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) -
          ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ))) - J2) +
        ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ)) -
          ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ))) - J3) =
        ((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ)) -
          ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ)) +
          ((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ)) -
          ((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ)) - J1 - J2 - J3 := by
      rw [← hca, ← hcb, hneg_hi]
      ring
    rw [hdiv', hnum]
  rw [hcomb, norm_div, norm_neg, norm_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg ‖z‖)

  have hvar_piece : ∀ {p q c : ℝ}, lo ≤ p → p ≤ q → q ≤ hi → 0 ≤ c →
      ‖∫ u in p..q, ((c * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
        c * (1 / p ^ 2 - 1 / q ^ 2) * E := by
    intro p q c hp hpq hq hc
    have hp_pos : 0 < p := lt_of_lt_of_le hlo hp
    have hcont_c : ContinuousOn (fun u : ℝ => ((c * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)))
        (Set.uIcc p q) := by
      refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      intro u hu; rw [Set.uIcc_of_le hpq] at hu
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3)
        (pow_ne_zero 3 (lt_of_lt_of_le hp_pos hu.1).ne'))).continuousWithinAt
    have hcont_r : ContinuousOn (fun u : ℝ => (c * E) * (2 / u ^ 3)) (Set.uIcc p q) := by
      intro u hu; rw [Set.uIcc_of_le hpq] at hu
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3)
        (pow_ne_zero 3 (lt_of_lt_of_le hp_pos hu.1).ne'))).continuousWithinAt
    calc ‖∫ u in p..q, ((c * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖
        ≤ ∫ u in p..q, ‖((c * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpq
      _ ≤ ∫ u in p..q, (c * E) * (2 / u ^ 3) := by
          refine intervalIntegral.integral_mono_on hpq hcont_c.norm.intervalIntegrable
            hcont_r.intervalIntegrable fun u hu => ?_
          have hu_pos : 0 < u := lt_of_lt_of_le hp_pos hu.1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have he := hexp_le u (hp.trans hu.1) (hu.2.trans hq)
          have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ c * (2 / u ^ 3) by positivity)
          linarith
      _ = (c * E) * (∫ u in p..q, (2 : ℝ) / u ^ 3) := intervalIntegral.integral_const_mul _ _
      _ = c * (1 / p ^ 2 - 1 / q ^ 2) * E := by rw [integral_inv_cube_Icc_sw hp_pos hpq]; ring
  have hJ1 : ‖((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (z * (a : ℂ))‖ ≤ (1 / (wLo * a)) * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hexp_le a (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)) (by positivity)
  have hJ2 : ‖((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (z * (lo : ℂ))‖ ≤ (1 / (wLo * lo)) * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hexp_le lo le_rfl (by dsimp [lo, hi]; linarith)) (by positivity)
  have hJ3 : ‖((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (z * (b : ℂ))‖ ≤ (1 / (wHi * b)) * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hexp_le b (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)) (by positivity)
  have hJ4 : ‖((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (z * (hi : ℂ))‖ ≤ (1 / (wHi * hi)) * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hexp_le hi (by dsimp [lo, hi]; linarith) le_rfl) (by positivity)
  have hV1 : ‖∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
      (lo / wLo) * (1 / lo ^ 2 - 1 / a ^ 2) * E := by
    have hneg : (∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) =
        -(∫ u in lo..a, (((lo / wLo) * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← neg_mul, ← Complex.ofReal_neg]; congr 2; ring
    rw [hneg, norm_neg]
    exact hvar_piece le_rfl (by dsimp [lo]; linarith) (by dsimp [hi]; linarith) (by positivity)
  have hV2 : ‖∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
      1 * (1 / a ^ 2 - 1 / b ^ 2) * E := by
    have hrew : (∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) =
        ∫ u in a..b, ((1 * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u _ => by simp
    rw [hrew]
    exact hvar_piece (by dsimp [lo]; linarith) hab (by dsimp [hi]; linarith) zero_le_one
  have hV3 : ‖∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
      (hi / wHi) * (1 / b ^ 2 - 1 / hi ^ 2) * E := by
    have hrew : (∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) =
        ∫ u in b..hi, (((hi / wHi) * (2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      congr 2; ring
    rw [hrew]
    exact hvar_piece (by dsimp [lo]; linarith) (by dsimp [hi]; linarith) le_rfl (by positivity)
  have htri : ∀ x1 x2 x3 x4 x5 x6 x7 : ℂ,
      ‖x1 - x2 + x3 - x4 - x5 - x6 - x7‖ ≤
        ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ := fun x1 x2 x3 x4 x5 x6 x7 => by
    calc ‖x1 - x2 + x3 - x4 - x5 - x6 - x7‖
        ≤ ‖x1 - x2 + x3 - x4 - x5 - x6‖ + ‖x7‖ := norm_sub_le _ _
      _ ≤ ‖x1 - x2 + x3 - x4 - x5‖ + ‖x6‖ + ‖x7‖ := by linarith [norm_sub_le (x1 - x2 + x3 - x4 - x5) x6]
      _ ≤ ‖x1 - x2 + x3 - x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ := by linarith [norm_sub_le (x1 - x2 + x3 - x4) x5]
      _ ≤ ‖x1 - x2 + x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ := by linarith [norm_sub_le (x1 - x2 + x3) x4]
      _ ≤ ‖x1 - x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ := by linarith [norm_add_le (x1 - x2) x3]
      _ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ := by linarith [norm_sub_le x1 x2]
  have halg :
      (1 / (wLo * a)) * E + (1 / (wLo * lo)) * E + (1 / (wHi * b)) * E + (1 / (wHi * hi)) * E +
        (lo / wLo) * (1 / lo ^ 2 - 1 / a ^ 2) * E + 1 * (1 / a ^ 2 - 1 / b ^ 2) * E +
        (hi / wHi) * (1 / b ^ 2 - 1 / hi ^ 2) * E =
      (jumps + variation) * E := by
    dsimp [jumps, variation]; ring
  exact (htri _ _ _ _ _ _ _).trans (by linarith [hJ1, hJ2, hJ3, hJ4, hV1, hV2, hV3, halg])

theorem differentiable_trapezoidLaplace {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) :
    Differentiable ℂ (trapezoidLaplace a b wLo wHi) := by
  intro z₀
  have hle : a - wLo ≤ b + wHi := by linarith
  have hhi_pos : 0 < b + wHi := by linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioc (a - wLo) (b + wHi))
  let F : ℂ → ℝ → ℂ := fun z u =>
    ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z u =>
    ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * ((u : ℂ) * Complex.exp (z * (u : ℂ)))
  let C : ℝ := (1 / (a - wLo)) * (b + wHi) * Real.exp ((‖z₀‖ + 1) * (b + wHi))
  have hcont_w : ContinuousOn (fun u : ℝ => trapezoidWindow a b wLo wHi u / u)
      (Set.Icc (a - wLo) (b + wHi)) :=
    (continuous_trapezoidWindow hwLo hwHi).continuousOn.div continuousOn_id fun u hu => by
      linarith [hu.1]
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ := Eventually.of_forall fun z => by
    have hc : ContinuousOn (F z) (Set.Ioc (a - wLo) (b + wHi)) :=
      ((Complex.continuous_ofReal.comp_continuousOn (hcont_w.mono Set.Ioc_subset_Icc_self)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F z₀) μ := by
    have hc : ContinuousOn (F z₀) (Set.Icc (a - wLo) (b + wHi)) :=
      (Complex.continuous_ofReal.comp_continuousOn hcont_w).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hc : ContinuousOn (F' z₀) (Set.Ioc (a - wLo) (b + wHi)) :=
      (Complex.continuous_ofReal.comp_continuousOn (hcont_w.mono Set.Ioc_subset_Icc_self)).mul
        (Complex.continuous_ofReal.continuousOn.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z u‖ ≤ C := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu z hz => ?_
    have hu_pos : 0 < u := lt_trans hlo hu.1
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 := norm_sub_le (z - z₀) (-z₀)
      simpa using (norm_add_le (z - z₀) z₀).trans (by linarith)
    have hw_le : trapezoidWindow a b wLo wHi u / u ≤ 1 / (a - wLo) := by
      calc trapezoidWindow a b wLo wHi u / u
          ≤ 1 / u := div_le_div_of_nonneg_right (trapezoidWindow_le_one _ _ _ _ _) hu_pos.le
        _ ≤ 1 / (a - wLo) := one_div_le_one_div_of_le hlo hu.1.le
    have hre_le : (z * (u : ℂ)).re ≤ (‖z₀‖ + 1) * (b + wHi) := by
      have h1 : (z * (u : ℂ)).re = z.re * u := by simp
      rw [h1]
      have h2 : z.re ≤ ‖z₀‖ + 1 := (Complex.re_le_norm z).trans hz_norm
      calc z.re * u ≤ (‖z₀‖ + 1) * u := mul_le_mul_of_nonneg_right h2 hu_pos.le
        _ ≤ (‖z₀‖ + 1) * (b + wHi) := mul_le_mul_of_nonneg_left hu.2 (by positivity)
    dsimp [F', C]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (trapezoidWindow_nonneg _ _ _ _ _) hu_pos.le),
      Real.norm_of_nonneg hu_pos.le, Complex.norm_exp]
    have hmul1 : (trapezoidWindow a b wLo wHi u / u) * u ≤ (1 / (a - wLo)) * (b + wHi) :=
      mul_le_mul hw_le hu.2 hu_pos.le (by positivity)
    have hexp_b : Real.exp (z * (u : ℂ)).re ≤ Real.exp ((‖z₀‖ + 1) * (b + wHi)) :=
      Real.exp_le_exp.mpr hre_le
    calc (trapezoidWindow a b wLo wHi u / u) * (u * Real.exp (z * (u : ℂ)).re)
        = ((trapezoidWindow a b wLo wHi u / u) * u) * Real.exp (z * (u : ℂ)).re := by ring
      _ ≤ ((1 / (a - wLo)) * (b + wHi)) * Real.exp ((‖z₀‖ + 1) * (b + wHi)) :=
          mul_le_mul hmul1 hexp_b (Real.exp_pos _).le (by positivity)
  have hbound_int : Integrable (fun _ : ℝ => C) μ :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h_diff : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w => F w u) (F' z u) z :=
    Eventually.of_forall fun u z _ => by
      dsimp [F, F']
      have hmul : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (u : ℂ)
      have hexp : HasDerivAt (fun w : ℂ => Complex.exp (w * (u : ℂ)))
          (Complex.exp (z * (u : ℂ)) * (u : ℂ)) z := hmul.cexp
      refine (hexp.const_mul _).congr_deriv ?_; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have heq : (fun z => ∫ u, F z u ∂μ) = trapezoidLaplace a b wLo wHi := by
    ext z; unfold trapezoidLaplace
    rw [intervalIntegral.integral_of_le hle]
  rw [heq] at hd
  exact hd.differentiableAt

def trapezoidMellinKernel (a b wLo wHi t : ℝ) (r : ℝ) : ℂ :=
  if 1 < r then
    ((trapezoidWindow a b wLo wHi (Real.log r) / Real.log r : ℝ) : ℂ) *
      (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))
  else 0

private lemma trapezoidMellinKernel_eq_zero_of_le {a b wLo wHi t r : ℝ}
    (hr : r ≤ Real.exp (a - wLo)) :
    trapezoidMellinKernel a b wLo wHi t r = 0 := by
  unfold trapezoidMellinKernel
  split_ifs with h1
  · have hlog : Real.log r ≤ a - wLo := by
      have := Real.log_le_log (lt_trans zero_lt_one h1) hr
      rwa [Real.log_exp] at this
    rw [trapezoidWindow_eq_zero_of_le hlog, zero_div, Complex.ofReal_zero, zero_mul]
  · rfl

private lemma trapezoidMellinKernel_eq_zero_of_ge {a b wLo wHi t r : ℝ}
    (hwHi : 0 < wHi) (hr : Real.exp (b + wHi) ≤ r) :
    trapezoidMellinKernel a b wLo wHi t r = 0 := by
  unfold trapezoidMellinKernel
  split_ifs with h1
  · have hlog : b + wHi ≤ Real.log r := by
      have := Real.log_le_log (Real.exp_pos _) hr
      rwa [Real.log_exp] at this
    rw [trapezoidWindow_eq_zero_of_ge hwHi hlog, zero_div, Complex.ofReal_zero, zero_mul]
  · rfl

private lemma continuousAt_ofReal_cpow_of_pos {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ContinuousAt (fun x : ℝ => (x : ℂ) ^ w) r := by
  have hev : (fun x : ℝ => (x : ℂ) ^ w) =ᶠ[𝓝 r] fun x : ℝ => Complex.exp ((Real.log x : ℂ) * w) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'),
      ← Complex.ofReal_log (Set.mem_Ioi.mp hx).le]
  refine ContinuousAt.congr ?_ hev.symm
  exact Complex.continuous_exp.continuousAt.comp
    ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hr.ne')).mul continuousAt_const)

private lemma continuous_trapezoidMellinKernel {a b wLo wHi t : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) :
    Continuous (trapezoidMellinKernel a b wLo wHi t) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  have hexp_gt1 : (1 : ℝ) < Real.exp (a - wLo) := Real.one_lt_exp_iff.mpr hlo
  rcases lt_or_ge r₀ (Real.exp (a - wLo)) with hlt | hge
  · have hev : trapezoidMellinKernel a b wLo wHi t =ᶠ[𝓝 r₀] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with r hr
      exact trapezoidMellinKernel_eq_zero_of_le hr.le
    exact continuousAt_const.congr hev.symm
  · have hr₀_gt1 : 1 < r₀ := lt_of_lt_of_le hexp_gt1 hge
    have hev : trapezoidMellinKernel a b wLo wHi t =ᶠ[𝓝 r₀]
        fun r => ((trapezoidWindow a b wLo wHi (Real.log r) / Real.log r : ℝ) : ℂ) *
          (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      filter_upwards [Ioi_mem_nhds hr₀_gt1] with r hr
      have hr1 : 1 < r := Set.mem_Ioi.mp hr
      unfold trapezoidMellinKernel; simp only [hr1, ↓reduceIte]
    refine ContinuousAt.congr ?_ hev.symm
    have hlog_ne : Real.log r₀ ≠ 0 := (Real.log_pos hr₀_gt1).ne'
    have hc1 : ContinuousAt (fun r : ℝ => trapezoidWindow a b wLo wHi (Real.log r) / Real.log r) r₀ :=
      ((continuous_trapezoidWindow hwLo hwHi).continuousAt.comp
        (Real.continuousAt_log (lt_trans zero_lt_one hr₀_gt1).ne')).div
        (Real.continuousAt_log (lt_trans zero_lt_one hr₀_gt1).ne') hlog_ne
    have hc2 := continuousAt_ofReal_cpow_of_pos (lt_trans zero_lt_one hr₀_gt1) (-((1 / 2 : ℂ) + (t : ℂ) * I))
    exact (Complex.continuous_ofReal.continuousAt.comp hc1).mul hc2

private lemma cpow_ofReal_exp (u : ℝ) (w : ℂ) :
    ((Real.exp u : ℝ) : ℂ) ^ w = Complex.exp (w * (u : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]

theorem mellin_trapezoidMellinKernel {a b wLo wHi t : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (s : ℂ) :
    mellin (trapezoidMellinKernel a b wLo wHi t) s =
      trapezoidLaplace a b wLo wHi (s - ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hle : a - wLo ≤ b + wHi := by linarith
  let g : ℝ → ℂ := fun r => (r : ℂ) ^ (s - 1) • trapezoidMellinKernel a b wLo wHi t r
  have hsupp : ∫ r in Set.Ioi (0 : ℝ), g r = ∫ r in Set.Ioc (Real.exp (a - wLo)) (Real.exp (b + wHi)), g r := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (fun r hr => lt_trans (Real.exp_pos _) hr.1) ?_
    refine Eventually.of_forall fun r hr => ?_
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and_or, not_lt, not_le] at hr
    rcases hr.2 with h1 | h2
    · dsimp [g]; rw [trapezoidMellinKernel_eq_zero_of_le h1, mul_zero]
    · dsimp [g]; rw [trapezoidMellinKernel_eq_zero_of_ge hwHi h2.le, mul_zero]
  have himg : Real.exp '' Set.Ioc (a - wLo) (b + wHi) =
      Set.Ioc (Real.exp (a - wLo)) (Real.exp (b + wHi)) := by
    ext r; constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨Real.exp_lt_exp.mpr h1, Real.exp_le_exp.mpr h2⟩
    · rintro ⟨h1, h2⟩
      have hr_pos : 0 < r := lt_trans (Real.exp_pos _) h1
      refine ⟨Real.log r, ⟨?_, ?_⟩, Real.exp_log hr_pos⟩
      · have := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
      · have := Real.log_le_log hr_pos h2; rwa [Real.log_exp] at this
  unfold mellin
  change ∫ r in Set.Ioi (0 : ℝ), g r = _
  rw [hsupp, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn g]
  unfold trapezoidLaplace
  rw [intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hu_pos : 0 < u := lt_trans hlo hu.1
  have hexp_u_gt1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
  rw [abs_of_pos (Real.exp_pos u)]
  dsimp [g, trapezoidMellinKernel]
  simp only [hexp_u_gt1, ↓reduceIte, Real.log_exp]
  rw [cpow_ofReal_exp u (s - 1), cpow_ofReal_exp u (-((1 / 2 : ℂ) + (t : ℂ) * I)), Complex.ofReal_exp u]
  calc Complex.exp (u : ℂ) *
        (Complex.exp ((s - 1) * (u : ℂ)) *
          (((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
            Complex.exp (-((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ))))
      = ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          (Complex.exp (u : ℂ) * Complex.exp ((s - 1) * (u : ℂ)) *
            Complex.exp (-((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ))) := by ring
    _ = ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          Complex.exp ((s - ((1 / 2 : ℂ) + (t : ℂ) * I)) * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 2; ring

private lemma mellinConvergent_trapezoidMellinKernel {a b wLo wHi t : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (s : ℂ) :
    MellinConvergent (trapezoidMellinKernel a b wLo wHi t) s := by
  have hle : a - wLo ≤ b + wHi := by linarith
  unfold MellinConvergent
  let g : ℝ → ℂ := fun r => (r : ℂ) ^ (s - 1) • trapezoidMellinKernel a b wLo wHi t r
  change IntegrableOn g (Set.Ioi 0) volume
  have hcont_g : ContinuousOn g (Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi))) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hr.1
    exact ((continuousAt_ofReal_cpow_of_pos hr_pos (s - 1)).smul
      (continuous_trapezoidMellinKernel hwLo hwHi hlo).continuousAt).continuousWithinAt
  have hint_Icc : IntegrableOn g (Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi))) volume :=
    hcont_g.integrableOn_Icc
  have hzero : ∀ r ∈ Set.Ioi (0 : ℝ) \ Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi)), g r = 0 := by
    intro r hr
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Icc, not_and_or, not_le] at hr
    rcases hr.2 with h1 | h2
    · dsimp [g]; rw [trapezoidMellinKernel_eq_zero_of_le h1.le, mul_zero]
    · dsimp [g]; rw [trapezoidMellinKernel_eq_zero_of_ge hwHi h2.le, mul_zero]
  have hsub : Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi)) ⊆ Set.Ioi (0 : ℝ) :=
    fun r hr => lt_of_lt_of_le (Real.exp_pos _) hr.1
  have hunion : Set.Ioi (0 : ℝ) =
      Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi)) ∪
        (Set.Ioi (0 : ℝ) \ Set.Icc (Real.exp (a - wLo)) (Real.exp (b + wHi))) :=
    (Set.union_sdiff_cancel hsub).symm
  rw [hunion]
  refine hint_Icc.union ?_
  rw [integrableOn_congr_fun hzero (measurableSet_Ioi.diff measurableSet_Icc)]
  exact integrableOn_zero

private lemma norm_trapezoidLaplace_vertical_le {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (σ t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
        C / (1 + (y - t) ^ 2) := by
  let lo := a - wLo
  let hi := b + wHi
  let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
  let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
    hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
  let E := Real.exp (max ((σ - 1 / 2) * lo) ((σ - 1 / 2) * hi))
  let C : ℝ := 2 * (windowIntegral a b wLo wHi + jumps + variation) * E
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hhi_pos : 0 < hi := by dsimp [hi]; linarith
  have hwin_nn : 0 ≤ windowIntegral a b wLo wHi := windowIntegral_nonneg hwLo hwHi hlo hab
  have hjumps_nn : 0 ≤ jumps := by dsimp [jumps]; positivity
  have hvar_nn : 0 ≤ variation := by
    have h1 : 0 ≤ 1 / lo ^ 2 - 1 / a ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hlo)
      (pow_le_pow_left₀ hlo.le (by linarith) 2))
    have h2 : 0 ≤ 1 / a ^ 2 - 1 / b ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos ha_pos)
      (pow_le_pow_left₀ ha_pos.le hab 2))
    have h3 : 0 ≤ 1 / b ^ 2 - 1 / hi ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hb_pos)
      (pow_le_pow_left₀ hb_pos.le (by linarith) 2))
    positivity
  have hC_nn : 0 ≤ C := by dsimp [C, E]; positivity
  refine ⟨C, hC_nn, fun y => ?_⟩
  set z : ℂ := ((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)
  have hz_re : z.re = σ - 1 / 2 := by dsimp [z]; simp
  have hz_im : z.im = y - t := by dsimp [z]; simp
  have h0 := norm_trapezoidLaplace_le_zero hwLo hwHi hlo hab z
  rw [hz_re] at h0
  by_cases hyt : |y - t| ≤ 1
  · have hden : 1 + (y - t) ^ 2 ≤ 2 := by
      have hsq : (y - t) ^ 2 ≤ 1 := by nlinarith [sq_abs (y - t), abs_nonneg (y - t), hyt]
      linarith
    have hE_pos : 0 < E := Real.exp_pos _
    have hC_ge : 2 * (windowIntegral a b wLo wHi * E) ≤ C := by
      dsimp [C]; nlinarith
    refine h0.trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hwin_nn hE_pos.le]
  · push Not at hyt
    have hne : z ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      rw [hz_im, Complex.zero_im] at this
      rw [this, abs_zero] at hyt; linarith
    have h2 := norm_trapezoidLaplace_le_inv_sq hwLo hwHi hlo hab hne
    rw [hz_re] at h2
    have hnsq : (y - t) ^ 2 ≤ ‖z‖ ^ 2 := by
      have h1 : |y - t| ≤ ‖z‖ := by rw [← hz_im]; exact Complex.abs_im_le_norm z
      nlinarith [sq_abs (y - t), norm_nonneg z]
    have h2sq : 1 + (y - t) ^ 2 ≤ 2 * (y - t) ^ 2 := by
      have : 1 < (y - t) ^ 2 := by nlinarith [sq_abs (y - t), abs_nonneg (y - t), hyt]
      linarith
    have hden_le : 1 + (y - t) ^ 2 ≤ 2 * ‖z‖ ^ 2 := by linarith
    have hE_pos : 0 < E := Real.exp_pos _
    have hC_ge : 2 * ((jumps + variation) * E) ≤ C := by
      dsimp [C]; nlinarith
    refine h2.trans ?_
    rw [div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by positivity)]
    have hnn : 0 ≤ (jumps + variation) * E := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hden_le hnn]

private lemma integrable_inv_one_add_sq_shift (t : ℝ) :
    Integrable (fun y : ℝ => 1 / (1 + (y - t) ^ 2)) volume := by
  simpa [one_div] using (integrable_inv_one_add_sq.comp_sub_right t)

lemma integrable_trapezoidLaplace_vertical {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (σ t : ℝ) :
    Integrable (fun y : ℝ =>
      trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))) volume := by
  obtain ⟨C, hC_nn, hbd⟩ := norm_trapezoidLaplace_vertical_le hwLo hwHi hlo hab σ t
  have hcont : Continuous (fun y : ℝ =>
      trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))) :=
    (differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const))
  refine ((integrable_inv_one_add_sq_shift t).const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  simpa [div_eq_mul_inv] using hbd y

theorem trapezoidLaplace_mellin_inv {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    (σ t : ℝ) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) *
        trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      trapezoidMellinKernel a b wLo wHi t x := by
  have hm := mellinInv_mellin_eq σ (trapezoidMellinKernel a b wLo wHi t) hx
    (mellinConvergent_trapezoidMellinKernel hwLo hwHi hlo hab _)
    (by
      change Integrable (fun y : ℝ => mellin (trapezoidMellinKernel a b wLo wHi t) ((σ : ℂ) + (y : ℂ) * I)) volume
      have heq : (fun y : ℝ => mellin (trapezoidMellinKernel a b wLo wHi t) ((σ : ℂ) + (y : ℂ) * I)) =
          fun y : ℝ => trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
        funext fun y => mellin_trapezoidMellinKernel hwLo hwHi hlo hab _
      rw [heq]
      exact integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab σ t)
    (continuous_trapezoidMellinKernel hwLo hwHi hlo).continuousAt
  rw [← hm, mellinInv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_eq_mul, mellin_trapezoidMellinKernel hwLo hwHi hlo hab]

lemma integral_trapezoidLaplace_vertical_eq_zero {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (σ t : ℝ) :
    ∫ y : ℝ, trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
  have h := trapezoidLaplace_mellin_inv hwLo hwHi hlo hab σ t zero_lt_one
  have h0 : trapezoidMellinKernel a b wLo wHi t 1 = 0 :=
    trapezoidMellinKernel_eq_zero_of_le (Real.one_le_exp hlo.le)
  rw [h0] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact (mul_eq_zero.mp h).resolve_left hne

theorem trapezoidPsiSum_eq_vertical_integral {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    trapezoidPsiSum a b wLo wHi ψ t =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  let sLine : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hs32 : ∀ y : ℝ, ((3 / 2 : ℂ) + (y : ℂ) * I) = sLine y := fun y => by
    dsimp [sLine]; norm_num
  have hH_int : Integrable H volume := by
    have h := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (3 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  let F : ℕ → ℝ → ℂ := fun n y => LSeries.term ((fun n : ℕ => (ψ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (sLine y) n * H y
  have hterm : ∀ n : ℕ, 1 ≤ n →
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F n y =
        (ψ (n : ZMod f) * (Λ n : ℂ)) * trapezoidMellinKernel a b wLo wHi t n := by
    intro n hn1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hinv := trapezoidLaplace_mellin_inv hwLo hwHi hlo hab (3 / 2) t (Nat.cast_pos.mpr hn_pos)
    have hrew : ∫ y : ℝ, F n y =
        (ψ (n : ZMod f) * (Λ n : ℂ)) *
          ∫ y : ℝ, ((n : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
            trapezoidLaplace a b wLo wHi ((((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp [F, H, sLine]
      rw [LSeries.term_of_ne_zero hn_pos.ne', Pi.mul_apply,
        Complex.cpow_neg, div_eq_mul_inv]
      norm_num; ring
    rw [hrew]
    calc (1 / (2 * (Real.pi : ℂ))) *
          ((ψ (n : ZMod f) * (Λ n : ℂ)) *
            ∫ y : ℝ, ((n : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
              trapezoidLaplace a b wLo wHi ((((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)))
        = (ψ (n : ZMod f) * (Λ n : ℂ)) *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ y : ℝ, ((n : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
                trapezoidLaplace a b wLo wHi ((((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))) := by ring
      _ = (ψ (n : ZMod f) * (Λ n : ℂ)) * trapezoidMellinKernel a b wLo wHi t n := by rw [hinv]
  have hsum_F : ∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ ≠ ⊤ := by
    have hle_n : ∀ n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ ≤
        ENNReal.ofReal ((Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) * ∫⁻ y : ℝ, ‖H y‖ₑ := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [F, LSeries.term]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y => ?_
        dsimp [F]
        rw [← ofReal_norm, ← ofReal_norm, norm_mul,
          LSeries.term_of_ne_zero hn0, Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos hn_pos]
        have hsre : (sLine y).re = 3 / 2 := by dsimp [sLine]; simp
        rw [hsre]
        have hψ1 : ‖ψ (n : ZMod f)‖ ≤ 1 := by
          simpa using DirichletCharacter.norm_le_one ψ (n : ZMod f)
        have hbd : ‖ψ (n : ZMod f)‖ * (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖ ≤
            (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖ := by
          have h1 : ‖ψ (n : ZMod f)‖ * (Λ n : ℝ) ≤ (Λ n : ℝ) := by
            nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h1 (by positivity)) (norm_nonneg _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hbd
    have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
      have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by simp; norm_num)
      refine h.norm.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        norm_num
    have htsum_le : (∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ) ≤
        (∑' n : ℕ, ENNReal.ofReal ((Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)))) * ∫⁻ y : ℝ, ‖H y‖ₑ := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle_n
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ hH_int.2.ne) htsum_le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_dom]
    exact ENNReal.ofReal_ne_top
  have hmeas_F : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; simpa [F, LSeries.term] using aestronglyMeasurable_const
    · have hc1 : Continuous (fun y : ℝ => LSeries.term ((fun n : ℕ => (ψ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (sLine y) n) := by
        have hrew : (fun y : ℝ => LSeries.term ((fun n : ℕ => (ψ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (sLine y) n) =
            fun y => (ψ (n : ZMod f) * (Λ n : ℂ)) / ((n : ℂ) ^ (sLine y)) := by
          ext y; simp [LSeries.term_of_ne_zero hn0]
        rw [hrew]
        refine continuous_const.div ?_ (fun y => by
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0)]; exact Complex.exp_ne_zero _)
        have hcpow_eq : (fun y : ℝ => (n : ℂ) ^ (sLine y)) =
            fun y => Complex.exp (Complex.log (n : ℂ) * sLine y) :=
          funext fun y => Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0) (sLine y)
        rw [hcpow_eq]
        exact Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      exact (hc1.mul ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const))).aestronglyMeasurable
  have hswap := MeasureTheory.integral_tsum hmeas_F hsum_F

  have hpt_sum : ∀ y : ℝ, ∑' n : ℕ, F n y =
      (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) * H y := by
    intro y
    have hre1 : 1 < (sLine y).re := by dsimp [sLine]; simp; norm_num
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hre1
    rw [← DirichletCharacter.LFunction_eq_LSeries ψ hre1,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hre1] at hL
    have hts : ∑' n : ℕ, F n y = (LSeries ((fun n : ℕ => (ψ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (sLine y)) * H y := by
      dsimp [F, LSeries]; exact tsum_mul_right
    rw [hts, hL, ← hs32 y, neg_div]
  have hRHS_eq : (1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) * H y =
      ∑' n : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F n y := by
    symm
    rw [tsum_mul_left, ← hswap]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y => hpt_sum y)
  rw [hRHS_eq]

  rw [tsum_eq_sum (s := Finset.Icc 2 (Nat.floor (Real.exp (b + wHi))))]
  · unfold trapezoidPsiSum
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1 : 1 ≤ n := by lia
    have hgt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 1 < n)
    rw [hterm n hn1]
    unfold trapezoidMellinKernel
    simp only [hgt1, ↓reduceIte, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  · intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp [F, LSeries.term]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [hterm n hn1]
      rcases lt_or_ge n 2 with hn_lt2 | hn_ge2
      · have hne1 : n = 1 := by lia
        subst hne1
        simp only [Nat.cast_one]
        rw [trapezoidMellinKernel_eq_zero_of_le (Real.one_le_exp hlo.le), mul_zero]
      · have hgt : Nat.floor (Real.exp (b + wHi)) < n := by
          by_contra hle_fl
          exact hn (Finset.mem_Icc.mpr ⟨hn_ge2, le_of_not_gt hle_fl⟩)
        have hge_exp : Real.exp (b + wHi) ≤ (n : ℝ) := (Nat.lt_of_floor_lt hgt).le
        rw [trapezoidMellinKernel_eq_zero_of_ge hwHi hge_exp, mul_zero]

lemma integral_logDeriv_LFunction_inv_neg_half_eq_zero {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    ∫ y : ℝ, (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
      trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((-1 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  let sLine : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) - (y : ℂ) * I
  have hs32 : ∀ y : ℝ, ((3 / 2 : ℂ) - (y : ℂ) * I) = sLine y := fun y => by dsimp [sLine]; norm_num
  have hH_int : Integrable H volume := by
    have h := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab (-1 / 2) t
    exact h.congr (Eventually.of_forall fun y => by dsimp [H]; norm_num)
  let F : ℕ → ℝ → ℂ := fun n y => -(LSeries.term ((fun n : ℕ => ((ψ⁻¹) n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (sLine y) n) * H y
  have hterm_zero : ∀ n : ℕ, ∫ y : ℝ, F n y = 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [F, LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hx_pos : 0 < ((n : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
      have hx_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn_pos)
      have hinv := trapezoidLaplace_mellin_inv hwLo hwHi hlo hab (-1 / 2) t hx_pos
      have h0 : trapezoidMellinKernel a b wLo wHi t (n : ℝ)⁻¹ = 0 :=
        trapezoidMellinKernel_eq_zero_of_le (hx_le1.trans (Real.one_le_exp hlo.le))
      rw [h0] at hinv
      have hne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
        div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hint0 : ∫ y : ℝ, (((n : ℝ)⁻¹ : ℝ) : ℂ) ^ (-(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
          trapezoidLaplace a b wLo wHi ((((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 :=
        (mul_eq_zero.mp hinv).resolve_left hne
      have hcpow_id : ∀ y : ℝ, ((n : ℂ) ^ (sLine y))⁻¹ =
          ((n : ℂ) ^ (1 : ℂ))⁻¹ * (((n : ℝ)⁻¹ : ℝ) : ℂ) ^ (-(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
        intro y
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hposR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        rw [Complex.ofReal_inv, Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC,
          Complex.cpow_def_of_ne_zero (inv_ne_zero hnC),
          ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          ← Complex.ofReal_log hposR.le, ← Complex.ofReal_log hx_pos.le,
          Real.log_inv, Complex.ofReal_neg, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
        congr 1; dsimp [sLine]; norm_num; ring
      have hrew : ∫ y : ℝ, F n y =
          (-(ψ⁻¹ (n : ZMod f) * (Λ n : ℂ)) * ((n : ℂ) ^ (1 : ℂ))⁻¹) *
            ∫ y : ℝ, (((n : ℝ)⁻¹ : ℝ) : ℂ) ^ (-(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
              trapezoidLaplace a b wLo wHi ((((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp [F, H]
        rw [LSeries.term_of_ne_zero hn0, Pi.mul_apply, div_eq_mul_inv, hcpow_id y]
        norm_num; ring
      rw [hrew, hint0, mul_zero]
  have hsum_F : ∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ ≠ ⊤ := by
    have hle_n : ∀ n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ ≤
        ENNReal.ofReal ((Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) * ∫⁻ y : ℝ, ‖H y‖ₑ := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [F, LSeries.term]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y => ?_
        dsimp [F]
        rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_neg,
          LSeries.term_of_ne_zero hn0, Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos hn_pos]
        have hsre : (sLine y).re = 3 / 2 := by dsimp [sLine]; simp
        rw [hsre]
        have hψ1 : ‖ψ⁻¹ (n : ZMod f)‖ ≤ 1 := by
          simpa using DirichletCharacter.norm_le_one ψ⁻¹ (n : ZMod f)
        have hbd : ‖ψ⁻¹ (n : ZMod f)‖ * (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖ ≤
            (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) * ‖H y‖ := by
          have h1 : ‖ψ⁻¹ (n : ZMod f)‖ * (Λ n : ℝ) ≤ (Λ n : ℝ) := by
            nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h1 (by positivity)) (norm_nonneg _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hbd
    have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
      have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by simp; norm_num)
      refine h.norm.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        norm_num
    have htsum_le : (∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ) ≤
        (∑' n : ℕ, ENNReal.ofReal ((Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)))) * ∫⁻ y : ℝ, ‖H y‖ₑ := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle_n
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ hH_int.2.ne) htsum_le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_dom]
    exact ENNReal.ofReal_ne_top
  have hmeas_F : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; simpa [F, LSeries.term] using aestronglyMeasurable_const
    · have hc1 : Continuous (fun y : ℝ => -(LSeries.term ((fun n : ℕ => ((ψ⁻¹) n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (sLine y) n)) := by
        have hrew : (fun y : ℝ => -(LSeries.term ((fun n : ℕ => ((ψ⁻¹) n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (sLine y) n)) =
            fun y => -(ψ⁻¹ (n : ZMod f) * (Λ n : ℂ)) / ((n : ℂ) ^ (sLine y)) := by
          ext y; simp [LSeries.term_of_ne_zero hn0, neg_div]
        rw [hrew]
        refine continuous_const.div ?_ (fun y => by
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0)]; exact Complex.exp_ne_zero _)
        have hcpow_eq : (fun y : ℝ => (n : ℂ) ^ (sLine y)) =
            fun y => Complex.exp (Complex.log (n : ℂ) * sLine y) :=
          funext fun y => Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0) (sLine y)
        rw [hcpow_eq]
        exact Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)))
      exact (hc1.mul ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const))).aestronglyMeasurable
  have hswap := MeasureTheory.integral_tsum hmeas_F hsum_F
  have hpt_sum : ∀ y : ℝ, ∑' n : ℕ, F n y =
      (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * H y := by
    intro y
    have hre1 : 1 < (sLine y).re := by dsimp [sLine]; simp; norm_num
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ⁻¹ hre1
    rw [← DirichletCharacter.LFunction_eq_LSeries ψ⁻¹ hre1,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ⁻¹ hre1] at hL
    have hts : ∑' n : ℕ, F n y = (-(LSeries ((fun n : ℕ => ((ψ⁻¹) n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (sLine y))) * H y := by
      dsimp [F, LSeries]
      rw [← tsum_neg, ← tsum_mul_right]
    rw [hts, hL, neg_div, neg_neg, ← hs32 y]
  calc ∫ y : ℝ, (deriv (DirichletCharacter.LFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) * H y
      = ∫ y : ℝ, ∑' n : ℕ, F n y :=
          integral_congr_ae (Eventually.of_forall fun y => (hpt_sum y).symm)
    _ = ∑' n : ℕ, ∫ y : ℝ, F n y := hswap
    _ = 0 := by simp [hterm_zero]

private lemma integral_exp_neg_mul_Ioi {c : ℂ} (hc : 0 < c.re) :
    ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-c * (v : ℂ)) = 1 / c := by
  have hc_ne : c ≠ 0 := Complex.ne_zero_of_re_pos hc
  have hderiv : ∀ v ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Complex.exp (-c * (x : ℂ)) / c) (Complex.exp (-c * (v : ℂ))) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ => -c * (x : ℂ)) (-c) v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-c)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-c * (x : ℂ)))
        (Complex.exp (-c * (v : ℂ)) * (-c)) v := h1.cexp
    refine ((h2.neg).div_const c).congr_deriv ?_
    field_simp [hc_ne]
  have htend : Tendsto (fun x : ℝ => -Complex.exp (-c * (x : ℂ)) / c) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : ℝ => ‖-Complex.exp (-c * (x : ℂ)) / c‖) =
        fun x : ℝ => Real.exp (-c.re * x) / ‖c‖ := by
      ext x
      rw [norm_div, norm_neg, Complex.norm_exp]
      have hre : (-c * (x : ℂ)).re = -c.re * x := by simp
      rw [hre]
    rw [hnorm]
    have hlin : Tendsto (fun x : ℝ => -c.re * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).div_const ‖c‖
  have hint : IntegrableOn (fun v : ℝ => Complex.exp (-c * (v : ℂ))) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun v : ℝ => Real.exp (-c.re * v)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
    refine hdom.mono'
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [Complex.norm_exp, show (-c * (v : ℂ)).re = -c.re * v by simp]
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hres]; simp; ring

lemma integral_inv_add_I_mul_trapezoidLaplace {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    (σ t : ℝ) {c : ℝ} (hc : 0 < c) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ *
        trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∫ u in (a - wLo)..(b + wHi),
        ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          Complex.exp (-((c - σ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ)) := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hH_int : Integrable H volume := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab σ t
  have hpt : ∀ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y =
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y := by
    intro y
    rw [integral_mul_const, integral_exp_neg_mul_Ioi (by simp [hc]), one_div]
  have hprod_int : Integrable
      (fun p : ℝ × ℝ => Complex.exp (-((c : ℂ) + (p.1 : ℂ) * I) * (p.2 : ℂ)) * H p.1)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-((c : ℂ) + (p.1 : ℂ) * I) * (p.2 : ℂ)) * H p.1) := by
      have hc1 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-((c : ℂ) + (p.1 : ℂ) * I) * (p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).neg).mul
            (Complex.continuous_ofReal.comp continuous_snd))
      have hc2 : Continuous (fun p : ℝ × ℝ => H p.1) :=
        ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).comp
          continuous_fst
      exact hc1.mul hc2
    have hdom : Integrable (fun p : ℝ × ℝ => ‖H p.1‖ * Real.exp (-c * p.2))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      hH_int.norm.mul_prod (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_exp,
      show (-((c : ℂ) + (p.1 : ℂ) * I) * (p.2 : ℂ)).re = -c * p.2 by simp, mul_comm]
  have hswap : ∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y =
      ∫ v in Set.Ioi (0 : ℝ), ∫ y : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y := by
    calc ∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I)⁻¹ * H y
        = ∫ y : ℝ, ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y :=
          integral_congr_ae (Eventually.of_forall hpt)
      _ = ∫ v in Set.Ioi (0 : ℝ), ∫ y : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y :=
          MeasureTheory.integral_integral_swap hprod_int
  rw [hswap, ← integral_const_mul]
  have hinner : ∀ v : ℝ,
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y =
      Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) * trapezoidMellinKernel a b wLo wHi t (Real.exp v) := by
    intro v
    have hinv := trapezoidLaplace_mellin_inv hwLo hwHi hlo hab σ t (Real.exp_pos v)
    have hfac : ∫ y : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y =
        Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
          ∫ y : ℝ, ((Real.exp v : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * H y := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [cpow_ofReal_exp v (-((σ : ℂ) + (y : ℂ) * I)), ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac]
    calc (1 / (2 * (Real.pi : ℂ))) *
          (Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
            ∫ y : ℝ, ((Real.exp v : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * H y)
        = Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ y : ℝ, ((Real.exp v : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * H y) := by ring
      _ = Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) * trapezoidMellinKernel a b wLo wHi t (Real.exp v) := by
          rw [hinv]
  have heq_Ioi : ∫ v in Set.Ioi (0 : ℝ),
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * I) * (v : ℂ)) * H y =
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
        trapezoidMellinKernel a b wLo wHi t (Real.exp v) :=
    setIntegral_congr_fun measurableSet_Ioi fun v _ => hinner v
  rw [heq_Ioi]
  have hle : a - wLo ≤ b + wHi := by linarith
  have hred : ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
        trapezoidMellinKernel a b wLo wHi t (Real.exp v) =
      ∫ v in Set.Ioc (a - wLo) (b + wHi), Complex.exp (-((c - σ : ℝ) : ℂ) * (v : ℂ)) *
        trapezoidMellinKernel a b wLo wHi t (Real.exp v) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (fun v hv => lt_trans hlo hv.1) ?_
    refine Eventually.of_forall fun v hv => ?_
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
    rcases hv.2 with h1 | h2
    · rw [trapezoidMellinKernel_eq_zero_of_le (Real.exp_le_exp.mpr h1), mul_zero]
    · rw [trapezoidMellinKernel_eq_zero_of_ge hwHi (Real.exp_le_exp.mpr h2.le), mul_zero]
  rw [hred, ← intervalIntegral.integral_of_le hle]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hle] at hu
  have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
  have hexp_gt1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
  unfold trapezoidMellinKernel
  simp only [hexp_gt1, ↓reduceIte, Real.log_exp]
  rw [cpow_ofReal_exp u (-((1 / 2 : ℂ) + (t : ℂ) * I))]
  calc Complex.exp (-((c - σ : ℝ) : ℂ) * (u : ℂ)) *
        (((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          Complex.exp (-((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ)))
      = ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          (Complex.exp (-((c - σ : ℝ) : ℂ) * (u : ℂ)) *
            Complex.exp (-((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ))) := by ring
    _ = ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) *
          Complex.exp (-((c - σ + 1 / 2 : ℝ) : ℂ) * (u : ℂ) - I * (t : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

lemma integral_inv_sub_I_mul_trapezoidLaplace {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    (σ t : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ y : ℝ, ((c : ℂ) - (y : ℂ) * I)⁻¹ *
      trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
  let H : ℝ → ℂ := fun y =>
    trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))
  have hH_int : Integrable H volume := integrable_trapezoidLaplace_vertical hwLo hwHi hlo hab σ t
  have hpt : ∀ y : ℝ, ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y =
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c : ℂ) - (y : ℂ) * I) * (v : ℂ)) * H y := by
    intro y
    rw [integral_mul_const, integral_exp_neg_mul_Ioi (by simp [hc]), one_div]
  have hprod_int : Integrable
      (fun p : ℝ × ℝ => Complex.exp (-((c : ℂ) - (p.1 : ℂ) * I) * (p.2 : ℂ)) * H p.1)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-((c : ℂ) - (p.1 : ℂ) * I) * (p.2 : ℂ)) * H p.1) := by
      have hc1 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-((c : ℂ) - (p.1 : ℂ) * I) * (p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (((continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).neg).mul
            (Complex.continuous_ofReal.comp continuous_snd))
      have hc2 : Continuous (fun p : ℝ × ℝ => H p.1) :=
        ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).comp
          continuous_fst
      exact hc1.mul hc2
    have hdom : Integrable (fun p : ℝ × ℝ => ‖H p.1‖ * Real.exp (-c * p.2))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      hH_int.norm.mul_prod (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_exp,
      show (-((c : ℂ) - (p.1 : ℂ) * I) * (p.2 : ℂ)).re = -c * p.2 by simp, mul_comm]
  have hswap : ∫ y : ℝ, ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y =
      ∫ v in Set.Ioi (0 : ℝ), ∫ y : ℝ, Complex.exp (-((c : ℂ) - (y : ℂ) * I) * (v : ℂ)) * H y := by
    calc ∫ y : ℝ, ((c : ℂ) - (y : ℂ) * I)⁻¹ * H y
        = ∫ y : ℝ, ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((c : ℂ) - (y : ℂ) * I) * (v : ℂ)) * H y :=
          integral_congr_ae (Eventually.of_forall hpt)
      _ = ∫ v in Set.Ioi (0 : ℝ), ∫ y : ℝ, Complex.exp (-((c : ℂ) - (y : ℂ) * I) * (v : ℂ)) * H y :=
          MeasureTheory.integral_integral_swap hprod_int
  rw [hswap]
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have hv_pos : 0 < v := hv
  have hinv := trapezoidLaplace_mellin_inv hwLo hwHi hlo hab σ t (Real.exp_pos (-v))
  have h0 : trapezoidMellinKernel a b wLo wHi t (Real.exp (-v)) = 0 :=
    trapezoidMellinKernel_eq_zero_of_le (Real.exp_le_exp.mpr (by linarith))
  rw [h0] at hinv
  have hne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hint0 : ∫ y : ℝ, ((Real.exp (-v) : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * H y = 0 :=
    (mul_eq_zero.mp hinv).resolve_left hne
  have hfac : ∫ y : ℝ, Complex.exp (-((c : ℂ) - (y : ℂ) * I) * (v : ℂ)) * H y =
      Complex.exp (-((c + σ : ℝ) : ℂ) * (v : ℂ)) *
        ∫ y : ℝ, ((Real.exp (-v) : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * H y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [cpow_ofReal_exp (-v) (-((σ : ℂ) + (y : ℂ) * I)), ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, hint0, mul_zero]

lemma norm_digammaTerm_le_amgm {z : ℂ} (hz1 : 3 / 4 ≤ z.re) (hz2 : z.re ≤ 5 / 4) (k : ℕ) :
    ‖digammaTerm k z‖ ≤ 4 * Real.sqrt (1 + 2 * |z.im|) / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hz_pos : 0 < z.re := by linarith
  rw [digammaTerm_eq_div hz_pos, norm_div, norm_mul, Complex.norm_natCast]
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1y_pos : (0 : ℝ) < 1 + 2 * |z.im| := by positivity
  have hnum : ‖z - 1‖ ≤ 1 + 2 * |z.im| := by
    have hre : |(z - 1).re| ≤ 1 / 4 := by simp [abs_le]; constructor <;> linarith
    have him : |(z - 1).im| = |z.im| := by simp
    have htri := Complex.norm_le_abs_re_add_abs_im (z - 1)
    linarith
  have hden1 : (3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ‖z + (k : ℂ)‖ := by
    have hre : (3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (z + (k : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]; linarith
    exact hre.trans (Complex.re_le_norm _)
  have hden2 : (1 / 4 : ℝ) * (1 + 2 * |z.im|) ≤ ‖z + (k : ℂ)‖ := by
    have hre : (3 / 4 : ℝ) ≤ (z + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
    have him : |z.im| ≤ ‖z + (k : ℂ)‖ := by
      have : (z + (k : ℂ)).im = z.im := by simp
      rw [← this]; exact Complex.abs_im_le_norm _
    have hre_n : (3 / 4 : ℝ) ≤ ‖z + (k : ℂ)‖ := hre.trans (Complex.re_le_norm _)
    linarith
  have hsq : (1 / 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (1 + 2 * |z.im|)) ^ 2 ≤ ‖z + (k : ℂ)‖ ^ 2 := by
    have hmul : ((3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((1 / 4 : ℝ) * (1 + 2 * |z.im|)) ≤ ‖z + (k : ℂ)‖ ^ 2 := by
      rw [sq]; exact mul_le_mul hden1 hden2 (by positivity) (norm_nonneg _)
    have hsq_eq : (1 / 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (1 + 2 * |z.im|)) ^ 2 =
        (1 / 16 : ℝ) * ((k + 1 : ℕ) : ℝ) * (1 + 2 * |z.im|) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt h1y_pos.le]; ring
    rw [hsq_eq]; nlinarith
  have hzk_ge : 1 / 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (1 + 2 * |z.im|) ≤ ‖z + (k : ℂ)‖ := by
    nlinarith [norm_nonneg (z + (k : ℂ)), Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ), Real.sqrt_nonneg (1 + 2 * |z.im|)]
  have hpow32 : ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num)]; norm_num
  have hprod_ge : (1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (1 + 2 * |z.im|) ≤
      ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := by
    have := mul_le_mul_of_nonneg_left hzk_ge hk_pos.le
    calc (1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (1 + 2 * |z.im|)
        = ((k + 1 : ℕ) : ℝ) * (1 / 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (1 + 2 * |z.im|)) := by
          rw [← hpow32]; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := this
  have hzk_pos : 0 < ‖z + (k : ℂ)‖ := lt_of_lt_of_le (by positivity) hden1
  calc ‖z - 1‖ / (((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖)
      ≤ (1 + 2 * |z.im|) / ((1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (1 + 2 * |z.im|)) :=
        div_le_div₀ h1y_pos.le hnum (by positivity) hprod_ge
    _ = 4 * Real.sqrt (1 + 2 * |z.im|) / (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
        have hsr : Real.sqrt (1 + 2 * |z.im|) ≠ 0 := (Real.sqrt_pos.mpr h1y_pos).ne'
        have hp_ne : (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
        field_simp [hsr, hp_ne]
        rw [Real.sq_sqrt h1y_pos.le]

private lemma integrable_sqrt_one_add_abs_div_sq (t : ℝ) :
    Integrable (fun y : ℝ => Real.sqrt (1 + |y|) / (1 + (y - t) ^ 2)) volume := by
  have h1 : Integrable (fun u : ℝ => (Real.sqrt (1 + |t|) + Real.sqrt |u|) / (1 + u ^ 2)) volume := by
    have ha : Integrable (fun u : ℝ => Real.sqrt (1 + |t|) * (1 + u ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    have hb : Integrable (fun u : ℝ => Real.sqrt |u| / (1 + u ^ 2)) volume := by
      have hsub : Integrable (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) volume := by
        have hpos : IntegrableOn (fun u : ℝ => (1 + u) ^ (-(3 / 2 : ℝ))) (Set.Ioi 0) volume := by
          have h := integrableOn_Ioi_rpow_of_lt (show -(3 / 2 : ℝ) < -1 by norm_num) (show (0 : ℝ) < 1 by norm_num)
          have hind : Integrable (Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ)))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr h
          have hsh := hind.comp_add_left (1 : ℝ)
          rw [← integrable_indicator_iff measurableSet_Ioi]
          refine hsh.congr (Eventually.of_forall fun u => ?_)
          by_cases hu : 0 < u
          · have h1u : (1 : ℝ) < 1 + u := by linarith
            simp [Set.indicator, Set.mem_Ioi, hu, h1u]
          · have h1u : ¬ ((1 : ℝ) < 1 + u) := by linarith
            simp [Set.indicator, Set.mem_Ioi, hu, h1u]
        have hneg : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(3 / 2 : ℝ))) (Set.Iic 0) volume := by
          have hind : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ => (1 + x) ^ (-(3 / 2 : ℝ)))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr hpos
          have hcomp := hind.comp_neg
          rw [integrableOn_Iic_iff_integrableOn_Iio, ← integrable_indicator_iff measurableSet_Iio]
          refine hcomp.congr (Eventually.of_forall fun u => ?_)
          by_cases hu : u < 0
          · have hnu : 0 < -u := neg_pos.mpr hu
            simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, hu, hnu, sub_eq_add_neg]
          · have hnu : ¬ (0 < -u) := by linarith
            simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, hu, hnu]
        have hIoi : IntegrableOn (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) (Set.Ioi 0) volume :=
          hpos.congr_fun (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
        have hIic : IntegrableOn (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) (Set.Iic 0) volume :=
          hneg.congr_fun (fun u hu => by rw [abs_of_nonpos hu]; ring_nf) measurableSet_Iic
        rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
        exact hIic.union hIoi
      have hcont : Continuous (fun u : ℝ => Real.sqrt |u| / (1 + u ^ 2)) :=
        (Real.continuous_sqrt.comp continuous_abs).div
          (continuous_const.add (continuous_id.pow 2)) (fun u => by positivity)
      refine (hsub.const_mul 2).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1u : 0 < 1 + |u| := by positivity
      have hsq : (1 + |u|) ^ 2 ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
      have hsr : Real.sqrt |u| ≤ (1 + |u|) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (abs_nonneg u) (by linarith) (by norm_num)
      have hmul : (1 + |u|) ^ (1 / 2 : ℝ) / (1 + |u|) ^ 2 = (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (1 + |u|) 2, ← Real.rpow_sub h1u]; norm_num
      calc Real.sqrt |u| / (1 + u ^ 2)
          ≤ (1 + |u|) ^ (1 / 2 : ℝ) / ((1 + |u|) ^ 2 / 2) :=
            div_le_div₀ (Real.rpow_nonneg h1u.le _) hsr (by positivity) (by linarith)
        _ = 2 * ((1 + |u|) ^ (1 / 2 : ℝ) / (1 + |u|) ^ 2) := by field_simp
        _ = 2 * (1 + |u|) ^ (-(3 / 2 : ℝ)) := by rw [hmul]
    exact (ha.add hb).congr (Eventually.of_forall fun u => by dsimp only [Pi.add_apply]; ring)
  have hcomp := h1.comp_sub_right t
  have hcont : Continuous (fun y : ℝ => Real.sqrt (1 + |y|) / (1 + (y - t) ^ 2)) :=
    (Real.continuous_sqrt.comp (continuous_const.add continuous_abs)).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) (fun y => by positivity)
  refine hcomp.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have htri : 1 + |y| ≤ (1 + |t|) + |y - t| := by
    have := abs_add_le (y - t) t; simp only [sub_add_cancel] at this; linarith
  have hsq : (Real.sqrt (1 + |y|)) ^ 2 ≤ (Real.sqrt (1 + |t|) + Real.sqrt |y - t|) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (abs_nonneg _)]
    nlinarith [Real.sqrt_nonneg (1 + |t|), Real.sqrt_nonneg |y - t|]
  nlinarith [Real.sqrt_nonneg (1 + |y|), Real.sqrt_nonneg (1 + |t|), Real.sqrt_nonneg |y - t|]

lemma integrable_sqrt_mul_trapezoidLaplace {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (σ t : ℝ) :
    Integrable (fun y : ℝ => Real.sqrt (1 + |y|) *
      ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) volume := by
  obtain ⟨C, hC_nn, hbd⟩ := norm_trapezoidLaplace_vertical_le hwLo hwHi hlo hab σ t
  have hcont : Continuous (fun y : ℝ => Real.sqrt (1 + |y|) *
      ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖) :=
    (Real.continuous_sqrt.comp (continuous_const.add continuous_abs)).mul
      ((differentiable_trapezoidLaplace hwLo hwHi hlo hab).continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).norm
  refine ((integrable_sqrt_one_add_abs_div_sq t).const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.sqrt (1 + |y|) *
        ‖trapezoidLaplace a b wLo wHi (((σ : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖
      ≤ Real.sqrt (1 + |y|) * (C / (1 + (y - t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbd y) (Real.sqrt_nonneg _)
    _ = C * (Real.sqrt (1 + |y|) / (1 + (y - t) ^ 2)) := by ring

end

end BuchstabSwitchingK2.FiniteSlabs
