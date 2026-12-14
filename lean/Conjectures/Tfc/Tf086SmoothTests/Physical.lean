import Conjectures.Tfc.Tf086SmoothTests.Double
import Conjectures.Tfc.Tf086SmoothTests.Row
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Set Filter Topology Real Metric
open Tf086LocalProof TF086compact TF086transfer
open Tf086LocalProof.TF082 (σ)
noncomputable section
namespace Tf086Main

def corrRow (h : X → ℝ) (z : X × X) := row z.1 z.2 * h z.1 ^ 2

theorem split_pair (h : X → ℝ) (hr : ℝ → ℝ) (hrep : ∀ᵐ x, h x = hr ‖x‖) :
    pair hr =ᵐ[μ] (fun z => near h h z - 2 * far h h z + corrRow h z + corrRow h z.swap) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrep,Measure.quasiMeasurePreserving_snd.ae hrep,
    Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne (0:X)),
    Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:X))] with z hx hy ha hb
  simp only [pair,near,far,corrRow,row,Prod.fst_swap,Prod.snd_swap,hx,hy,
    norm_sub_rev z.2 z.1, factor_expand hr _ _ (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)]
  by_cases hl : ‖z.1-z.2‖ < 1
  · simp only [hl, ite_true, not_le.mpr hl, ite_false]
    ring
  · simp only [hl, ite_false, not_lt.mp hl, ite_true]
    ring

theorem physical_formula (κ : ℝ) : ∃ D : ℝ, ∀ (h : X → ℝ) (hr : ℝ → ℝ), Espace h →
    Measurable hr → (∀ᵐ x, h x = hr ‖x‖) → Integrable (E (ampl hr)) ν ∧
    J κ h = (∫ x, Real.log ‖x‖ * h x ^ 2) + D * (∫ x, h x ^ 2) - (∫ z, E (ampl hr) z ∂ν)/2 := by
  obtain ⟨C,hC⟩ := row_formula
  refine ⟨κ+C, ?_⟩
  intro h hr hh hm hrep
  obtain ⟨hc,he⟩ := hC h hh
  change Integrable (corrRow h) μ at hc
  change (∫ z, corrRow h z ∂μ) = _ at he
  have hf := far_int hh hh
  have hn := hh.2.1
  have hi : Integrable (fun z => near h h z - 2 * far h h z) μ := hn.sub (hf.const_mul 2)
  have hic : Integrable (fun z => near h h z - 2 * far h h z + corrRow h z) μ := hi.add hc
  have hsw : Integrable (fun z => corrRow h z.swap) μ := hc.swap
  have hp := split_pair h hr hrep
  obtain ⟨heint,hpair⟩ := pair_energy hr hm (((hi.add hc).add hc.swap).congr hp.symm)
  have hl : Integrable (fun x => Real.log ‖x‖ * h x ^ 2) volume := by
    refine (logWeight hh).mono' ((measurable_norm.log.aestronglyMeasurable).mul
      hh.1.integrable_sq.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_pow,sq_abs]
  have hsplit : (∫ x, (Real.log ‖x‖ + C) * h x ^ 2) =
      (∫ x, Real.log ‖x‖ * h x ^ 2) + C * ∫ x, h x ^ 2 := by
    simp_rw [add_mul]
    rw [integral_add hl (hh.1.integrable_sq.const_mul C),integral_const_mul]
  rw [hsplit] at he
  rw [integral_congr_ae hp,integral_add hic hsw,integral_add hi hc,integral_sub hn
    (hf.const_mul 2),integral_const_mul,integral_prod_swap (corrRow h),he] at hpair
  refine ⟨heint,?_⟩
  have hs : σ ≠ 0 := by unfold σ; positivity
  unfold J
  simp only [← sq]
  field_simp
  linarith only [hpair]
end Tf086Main

