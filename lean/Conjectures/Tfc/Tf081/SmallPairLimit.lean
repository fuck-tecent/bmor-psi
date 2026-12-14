import Conjectures.Tfc.Tf086SmoothTests.Upstream.Newton
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

/-
SPDX-License-Identifier: Apache-2.0
Based on the Newton argument of KamyuRuri in Tf086Part03SmoothTests.lean.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
License: https://www.apache.org/licenses/LICENSE-2.0
Modified by mili-ux. We take an absolute-value Borel version after dilation
and transfer the two integrals directly in the proof of the exclusion.
-/

open MeasureTheory Filter Set
open scoped Topology
open Tf086LocalProof Tf086LocalProof.DotSpherical Tf086LocalProof.TF082
noncomputable section
namespace TF085

/- TF085 extracts the Newton gap independently of any null direction.
The endpoint step and selection of the logarithmic limit adapt
Tf086SmoothTests.Upstream.Variation and Upstream.Bubble by KamyuRuri
and mili-ux (Apache-2.0). Both sequences use the same mass and entropy
normalizations, so uniqueness of the normalized bubble fixes the limit. -/
theorem newtonGap : NewtonGap := by
  intro f R hf hR
  let d := ScoutNewtonPure.dilation R f
  have hd : MemLp d 2 volume := ScoutNewtonPure.dilation_mem hR hf.mem
  let j := fun x => |hd.aemeasurable.mk d x|
  have hj : Measurable j := hd.aemeasurable.measurable_mk.abs
  have hrep : d =ᵐ[volume] j := by
    filter_upwards [hd.aemeasurable.ae_eq_mk, ScoutNewtonPure.dilation_nonneg hR hf.2.1]
      with x hx hx0
    exact (abs_of_nonneg (show 0 ≤ d x from hx0)).symm.trans (congrArg abs hx)
  have hj2 : (∫ x, j x ^ 2) = 1 := by
    calc
      _ = ∫ x, d x ^ 2 := integral_congr_ae (hrep.symm.mono fun x hx => congrArg (· ^ 2) hx)
      _ = 1 := (ScoutNewtonPure.dilation_norm_sq hR f).trans hf.2.2.2.2.1
  have hbd := (newton_unit_gap_measurable (hd.ae_eq hrep) hj (fun _ => abs_nonneg _) hj2).2
  have hu : (∫ x, (d x - unitBubble x)^2) = ∫ x, (j x - unitBubble x)^2 := by
    apply integral_congr_ae
    filter_upwards [hrep] with x hx using congrArg (fun v => (v - unitBubble x)^2) hx
  have hv :
      (∫ z : X × X, ScoutNewtonPure.T z.1 z.2 * d z.1 * d z.2 ∂((volume : Measure X).prod volume)) =
      (∫ z : X × X, ScoutNewtonPure.T z.1 z.2 * j z.1 * j z.2 ∂((volume : Measure X).prod volume)) := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrep,
      Measure.quasiMeasurePreserving_snd.ae hrep] with z ha hb
    rw [ha, hb]
  rw [← hv, ← hu] at hbd
  rw [ScoutNewtonPure.trace_scale hR]
  exact le_sub_comm.mp hbd

open Tf086LocalProof.TF086compact

theorem pairSharp {τ : ℕ → ℝ} {f : ℕ → X → ℝ}
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hf : ∀ n, TF086transfer.admissible (f n))
    (hm : ∀ n v, TF086transfer.admissible v → physicalValue (τ n) v ≤ physicalValue (τ n) (f n))
    (hr : ∀ n, TF086transfer.radial (f n)) : RadialSharp := by
  have hv (n : ℕ) := (TF086transfer.adm_iff _).mp (hf n)
  have hmax (n : ℕ) := TF086transfer.transfer_max (κ := physicalKappa) (t := τ n) (hf n) (hm n)
  have hu := endpoint_upper_of_sequence newtonGap (fun n => (hτ n).1.le) ht hv hr hmax
  intro g hg hdg
  refine ⟨hu g hg,?_⟩
  intro he
  have hmax0 (j : X → ℝ) (hj : valid j) :
      J physicalKappa j - 0*M j/2 ≤ J physicalKappa g - 0*M g/2 := by
    simpa only [zero_mul,zero_div,sub_zero,he] using hu j hj
  obtain ⟨u,_,hu'⟩ := hdg
  obtain ⟨R,hR,hb⟩ := centered_max_bound newtonGap (le_refl (0:ℝ)) hg ⟨u,hu'⟩ hmax0
  rw [mul_zero,zero_div] at hb
  exact centeredScale_equality hg hR hb

theorem singleLimit {τ : ℕ → ℝ} {f : ℕ → X → ℝ} {r : ℕ → ℝ → ℝ}
    (sharp : RadialSharp)
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hf : ∀ n, TF086transfer.admissible (f n))
    (hm : ∀ n v, TF086transfer.admissible v → physicalValue (τ n) v ≤ physicalValue (τ n) (f n))
    (hr : ∀ n, ∀ᵐ x ∂volume, f n x = r n ‖x‖)
    (hd : ∀ n, AntitoneOn (r n) (Ioi 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᵐ t ∂volume, Tendsto (fun n => logs (r (j n)) t) atTop (𝓝 (logs trialProfile t)) := by
  have hv (n : ℕ) := (TF086transfer.adm_iff _).mp (hf n)
  have hdec (n : ℕ) : decreasing (f n) := ⟨r n,hd n,hr n⟩
  have hb (n : ℕ) : J physicalKappa trialBubble - τ n * M trialBubble / 2 ≤
      J physicalKappa (f n) - τ n * M (f n) / 2 := by
    rw [← physicalValue_eq trialBubble_admissible,← physicalValue_eq (hf n)]
    exact hm n _ trialBubble_admissible
  obtain ⟨j,g,hj,hg,hdg,hJ,hl⟩ := sharp_subsequence hτ ht hv hdec
    (fun v hv' hvd => (sharp v hv' hvd).1) hb
  obtain ⟨C,R,hC,hR,hg'⟩ := (sharp g hg hdg).2 hJ
  have hge : ∀ᵐ x ∂volume, g x = trialProfile ‖x‖ := by
    filter_upwards [unique_bubble hg hC hR hg'] with x hx
    exact hx.trans (trialBubble_profile x)
  exact ⟨j,hj,radial_log_pass (fun n => hr (j n)) hge
    (fun _ _ => bubbleProfile_pos trialC_pos trialR_pos _) hl⟩

theorem pairLimit {τ : ℕ → ℝ} {f g : ℕ → X → ℝ} {r s : ℕ → ℝ → ℝ}
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hf : ∀ n, TF086transfer.admissible (f n))
    (hm : ∀ n v, TF086transfer.admissible v → physicalValue (τ n) v ≤ physicalValue (τ n) (f n))
    (hr : ∀ n, ∀ᵐ x ∂volume, f n x = r n ‖x‖)
    (hd : ∀ n, AntitoneOn (r n) (Ioi 0))
    (hg : ∀ n, TF086transfer.admissible (g n))
    (hm' : ∀ n v, TF086transfer.admissible v → physicalValue (τ n) v ≤ physicalValue (τ n) (g n))
    (hs : ∀ n, ∀ᵐ x ∂volume, g n x = s n ‖x‖)
    (hd' : ∀ n, AntitoneOn (s n) (Ioi 0)) :
    RadialSharp ∧ ∃ j : ℕ → ℕ, StrictMono j ∧
      (∀ᵐ t ∂volume, Tendsto (fun n => logs (r (j n)) t) atTop (𝓝 (logs trialProfile t))) ∧
      (∀ᵐ t ∂volume, Tendsto (fun n => logs (s (j n)) t) atTop (𝓝 (logs trialProfile t))) := by
  have sharp := pairSharp hτ ht hf hm (fun n => ⟨r n,hr n⟩)
  obtain ⟨i,hi,h₁⟩ := singleLimit sharp hτ ht hf hm hr hd
  obtain ⟨j,hj,h₂⟩ := singleLimit (τ := τ ∘ i) (f := g ∘ i) (r := s ∘ i)
    sharp (fun n => hτ (i n)) (ht.comp hi.tendsto_atTop)
    (fun n => hg (i n)) (fun n => hm' (i n)) (fun n => hs (i n)) (fun n => hd' (i n))
  refine ⟨sharp,i ∘ j,hi.comp hj,?_,h₂⟩
  filter_upwards [h₁] with t ht'
  exact ht'.comp hj.tendsto_atTop

end TF085
