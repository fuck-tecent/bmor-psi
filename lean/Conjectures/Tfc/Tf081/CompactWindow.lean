import Conjectures.Tfc.Tf081.KernelLimit
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness by
kamyururi (KamyuRuri), PR 10170, adapted there by mili-ux for TF086.
Here each member of the sequence has its own kernel.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
open Tf086LocalProof.TF086compact
noncomputable section
namespace TF081

theorem window {a : ℕ → ℝ} (ha : ∀ n, 0<a n ∧ a n<1) (ht : Tendsto a atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) :
    ∃ w : ℝ → ℝ, Measurable w ∧ Integrable w volume ∧ MemLp w 2 volume ∧
      R ≤ (∫ x, w x) ∧ ∀ᶠ n in atTop, ∀ x, 0 ≤ w x ∧ w x ≤ K (a n) x / a n := by
  obtain ⟨w, hm, hi, hw, hk, he⟩ := truncate (4*R) (by positivity)
  let S := fun N : ℕ => {x : ℝ | ∀ n, N ≤ n → w x / 2 ≤ K (a n) x / a n}
  let W := fun N : ℕ => (S N).indicator (fun x => w x / 2)
  have hS (N : ℕ) : MeasurableSet (S N) := by
    simp only [S, ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (hm.div_const _) ((K_meas _).div_const _)
  have hm' (N : ℕ) : Measurable (W N) := (hm.div_const _).indicator (hS N)
  have hlt : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun n => (ha n).1⟩
  have hW : Tendsto (fun N => ∫ x, W N x) atTop (𝓝 (∫ x, w x / 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => w x / 2)
      (.of_forall fun n => (hm' n).aestronglyMeasurable) ?_ (hi.div_const _) ?_
    · refine .of_forall fun n => .of_forall fun x => ?_
      have hx := (hk x).1
      by_cases hs : x ∈ S n
      · rw [show W n x = w x/2 by simp [W,hs],Real.norm_of_nonneg (by positivity)]
      · simp only [W,indicator_of_notMem hs,norm_zero]
        positivity
    · refine .of_forall fun x => ?_
      rcases (hk x).1.eq_or_lt with h|h
      · simp [W,Set.indicator,← h]
      have hb := ((K_limit x).comp hlt).eventually
        (lt_mem_nhds ((half_lt_self h).trans_le (hk x).2))
      obtain ⟨N,hN⟩ := eventually_atTop.1 hb
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (indicator_of_mem (show x ∈ S n from fun m hm => (hN m (hn.trans hm)).le) (fun x => w x / 2)).symm
  rw [integral_div,he] at hW
  obtain ⟨N,hN⟩ := (hW.eventually (lt_mem_nhds (show R < 4*R/2 by linarith))).exists
  refine ⟨W N,hm' N,(hi.div_const _).indicator (hS N),
    (show MemLp (fun x => w x / 2) 2 volume by simp_rw [div_eq_mul_inv]; exact hw.mul_const _).indicator (hS N).nullMeasurableSet,hN.le,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn x
  by_cases hx : x ∈ S N
  · rw [show W N x = w x / 2 from indicator_of_mem hx _]
    exact ⟨div_nonneg (hk x).1 (by norm_num),hx n hn⟩
  · simp only [W,indicator_of_notMem hx]
    exact ⟨le_rfl,div_nonneg (K_nonneg (ha n).1 (ha n).2 _) (ha n).1.le⟩

end TF081
end
