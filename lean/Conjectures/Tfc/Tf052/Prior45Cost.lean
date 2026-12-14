import Conjectures.Tfc.Tf052.Prior45Coercive

-- Use the same near/far decomposition as TF45.slopeBound, now with a bounded moment.
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
namespace TF45
variable {N : ℕ} {γ c L : ℝ} {α l : ℕ → ℝ} {W h : ℕ → Profile N}

theorem testCost (hn : 1≤N) (hg : 0<γ) (hc : 0<c)
    (ha : Tendsto α atTop (𝓝 0)) (hl : Tendsto l atTop (𝓝 L))
    (hw : ∀ i, ∀ᵐ x ∂volume,c*(1+‖x‖)^γ ≤ W i x) (ht : ∀ i, Test (α i) (l i) (W i) (h i)) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ i in atTop, (∫ x,W i x*h i x^2) ≤ B := by
  obtain ⟨M,_,hM⟩ := testBounds hn hg hc ha hl hw ht
  let k := 1 / sphereCoefficient N
  have hk : 0 < k := one_div_pos.mpr (sphereCoefficient_pos hn)
  let A := firstCoefficient N + 1
  have hA : firstCoefficient N < A := lt_add_one _
  let D := ∫ z,env N γ z
  have hD : 0 ≤ D := integral_nonneg env_pos
  have ev : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), (kernelMassFactor N a - 1)/a < A ∧
      rieszConstant N a/a < 2*k :=
    ((kernelMassFactor_first_order hn).eventually (gt_mem_nhds hA)).and
      ((rieszConstant_div_alpha_tendsto hn).eventually (gt_mem_nhds (show k<2*k by linarith)))
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  let B := L+1 + (A + D*(M+(2*k)^2))
  refine ⟨max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  filter_upwards [ha.eventually (gt_mem_nhds hε), hl.eventually (gt_mem_nhds (lt_add_one L)),
    hM,ha.eventually (gt_mem_nhds (show 0<γ/4 by positivity))] with i hai hli hmi hgi
  have t := ht i
  have hi := (weightedMoment hc (hw i) t.hf t.hi).1
  have hb (a b : ℝ) (ha' : a≤γ/4) (hb : 0<b) (hb' : b≤2*k) :
      b*farCorrelationIntegral a (h i) ≤ D*(M+(2*k)^2) :=
    (farEst hg (h i) t.hf t.hu hi hb ha').trans
      (mul_le_mul_of_nonneg_left (add_le_add hmi.1 (pow_le_pow_left₀ hb.le hb' 2)) hD)
  apply le_trans _ (le_max_right 1 B)
  unfold B
  rcases t.ha.eq_or_lt with hz|hp
  · refine (t.hz hz.symm).2.trans (add_le_add hli.le ?_)
    have hfar := hb 0 k (by positivity) hk (by linarith)
    have hnz := div_nonneg (nearTranslationIntegral_nonneg 0 (h i))
      (mul_pos two_pos (sphereCoefficient_pos hn)).le
    unfold criticalForm
    rw [t.hu,mul_one,show farCorrelationIntegral 0 (h i)/sphereCoefficient N =
      k*farCorrelationIntegral 0 (h i) by unfold k; ring]
    linarith only [hA,hnz,hfar]
  · obtain ⟨h1,h2⟩ := he (show α i ∈ Ioo 0 ε from ⟨hp,hai⟩)
    obtain ⟨hint,hlo⟩ := t.ht hp
    refine hlo.trans (add_le_add hli.le ?_)
    rw [(pairEnergy_first_order_identity hn hp t.hn t.hf hint).2,t.hu,mul_one]
    have hfar := hb (α i) _ hgi.le (div_pos (rieszConstant_pos hp t.hn) hp) h2.le
    have hnz := mul_nonneg (div_pos (rieszConstant_pos hp t.hn) (mul_pos two_pos hp)).le
      (nearTranslationIntegral_nonneg (α i) (h i))
    linarith only [h1,hnz,hfar]
end TF45
