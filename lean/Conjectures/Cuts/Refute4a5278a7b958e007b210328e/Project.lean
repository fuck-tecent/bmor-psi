import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PCompare
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PActive
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ModelLower

open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section
namespace Shift18

/-- Averaging in the phase before taking norms removes the constant logarithms
    on the exceptional set. The translation of the window costs one less power of L. -/
theorem projection (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) : Projection G := by
  intro u hu
  obtain ⟨D,hD,low⟩ := model_lower G u hu
  obtain ⟨C,hC,compare⟩ := Circle.compare
  obtain ⟨_,_,reg⟩ := model_reg
  refine ⟨D/2,half_pos hD,?_⟩
  intro d hd
  let δ := D/(2*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : C*δ = D/2 := by unfold δ; field_simp
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [accurate G hG d δ hd hδ, ht.eventually_ge_atTop 100,
    hn.eventually_ge_atTop (100/d)] with K hfg hA hk
  change 100 ≤ Real.log (K:ℝ) at hA
  intro c y hc hc' hy hy' hb hl hl' hω hp
  have hy₀ : 100 ≤ y := le_trans ((div_le_iff₀ hd).mp hk) (by linarith)
  rw [stripe,←neg_div] at hp
  obtain ⟨hf,ha,h₁,h₂⟩ := hfg c y (l G K) hc hc' hy hy' hl hl' hp
  obtain ⟨hg,hg',_⟩ := reg G K c y (l G K) hy₀ hb hA hl
  obtain ⟨hi,hu⟩ := compare hA hl hl' hδ hf hg ha hg' h₁ h₂
  rw [he] at hu
  have hb' := low K c y (l G K) (hA.trans hl) hb hA (hω.trans (by linarith))
  refine ⟨hi,?_⟩
  change D/2 * Real.log (K:ℝ) ≤
    ‖trCoeff (active G K c y) (l G K) (fun σ => σ/Real.log K)‖
  rw [norm_sub_rev] at hu
  have hh := (norm_sub_norm_le (trCoeff (model G K c y) (l G K) (fun _ => 0))
    (trCoeff (active G K c y) (l G K) (fun σ => σ/Real.log K))).trans hu
  linarith only [hh,hb']

end Shift18
