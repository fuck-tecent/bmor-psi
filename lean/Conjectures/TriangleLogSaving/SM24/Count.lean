import Conjectures.TriangleLogSaving.SM24.RootCount
import Conjectures.TriangleLogSaving.SM23

namespace Mesh24
open Filter Complex

private lemma isAnalyticGamma (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    (w : ℂ) (hw : 0 < w.re) : AnalyticAt ℂ G w := by
  have hd : DifferentiableOn ℂ G {s : ℂ | 0 < s.re} :=
    fun s hs => (hG.2 s hs).1.differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hw)

private lemma analyticPhase (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    (z : ℂ) (hz : |z.im| ≤ 1/10000) : AnalyticAt ℂ (SM23.th G) z := by
  have hz' := abs_le.mp hz
  have ha : AnalyticAt ℂ (fun w : ℂ => G (1/4+I*w/2)) z := by
    have hh : AnalyticAt ℂ G (1/4+I*z/2) := isAnalyticGamma _ hG _ (by simp; linarith)
    exact hh.comp (f := fun w => 1/4+I*w/2) (by fun_prop)
  have hb : AnalyticAt ℂ (fun w : ℂ => G (1/4-I*w/2)) z := by
    have hh : AnalyticAt ℂ G (1/4-I*z/2) := isAnalyticGamma _ hG _ (by simp; linarith)
    exact hh.comp (f := fun w => 1/4-I*w/2) (by fun_prop)
  unfold SM23.th
  exact ((ha.sub hb).div_const).sub ((analyticAt_id.mul analyticAt_const).div_const)

theorem counted (_rh : RiemannHypothesis) : ∀ᶠ q : ℝ in atTop,
    ∀ (G : ℂ → ℂ), SM23.IsLogGamma G → ∀ c : ℝ,
    2*q^16 ≤ Real.log c → Real.log c ≤ 2*q^16+5 → 100 ≤ c →
    Counted q c (SM23.Zf G) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
  intro G hG c _ hlog hc
  refine counted_exp_factor q c hq hlog hc
    (fun w => Complex.exp (I*SM23.th G w)) ?_
  intro z hz
  exact ⟨(analyticAt_const.mul (analyticPhase G hG z hz)).cexp', Complex.exp_ne_zero _⟩

end Mesh24
