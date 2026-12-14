import Conjectures.Tfc.Tf022Part01.PowerMomentStrong
open MeasureTheory Filter TfcTf000 Topology
namespace CriticalScale
theorem moment_floor {N : ℕ} {r : ℝ} (hr : 0<r) {w : ℕ → Profile N} {b : Profile N}
    (hi : ∀ n, Integrable (absPow r (w n)) (lebesgue N))
    (hb : Integrable (absPow r b) (lebesgue N))
    (hl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (b x))) :
    ∃ L : ℕ → ℝ, (∀ n, L n≤localLq r (w n)) ∧ Tendsto L atTop (𝓝 (localLq r b)) := by
  let f := fun n => absPow r (w n)
  let g := absPow r b
  let m := fun n x => min (f n x) (g x)
  have hI n : Integrable (m n) (lebesgue N) := (hi n).inf hb
  refine ⟨fun n => ∫ x, m n x ∂lebesgue N,fun n => integral_mono (hI n) (hi n) (fun x => min_le_left _ _),?_⟩
  apply tendsto_integral_filter_of_dominated_convergence g
  · exact Eventually.of_forall fun n => (hI n).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
      change ‖min (f n x) (g x)‖≤g x
      rw [Real.norm_of_nonneg (le_min (show 0≤f n x from Real.rpow_nonneg (abs_nonneg _) _) (show 0≤g x from Real.rpow_nonneg (abs_nonneg _) _))]
      exact min_le_right _ _
  · exact hb
  · apply ae_of_all
    intro x
    simpa [m,g,f,absPow] using ((hl x).abs.rpow_const (p:=r) (Or.inr hr.le)).min (tendsto_const_nhds (x:=|b x|^r))
end CriticalScale
