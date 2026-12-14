import Conjectures.Tfc.Tf055.PackForceEq
import Conjectures.Tfc.Tf055.PackResidual

-- Conjectures.Tfc.Tf055.ReadRem
section UnitConjecturesTfcTf055ReadRem
open MeasureTheory TfcTf000 Filter Topology
open scoped BoundedContinuousFunction

namespace TF55

theorem readRem {N : ℕ} {ι : Type} [TopologicalSpace ι] (p t : ℝ) (f : Profile N)
    {E : Readout N ι} [DiscreteTopology ι] {A B : ι →ᵇ ℝ}
    (ha : ∀ᵐ x ∂volume, E A x=f x^(2-2/p))
    (hb : ∀ᵐ x ∂volume, E B x=f x^(2-2/p)*Real.log (f x))
    (hx : ∀ᵐ x ∂volume, ∃ a : ι, ∀ v, E v x=v a) :
    ∃ R : State ι → Rem ι, AnalyticAt ℝ R 0 ∧ R 0 = 0 ∧
      HasFDerivAt R (0 : State ι →L[ℝ] Rem ι) 0 ∧
      ∀ᶠ x in 𝓝 (0 : State ι), ‖x.2.2‖ < 1/2 ∧
        (∀ᵐ y ∂volume, E (R x).1 y = (E x.2.2 y)^2) ∧
        (∀ᵐ y ∂volume, E (R x).2.1 y = (1+E x.2.2 y)^(2/p)-1-(2/p)*E x.2.2 y) ∧
        (∀ᵐ y ∂volume, E (R x).2.2.1 y = (1+E x.2.2 y)^2*Real.log (1+E x.2.2 y)-E x.2.2 y) ∧
        (∀ᵐ y ∂volume, E (R x).2.2.2 y = rem4 (2/p) t (coef N p t) ((2/p)/(2*(2-2/p)))
          (f y^(2-2/p)) (f y^(2-2/p)*Real.log (f y)) x.1 x.2.1 (E x.2.2 y)) := by
  obtain ⟨R,hr,h0,hd,he⟩ := residual (2/p) t (coef N p t) ((2/p)/(2*(2-2/p))) A B
  refine ⟨R,hr,h0,hd,?_⟩
  have hn : Continuous (fun x : State ι => ‖x.2.2‖) := continuous_snd.snd.norm
  filter_upwards [he, hn.continuousAt.eventually (gt_mem_nhds
    (show ‖(0 : State ι).2.2‖ < 1/2 by simp))] with x ex bx
  refine ⟨bx,?_,?_,?_,?_⟩
  · filter_upwards [hx] with y hy
    obtain ⟨i,ei⟩ := hy
    rw [ei,ei]
    exact (ex i).1
  · filter_upwards [hx] with y hy
    obtain ⟨i,ei⟩ := hy
    rw [ei,ei]
    exact (ex i).2.1
  · filter_upwards [hx] with y hy
    obtain ⟨i,ei⟩ := hy
    rw [ei,ei]
    exact (ex i).2.2.1
  · filter_upwards [hx,ha,hb] with y hy ay by'
    obtain ⟨i,ei⟩ := hy
    rw [← by',← ay]
    simp only [ei]
    exact (ex i).2.2.2

end TF55
end UnitConjecturesTfcTf055ReadRem
