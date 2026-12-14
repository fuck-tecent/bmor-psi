import Conjectures.Tfc.Tf044.Slope
import Conjectures.Tfc.Tf044.RefCost
import Conjectures.Tfc.Tf044.Prior45Tangent
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF44
variable {N : ℕ} {m α : ℝ} {f h : Profile N} {v : ℝ → ℝ}

open TF45
open Dot042 (offset domain_max)
open Tf042Selection.Selection033 (maxer)
variable {g : ℝ → ℝ} {C : ℝ}
def V (m : ℝ) (f : Profile N) (g : ℝ→ℝ) := confining m N g
  (2*Real.log 2 + 2*(deriv Real.Gamma ((N:ℝ)/4)/Real.Gamma ((N:ℝ)/4)))
  (criticalForm f - lam N m)

lemma refDomain (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x=g ‖x‖) (C : ℝ) :
    ∃ w, Measurable w ∧ pull N w =ᵐ[volume] f ∧ Dom ((N:ℝ)/2) (V m f g) C w := by
  obtain ⟨hw,ew,hi⟩ := reference hn hm hu hf hg he
  let w := fun t => Real.exp ((N:ℝ)/2*t)*g (Real.exp t)
  have hf' := (domain_max hn (zero_lt_one.trans hm) hu hf).2
  have hp : Dot042.Domain m (pull N w) :=
    ⟨hf'.lm.ae_eq ew.symm, hf'.l2.ae_eq ew.symm,(finiteNearForm_congr_ae ew).mpr hf'.near⟩
  have hl : MemLp w 2 volume := (pullMem hn hw).mpr hp.l2
  let A := 2*Real.log 2+2*(deriv Real.Gamma ((N:ℝ)/4)/Real.Gamma ((N:ℝ)/4))
  let μ := criticalForm f-lam N m
  have hc := refCost hn hm hu hf hg he A μ C
  refine ⟨w,hw,ew,hl,?_,hc⟩
  obtain ⟨_,_,ε,heps,hε⟩ := costs hn hm hu hf hg he A μ hl hc
  have hw' := (weight hn hw (F:=fun t=>Real.exp (ε*t)) (by fun_prop)).1.mp hε
  refine kineticOfNear hn (zero_lt_one.trans hm) hu hw hl hp (hi.congr ?_) heps (hw'.congr ?_)
  · filter_upwards [ew] with x hx
    exact congrArg (fun t=>Real.log ‖x‖*t^2) hx.symm
  · let _ : NeZero N := ⟨by omega⟩
    filter_upwards [volume.ae_ne (0:Space N)] with x hx
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hx),mul_comm ε]
end TF44
