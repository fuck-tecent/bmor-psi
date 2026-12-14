import Conjectures.Tfc.Tf044.Trivial
import Conjectures.Tfc.Tf044.Bridge
import Conjectures.Tfc.Tf044.Closed
import Conjectures.Tfc.Tf044.Compact
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF44
variable {N : ℕ} {m α : ℝ} {f h : Profile N} {v : ℝ → ℝ}

open Dot042 (offset)
open Tf042Selection.Selection033 (maxer)

theorem finish {g : ℝ→ℝ} (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x=g ‖x‖) : Spectral N m f g := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hν := half_pos hn0
  let A := 2*Real.log 2+2*(deriv Real.Gamma ((N:ℝ)/4)/Real.Gamma ((N:ℝ)/4))
  let μ := criticalForm f-TF45.lam N m
  obtain ⟨C,hC,ht⟩ := confine hn hm hu hf hg he A μ
  refine ⟨C,hC,fun _ hv => (shifted_le hν hC hv).1, closed hν (meas m N hg A μ) hC,
    compact hν hC ht, ?_⟩
  intro v hv hk
  exact trivialKernel hn hm hu hf hg he hv hk
end TF44
