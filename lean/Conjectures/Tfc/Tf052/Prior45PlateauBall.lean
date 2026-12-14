import Conjectures.Tfc.Tf052.Prior45Ball
import Conjectures.Tfc.Tf042.Obstruction
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.HalfspacePolarization
open Tf042Selection.Selection033 Dot042
namespace TF45
variable {N : ℕ} {f : Profile N}
theorem patch_dom (hn : 1≤N) {m : ℝ} (x : TfcTf000.Space N) {r : ℝ} (hr : 0<r) :
    Domain m (patch x r) := by
  have ht (s) : MemLp (patch x r) s (lebesgue N) := by
    rw [patch_eq]
    exact memLp_translate (ballIndicator_memLp N s r) x
  exact ⟨ht _,ht _,patch_near hn x hr⟩

theorem patch_asym (_hn : 1≤N) {m : ℝ} (_hm : 1 < m) (_hu : m<2)
    (hf : maxer (offset N) m f) (e : TfcTf000.Space N) (he : ‖e‖=1) (t : ℝ) (ht : 0<t) :
    ¬(∀ᵐ y ∂volume, f y=f (reflection e t y)) := by
  obtain ⟨F,_,hF⟩ := hf.2.1
  exact asym ⟨F,hF⟩ hf.1.2.2.2 e he t ht
end TF45
