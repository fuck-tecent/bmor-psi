import Conjectures.Tfc.Tf047.Sample
import Conjectures.Tfc.Tf047.LawLimit
import Conjectures.Tfc.Tf047.Jump
import Conjectures.Tfc.Tf047.Variation
import Conjectures.Tfc.Tf047.Roots
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47

/- Local competitors on two shrinking balls select the stable branches.
   Comparing the kernel rows outside the balls gives the common slope. -/
theorem selectBranches : Selection := by
  intro N s C a hq x y b t u v hb tb tx ty hd hx hy hu hv
  have hn : 1 ≤ N := by have := s.hN; omega
  have hbd : ∃ M : ℝ, ∀ᶠ i in atTop, ∀ z, a.ρ i z ≤ M := by
    refine ⟨2,?_⟩
    filter_upwards [a.peakLimit.eventually (gt_mem_nhds one_lt_two)] with i hi z
    exact (a.anti i 0 z (by simp)).trans hi.le
  have h1 := centerLimit hb hx
  have h2 := centerLimit hb hy
  have h0 : 0 ≤ v := ge_of_tendsto h2 (Eventually.of_forall fun i => (a.pos i _).le)
  have h := jumpRows hn s.ha s.ta hb tx a.ρ (fun i z => (a.pos i z).le)
    hbd a.row x y hd hx hy (a.lawLimit hq x h1) (a.lawLimit hq y h2)
  have hr i : 0 < b i/4 := by have := hb i; positivity
  have tr := tb.div_const (4:ℝ)
  rw [zero_div] at tr
  exact roots hu hv h0 h (variation a hq x _ hr tr ty (by linarith) hx)
    (variation a hq y _ hr tr ty h0 hy)
end TF47
