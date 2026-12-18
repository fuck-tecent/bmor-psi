import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.PreScreen
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.FiberEndpoint
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Supply
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Zero

/- Adapted from @zhengjieji, Seven, 24 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/
open Seven

-- Reduction
section
open scoped Classical
open Finset Real Filter
namespace Twenty
noncomputable section
namespace Aux

open Twenty.ConeSelection Twenty.WedgeGrid Twenty.WedgeWalk
open scoped BigOperators

variable {m D : ℕ} {z : O} {ε δ c C t θ : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem reduce_middle (hm : 0 < m) (hz : z ≠ 0) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hd : 0 < δ) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, Good t →
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
        tail q g (midCut t) ≤ 3.91 * q.density * totalMass (q.F g.n) → Represents z := by
  obtain ⟨K₀,B,B',hK,hs⟩ := range_exists hm
  have h₀ : 0 < exp (-B)/64 := by positivity
  have h₁ : 0 < exp (-B')/64 := by positivity
  obtain ⟨R,A,_,hA,ha⟩ := grid_represents hm hz he he' hd hc hC (4/(exp (-B)/64)) K₀
  have hmid := mid_loss_eventually (C:=C) hm hz he he' hd hc.le h₀ h₁ hK
    (by norm_num : (0:ℝ) < 0.01)
  filter_upwards [hs,ha,hmid,ready_all hm hz hc hA,ready_all hm hz hc le_rfl,
    slideReady_eventually hm z hd,scale_log_top.eventually (eventually_ge_atTop (R:ℝ))]
    with t hR hh hh' hr hr' hv hsize
  intro h q g inst htail
  have hn := grid_pos g
  have hb := hR.tables h hn hsize hr
  have hb' := hR.middle h hn hr'
  apply hh q g (q.slide_tableBound g hv he he' hc.le h₀ hK hb)
  exact (hh' q g hb').trans ((add_le_add htail le_rfl).trans_eq (by ring))


end Aux
end
end Twenty
end
