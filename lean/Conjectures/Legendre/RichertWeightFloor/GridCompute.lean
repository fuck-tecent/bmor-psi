import Conjectures.Legendre.RichertWeightFloor.GridReadback
import Conjectures.Legendre.RichertWeightFloor.GridKernel
import Conjectures.Legendre.RichertWeightFloor.GridVAdvance

namespace LegendreFloor.Grid

theorem grid_numeric :
    Sieve.gridCheck K S (run 208).1 ((run 208).2 0) = true ∧
    ∀ i ∈ Finset.Ico (K/8) (K/2), (run 208).1 i < top K := by
  obtain ⟨h₁,h₂⟩ := holds_vRun (by decide : 208 + 2 ≤ M)
  exact read_testRun (a := vRun seed 208) h₁ h₂ testRun_ok

end LegendreFloor.Grid
