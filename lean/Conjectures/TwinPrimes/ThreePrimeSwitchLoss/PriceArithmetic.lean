import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StageSupport
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.TriangleBudget
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.DomainPayment

namespace Tri.Price

open Finset TripleSwitch
open scoped ENNReal

theorem slabs_of_moments (hU : ∀ r ∈ uRows, uRowBounds r) (n : ℕ) (hn : 2 ≤ n)
    (r : Row) (hr : r ∈ uRows) (m : Mesh) (_ : 0 < m.count) (_ : 0 < m.density)
    (hp : totalCost r m < whole) : SlabBounds r m (rowDensity n r) := by
  apply CellBounds.slabs _ hr m hp
  intro b hb hv hk hp hkp hcell
  have hb' : b.row ∈ uRows := hb.symm ▸ hr
  exact cell_stage_le hn b hb' (hU _ hb') hv hk hp hkp hcell

/-- All rounding and the mass of the omitted tail are included here. -/
theorem grid_of_certificates
    (hI : Invoice uRows 834950718925554)
    (hU : ∀ r ∈ uRows, uRowBounds r)
    {C : ℝ}
    (hStage : ∀ n : ℕ, 2 ≤ n →
      ENNReal.ofReal (Tri.LayerPolicy.continuousChargeSum n) ≤
        ENNReal.ofReal (gridMass n (fun _ => 1)) * smallTail (1/1000) +
          (∑ j ∈ range 4, stageTotal n j) + ENNReal.ofReal (C * uniformError n))
    (hnodes : ∀ n : ℕ, 0 < n → ∀ j ∈ allTriangleIndices n, Tri.LayerPolicy.MeshLevelLimit n j) :
    Tri.LayerPolicy.GridChargeBound :=
  gridChargeBound_of_invoice hI (by decide) (slabs_of_moments hU) hStage hnodes

end Tri.Price
