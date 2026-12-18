import Conjectures.Goldbach.GmxRoughFifthMass.Medium100A
import Conjectures.Goldbach.GmxRoughFifthMass.Medium100B

/-! Combine shards 100A and 100B. -/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Medium

theorem checked100 : Certified ((Grid.table.drop 386).take 100) := by
  change Certified ((Grid.table.drop 386).take (50 + 50))
  rw [List.take_add, List.drop_drop]
  exact checked100A.append checked100B

end Conjectures.Goldbach.GmxRoughFifthMass.Medium
