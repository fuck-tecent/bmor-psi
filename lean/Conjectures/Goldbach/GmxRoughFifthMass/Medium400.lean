import Conjectures.Goldbach.GmxRoughFifthMass.Medium400A
import Conjectures.Goldbach.GmxRoughFifthMass.Medium400B

/-! Combine shards 400A and 400B. -/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Medium

theorem checked400 : Certified ((Grid.table.drop 586).take 100) := by
  change Certified ((Grid.table.drop 586).take (50 + 50))
  rw [List.take_add, List.drop_drop]
  exact checked400A.append checked400B

end Conjectures.Goldbach.GmxRoughFifthMass.Medium
