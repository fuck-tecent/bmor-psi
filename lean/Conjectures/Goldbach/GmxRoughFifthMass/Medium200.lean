import Conjectures.Goldbach.GmxRoughFifthMass.Medium200A
import Conjectures.Goldbach.GmxRoughFifthMass.Medium200B

/-! Combine shards 200A and 200B. -/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Medium

theorem checked200 : Certified ((Grid.table.drop 486).take 100) := by
  change Certified ((Grid.table.drop 486).take (50 + 50))
  rw [List.take_add, List.drop_drop]
  exact checked200A.append checked200B

end Conjectures.Goldbach.GmxRoughFifthMass.Medium
