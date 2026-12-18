import Conjectures.Goldbach.GmxRoughFifthMass.Medium29A
import Conjectures.Goldbach.GmxRoughFifthMass.Medium29B

/-! Combine shards 29A and 29B. -/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Medium

theorem checked29 : Certified ((Grid.table.drop 76).take 210) := by
  change Certified ((Grid.table.drop 76).take (105 + 105))
  rw [List.take_add, List.drop_drop]
  exact checked29A.append checked29B

end Conjectures.Goldbach.GmxRoughFifthMass.Medium
