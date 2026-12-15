import Conjectures.Goldbach.Anon16Fermat7p11.Part12Small
import Conjectures.Goldbach.Anon16Fermat7p11.Part12CDiscr
import Conjectures.Goldbach.Anon16Fermat7p11.Part12DDiscr
import Conjectures.Goldbach.Anon16Fermat7p11.Part5XIdeal
import Conjectures.Goldbach.Anon16Fermat7p11.Part9JClass

namespace F711.Short
open NumberField
local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K D0.L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField D0.L := NumberField.of_module_finite K D0.L

theorem classC (rows : Rows Descent.L 70000 22) : Nat.card (D0.ClTwo Descent.L) = 1 := by
  refine class_one (d := 143) Descent.absolute_degree Descent.discriminant_bound ?_ ?_ ?_ rows
  · norm_num
  · norm_num
  · simpa using Descent.class_bad

theorem classD0 (rows : Rows D0.L 91000 154) : Nat.card (D0.ClTwo D0.L) = 1 := by
  refine class_one (d := 163) D0.absolute_degree D0.discriminant_bound ?_ ?_ ?_ rows
  · norm_num
  · norm_num
  · simpa using D0.class_bad

theorem classD4 (rows : Rows D4.L 70000 22) : Nat.card (D0.ClTwo D4.L) = 1 := by
  refine class_one (d := 143) D4.absolute_degree D4.discriminant_bound ?_ ?_ ?_ rows
  · norm_num
  · norm_num
  · simpa using D4.class_bad

end F711.Short
