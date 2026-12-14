import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base023
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer070

-- Fixed-residue adaptation of TypeII.
namespace Pascal

theorem pascadi_typeII : Prime.TypeII := by
  apply typeII_of_shiftPower
  intro a P η ha hη hη'
  exact shift_power a P ha hη hη'

end Pascal
