import Conjectures.Goldbach.FctCube9.MordellComplete
import Conjectures.Goldbach.FctCube9.APDescent
import Conjectures.Goldbach.FctCube9.AP3Strict
import Conjectures.Goldbach.FctCube9.AP3FLT

namespace FctCube9

theorem completed_classification : SignedCore :=
  signed_of_shapes Mordell.proved_shapes cd_flt (AP.ap3 norm_cube_param)

end FctCube9
