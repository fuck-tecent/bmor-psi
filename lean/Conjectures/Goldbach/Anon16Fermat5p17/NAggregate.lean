import Conjectures.Goldbach.Anon16Fermat5p17.NFinal
import Conjectures.Goldbach.Anon16Fermat5p17.NJoin0
import Conjectures.Goldbach.Anon16Fermat5p17.NJoin1
import Conjectures.Goldbach.Anon16Fermat5p17.NJoin2
import Conjectures.Goldbach.Anon16Fermat5p17.NJoin3

namespace Fermat517.NormCert

theorem full_coverage : Covered 2 6250001 :=
  small_coverage
    |>.join (assembled0 Covered verified_sound Covered.join)
    |>.join (assembled1 Covered verified_sound Covered.join)
    |>.join (assembled2 Covered verified_sound Covered.join)
    |>.join (assembled3 Covered verified_sound Covered.join)

end Fermat517.NormCert
