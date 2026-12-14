import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

theorem typeIGrh : Goldbach.GRH :=
  fun q _ χ s h1 h2 h3 => LFunction_eq_zero_re q χ s h1 h2 h3

end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
