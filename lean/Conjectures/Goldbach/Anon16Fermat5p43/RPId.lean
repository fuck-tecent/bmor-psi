import Conjectures.Goldbach.Anon16Fermat5p43.SSmall
import Conjectures.Goldbach.Anon16Fermat5p43.RBound

namespace F543Real
theorem pid : IsPrincipalIdealRing R :=
  pid_of_small (fun h hb => small_ideal h hb)
end F543Real
