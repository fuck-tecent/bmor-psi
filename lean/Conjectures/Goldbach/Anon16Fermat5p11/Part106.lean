import Conjectures.Goldbach.Anon16Fermat5p11.Part101
import Conjectures.Goldbach.Anon16Fermat5p11.Part103

namespace F511Quintic

theorem noRamified : Fermat511.NoRamified :=
  ramified_of_even (fun hm hl hd hv => signed_even hm hl hd hv)

end F511Quintic
