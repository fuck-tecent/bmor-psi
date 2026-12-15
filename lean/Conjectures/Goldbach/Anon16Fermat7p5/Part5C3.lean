import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Last
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data

namespace Fermat75

open C3.Cert in
/-- Dahmen–Siksek Table 4, restricted to reduced representatives. -/
theorem boundC3 : TwoClasses c3 := by
  apply C3.bound_of_small
  apply principal_certificates
  exact all_rows Covered (fun h => covered h) (fun a b => covered_join a b)

end Fermat75
