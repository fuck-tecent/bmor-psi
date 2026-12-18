import Conjectures.Goldbach.GmxRoughFifthMass.SmallMass
import Conjectures.Goldbach.GmxRoughFifthMass.MediumMass

/-! Merge the small and medium ranges at log n = 29 into Moderate. -/
namespace Conjectures.Goldbach.GmxRoughFifthMass
open Real

theorem moderate : Moderate := by
  intro n hn he hu
  rcases lt_or_ge (log (n : ℝ)) 29 with h | h
  · exact small_mass n hn he h
  · exact medium_mass n hn he h hu

end Conjectures.Goldbach.GmxRoughFifthMass
