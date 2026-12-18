import Conjectures.Goldbach.GmxRoughFifthMass.SmallIntervals
import Conjectures.Goldbach.GmxRoughFifthMass.SieveVectors

/-! The lower residual for every small row of the moderate-range grid. -/
namespace Conjectures.Goldbach.GmxRoughFifthMass
open Real

theorem small_mass (n : ℕ) (hn : 442414 < n) (he : Even n) (hu : log (n : ℝ) < 29) :
    Grid.MassBound Grid.table (log n) (ratio n) := by
  intro z hz ha hb
  obtain ⟨P,cost,hP,hc,hv,hr⟩ := Small.early_cuts hu hz ha hb
  exact hr.trans (Sieve.ratio_of_vector_bounds hn he ha hP cost hc
    (fun q hq => hv q (hP hq)))

end Conjectures.Goldbach.GmxRoughFifthMass
