import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer052
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough069

-- Fixed-residue adaptation of OuterTypeII.
namespace Pascal

theorem typeII_of_shiftPower
    (hs : ∀ (a P : ℕ) (η : ℝ), 1 ≤ a → 0 < η → η ≤ 1/10000 → ShiftPower a P η) :
    Prime.TypeII := by
  apply Rough.typeII_of_highDyadic
  intro a η P ha hη hη'
  exact ⟨η/10^8,η/10^8,by positivity,by linarith,by positivity,
    highDyadic_of_shiftPower hη hη' (hs a P η ha hη hη')⟩

end Pascal
