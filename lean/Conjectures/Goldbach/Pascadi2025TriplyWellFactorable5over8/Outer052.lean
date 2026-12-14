import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer048
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Fourier051

-- Fixed-residue adaptation of OuterHigh.
namespace Pascal

theorem highDyadic_of_shiftPower {a P : ℕ} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10000)
    (hshift : ShiftPower a P η) :
    Rough.HighDyadic a η (η/10^8) (η/10^8) P :=
  Outer.high_of_wordRaw hη (Outer.eventually_wordRaw_power hη hη' hshift)

end Pascal
