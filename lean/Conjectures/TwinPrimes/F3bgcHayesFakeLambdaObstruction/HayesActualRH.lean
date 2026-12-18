import Conjectures.Goldbach.FqMonicThreeIrreducibles.ClosingGeometryPart2

open Polynomial
open FqMonicThree.Jet FqMonicThree.RayApprox FqMonicThree.Twist GoldbachDesk.Hayes

namespace FHayes

theorem actual_hayes : HasMixedRootBound (ZMod 3) := by
  let : IsAlgClosed (primeRowAmbient 3) := IsAlgClosure.isAlgClosed (ZMod 3)
  exact hasMixedRootBound_of_fixed_plane_rows (K := ZMod 3) (Ω := primeRowAmbient 3)
    3 (actualPrimeProjectedRows 3)

theorem actual_char_bound (m : Polynomial (ZMod 3)) (hm : m.Monic)
    (n : ℕ) (hn : 0 < n)
    (χ : ((AdjoinRoot m)ˣ × unitsAt (ZMod 3) 1) →* ℂˣ) (hχ : χ ≠ 1) :
    ‖mixedLambdaAt (ZMod 3) m 1 n χ‖ ≤
      (m.natDegree : ℝ) * Real.sqrt ((3 : ℝ) ^ n) := by
  simpa only [Nat.add_sub_cancel, ZMod.card, Nat.cast_ofNat] using
    actual_hayes m hm 1 n hn χ hχ

end FHayes
