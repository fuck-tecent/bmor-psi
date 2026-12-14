import Conjectures.Goldbach.AgocQuatTwoFiveAllspaceOddprimeIffConjecture.Q25Joint
import Conjectures.Goldbach.AgocQuatTwoFiveAllspaceOddprimeIffConjecture.Q25Geom
import Conjectures.Goldbach.AgocQuatTwoFiveAllspaceOddprimeIffConjecture.Q25Cq
import Conjectures.Goldbach.AgocQuatTwoFiveAllspaceOddprimeIffConjecture.Q25Extract
import Conjectures.Goldbach.AgocQuatTwoFiveAllspaceOddprimeIffConjecture.Q25Arch
import Conjectures.Goldbach.AgocQuatTwoFiveAllspaceOddprimeIffConjecture.Q25Minor
import Conjectures.Goldbach.AgocQuatTwoFiveAllspaceOddprimeIffConjecture.Q25Major
import Conjectures.Goldbach.AgocQuatTwoFiveAllspaceOddprimeIffConjecture.Q25Approx

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,5,10).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).
-- Extended from our (1,1,7,7) scheme. Here all three quadratic coefficients may differ.
-- The CRT base is chosen in the real and J coordinates. No pending proof is imported.
-- We average one logarithmic shift and retain both prime conditions.
-- The short interval estimate uses the project-supplied Main theorem.
-- The other prime is treated by the verified RoughFifthMass progression bound.

theorem Conjectures.Goldbach.AgocQuatTwoFiveAllspaceOddprimeIffConjecture : (
by
  classical
  exact
    let Q25 := QuaternionAlgebra ℤ (-2) 0 (-5)
    let isOddPrime25 : (Q25 → Prop) := fun q =>
      2 < q.re ^ 2 + 2 * q.imI ^ 2 + 5 * q.imJ ^ 2 + 10 * q.imK ^ 2 ∧
      (q.re ^ 2 + 2 * q.imI ^ 2 + 5 * q.imJ ^ 2 + 10 * q.imK ^ 2).natAbs.Prime
    ∀ w : Q25,
      (∃ p q : Q25, isOddPrime25 p ∧ isOddPrime25 q ∧ p + q = w) ↔
      Even (w.re + w.imJ)
) := by
  apply Q25.finishGeom
  intro P
  have hw := Q25.polyBounded P
  have hm := Q25.approx P (Q25.tiles P)
  have hp := Q25MaxTrack4.assembly_from_tracks P.poly (Q25.M P) hw hm
    (Q25MaxTrack1.archMain_real_and_lower P.poly)
    (Q25MaxTrack2.minor_arc_integral_bound P.poly hw) (Q25.cq_eventually P P.ww)
  obtain ⟨T,hr,hpos⟩ := ((Q25.eventually_ready P).and hp).exists
  exact Q25.extract P hr hpos
