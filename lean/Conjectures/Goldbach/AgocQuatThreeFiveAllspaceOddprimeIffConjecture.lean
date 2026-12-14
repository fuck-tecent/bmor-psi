import Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture.Q35Joint
import Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture.Q35Geom
import Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture.Q35Cq
import Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture.Q35Extract
import Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture.Q35Arch
import Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture.Q35Minor
import Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture.Q35Major
import Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture.Q35Approx

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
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

theorem Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture : (
by
  classical
  exact
    let Q35 := QuaternionAlgebra ℤ (-3) 0 (-5)
    let isOddPrime35 : (Q35 → Prop) := fun q =>
      2 < q.re ^ 2 + 3 * q.imI ^ 2 + 5 * q.imJ ^ 2 + 15 * q.imK ^ 2 ∧
      (q.re ^ 2 + 3 * q.imI ^ 2 + 5 * q.imJ ^ 2 + 15 * q.imK ^ 2).natAbs.Prime
    ∀ w : Q35,
      (∃ p q : Q35, isOddPrime35 p ∧ isOddPrime35 q ∧ p + q = w) ↔
      Even (w.re + w.imI + w.imJ + w.imK)
) := by
  apply Q35.finishGeom
  intro P
  have hw := Q35.polyBounded P
  have hm := Q35.approx P (Q35.tiles P)
  have hp := Q35MaxTrack4.assembly_from_tracks P.poly (Q35.M P) hw hm
    (Q35MaxTrack1.archMain_real_and_lower P.poly)
    (Q35MaxTrack2.minor_arc_integral_bound P.poly hw) (Q35.cq_eventually P P.ww)
  obtain ⟨T,hr,hpos⟩ := ((Q35.eventually_ready P).and hp).exists
  exact Q35.extract P hr hpos
