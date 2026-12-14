import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Joint
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Geom
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Cq
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Extract
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Arch
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Minor
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Major
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Approx

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,1,7,7).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).
-- We average one logarithmic shift and retain both prime conditions.
-- The short interval estimate uses the project-supplied Main theorem.
-- The other prime is treated by the verified RoughFifthMass progression bound.

theorem Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture : (
by
  classical
  exact
    let Q17 := QuaternionAlgebra ℤ (-1) 0 (-7)
    let isOddPrime17 : (Q17 → Prop) := fun q =>
      2 < q.re ^ 2 + q.imI ^ 2 + 7 * q.imJ ^ 2 + 7 * q.imK ^ 2 ∧
      (q.re ^ 2 + q.imI ^ 2 + 7 * q.imJ ^ 2 + 7 * q.imK ^ 2).natAbs.Prime
    ∀ w : Q17,
      (∃ p q : Q17, isOddPrime17 p ∧ isOddPrime17 q ∧ p + q = w) ↔
      Even (w.re + w.imI + w.imJ + w.imK)
) := by
  apply Q17.conclude
  intro P
  have hw := Q17.polyBounded P
  have hm := Q17.approx P (Q17.tiles P)
  have hp := Q17MaxTrack4.assembly_from_tracks P.poly (Q17.M P) hw hm
    (Q17MaxTrack1.archMain_real_and_lower P.poly)
    (Q17MaxTrack2.minor_arc_integral_bound P.poly hw) (Q17.cq_eventually P P.ww)
  obtain ⟨T,hr,hpos⟩ := ((Q17.eventually_ready P).and hp).exists
  exact Q17.extract P hr hpos
