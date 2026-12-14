import Conjectures.Goldbach.AntoQuatThreeElevenAllspaceOddprimeIffConjecture.Joint
import Conjectures.Goldbach.AntoQuatThreeElevenAllspaceOddprimeIffConjecture.Geometry
import Conjectures.Goldbach.AntoQuatThreeElevenAllspaceOddprimeIffConjecture.Minor
import Conjectures.Goldbach.AntoQuatThreeElevenAllspaceOddprimeIffConjecture.Major

-- Apache-2.0. Adapted from ji-jia and the Goldbach community,
-- AgocQuatThreeFiveAllspaceOddprimeIffConjecture, revision 399aceb52.
-- The quadratic sums build on bowenzhu433-tech, revision 712a92994,
-- and the Selberg estimates on SingleNGeneral2sEnergyGrh and alexivy.
-- The real and J offsets here use the coefficient 11. The local argument
-- combines differences 6 and 20 to rule out every odd characteristic.
-- The analytic proof uses the zeros-on-line theorem from New.Main.



theorem Conjectures.Goldbach.AntoQuatThreeElevenAllspaceOddprimeIffConjecture : (by
  classical
  exact ∀ q : QuaternionAlgebra ℤ (-3) 0 (-11),
    (∃ p₁ p₂ : QuaternionAlgebra ℤ (-3) 0 (-11),
      let n₁ := p₁.re ^ 2 + 3 * p₁.imI ^ 2 + 11 * p₁.imJ ^ 2 + 33 * p₁.imK ^ 2
      let n₂ := p₂.re ^ 2 + 3 * p₂.imI ^ 2 + 11 * p₂.imJ ^ 2 + 33 * p₂.imK ^ 2
      3 ≤ n₁ ∧ n₁.natAbs.Prime ∧ 3 ≤ n₂ ∧ n₂.natAbs.Prime ∧ p₁ + p₂ = q) ↔
    Even (q.re + q.imI + q.imJ + q.imK)) := by
  have h : ∀ P : Q311.Params, Q311.Success P := by
    intro P
    have hw := Q311.polyBounded P
    have hm := Q311.approx P (Q311.tiles P)
    have hp := Q311MaxTrack4.assembly_from_tracks P.poly (Q311.M P) hw hm
      (Q311MaxTrack1.archMain_real_and_lower P.poly)
      (Q311MaxTrack2.minor_arc_integral_bound P.poly hw) (Q311.cq_eventually P P.ww)
    obtain ⟨T,hr,hpos⟩ := ((Q311.eventually_ready P).and hp).exists
    exact Q311.extract P hr hpos
  intro q
  refine Iff.trans ?_ (Q311.finishGeom h q)
  constructor
  · rintro ⟨a,b,ha,ha',hb,hb',e⟩
    exact ⟨a,b,⟨by omega,ha'⟩,⟨by omega,hb'⟩,e⟩
  · rintro ⟨a,b,⟨ha,ha'⟩,⟨hb,hb'⟩,e⟩
    exact ⟨a,b,by omega,ha',by omega,hb',e⟩
