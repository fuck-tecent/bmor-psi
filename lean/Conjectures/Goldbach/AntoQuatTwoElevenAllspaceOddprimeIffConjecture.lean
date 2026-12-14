import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Joint
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Geom
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Cq
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Extract
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Arch
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Minor
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Major
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Approx

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,11,22).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).
-- Extended from the (1,1,7,7) scheme. Here all three quadratic coefficients may differ.
-- The CRT base is chosen in the real and J coordinates. No pending proof is imported.
-- We average one logarithmic shift and retain both prime conditions.
-- The short interval estimate uses New.zeros_on_line New.grh.
-- The other prime is treated by the verified RoughFifthMass progression bound.

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, AgocQuatTwoFiveAllspaceOddprimeIffConjecture.
-- The local argument combines the differences 6 and 20 to rule out every odd characteristic.

theorem Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture : (by
  classical
  exact ∀ q : QuaternionAlgebra ℤ (-2) 0 (-11),
    (∃ p₁ p₂ : QuaternionAlgebra ℤ (-2) 0 (-11),
      let n₁ := p₁.re ^ 2 + 2 * p₁.imI ^ 2 + 11 * p₁.imJ ^ 2 + 22 * p₁.imK ^ 2
      let n₂ := p₂.re ^ 2 + 2 * p₂.imI ^ 2 + 11 * p₂.imJ ^ 2 + 22 * p₂.imK ^ 2
      3 ≤ n₁ ∧ n₁.natAbs.Prime ∧ 3 ≤ n₂ ∧ n₂.natAbs.Prime ∧ p₁ + p₂ = q) ↔
    Even (q.re + q.imJ)) := by
  have h := Q25.finishGeom (by
    intro P
    have hw := Q25.polyBounded P
    have hm := Q25.approx P (Q25.tiles P)
    have hp := Q25MaxTrack4.assembly_from_tracks P.poly (Q25.M P) hw hm
      (Q25MaxTrack1.archMain_real_and_lower P.poly)
      (Q25MaxTrack2.minor_arc_integral_bound P.poly hw) (Q25.cq_eventually P P.ww)
    obtain ⟨T,hr,hpos⟩ := ((Q25.eventually_ready P).and hp).exists
    exact Q25.extract P hr hpos)
  intro w
  dsimp only at h
  specialize h w
  constructor
  · rintro ⟨p,q,hp,hp',hq,hq',e⟩
    exact h.mp ⟨p,q,⟨by omega,hp'⟩,⟨by omega,hq'⟩,e⟩
  · intro he
    obtain ⟨p,q,⟨hp,hp'⟩,⟨hq,hq'⟩,e⟩ := h.mpr he
    exact ⟨p,q,by omega,hp',by omega,hq',e⟩
