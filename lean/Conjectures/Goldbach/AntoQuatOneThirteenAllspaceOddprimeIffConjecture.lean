import Conjectures.Goldbach.AntoQuatOneThirteenAllspaceOddprimeIffConjecture.Q17Joint
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Cq
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Extract
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Arch
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Minor
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Major
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Approx
import Conjectures.Goldbach.AntoQuatOneThirteenAllspaceOddprimeIffConjecture.Lift


theorem Conjectures.Goldbach.AntoQuatOneThirteenAllspaceOddprimeIffConjecture : (by
  classical
  exact ∀ q : QuaternionAlgebra ℤ (-1) 0 (-13),
    (∃ p₁ p₂ : QuaternionAlgebra ℤ (-1) 0 (-13),
      let n₁ := p₁.re ^ 2 + p₁.imI ^ 2 + 13 * p₁.imJ ^ 2 + 13 * p₁.imK ^ 2
      let n₂ := p₂.re ^ 2 + p₂.imI ^ 2 + 13 * p₂.imJ ^ 2 + 13 * p₂.imK ^ 2
      3 ≤ n₁ ∧ n₁.natAbs.Prime ∧ 3 ≤ n₂ ∧ n₂.natAbs.Prime ∧ p₁ + p₂ = q) ↔
    Even (q.re + q.imI + q.imJ + q.imK)) := by
  classical
  have h : ∀ P : Q17.Params, Q17.Success P := by
    intro P
    have hw := Q17.polyBounded P
    have hm := Q17.approx P (Q17.tiles P)
    have hp := Q17MaxTrack4.assembly_from_tracks P.poly (Q17.M P) hw hm
      (Q17MaxTrack1.archMain_real_and_lower P.poly)
      (Q17MaxTrack2.minor_arc_integral_bound P.poly hw) (Q17.cq_eventually P P.ww)
    obtain ⟨T,hr,hpos⟩ := ((Q17.eventually_ready P).and hp).exists
    exact Q17.extract P hr hpos
  intro w
  constructor
  · rintro ⟨p,q,hp,hp',hq,hq',he⟩
    exact (Q113Lift.conclude h w).mp ⟨p,q,⟨hp,hp'⟩,⟨hq,hq'⟩,he⟩
  · intro hw
    obtain ⟨p,q,⟨hp,hp'⟩,⟨hq,hq'⟩,he⟩ := (Q113Lift.conclude h w).mpr hw
    exact ⟨p,q,hp,hp',hq,hq',he⟩

