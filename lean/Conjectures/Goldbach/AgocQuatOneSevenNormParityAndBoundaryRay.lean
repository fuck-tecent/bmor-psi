import Mathlib

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.AgocQuatOneSevenNormParityAndBoundaryRay : (by
  classical
  exact
    let Q17 := QuaternionAlgebra ℤ (-1) 0 (-7)
    let nm17 : Q17 → ℤ := fun q => q.re ^ 2 + q.imI ^ 2 + 7 * q.imJ ^ 2 + 7 * q.imK ^ 2
    let isPosPrime17 : Q17 → Prop := fun q =>
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧ (nm17 q).natAbs.Prime
    (∀ p q : Q17, nm17 (p * q) = nm17 p * nm17 q) ∧
    (∀ q : Q17, isPosPrime17 q → Odd (q.re + q.imI + q.imJ + q.imK)) ∧
    (¬ ∃ p q : Q17, isPosPrime17 p ∧ isPosPrime17 q ∧ p + q = ⟨2, 2, 2, 6⟩)) := by
  intro Q17 nm17 isPosPrime17
  have parity : ∀ q : Q17, isPosPrime17 q → Odd (q.re + q.imI + q.imJ + q.imK) := by
    rintro q ⟨ha, hb, hc, hd, hp⟩
    have hlarge : 2 < nm17 q := by
      dsimp only [nm17]
      nlinarith [sq_nonneg (q.imJ - 1)]
    have ho : Odd (nm17 q) := Int.natAbs_odd.mp (hp.odd_of_ne_two (by omega))
    simpa +decide only [nm17, Int.odd_add, Int.even_mul, Int.even_pow, Int.odd_pow,
      and_true, or_false, false_or] using ho
  refine ⟨?_, parity, ?_⟩
  · intro p q
    dsimp only [nm17, Q17]
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    ring
  · rintro ⟨p, q, hp, hq, he⟩
    have op := Int.odd_iff.mp (parity p hp)
    have oq := Int.odd_iff.mp (parity q hq)
    obtain ⟨pa, pb, pc, pd, pp⟩ := hp
    obtain ⟨qa, qb, qc, qd, qp⟩ := hq
    have ea : p.re + q.re = 2 := congrArg QuaternionAlgebra.re he
    have eb : p.imI + q.imI = 2 := congrArg QuaternionAlgebra.imI he
    have ec : p.imJ + q.imJ = 2 := congrArg QuaternionAlgebra.imJ he
    have ed : p.imK + q.imK = 6 := congrArg QuaternionAlgebra.imK he
    have bad : ¬ Nat.Prime 121 := by decide
    rcases (show p.imK = 4 ∨ q.imK = 4 by omega) with h | h
    · have hn : nm17 p = 121 := by
        dsimp only [nm17]
        rw [show p.re = 1 by omega, show p.imI = 1 by omega, show p.imJ = 1 by omega, h]
        decide
      rw [hn] at pp
      exact bad pp
    · have hn : nm17 q = 121 := by
        dsimp only [nm17]
        rw [show q.re = 1 by omega, show q.imI = 1 by omega, show q.imJ = 1 by omega, h]
        decide
      rw [hn] at qp
      exact bad qp
