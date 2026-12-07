import Mathlib

theorem Conjectures.Goldbach.QuaternionNormsqAdd : (by
    classical
    exact ∀ p q : Quaternion ℤ,
      (p + q).normSq = p.normSq + q.normSq +
        2 * (p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK)) := by
  intro p q
  simp [Quaternion.normSq]
  ring
