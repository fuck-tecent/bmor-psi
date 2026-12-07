import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Goldbach.QuaternionNormsqParity : (by
    classical
    exact ∀ p q : Quaternion ℤ, Odd p.normSq → Odd q.normSq → Even (p + q).normSq) := by
  intro p q hp hq
  rw [Quaternion.normSq_add]
  exact (hp.add_odd hq).add (even_two_mul _)
