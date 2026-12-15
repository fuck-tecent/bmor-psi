import Conjectures.Goldbach.Anon16Fermat7p5.Part3Extraction
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3
import Conjectures.Goldbach.Anon16Fermat7p5.Part7D4
import Conjectures.Goldbach.Anon16Fermat7p5.Part8Coleman
import Conjectures.Goldbach.Anon16Fermat7p5.Part10Jets
import Conjectures.Goldbach.Anon16Fermat7p5.Part11Reduction

open Fermat75

theorem Conjectures.Goldbach.Anon16Fermat7p5 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^7 + y^7 ≠ z^5) := by
  refine Fermat75.reduce extraction coverage ?_ boundD4 ?_
  · intro X Y on hd
    exact disc_exclude on hd (relationOfTwo (Or.inl rfl) boundC3 _ _)
  · intro X Y on hj
    exact d4_exclude on hj (relationOfTwo (Or.inr (Or.inr rfl)) boundD4 _ _)
