import Conjectures.Goldbach.Anon16Fermat7p11.Part5RankC
import Conjectures.Goldbach.Anon16Fermat7p11.Part7RankD0
import Conjectures.Goldbach.Anon16Fermat7p11.Part9RankD4
import Conjectures.Goldbach.Anon16Fermat7p11.Part11Assembly

theorem Conjectures.Goldbach.Anon16Fermat7p11 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^7 + y^7 ≠ z^11) := by
  exact F711.from_ranks F711.rankC F711.rankD0 F711.rankD4
