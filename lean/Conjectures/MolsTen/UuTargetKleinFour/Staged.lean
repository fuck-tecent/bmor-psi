import Conjectures.MolsTen.UuTargetKleinFour.OptGate

namespace KTen.Fast
open Gate

def staged := fast

theorem staged_good (xs ys zs : List Nat) (i j k x y z : Nat)
    (hx : ∀ t ∈ xs, t < 2^144) (hy : ∀ t ∈ ys, t < 2^144) (hz : ∀ t ∈ zs, t < 2^144)
    (hxi : xs[i]? = some x) (hyj : ys[j]? = some y) (hzk : zs[k]? = some z)
    (h : ∀ r : Nat, r<4 → ∃ a b c : Nat, a<6 ∧ b<6 ∧ c<6 ∧
      x.testBit (36*r+6*a+b) = true ∧ y.testBit (36*r+6*b+c) = true ∧
      z.testBit (36*r+6*a+c) = true)
    {g : F} (ok : staged xs ys zs g = true) : g (i,j,k) = true := by
  change fast xs ys zs g = true at ok
  rw [fast_eq] at ok
  exact List.all_eq_true.mp ok _ (screen_mem xs ys zs i j k x y z hx hy hz hxi hyj hzk h)

end KTen.Fast
