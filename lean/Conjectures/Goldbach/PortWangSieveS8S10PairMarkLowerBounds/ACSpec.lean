import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Cell

/-! Extra AC cells in which the choice of the retained factors can change
after the ordinary two-bin packing. -/

namespace PM.Cell

structure Extra (c : Cell) : Prop where
  lo : 0.1953125 ≤ c.t
  slope : c.H ≤ 0.54926 + 0.3*c.s
  head : c.H + (c.T+0.000001) ≤ 0.8197
  split : c.H + 2*(c.T+0.000001) ≤ 0.9998 ∨
    (c.H + 3*(c.T+0.000001) ≤ 1.2406 ∧ c.H + 7*(c.T+0.000001) ≤ 1.9996+c.s)

end PM.Cell
