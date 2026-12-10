import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.ModelCountAux1

/-
Candidate port from goldbach-frontier b9a1090c996159da138958e0939535a836e49d63.
Original authors and contributors; Apache-2.0. Exact inputs and source removals are bound in the adjacent manifest.
Isolated static candidate: no compilation or formal verification has been run.
-/


/-!
# Goldbach.ModelCount, part 2: the singular series

The quadratic form `sing Q0 a` of part 1 is evaluated with the weight identity (K1),
`∑_{d ≤ Q0, q ∣ d} w_d / d = μ(q)/φ(q)` for `q ≤ Q0`, and with Ramanujan sums:
`sing Q0 a = ∑_{q ≤ Q0} (μ(q)/φ(q))² c_q(a)`.  For `a = 0` this is `selbergG Q0`.
-/

namespace Goldbach.ModelCount

open Finset

/-! ## Möbius sums -/

end Goldbach.ModelCount
