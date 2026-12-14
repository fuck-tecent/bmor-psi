import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters

/-!
For the wheel and logarithmic convolution in
`Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d`, the error coefficient is
a linear function of the number of nonzero Möbius terms.  The constant
term pays for a few rows with the smallest divisors.
-/

namespace QuadAP

def D (q : ℕ) : ℕ := if q = 24 ∨ q = 48 then 84 else 102

def K (q : ℕ) : ℕ := if q = 24 ∨ q = 48 then 500 else 2500

end QuadAP
