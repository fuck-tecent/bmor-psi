import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Strict
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongDefs
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank

/-! A cell has two tests. The lower test uses the left value of the
Chebyshev function and the right value of the main term. The upper
test uses the opposite endpoints. All quantities in the tests are
integers and both errors are paid for at the smaller square root. -/

noncomputable section
namespace QuadAP
open PrimePowerAP PrimePowerAP.Long

def Gate (q J : ℕ) (u : Bool) (t : ℤ) : Prop :=
  let R := Even4AP.rate q
  let x := Strict.node R J
  let f : ℤ := ↑(Center.F * Rank.denominator q)
  let h : ℤ := ↑Rank.numerator
  let C := Center.center (16 * R) 1000000000 x
  let E : ℤ := ↑((nonzeroDivs 1000000000 x).card * D q + K q + 13)
  let v : ℤ := ↑q.totient
  let scale : ℤ := 16 * 840 * f * (R : ℕ)
  if u then
    let l := Strict.node R (J - 1)
    v * (16 * f * t + 840 * h * C.hi + 16 * 840 * f * E * J) ≤
      scale * ((l : ℤ) + v * 4 * Nat.sqrt l)
  else
    let r := Strict.node R (J + 1)
    scale * ((r : ℤ) - v * 4 * Nat.sqrt x) ≤
      v * (16 * f * t + 840 * h * C.lo - 16 * 840 * f * E * J)

def CoversSide (q a J : ℕ) (u : Bool) : Prop :=
  ∃ t : ℤ, Gate q J u t ∧
    let s := Strict.side (Even4AP.rate q) q 1000000000 a J u
    if u then s ≤ t else t ≤ s

end QuadAP
