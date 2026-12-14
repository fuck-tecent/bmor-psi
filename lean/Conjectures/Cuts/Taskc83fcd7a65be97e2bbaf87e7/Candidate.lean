import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cubic
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Taylor
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.GridStable
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Gate
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Grid

/-! Conservative cubic thresholds. The same page is used for both tests. -/
namespace QuadAP.Candidate
open PrimePowerAP QuadAP.Cubic

def centerPoly (q J n d : ℕ) (u : Bool) : P :=
  let R := Even4AP.rate q
  let sc := Taylor.scale R
  let s := Regs.data q d
  let offset := Regs.Cd q J 0 d
  if u then
    let b := Taylor.upper R (Grid.expHi R (J-1)) 1
    (b.proj true n (16*(J:ℤ)-16*(R:ℕ)) 64).scale s.iu + const (sc*offset.hi)
  else
    let b := Taylor.lower R (Grid.expLo R (J-1)) 1
    (b.proj false n (16*(J:ℤ)-1-16*(R:ℕ)) 64).scale s.il + const (sc*offset.lo)

def polyAt (q J n d root : ℕ) (u : Bool) : P :=
  let R := Even4AP.rate q
  let sc := Taylor.scale R
  let v : ℤ := q.totient
  let f : ℤ := ↑(Center.F * Rank.denominator q)
  let h : ℤ := ↑Rank.numerator
  let E : ℤ := ↑((Regs.data q d).nz * D q + K q + 13)
  let shift := const (sc * v * 4 * root)
  let main := if u then Taylor.lower R (Grid.expLo R (J-1)) 0 + shift
    else Taylor.upper R (Grid.expHi R (J-1)) 2 - shift
  let cost := (linear J 4).scale (sc * v * 16 * 840 * f * E)
  let net := main.scale (16 * 840 * f * (R : ℕ)) - (centerPoly q J n d u).scale (v * 840 * h)
  (if u then net - cost else net + cost).round (!u) (sc * v * 16 * f)

def poly (q J n d : ℕ) (u : Bool) : P := polyAt q J n d (Grid.root q J) u

end QuadAP.Candidate
