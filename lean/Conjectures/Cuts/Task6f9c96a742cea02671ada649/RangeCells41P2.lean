import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms41P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P1

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P41.Half3B0
def cfg10 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,40924,20,3853237497104,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored10 := held (Split.run 40 249856 10 7 false load1 load2 cfg10)
def cfg9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,290780,20,691184881522,0,17⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored9 := held (Split.run 40 249856 9 7 false load1 load2 cfg9)
end Astra.P41.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain separate moment tapes for long products. -/

namespace Astra.P41.Half3B0
noncomputable def raw : Nat → SliceKey
  | 0 => ⟨route3R0,z3R0.val-1⟩
  | 1 => ⟨route3R1,z3R1.val-1⟩
  | 2 => ⟨route3R2,z3R2.val-1⟩
  | 3 => ⟨route3R3,z3R3.val-1⟩
  | 4 => ⟨route3R4,z3R4.val-1⟩
  | 5 => ⟨route3R5,z3R5.val-1⟩
  | 6 => ⟨route3R6,z3R6.val-1⟩
  | 7 => ⟨cfg7,stored7.val-1⟩
  | 8 => ⟨cfg8,stored8.val-1⟩
  | 9 => ⟨cfg9,stored9.val-1⟩
  | 10 => ⟨cfg10,stored10.val-1⟩
  | _ => nilKey
end Astra.P41.Half3B0
namespace Astra.P41
noncomputable def load3 : Nat → Nat → Nat
  | 0,_ => reload 40 249856 Half3B0.raw 0 20
  | 1,_ => Joining.fold 40 249856 (Half3B0.raw 0) (Half3B0.raw 1)
  | 2,_ => reload 40 249856 Half3B0.raw 2 20
  | 3,_ => Joining.fold 40 249856 (Half3B0.raw 2) (Half3B0.raw 3)
  | 4,_ => reload 40 249856 Half3B0.raw 4 20
  | 5,_ => Joining.fold 40 249856 (Half3B0.raw 4) (Half3B0.raw 5)
  | _,_ => 0
noncomputable def fee3 := amount Half3B0.raw
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P41.Half3B1
def cfg5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored5 := held (Split.run 40 249856 5 7 true load1 load2 cfg5)
def cfg4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored4 := held (Split.run 40 249856 4 7 true load1 load2 cfg4)
def cfg3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored3 := held (Split.run 40 249856 3 7 true load1 load2 cfg3)
def cfg2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored2 := held (Split.run 40 249856 2 7 true load1 load2 cfg2)
def cfg1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored1 := held (Split.run 40 249856 1 7 true load1 load2 cfg1)
def cfg0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored0 := held (Split.run 40 249856 0 7 true load1 load2 cfg0)
def cfg6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored6 := held (Collapse.priceWord 40 6 (Astra.Split.sideAmount true 7 initialValues) book2 + 1)
end Astra.P41.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P41.Half3B1
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,182938,316774,20,10172129099,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Split.run 40 249856 8 7 true load1 load2 cfg8)
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,432794,66918,20,693981105,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Split.run 40 249856 7 7 true load1 load2 cfg7)
end Astra.P41.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P41.Half3B1
def cfg10 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,40924,20,690126512776,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored10 := held (Split.run 40 249856 10 7 true load1 load2 cfg10)
def cfg9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,290780,20,94257169536,0,17⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored9 := held (Split.run 40 249856 9 7 true load1 load2 cfg9)
end Astra.P41.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain separate moment tapes for long products. -/

namespace Astra.P41.Half3B1
noncomputable def raw : Nat → SliceKey
  | 0 => ⟨cfg0,stored0.val-1⟩
  | 1 => ⟨cfg1,stored1.val-1⟩
  | 2 => ⟨cfg2,stored2.val-1⟩
  | 3 => ⟨cfg3,stored3.val-1⟩
  | 4 => ⟨cfg4,stored4.val-1⟩
  | 5 => ⟨cfg5,stored5.val-1⟩
  | 6 => ⟨cfg6,stored6.val-1⟩
  | 7 => ⟨cfg7,stored7.val-1⟩
  | 8 => ⟨cfg8,stored8.val-1⟩
  | 9 => ⟨cfg9,stored9.val-1⟩
  | 10 => ⟨cfg10,stored10.val-1⟩
  | _ => nilKey
end Astra.P41.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store the common split point. -/

namespace Astra.P41
def boundary3 : Nat := 7
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store exact first two scalar moments of the reusable input limbs. -/

namespace Astra.P41
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C0 := held (Collapse.balance 40 249856 load3 fee3 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C1 := held (Collapse.balance 40 249856 load3 fee3 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C2 := held (Collapse.balance 40 249856 load3 fee3 2)
noncomputable def book3 : Nat → Nat
  | 0 => bill3C0.val-1
  | 1 => bill3C1.val-1
  | 2 => bill3C2.val-1
  | _ => 0
end Astra.P41
end
