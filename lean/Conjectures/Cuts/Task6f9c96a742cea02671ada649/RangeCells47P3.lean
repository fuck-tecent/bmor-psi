import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells13P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms47P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P2

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P47.Half3B0
def cfg14 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,77409,20,1055305516092,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored14 := held (Split.run 46 217088 14 8 false load1 load2 cfg14)
def cfg13 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,294497,20,311261086158,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored13 := held (Split.run 46 217088 13 8 false load1 load2 cfg13)
def cfg12 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,72592,361584,20,91028367098,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored12 := held (Split.run 46 217088 12 8 false load1 load2 cfg12)
def cfg11 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,289680,144496,20,26375399699,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored11 := held (Split.run 46 217088 11 8 false load1 load2 cfg11)
end Astra.P47.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain separate moment tapes for long products. -/

namespace Astra.P47.Half3B0
noncomputable def raw : Nat → SliceKey
  | 0 => ⟨route3R0,z3R0.val-1⟩
  | 1 => ⟨route3R1,z3R1.val-1⟩
  | 2 => ⟨route3R2,z3R2.val-1⟩
  | 3 => ⟨route3R3,z3R3.val-1⟩
  | 4 => ⟨route3R4,z3R4.val-1⟩
  | 5 => ⟨route3R5,z3R5.val-1⟩
  | 6 => ⟨route3R6,z3R6.val-1⟩
  | 7 => ⟨route3R7,z3R7.val-1⟩
  | 8 => ⟨cfg8,stored8.val-1⟩
  | 9 => ⟨cfg9,stored9.val-1⟩
  | 10 => ⟨cfg10,stored10.val-1⟩
  | 11 => ⟨cfg11,stored11.val-1⟩
  | 12 => ⟨cfg12,stored12.val-1⟩
  | 13 => ⟨cfg13,stored13.val-1⟩
  | 14 => ⟨cfg14,stored14.val-1⟩
  | _ => nilKey
end Astra.P47.Half3B0
namespace Astra.P47
noncomputable def load3 : Nat → Nat → Nat
  | 0,_ => reload 46 217088 Half3B0.raw 0 20
  | 1,_ => Joining.fold 46 217088 (Half3B0.raw 0) (Half3B0.raw 1)
  | 2,_ => Joining.fold 46 217088 (Half3B0.raw 1) (Half3B0.raw 2)
  | 3,_ => reload 46 217088 Half3B0.raw 3 20
  | 4,_ => reload 46 217088 Half3B0.raw 4 20
  | 5,_ => Joining.fold 46 217088 (Half3B0.raw 4) (Half3B0.raw 5)
  | 6,_ => reload 46 217088 Half3B0.raw 6 20
  | 7,_ => Joining.fold 46 217088 (Half3B0.raw 6) (Half3B0.raw 7)
  | _,_ => 0
noncomputable def fee3 := amount Half3B0.raw
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P47.Half3B1
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Split.run 46 217088 7 8 true load1 load2 cfg7)
def cfg6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored6 := held (Split.run 46 217088 6 8 true load1 load2 cfg6)
def cfg5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored5 := held (Split.run 46 217088 5 8 true load1 load2 cfg5)
def cfg4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored4 := held (Split.run 46 217088 4 8 true load1 load2 cfg4)
def cfg3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored3 := held (Split.run 46 217088 3 8 true load1 load2 cfg3)
def cfg2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored2 := held (Split.run 46 217088 2 8 true load1 load2 cfg2)
def cfg1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored1 := held (Split.run 46 217088 1 8 true load1 load2 cfg1)
def cfg0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored0 := held (Split.run 46 217088 0 8 true load1 load2 cfg0)
end Astra.P47.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P47.Half3B1
def cfg10 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,850040296,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored10 := held (Collapse.priceWord 46 10 (Astra.Split.sideAmount true 8 initialValues) book2 + 1)
def cfg9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,136231368,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored9 := held (Collapse.priceWord 46 9 (Astra.Split.sideAmount true 8 initialValues) book2 + 1)
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,12531840,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Collapse.priceWord 46 8 (Astra.Split.sideAmount true 8 initialValues) book2 + 1)
end Astra.P47.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P47.Half3B1
def cfg14 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,77409,20,327321653835,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored14 := held (Split.run 46 217088 14 8 true load1 load2 cfg14)
def cfg13 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,294497,20,80837584160,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored13 := held (Split.run 46 217088 13 8 true load1 load2 cfg13)
def cfg12 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,72592,361584,20,19051834099,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored12 := held (Split.run 46 217088 12 8 true load1 load2 cfg12)
def cfg11 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,289680,144496,20,4238735765,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored11 := held (Split.run 46 217088 11 8 true load1 load2 cfg11)
end Astra.P47.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain separate moment tapes for long products. -/

namespace Astra.P47.Half3B1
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
  | 11 => ⟨cfg11,stored11.val-1⟩
  | 12 => ⟨cfg12,stored12.val-1⟩
  | 13 => ⟨cfg13,stored13.val-1⟩
  | 14 => ⟨cfg14,stored14.val-1⟩
  | _ => nilKey
end Astra.P47.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store the common split point. -/

namespace Astra.P47
def boundary3 : Nat := 8
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store exact first two scalar moments of the reusable input limbs. -/

namespace Astra.P47
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C0 := held (Collapse.balance 46 217088 load3 fee3 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C1 := held (Collapse.balance 46 217088 load3 fee3 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C2 := held (Collapse.balance 46 217088 load3 fee3 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C3 := held (Collapse.balance 46 217088 load3 fee3 3)
noncomputable def book3 : Nat → Nat
  | 0 => bill3C0.val-1
  | 1 => bill3C1.val-1
  | 2 => bill3C2.val-1
  | 3 => bill3C3.val-1
  | _ => 0
end Astra.P47
end
