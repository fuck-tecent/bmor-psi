import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms43P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P2

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P43.Half3B0
def cfg13 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,28257,20,1823920044613,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored13 := held (Split.run 42 237568 13 8 false load1 load2 cfg13)
def cfg12 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,265825,20,480502818094,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored12 := held (Split.run 42 237568 12 8 false load1 load2 cfg12)
def cfg11 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,64400,410736,20,124892482682,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored11 := held (Split.run 42 237568 11 8 false load1 load2 cfg11)
end Astra.P43.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain separate moment tapes for long products. -/

namespace Astra.P43.Half3B0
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
  | _ => nilKey
end Astra.P43.Half3B0
namespace Astra.P43
noncomputable def load3 : Nat → Nat → Nat
  | 0,_ => reload 42 237568 Half3B0.raw 0 20
  | 1,_ => Joining.fold 42 237568 (Half3B0.raw 0) (Half3B0.raw 1)
  | 2,_ => Joining.fold 42 237568 (Half3B0.raw 1) (Half3B0.raw 2)
  | 3,_ => reload 42 237568 Half3B0.raw 3 20
  | 4,_ => Joining.fold 42 237568 (Half3B0.raw 3) (Half3B0.raw 4)
  | 5,_ => reload 42 237568 Half3B0.raw 5 20
  | 6,_ => Joining.fold 42 237568 (Half3B0.raw 5) (Half3B0.raw 6)
  | 7,_ => Joining.fold 42 237568 (Half3B0.raw 6) (Half3B0.raw 7)
  | _,_ => 0
noncomputable def fee3 := amount Half3B0.raw
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P43.Half3B1
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Split.run 42 237568 7 8 true load1 load2 cfg7)
def cfg6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored6 := held (Split.run 42 237568 6 8 true load1 load2 cfg6)
def cfg5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored5 := held (Split.run 42 237568 5 8 true load1 load2 cfg5)
def cfg4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored4 := held (Split.run 42 237568 4 8 true load1 load2 cfg4)
def cfg3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored3 := held (Split.run 42 237568 3 8 true load1 load2 cfg3)
def cfg2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored2 := held (Split.run 42 237568 2 8 true load1 load2 cfg2)
def cfg1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored1 := held (Split.run 42 237568 1 8 true load1 load2 cfg1)
def cfg0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored0 := held (Split.run 42 237568 0 8 true load1 load2 cfg0)
end Astra.P43.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P43.Half3B1
def cfg10 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,301968,173168,20,3568262802,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored10 := held (Split.run 42 237568 10 8 true load1 load2 cfg10)
def cfg9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,517366069,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored9 := held (Collapse.priceWord 42 9 (Astra.Split.sideAmount true 8 initialValues) book2 + 1)
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,42521820,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Collapse.priceWord 42 8 (Astra.Split.sideAmount true 8 initialValues) book2 + 1)
end Astra.P43.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P43.Half3B1
def cfg13 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,28257,20,459828520166,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored13 := held (Split.run 42 237568 13 8 true load1 load2 cfg13)
def cfg12 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,265825,20,99354031834,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored12 := held (Split.run 42 237568 12 8 true load1 load2 cfg12)
def cfg11 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,64400,410736,20,19756761856,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored11 := held (Split.run 42 237568 11 8 true load1 load2 cfg11)
end Astra.P43.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain separate moment tapes for long products. -/

namespace Astra.P43.Half3B1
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
  | _ => nilKey
end Astra.P43.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store the common split point. -/

namespace Astra.P43
def boundary3 : Nat := 8
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store exact first two scalar moments of the reusable input limbs. -/

namespace Astra.P43
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C0 := held (Collapse.balance 42 237568 load3 fee3 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C1 := held (Collapse.balance 42 237568 load3 fee3 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C2 := held (Collapse.balance 42 237568 load3 fee3 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C3 := held (Collapse.balance 42 237568 load3 fee3 3)
noncomputable def book3 : Nat → Nat
  | 0 => bill3C0.val-1
  | 1 => bill3C1.val-1
  | 2 => bill3C2.val-1
  | 3 => bill3C3.val-1
  | _ => 0
end Astra.P43
end
