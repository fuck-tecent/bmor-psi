import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells11P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms23P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells23P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P23.Half3B0
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,470502,447002,20,83632553655,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Split.run 22 458752 7 7 false load1 load2 cfg7)
end Astra.P23.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P23.Half3B0
def cfg9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,156611,20,3708934884162,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored9 := held (Split.run 22 458752 9 7 false load1 load2 cfg9)
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,11750,603613,20,564211270235,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Split.run 22 458752 8 7 false load1 load2 cfg8)
end Astra.P23.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P23
def route3R5 : Route := ⟨⟨9,2,0⟩,⟨0,1,0⟩,917504,0,0,1598326897,369531759,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R5 := held (operate false 22 458752 20 5 load1 load2 route3R5)
def route3R4 : Route := ⟨⟨8,2,0⟩,⟨9,2,0⟩,917504,0,0,205522870,47306456,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R4 := held (operate false 22 458752 20 4 load1 load2 route3R4)
def route3R3 : Route := ⟨⟨7,2,0⟩,⟨8,2,0⟩,917504,0,0,24958167,5704168,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R3 := held (operate false 22 458752 20 3 load1 load2 route3R3)
def route3R2 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,917504,0,0,2798432,636018,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R2 := held (operate false 22 458752 20 2 load1 load2 route3R2)
def route3R1 : Route := ⟨⟨3,6,0⟩,⟨4,5,0⟩,917504,0,0,278340,61255,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R1 := held (operate false 22 458752 20 1 load1 load2 route3R1)
def route3R0 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,917504,0,0,18400,3317,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R0 := held (operate false 22 458752 20 0 load1 load2 route3R0)
def route3R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,11938403232,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R6 := held (Collapse.priceWord 22 6 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain separate moment tapes for long products. -/

namespace Astra.P23.Half3B0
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
  | _ => nilKey
end Astra.P23.Half3B0
namespace Astra.P23
noncomputable def load3 : Nat → Nat → Nat
  | 0,_ => reload 22 458752 Half3B0.raw 0 20
  | 1,_ => Joining.fold 22 458752 (Half3B0.raw 0) (Half3B0.raw 1)
  | 2,_ => reload 22 458752 Half3B0.raw 2 20
  | 3,_ => reload 22 458752 Half3B0.raw 3 20
  | 4,_ => Joining.fold 22 458752 (Half3B0.raw 3) (Half3B0.raw 4)
  | 5,_ => Joining.fold 22 458752 (Half3B0.raw 4) (Half3B0.raw 5)
  | _,_ => 0
noncomputable def fee3 := amount Half3B0.raw
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P23.Half3B1
def cfg5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored5 := held (Split.run 22 458752 5 7 true load1 load2 cfg5)
def cfg4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored4 := held (Split.run 22 458752 4 7 true load1 load2 cfg4)
def cfg3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored3 := held (Split.run 22 458752 3 7 true load1 load2 cfg3)
def cfg2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored2 := held (Split.run 22 458752 2 7 true load1 load2 cfg2)
def cfg1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored1 := held (Split.run 22 458752 1 7 true load1 load2 cfg1)
def cfg0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored0 := held (Split.run 22 458752 0 7 true load1 load2 cfg0)
def cfg6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored6 := held (Collapse.priceWord 22 6 (Astra.Split.sideAmount true 7 initialValues) book2 + 1)
end Astra.P23.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P23.Half3B1
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,470502,447002,20,2851678920,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Split.run 22 458752 7 7 true load1 load2 cfg7)
end Astra.P23.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P23.Half3B1
def cfg9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,156611,20,458364304750,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored9 := held (Split.run 22 458752 9 7 true load1 load2 cfg9)
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,11750,603613,20,47357013544,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Split.run 22 458752 8 7 true load1 load2 cfg8)
end Astra.P23.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain separate moment tapes for long products. -/

namespace Astra.P23.Half3B1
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
  | _ => nilKey
end Astra.P23.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store the common split point. -/

namespace Astra.P23
def boundary3 : Nat := 7
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store exact first two scalar moments of the reusable input limbs. -/

namespace Astra.P23
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C0 := held (Collapse.balance 22 458752 load3 fee3 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C1 := held (Collapse.balance 22 458752 load3 fee3 1)
noncomputable def book3 : Nat → Nat
  | 0 => bill3C0.val-1
  | 1 => bill3C1.val-1
  | _ => 0
end Astra.P23
end
