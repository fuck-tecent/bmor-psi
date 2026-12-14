import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms5P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms7P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells7P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells7P1

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P7.Half3B0
def cfg9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,884490,20,2485814872983,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored9 := held (Split.run 6 1806336 9 6 false load1 load2 cfg9)
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,276387,2414439,20,390559721843,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Split.run 6 1806336 8 6 false load1 load2 cfg8)
end Astra.P7.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain separate moment tapes for long products. -/

namespace Astra.P7.Half3B0
noncomputable def raw : Nat → SliceKey
  | 0 => ⟨route3R0,z3R0.val-1⟩
  | 1 => ⟨route3R1,z3R1.val-1⟩
  | 2 => ⟨route3R2,z3R2.val-1⟩
  | 3 => ⟨route3R3,z3R3.val-1⟩
  | 4 => ⟨route3R4,z3R4.val-1⟩
  | 5 => ⟨route3R5,z3R5.val-1⟩
  | 6 => ⟨cfg6,stored6.val-1⟩
  | 7 => ⟨cfg7,stored7.val-1⟩
  | 8 => ⟨cfg8,stored8.val-1⟩
  | 9 => ⟨cfg9,stored9.val-1⟩
  | _ => nilKey
end Astra.P7.Half3B0
namespace Astra.P7
noncomputable def load3 : Nat → Nat → Nat
  | 0,_ => reload 6 1806336 Half3B0.raw 0 20
  | 1,_ => Joining.fold 6 1806336 (Half3B0.raw 0) (Half3B0.raw 1)
  | 2,_ => reload 6 1806336 Half3B0.raw 2 20
  | 3,_ => reload 6 1806336 Half3B0.raw 3 20
  | 4,_ => reload 6 1806336 Half3B0.raw 4 20
  | 5,_ => Joining.fold 6 1806336 (Half3B0.raw 4) (Half3B0.raw 5)
  | _,_ => 0
noncomputable def fee3 := amount Half3B0.raw
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P7.Half3B1
def cfg5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored5 := held (Split.run 6 1806336 5 6 true load1 load2 cfg5)
def cfg4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored4 := held (Split.run 6 1806336 4 6 true load1 load2 cfg4)
def cfg3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored3 := held (Split.run 6 1806336 3 6 true load1 load2 cfg3)
def cfg2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored2 := held (Split.run 6 1806336 2 6 true load1 load2 cfg2)
def cfg1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored1 := held (Split.run 6 1806336 1 6 true load1 load2 cfg1)
def cfg0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored0 := held (Split.run 6 1806336 0 6 true load1 load2 cfg0)
end Astra.P7.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P7.Half3B1
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2082723,1529949,20,6273825936,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Split.run 6 1806336 7 6 true load1 load2 cfg7)
def cfg6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,384719220,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored6 := held (Collapse.priceWord 6 6 (Astra.Split.sideAmount true 6 initialValues) book2 + 1)
end Astra.P7.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P7.Half3B1
def cfg9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,884490,20,563285373962,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored9 := held (Split.run 6 1806336 9 6 true load1 load2 cfg9)
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,276387,2414439,20,65305967317,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Split.run 6 1806336 8 6 true load1 load2 cfg8)
end Astra.P7.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain separate moment tapes for long products. -/

namespace Astra.P7.Half3B1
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
end Astra.P7.Half3B1
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store the common split point. -/

namespace Astra.P7
def boundary3 : Nat := 6
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store exact first two scalar moments of the reusable input limbs. -/

namespace Astra.P7
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C0 := held (Collapse.balance 6 1806336 load3 fee3 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill3C1 := held (Collapse.balance 6 1806336 load3 fee3 1)
noncomputable def book3 : Nat → Nat
  | 0 => bill3C0.val-1
  | 1 => bill3C1.val-1
  | _ => 0
end Astra.P7
end
