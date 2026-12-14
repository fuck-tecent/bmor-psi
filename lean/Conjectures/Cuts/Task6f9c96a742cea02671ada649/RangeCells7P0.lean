import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms7P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P7
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def allRoots : PLift (root0.val ≠ 0 ∧ root1.val ≠ 0 ∧ root2.val ≠ 0 ∧ root3.val ≠ 0 ∧ root4.val ≠ 0 ∧ root5.val ≠ 0 ∧ root6.val ≠ 0 ∧ root7.val ≠ 0 ∧ root8.val ≠ 0 ∧ root9.val ≠ 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price0 : PLift (heads 6 1806336 20 1806336 (load1 0 20)=initialValues 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price1 : PLift (heads 6 1806336 20 1806336 (load1 1 20)=initialValues 1) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price2 : PLift (heads 6 1806336 20 1806336 (load1 2 20)=initialValues 2) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price3 : PLift (heads 6 1806336 20 1806336 (load1 3 20)=initialValues 3) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price4 : PLift (heads 6 1806336 20 1806336 (load1 4 20)=initialValues 4) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price5 : PLift (heads 6 1806336 20 1806336 (load1 5 20)=initialValues 5) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price6 : PLift (heads 6 1806336 20 1806336 (load1 6 20)=initialValues 6) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price7 : PLift (heads 6 1806336 20 1806336 (load1 7 20)=initialValues 7) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price8 : PLift (heads 6 1806336 20 1806336 (load1 8 20)=initialValues 8) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price9 : PLift (heads 6 1806336 20 1806336 (load1 9 20)=initialValues 9) := ⟨by decide +kernel⟩
end Astra.P7

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P7
def route2R3 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,3612672,0,0,681120,174938,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R3 := held (operate true 6 1806336 20 3 load1 load1 route2R3)
def route2R2 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,3612672,0,0,94929,24822,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R2 := held (operate true 6 1806336 20 2 load1 load1 route2R2)
def route2R1 : Route := ⟨⟨2,6,0⟩,⟨3,6,0⟩,3612672,0,0,12870,3572,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R1 := held (operate true 6 1806336 20 1 load1 load1 route2R1)
def route2R0 : Route := ⟨⟨2,6,0⟩,⟨2,6,0⟩,3612672,0,0,1521,435,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R0 := held (operate true 6 1806336 20 0 load1 load1 route2R0)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P7
def route2R7 : Route := ⟨⟨8,2,0⟩,⟨10,2,0⟩,3612672,0,0,1238047016,307882280,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R7 := held (operate true 6 1806336 20 7 load1 load1 route2R7)
def route2R6 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,3612672,0,0,195720954,48928042,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R6 := held (operate true 6 1806336 20 6 load1 load1 route2R6)
def route2R5 : Route := ⟨⟨5,3,0⟩,⟨6,3,0⟩,3612672,0,0,30419692,7657210,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R5 := held (operate true 6 1806336 20 5 load1 load1 route2R5)
def route2R4 : Route := ⟨⟨4,3,0⟩,⟨5,3,0⟩,3612672,0,0,4626178,1175777,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R4 := held (operate true 6 1806336 20 4 load1 load1 route2R4)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P7
def route2R9 : Route := ⟨⟨12,6,3⟩,⟨0,1,0⟩,2413956,1198716,20,44300693324,11618627824,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R9 := held (operate true 6 1806336 20 9 load1 load1 route2R9)
def route2R8 : Route := ⟨⟨10,2,0⟩,⟨10,2,0⟩,3612672,0,0,7727964483,1913757075,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R8 := held (operate true 6 1806336 20 8 load1 load1 route2R8)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P7
def route2R11 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,1215722,20,1032909044192,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R11 := held (operate true 6 1806336 20 11 load1 load1 route2R11)
def route2R10 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,607620,2414438,20,209881296417,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R10 := held (operate true 6 1806336 20 10 load1 load1 route2R10)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P7
noncomputable def raw2 : Nat → SliceKey
  | 0 => ⟨route2R0,z2R0.val-1⟩
  | 1 => ⟨route2R1,z2R1.val-1⟩
  | 2 => ⟨route2R2,z2R2.val-1⟩
  | 3 => ⟨route2R3,z2R3.val-1⟩
  | 4 => ⟨route2R4,z2R4.val-1⟩
  | 5 => ⟨route2R5,z2R5.val-1⟩
  | 6 => ⟨route2R6,z2R6.val-1⟩
  | 7 => ⟨route2R7,z2R7.val-1⟩
  | 8 => ⟨route2R8,z2R8.val-1⟩
  | 9 => ⟨route2R9,z2R9.val-1⟩
  | 10 => ⟨route2R10,z2R10.val-1⟩
  | 11 => ⟨route2R11,z2R11.val-1⟩
  | _ => nilKey
noncomputable def load2 : Nat → Nat → Nat
  | 0,_ => reload 6 1806336 raw2 0 20
  | 1,_ => Joining.fold 6 1806336 (raw2 0) (raw2 1)
  | 2,_ => Joining.fold 6 1806336 (raw2 1) (raw2 2)
  | 3,_ => Joining.fold 6 1806336 (raw2 2) (raw2 3)
  | 4,_ => reload 6 1806336 raw2 4 20
  | 5,_ => Joining.fold 6 1806336 (raw2 4) (raw2 5)
  | 6,_ => Joining.fold 6 1806336 (raw2 5) (raw2 6)
  | 7,_ => reload 6 1806336 raw2 7 20
  | 8,_ => Joining.fold 6 1806336 (raw2 7) (raw2 8)
  | 9,_ => reload 6 1806336 raw2 9 20
  | _,_ => 0
noncomputable def fee2 := amount raw2
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store exact first two scalar moments of the reusable input limbs. -/

namespace Astra.P7
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C0 := held (Collapse.balance 6 1806336 load2 fee2 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C1 := held (Collapse.balance 6 1806336 load2 fee2 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C2 := held (Collapse.balance 6 1806336 load2 fee2 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C3 := held (Collapse.balance 6 1806336 load2 fee2 3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C4 := held (Collapse.balance 6 1806336 load2 fee2 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C5 := held (Collapse.balance 6 1806336 load2 fee2 5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C6 := held (Collapse.balance 6 1806336 load2 fee2 6)
noncomputable def book2 : Nat → Nat
  | 0 => bill2C0.val-1
  | 1 => bill2C1.val-1
  | 2 => bill2C2.val-1
  | 3 => bill2C3.val-1
  | 4 => bill2C4.val-1
  | 5 => bill2C5.val-1
  | 6 => bill2C6.val-1
  | _ => 0
end Astra.P7
end
