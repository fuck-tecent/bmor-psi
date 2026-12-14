import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q3ScalarFront

namespace AP3361.Q3Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u4v0 : {v : ℕ // v = Nat.mul (nextData row3 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u4v1 : {v : ℕ // v = Nat.mul (nextData row3 row1 1) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u4v2 : {v : ℕ // v = Nat.mul (nextData row3 row1 2) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u4v3 : {v : ℕ // v = Nat.mul (nextData row3 row1 3) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val4 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row3 row1 i) 1}
  | 0 => u4v0
  | 1 => u4v1
  | 2 => u4v2
  | 3 => u4v3
  | i => remember (nextData row3 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row4 : Row 3 4 8388608 7 :=
  cachedNext row3 row1 room val4 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u5v0 : {v : ℕ // v = Nat.mul (nextData row4 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u5v1 : {v : ℕ // v = Nat.mul (nextData row4 row1 1) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u5v2 : {v : ℕ // v = Nat.mul (nextData row4 row1 2) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val5 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row4 row1 i) 1}
  | 0 => u5v0
  | 1 => u5v1
  | 2 => u5v2
  | i => remember (nextData row4 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row5 : Row 3 5 8388608 7 :=
  cachedNext row4 row1 room val5 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u6v0 : {v : ℕ // v = Nat.mul (nextData row5 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u6v1 : {v : ℕ // v = Nat.mul (nextData row5 row1 1) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val6 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row5 row1 i) 1}
  | 0 => u6v0
  | 1 => u6v1
  | i => remember (nextData row5 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row6 : Row 3 6 8388608 7 :=
  cachedNext row5 row1 room val6 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u7v0 : {v : ℕ // v = Nat.mul (nextData row6 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val7 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row6 row1 i) 1}
  | 0 => u7v0
  | i => remember (nextData row6 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row7 : Row 3 7 8388608 7 :=
  cachedNext row6 row1 room val7 (by decide +kernel)

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 3 k := by
  interval_cases k
  · exact row1.small
  · exact row2.small
  · exact row3.small
  · exact row4.small
  · exact row5.small
  · exact row6.small
  · exact row7.small

end AP3361.Q3Scalar
