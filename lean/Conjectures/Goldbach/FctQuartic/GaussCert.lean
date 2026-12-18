import Mathlib
import Conjectures.Erdos.Oai14Beal.EdwardsPart01

namespace Quartic.Gauss
open OAI.NumberTheory.Beal.Pair
def safe (k d i j : ℕ) : Bool :=
  let a := (i:ℤ) - d
  let b := (j:ℤ) - d
  let z := a.natAbs^2 + b.natAbs^2
  z.ble 1 || decide (2^106 < z^k) ||
  let w : GaussianInt := ⟨a,b⟩
  let X := (w^k).re
  let Y := (w^k).im
  decide (X ≤ 1) || decide (Y ≤ 1) || X.natAbs.gcd Y.natAbs != 1 ||
  let t := bisect 2 Y.natAbs 55 0
  (t^2 < Y.natAbs && Y.natAbs < (t+1)^2)

def check (k d : ℕ) : Bool :=
  decide (2^106 < ((d+1)^2)^k) &&
    (List.range (2*d+1)).all (fun i => (List.range (2*d+1)).all (safe k d i))

end Quartic.Gauss

namespace Quartic.Gauss
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem gauss11 : check 11 28 = true := by decide
end Quartic.Gauss

namespace Quartic.Gauss

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss13 : check 13 16 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss17 : check 17 8 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss19 : check 19 6 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss23 : check 23 4 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss29 : check 29 3 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss31 : check 31 3 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss37 : check 37 2 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss41 : check 41 2 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss43 : check 43 2 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss47 : check 47 2 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss53 : check 53 2 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss59 : check 59 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss61 : check 61 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss67 : check 67 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss71 : check 71 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss73 : check 73 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss79 : check 79 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss83 : check 83 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss89 : check 89 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss97 : check 97 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss101 : check 101 1 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem gauss103 : check 103 1 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checked {k : ℕ} (hp : k.Prime) (hk : 11 ≤ k) (hk' : k ≤ 106) :
    ∃ d, check k d := by
  have exhaustive : ∀ i ∈ List.range 107, 11 ≤ i → i.Prime → i ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103] := by decide
  have e := exhaustive k (List.mem_range.mpr (by omega)) hk hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,gauss11⟩
  · exact ⟨_,gauss13⟩
  · exact ⟨_,gauss17⟩
  · exact ⟨_,gauss19⟩
  · exact ⟨_,gauss23⟩
  · exact ⟨_,gauss29⟩
  · exact ⟨_,gauss31⟩
  · exact ⟨_,gauss37⟩
  · exact ⟨_,gauss41⟩
  · exact ⟨_,gauss43⟩
  · exact ⟨_,gauss47⟩
  · exact ⟨_,gauss53⟩
  · exact ⟨_,gauss59⟩
  · exact ⟨_,gauss61⟩
  · exact ⟨_,gauss67⟩
  · exact ⟨_,gauss71⟩
  · exact ⟨_,gauss73⟩
  · exact ⟨_,gauss79⟩
  · exact ⟨_,gauss83⟩
  · exact ⟨_,gauss89⟩
  · exact ⟨_,gauss97⟩
  · exact ⟨_,gauss101⟩
  · exact ⟨_,gauss103⟩
end Quartic.Gauss
