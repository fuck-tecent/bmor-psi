import Conjectures.Goldbach.FctQuartic.SieveCert11
import Conjectures.Goldbach.FctQuartic.SieveCert13
import Conjectures.Goldbach.FctQuartic.SieveCert17
import Conjectures.Goldbach.FctQuartic.SieveCert29
import Conjectures.Goldbach.FctQuartic.SieveCert53
import Conjectures.Goldbach.FctQuartic.SieveCert97
import Conjectures.Goldbach.FctQuartic.Sound

namespace Quartic.Check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem certified {k : ℕ} (h : k.Prime) (lo : 11 ≤ k) (hi : k ≤ 127) :
    ∃ w v l, suite k w v l := by
  have exhaustive : ∀ i ∈ List.range 128, 11 ≤ i → i.Prime → i ∈ [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127] := by decide
  have e := exhaustive k (List.mem_range.mpr (by omega)) lo h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,_,cert11⟩
  · exact ⟨_,_,_,cert13⟩
  · exact ⟨_,_,_,cert17⟩
  · exact ⟨_,_,_,cert19⟩
  · exact ⟨_,_,_,cert23⟩
  · exact ⟨_,_,_,cert29⟩
  · exact ⟨_,_,_,cert31⟩
  · exact ⟨_,_,_,cert37⟩
  · exact ⟨_,_,_,cert41⟩
  · exact ⟨_,_,_,cert43⟩
  · exact ⟨_,_,_,cert47⟩
  · exact ⟨_,_,_,cert53⟩
  · exact ⟨_,_,_,cert59⟩
  · exact ⟨_,_,_,cert61⟩
  · exact ⟨_,_,_,cert67⟩
  · exact ⟨_,_,_,cert71⟩
  · exact ⟨_,_,_,cert73⟩
  · exact ⟨_,_,_,cert79⟩
  · exact ⟨_,_,_,cert83⟩
  · exact ⟨_,_,_,cert89⟩
  · exact ⟨_,_,_,cert97⟩
  · exact ⟨_,_,_,cert101⟩
  · exact ⟨_,_,_,cert103⟩
  · exact ⟨_,_,_,cert107⟩
  · exact ⟨_,_,_,cert109⟩
  · exact ⟨_,_,_,cert113⟩
  · exact ⟨_,_,_,cert127⟩

end Quartic.Check
