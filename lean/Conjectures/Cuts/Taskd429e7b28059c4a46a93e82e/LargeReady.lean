import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked53
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked59
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked61
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked67
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked71
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked73
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked79
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked83
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked89
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked97
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked101
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Checked103
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LargeBound

/-! Finite certificates for primes above 51, followed by the analytic tail.
The checked mesh adapts the cyclic convolution and node methods of wanyank,
Task6e0f1bf5168b5b9e6f14218d (Apache-2.0). The analytic tail uses the
explicit formula of Taskdb224990207d55f40b279c8c. -/

namespace PrimeAP

theorem largeReady (q : ℕ) (hq : 51 < q) (hle : q ≤ 105) (hp : q.Prime) : ready q := by
  have cover : ∀ k : Fin 106, 51 < k.val → k.val.Prime →
      k.val ∈ [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103] := by decide +kernel
  have h := cover ⟨q, by omega⟩ hq hp
  change q ∈ [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7921000000000, by decide, by decide, low53⟩
  · exact ⟨7911000000000, by decide, by decide, low59⟩
  · exact ⟨7908000000000, by decide, by decide, low61⟩
  · exact ⟨7897000000000, by decide, by decide, low67⟩
  · exact ⟨7889000000000, by decide, by decide, low71⟩
  · exact ⟨7885000000000, by decide, by decide, low73⟩
  · exact ⟨7873000000000, by decide, by decide, low79⟩
  · exact ⟨9276000000000, by decide, by decide, low83⟩
  · exact ⟨7852000000000, by decide, by decide, low89⟩
  · exact ⟨7840000000000, by decide, by decide, low97⟩
  · exact ⟨7840000000000, by decide, by decide, low101⟩
  · exact ⟨7840000000000, by decide, by decide, low103⟩

end PrimeAP
