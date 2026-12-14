import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Common
import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row10.Anchors
namespace Rolled10Complete
open FiniteBitCertificate RolledCommonSieve Rolled10Anchors

def targets : ℕ := unionBy (fun s => survivors >>> s) offsets
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 8388608 2 targets = true := by decide +kernel

theorem offset_bounds (s : ℕ) (hs : s ∈ offsets) : 2 ≤ s ∧ s ≤ 10127 := by
  have hc : offsets.all (fun s => decide (2 ≤ s ∧ s ≤ 10127)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp hc) s hs)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem cover (n : ℕ) (hlo : 3999999999941155906 ≤ n) (hhi : n ≤ 3999999999949544512) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨half, hh⟩ := he
  let k := half - 1999999999970577953
  have hn : n = 3999999999941155906 + 2*k := by dsimp [k]; omega
  have hk : 2*k < 8388608 := by omega
  have hb := multiples_in_mask targets_checked k hk
  obtain ⟨s, hs, hq⟩ := (unionBy_bit _ offsets (2*k)).mp hb
  rw [Nat.testBit_shiftRight] at hq
  have hbounds := offset_bounds s hs
  refine ⟨3999999999941155906-s,s+2*k,anchors_prime s hs,survivors_prime (by omega) ?_ hq,by omega⟩
  change _ < 8488607
  omega
end Rolled10Complete
