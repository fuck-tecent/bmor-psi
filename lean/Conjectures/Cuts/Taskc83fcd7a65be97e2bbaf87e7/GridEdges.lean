import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Strict
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerEdges
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters

/-! Scalar access to strict exponential nodes and fixed point enclosures.
The seed tables, micro tables and edge estimates come from
Task526c9b49614d44d25300ea64.Edges by yxydw98 (77918ecd6, Apache-2.0).
The four rates are from Taskdb224990207d55f40b279c8c.Parameters
by 1t1b5i7 (97e63d23f, Apache-2.0). -/

noncomputable section
namespace QuadAP.Grid

open Ap2PowWords Ap2PowEdges Ap2PowTiles

def tick (R : ℕ+) (J : ℕ) : ℕ := (4194304 / (R : ℕ)) * J

theorem rate_dvd {q : ℕ} (hm : Even4AP.Good q) : (Even4AP.rate q : ℕ) ∣ 4194304 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem twice_rate_dvd {q : ℕ} (hm : Even4AP.Good q) :
    ((2 * Even4AP.rate q : ℕ+) : ℕ) ∣ 4194304 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem tick_div {R : ℕ+} (hd : (R : ℕ) ∣ 4194304) (J : ℕ) :
    (tick R J : ℝ) / 4194304 = (J : ℝ) / (R : ℕ) := by
  apply (div_eq_div_iff (by norm_num : (4194304:ℝ) ≠ 0) (by positivity)).mpr
  have h : tick R J * (R : ℕ) = J * 4194304 := by
    unfold tick
    rw [Nat.mul_comm _ J,Nat.mul_assoc,Nat.div_mul_cancel hd]
  exact_mod_cast h

private def lane288 (i x : ℕ) : ℕ := (x >>> (288 * i)) % (1 <<< 288)

private theorem lane_shift (w i x : ℕ) : (x >>> (w * i)) % (1 <<< w) = lane w i x := by
  rw [lane, Nat.one_shiftLeft]

private theorem lane288_eq (i x : ℕ) : lane288 i x = lane 288 i x := lane_shift 288 i x

private theorem micro_lt_limit : (2 : ℕ) ^ 113 < 2 ^ 288 := by decide +kernel

private theorem lower_at {i : ℕ} (hi : i < tileSize) : lane288 i lower = (atIndex i).1 := by
  rw [lane288_eq,lower_spec]
  exact lane_word 288 tileSize _ (fun k hk =>
    ((ordered (atIndex_covers k)).trans (micro_upper hk)).trans_lt micro_lt_limit) hi

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem upper_table :
    upper = word (2 ^ 288) tileSize (fun i => (atIndex i).2) := by decide +kernel

private theorem upper_at {i : ℕ} (hi : i < tileSize) : lane288 i upper = (atIndex i).2 := by
  rw [lane288_eq,upper_table]
  exact lane_word 288 tileSize _ (fun k hk => (micro_upper hk).trans_lt micro_lt_limit) hi

private def approx (j : ℕ) : ℕ × ℕ :=
  Ap2PowEdges.mul (seedAt (j / 512)) (lane288 (j % 512) lower, lane288 (j % 512) upper)

private theorem approx_covers (j : ℕ) : Covers j (approx j) := by
  have hi := Nat.mod_lt j (by decide : 0 < tileSize)
  change Covers j (Ap2PowEdges.mul (seedAt (j / tileSize))
    (lane288 (j % tileSize) lower,lane288 (j % tileSize) upper))
  rw [lower_at hi, upper_at hi]
  have h := mul_covers (Ap2PowSeeds.seed_covers (j / tileSize)) (atIndex_covers (j % tileSize))
  rw [show 512 * (j / tileSize) + j % tileSize = j from Nat.div_add_mod _ _] at h
  exact h

def expLo (R : ℕ+) (J : ℕ) : ℕ := (approx (tick R J)).1 >>> 80

def expHi (R : ℕ+) (J : ℕ) : ℕ := ((approx (tick R J)).2 + (2^80-1)) >>> 80

theorem exp_bounds {R : ℕ+} (hd : (R : ℕ) ∣ 4194304) (J : ℕ) :
    (expLo R J : ℝ) ≤ 2^32 * Real.exp ((J : ℝ)/(R : ℕ)) ∧
    2^32 * Real.exp ((J : ℝ)/(R : ℕ)) ≤ expHi R J := by
  let p := approx (tick R J)
  have h : Covers (tick R J) p := approx_covers _
  unfold Covers at h
  rw [tick_div hd] at h
  have hl : expLo R J * 2^80 ≤ p.1 := by
    rw [expLo,Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ _
  have hu : p.2 ≤ expHi R J * 2^80 := by
    rw [expHi,Nat.shiftRight_eq_div_pow]
    exact QuadAP.mul_le_div_ceil _ _ (by positivity)
  have hl' : (expLo R J : ℝ) * 2^80 ≤ (p.1 : ℝ) := by exact_mod_cast hl
  have hu' : (p.2 : ℝ) ≤ (expHi R J : ℝ) * 2^80 := by exact_mod_cast hu
  constructor
  · apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ)<2^80)).mp
    exact (hl'.trans h.1).trans_eq (by norm_num [scale]; ring)
  · apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ)<2^80)).mp
    exact le_trans (le_of_eq (by norm_num [scale]; ring)) (h.2.trans hu')

def x (R : ℕ+) (J : ℕ) : ℕ :=
  let j := tick R J
  ceilProd (seedAt (j / 512)).1 (lane288 (j % 512) lower) - 1

private theorem edge_ceil {j : ℕ} (hl : 207488 ≤ j / 512) (hu : j / 512 < 247755) :
    edge j = ⌈Real.exp ((j : ℝ) / 4194304)⌉₊ := by
  have h (n : ℕ) (hn : 0<n) : edge j ≤ n ↔ ⌈Real.exp ((j : ℝ) / 4194304)⌉₊ ≤ n := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hnn : 0 ≤ (4194304:ℝ) * Real.log (n:ℝ) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
    rw [QuadAP.walk_edge_le_index hl hu hn, Nat.ceil_le]
    unfold logBinMax logBin
    push_cast
    rw [Nat.le_floor_iff hnn, mul_comm (4194304:ℝ), ← div_le_iff₀ (by norm_num : (0:ℝ)<4194304),
      Real.le_log_iff_exp_le hpos]
  have hpos : 0 < edge j := by
    by_contra! hz
    have h1 := (QuadAP.walk_edge_le_index hl hu (by decide : 0<1)).mp
      (hz.trans (by decide : 0≤1))
    have : logBinMax 1 = 0 := by simp [logBinMax, logBin]
    omega
  exact le_antisymm ((h _ (Nat.ceil_pos.mpr (Real.exp_pos _))).mpr le_rfl) ((h _ hpos).mp le_rfl)

theorem x_eq {R : ℕ+} {J : ℕ} (hd : (R : ℕ) ∣ 4194304)
    (hl : 207488 ≤ tick R J / 512) (hu : tick R J / 512 < 247755) :
    x R J = Strict.node R J := by
  unfold Strict.node
  rw [←tick_div hd, ←edge_ceil hl hu]
  change ceilProd (seedAt (tick R J / tileSize)).1 (lane288 (tick R J % tileSize) lower) - 1 = _
  rw [lower_at (Nat.mod_lt _ (by decide : 0 < tileSize))]
  rfl

end QuadAP.Grid
end
