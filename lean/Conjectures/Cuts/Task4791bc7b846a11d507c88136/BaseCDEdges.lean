import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCD3

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_R1_0 : Cache (computeE64Slice 0 0 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_R1_1 : Cache (computeE64Slice 0 80 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_R1_2 : Cache (computeE64Slice 0 160 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_R1_3 : Cache (computeE64Slice 0 240 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_R1 : Cache (((cE0_R1_0.val + (cE0_R1_1.val <<< (64 * 2 ^ (14 - 0) * 80))) + ((cE0_R1_2.val + (cE0_R1_3.val <<< (64 * 2 ^ (14 - 0) * 80))) <<< (64 * 2 ^ (14 - 0) * 160)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_0_0 : Cache (computeE64Slice 0 320 63) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_0_1 : Cache (computeE64Slice 0 383 63) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_0 : Cache ((cE0_0_0.val + (cE0_0_1.val <<< (64 * 2 ^ (14 - 0) * 63)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_1 : Cache (computeE64Slice 0 446 26) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_2 : Cache (computeE64Slice 0 472 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_3 : Cache (computeE64Slice 0 491 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_4 : Cache (computeE64Slice 0 507 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_5 : Cache (computeE64Slice 0 521 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE0_6 : Cache (computeE64Slice 0 532 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def edges64_0 : TierEdges64 0 where
  eR1 := cE0_R1.val; e0 := cE0_0.val; e1 := cE0_1.val; e2 := cE0_2.val; e3 := cE0_3.val; e4 := cE0_4.val; e5 := cE0_5.val; e6 := cE0_6.val
  hR1 := by rw [cE0_R1.eq]; simpa only [Nat.zero_add] using (cat2_packed (s1 := 0) (s2 := 160) (n1 := 160) (n2 := 160) (N := 320) (by decide) (by decide) (cat2_packed (s1 := 0) (s2 := 80) (n1 := 80) (n2 := 80) (N := 160) (by decide) (by decide) (cE0_R1_0.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE0_R1_1.eq.trans (computeE64Slice_eq (by decide) (by decide)))) (cat2_packed (s1 := 160) (s2 := 240) (n1 := 80) (n2 := 80) (N := 160) (by decide) (by decide) (cE0_R1_2.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE0_R1_3.eq.trans (computeE64Slice_eq (by decide) (by decide)))))
  h0 := by rw [cE0_0.eq]; exact (cat2_packed (s1 := 320) (s2 := 383) (n1 := 63) (n2 := 63) (N := 126) (by decide) (by decide) (cE0_0_0.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE0_0_1.eq.trans (computeE64Slice_eq (by decide) (by decide))))
  h1 := cE0_1.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h2 := cE0_2.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h3 := cE0_3.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h4 := cE0_4.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h5 := cE0_5.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h6 := cE0_6.eq.trans (computeE64Slice_eq (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_R1_0 : Cache (computeE64Slice 1 0 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_R1_1 : Cache (computeE64Slice 1 80 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_R1_2 : Cache (computeE64Slice 1 160 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_R1_3 : Cache (computeE64Slice 1 240 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_R1 : Cache (((cE1_R1_0.val + (cE1_R1_1.val <<< (64 * 2 ^ (14 - 1) * 80))) + ((cE1_R1_2.val + (cE1_R1_3.val <<< (64 * 2 ^ (14 - 1) * 80))) <<< (64 * 2 ^ (14 - 1) * 160)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_0_0 : Cache (computeE64Slice 1 320 63) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_0_1 : Cache (computeE64Slice 1 383 63) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_0 : Cache ((cE1_0_0.val + (cE1_0_1.val <<< (64 * 2 ^ (14 - 1) * 63)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_1 : Cache (computeE64Slice 1 446 26) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_2 : Cache (computeE64Slice 1 472 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_3 : Cache (computeE64Slice 1 491 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_4 : Cache (computeE64Slice 1 507 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_5 : Cache (computeE64Slice 1 521 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE1_6 : Cache (computeE64Slice 1 532 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def edges64_1 : TierEdges64 1 where
  eR1 := cE1_R1.val; e0 := cE1_0.val; e1 := cE1_1.val; e2 := cE1_2.val; e3 := cE1_3.val; e4 := cE1_4.val; e5 := cE1_5.val; e6 := cE1_6.val
  hR1 := by rw [cE1_R1.eq]; simpa only [Nat.zero_add] using (cat2_packed (s1 := 0) (s2 := 160) (n1 := 160) (n2 := 160) (N := 320) (by decide) (by decide) (cat2_packed (s1 := 0) (s2 := 80) (n1 := 80) (n2 := 80) (N := 160) (by decide) (by decide) (cE1_R1_0.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE1_R1_1.eq.trans (computeE64Slice_eq (by decide) (by decide)))) (cat2_packed (s1 := 160) (s2 := 240) (n1 := 80) (n2 := 80) (N := 160) (by decide) (by decide) (cE1_R1_2.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE1_R1_3.eq.trans (computeE64Slice_eq (by decide) (by decide)))))
  h0 := by rw [cE1_0.eq]; exact (cat2_packed (s1 := 320) (s2 := 383) (n1 := 63) (n2 := 63) (N := 126) (by decide) (by decide) (cE1_0_0.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE1_0_1.eq.trans (computeE64Slice_eq (by decide) (by decide))))
  h1 := cE1_1.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h2 := cE1_2.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h3 := cE1_3.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h4 := cE1_4.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h5 := cE1_5.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h6 := cE1_6.eq.trans (computeE64Slice_eq (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_R1_0 : Cache (computeE64Slice 2 0 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_R1_1 : Cache (computeE64Slice 2 80 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_R1_2 : Cache (computeE64Slice 2 160 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_R1_3 : Cache (computeE64Slice 2 240 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_R1 : Cache (((cE2_R1_0.val + (cE2_R1_1.val <<< (64 * 2 ^ (14 - 2) * 80))) + ((cE2_R1_2.val + (cE2_R1_3.val <<< (64 * 2 ^ (14 - 2) * 80))) <<< (64 * 2 ^ (14 - 2) * 160)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_0_0 : Cache (computeE64Slice 2 320 63) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_0_1 : Cache (computeE64Slice 2 383 63) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_0 : Cache ((cE2_0_0.val + (cE2_0_1.val <<< (64 * 2 ^ (14 - 2) * 63)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_1 : Cache (computeE64Slice 2 446 26) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_2 : Cache (computeE64Slice 2 472 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_3 : Cache (computeE64Slice 2 491 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_4 : Cache (computeE64Slice 2 507 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_5 : Cache (computeE64Slice 2 521 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE2_6 : Cache (computeE64Slice 2 532 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def edges64_2 : TierEdges64 2 where
  eR1 := cE2_R1.val; e0 := cE2_0.val; e1 := cE2_1.val; e2 := cE2_2.val; e3 := cE2_3.val; e4 := cE2_4.val; e5 := cE2_5.val; e6 := cE2_6.val
  hR1 := by rw [cE2_R1.eq]; simpa only [Nat.zero_add] using (cat2_packed (s1 := 0) (s2 := 160) (n1 := 160) (n2 := 160) (N := 320) (by decide) (by decide) (cat2_packed (s1 := 0) (s2 := 80) (n1 := 80) (n2 := 80) (N := 160) (by decide) (by decide) (cE2_R1_0.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE2_R1_1.eq.trans (computeE64Slice_eq (by decide) (by decide)))) (cat2_packed (s1 := 160) (s2 := 240) (n1 := 80) (n2 := 80) (N := 160) (by decide) (by decide) (cE2_R1_2.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE2_R1_3.eq.trans (computeE64Slice_eq (by decide) (by decide)))))
  h0 := by rw [cE2_0.eq]; exact (cat2_packed (s1 := 320) (s2 := 383) (n1 := 63) (n2 := 63) (N := 126) (by decide) (by decide) (cE2_0_0.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE2_0_1.eq.trans (computeE64Slice_eq (by decide) (by decide))))
  h1 := cE2_1.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h2 := cE2_2.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h3 := cE2_3.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h4 := cE2_4.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h5 := cE2_5.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h6 := cE2_6.eq.trans (computeE64Slice_eq (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_R1_0 : Cache (computeE64Slice 3 0 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_R1_1 : Cache (computeE64Slice 3 80 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_R1_2 : Cache (computeE64Slice 3 160 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_R1_3 : Cache (computeE64Slice 3 240 80) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_R1 : Cache (((cE3_R1_0.val + (cE3_R1_1.val <<< (64 * 2 ^ (14 - 3) * 80))) + ((cE3_R1_2.val + (cE3_R1_3.val <<< (64 * 2 ^ (14 - 3) * 80))) <<< (64 * 2 ^ (14 - 3) * 160)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_0_0 : Cache (computeE64Slice 3 320 63) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_0_1 : Cache (computeE64Slice 3 383 63) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_0 : Cache ((cE3_0_0.val + (cE3_0_1.val <<< (64 * 2 ^ (14 - 3) * 63)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_1 : Cache (computeE64Slice 3 446 26) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_2 : Cache (computeE64Slice 3 472 19) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_3 : Cache (computeE64Slice 3 491 16) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_4 : Cache (computeE64Slice 3 507 14) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_5 : Cache (computeE64Slice 3 521 11) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cE3_6 : Cache (computeE64Slice 3 532 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def edges64_3 : TierEdges64 3 where
  eR1 := cE3_R1.val; e0 := cE3_0.val; e1 := cE3_1.val; e2 := cE3_2.val; e3 := cE3_3.val; e4 := cE3_4.val; e5 := cE3_5.val; e6 := cE3_6.val
  hR1 := by rw [cE3_R1.eq]; simpa only [Nat.zero_add] using (cat2_packed (s1 := 0) (s2 := 160) (n1 := 160) (n2 := 160) (N := 320) (by decide) (by decide) (cat2_packed (s1 := 0) (s2 := 80) (n1 := 80) (n2 := 80) (N := 160) (by decide) (by decide) (cE3_R1_0.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE3_R1_1.eq.trans (computeE64Slice_eq (by decide) (by decide)))) (cat2_packed (s1 := 160) (s2 := 240) (n1 := 80) (n2 := 80) (N := 160) (by decide) (by decide) (cE3_R1_2.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE3_R1_3.eq.trans (computeE64Slice_eq (by decide) (by decide)))))
  h0 := by rw [cE3_0.eq]; exact (cat2_packed (s1 := 320) (s2 := 383) (n1 := 63) (n2 := 63) (N := 126) (by decide) (by decide) (cE3_0_0.eq.trans (computeE64Slice_eq (by decide) (by decide))) (cE3_0_1.eq.trans (computeE64Slice_eq (by decide) (by decide))))
  h1 := cE3_1.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h2 := cE3_2.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h3 := cE3_3.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h4 := cE3_4.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h5 := cE3_5.eq.trans (computeE64Slice_eq (by decide) (by decide))
  h6 := cE3_6.eq.trans (computeE64Slice_eq (by decide) (by decide))
end Task4791Tiers
