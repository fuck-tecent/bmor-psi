import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3Pages

namespace PrimeAP.Q3ScalarB
open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimeAP.PackedPower3 PrimeAP.ScalarLayers3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 3 := by decide

private theorem step_ok {k k' t v : ℕ} (hk : k' = k + 1)
    (h : ScalarBlockOK 3 (k + 1) t v) : ScalarBlockOK 3 k' t v := by
  subst hk; exact h

private theorem step_fits {k k' t v : ℕ} (hk : k' = k + 1)
    (hfk : Fits (PrimeAP.width 3) (PrimeAP.span 3 k) (SP3 3 k).coeff)
    (hblk : ScalarBlockOK 3 k' t v) (hok : checkBlockFits3 3 k' t v = true) :
    ∀ i, t * chunkSlots ≤ i → i < (t + 1) * chunkSlots → i < PrimeAP.span 3 k' →
      (SP3 3 k').coeff i < 2 ^ PrimeAP.width 3 := by
  subst hk; exact blockFits_sound hm hfk hblk hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_0_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 0} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s2_0 : ℕ := s2_0_val.val
private theorem s2_0_ok : ScalarBlockOK 3 2 0 s2_0 := by
  unfold s2_0; rw [s2_0_val.property]
  exact step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 0) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s2_0_fit : checkBlockFits3 3 2 0 s2_0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_1_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s2_1 : ℕ := s2_1_val.val
private theorem s2_1_ok : ScalarBlockOK 3 2 1 s2_1 := by
  unfold s2_1; rw [s2_1_val.property]
  exact step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 1) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s2_1_fit : checkBlockFits3 3 2 1 s2_1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_2_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s2_2 : ℕ := s2_2_val.val
private theorem s2_2_ok : ScalarBlockOK 3 2 2 s2_2 := by
  unfold s2_2; rw [s2_2_val.property]
  exact step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 2) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s2_2_fit : checkBlockFits3 3 2 2 s2_2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_3_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 3} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s2_3 : ℕ := s2_3_val.val
private theorem s2_3_ok : ScalarBlockOK 3 2 3 s2_3 := by
  unfold s2_3; rw [s2_3_val.property]
  exact step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 3) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s2_3_fit : checkBlockFits3 3 2 3 s2_3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_4_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s2_4 : ℕ := s2_4_val.val
private theorem s2_4_ok : ScalarBlockOK 3 2 4 s2_4 := by
  unfold s2_4; rw [s2_4_val.property]
  exact step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 4) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s2_4_fit : checkBlockFits3 3 2 4 s2_4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_5_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 5} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s2_5 : ℕ := s2_5_val.val
private theorem s2_5_ok : ScalarBlockOK 3 2 5 s2_5 := by
  unfold s2_5; rw [s2_5_val.property]
  exact step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 5) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s2_5_fit : checkBlockFits3 3 2 5 s2_5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_6_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 6} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s2_6 : ℕ := s2_6_val.val
private theorem s2_6_ok : ScalarBlockOK 3 2 6 s2_6 := by
  unfold s2_6; rw [s2_6_val.property]
  exact step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 6) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s2_6_fit : checkBlockFits3 3 2 6 s2_6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_7_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 7} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s2_7 : ℕ := s2_7_val.val
private theorem s2_7_ok : ScalarBlockOK 3 2 7 s2_7 := by
  unfold s2_7; rw [s2_7_val.property]
  exact step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 7) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s2_7_fit : checkBlockFits3 3 2 7 s2_7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_8_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 8} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s2_8 : ℕ := s2_8_val.val
private theorem s2_8_ok : ScalarBlockOK 3 2 8 s2_8 := by
  unfold s2_8; rw [s2_8_val.property]
  exact step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 8) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s2_8_fit : checkBlockFits3 3 2 8 s2_8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_9_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 9} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s2_9 : ℕ := s2_9_val.val
private theorem s2_9_ok : ScalarBlockOK 3 2 9 s2_9 := by
  unfold s2_9; rw [s2_9_val.property]
  exact step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 9) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s2_9_fit : checkBlockFits3 3 2 9 s2_9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_10_fitv : {b : Bool // b = checkBlockFits3 3 2 10 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 10)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s2_10_fit : checkBlockFits3 3 2 10 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 10) = true := by
  rw [← s2_10_fitv.property]; rfl
private theorem s2_10_ok : ScalarBlockOK 3 2 10 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 10) :=
  step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 10) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s2_11_fitv : {b : Bool // b = checkBlockFits3 3 2 11 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 11)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s2_11_fit : checkBlockFits3 3 2 11 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 11) = true := by
  rw [← s2_11_fitv.property]; rfl
private theorem s2_11_ok : ScalarBlockOK 3 2 11 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 11) :=
  step_ok (k := 1) (k' := 2) rfl (blockConv3_ok (q := 3) (k := 1) (t := 11) hm PrimeAP.Q3Pages.fits1 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3Pages.s1 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3Pages.s1_ok j (by omega)))

noncomputable def s2 : List ℕ := [s2_0, s2_1, s2_2, s2_3, s2_4, s2_5, s2_6, s2_7, s2_8, s2_9]
theorem s2_ok : ∀ j ≤ 9, ScalarBlockOK 3 2 j (s2.getD j 0) := by
  intro j hj
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s2_0_ok
  · exact s2_1_ok
  · exact s2_2_ok
  · exact s2_3_ok
  · exact s2_4_ok
  · exact s2_5_ok
  · exact s2_6_ok
  · exact s2_7_ok
  · exact s2_8_ok
  · exact s2_9_ok

theorem fits2 : Fits (PrimeAP.width 3) (PrimeAP.span 3 2) (SP3 3 2).coeff := by
  apply fits_of_blocks3 (B := 12) (by decide)
  intro t ht
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_0_ok s2_0_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_1_ok s2_1_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_2_ok s2_2_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_3_ok s2_3_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_4_ok s2_4_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_5_ok s2_5_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_6_ok s2_6_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_7_ok s2_7_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_8_ok s2_8_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_9_ok s2_9_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_10_ok s2_10_fit
  · exact step_fits (k := 1) (k' := 2) rfl PrimeAP.Q3Pages.fits1 s2_11_ok s2_11_fit

end PrimeAP.Q3ScalarB
