import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3Pages
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3ScalarB

namespace PrimeAP.Q3ScalarC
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
private noncomputable def s3_0_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 0} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s3_0 : ℕ := s3_0_val.val
private theorem s3_0_ok : ScalarBlockOK 3 3 0 s3_0 := by
  unfold s3_0; rw [s3_0_val.property]
  exact step_ok (k := 2) (k' := 3) rfl (blockConv3_ok (q := 3) (k := 2) (t := 0) hm PrimeAP.Q3ScalarB.fits2 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarB.s2_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s3_0_fit : checkBlockFits3 3 3 0 s3_0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s3_1_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s3_1 : ℕ := s3_1_val.val
private theorem s3_1_ok : ScalarBlockOK 3 3 1 s3_1 := by
  unfold s3_1; rw [s3_1_val.property]
  exact step_ok (k := 2) (k' := 3) rfl (blockConv3_ok (q := 3) (k := 2) (t := 1) hm PrimeAP.Q3ScalarB.fits2 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarB.s2_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s3_1_fit : checkBlockFits3 3 3 1 s3_1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s3_2_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s3_2 : ℕ := s3_2_val.val
private theorem s3_2_ok : ScalarBlockOK 3 3 2 s3_2 := by
  unfold s3_2; rw [s3_2_val.property]
  exact step_ok (k := 2) (k' := 3) rfl (blockConv3_ok (q := 3) (k := 2) (t := 2) hm PrimeAP.Q3ScalarB.fits2 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarB.s2_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s3_2_fit : checkBlockFits3 3 3 2 s3_2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s3_3_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 3} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s3_3 : ℕ := s3_3_val.val
private theorem s3_3_ok : ScalarBlockOK 3 3 3 s3_3 := by
  unfold s3_3; rw [s3_3_val.property]
  exact step_ok (k := 2) (k' := 3) rfl (blockConv3_ok (q := 3) (k := 2) (t := 3) hm PrimeAP.Q3ScalarB.fits2 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarB.s2_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s3_3_fit : checkBlockFits3 3 3 3 s3_3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s3_4_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s3_4 : ℕ := s3_4_val.val
private theorem s3_4_ok : ScalarBlockOK 3 3 4 s3_4 := by
  unfold s3_4; rw [s3_4_val.property]
  exact step_ok (k := 2) (k' := 3) rfl (blockConv3_ok (q := 3) (k := 2) (t := 4) hm PrimeAP.Q3ScalarB.fits2 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarB.s2_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s3_4_fit : checkBlockFits3 3 3 4 s3_4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s3_5_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 5} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s3_5 : ℕ := s3_5_val.val
private theorem s3_5_ok : ScalarBlockOK 3 3 5 s3_5 := by
  unfold s3_5; rw [s3_5_val.property]
  exact step_ok (k := 2) (k' := 3) rfl (blockConv3_ok (q := 3) (k := 2) (t := 5) hm PrimeAP.Q3ScalarB.fits2 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarB.s2_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s3_5_fit : checkBlockFits3 3 3 5 s3_5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s3_6_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 6} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s3_6 : ℕ := s3_6_val.val
private theorem s3_6_ok : ScalarBlockOK 3 3 6 s3_6 := by
  unfold s3_6; rw [s3_6_val.property]
  exact step_ok (k := 2) (k' := 3) rfl (blockConv3_ok (q := 3) (k := 2) (t := 6) hm PrimeAP.Q3ScalarB.fits2 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarB.s2_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s3_6_fit : checkBlockFits3 3 3 6 s3_6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s3_7_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 7} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s3_7 : ℕ := s3_7_val.val
private theorem s3_7_ok : ScalarBlockOK 3 3 7 s3_7 := by
  unfold s3_7; rw [s3_7_val.property]
  exact step_ok (k := 2) (k' := 3) rfl (blockConv3_ok (q := 3) (k := 2) (t := 7) hm PrimeAP.Q3ScalarB.fits2 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarB.s2_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s3_7_fit : checkBlockFits3 3 3 7 s3_7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s3_8_fitv : {b : Bool // b = checkBlockFits3 3 3 8 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 8)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s3_8_fit : checkBlockFits3 3 3 8 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 8) = true := by
  rw [← s3_8_fitv.property]; rfl
private theorem s3_8_ok : ScalarBlockOK 3 3 8 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 8) :=
  step_ok (k := 2) (k' := 3) rfl (blockConv3_ok (q := 3) (k := 2) (t := 8) hm PrimeAP.Q3ScalarB.fits2 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarB.s2_ok j (by omega)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s3_9_fitv : {b : Bool // b = checkBlockFits3 3 3 9 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 9)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s3_9_fit : checkBlockFits3 3 3 9 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 9) = true := by
  rw [← s3_9_fitv.property]; rfl
private theorem s3_9_ok : ScalarBlockOK 3 3 9 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 9) :=
  step_ok (k := 2) (k' := 3) rfl (blockConv3_ok (q := 3) (k := 2) (t := 9) hm PrimeAP.Q3ScalarB.fits2 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarB.s2 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarB.s2_ok j (by omega)))

noncomputable def s3 : List ℕ := [s3_0, s3_1, s3_2, s3_3, s3_4, s3_5, s3_6, s3_7]
theorem s3_ok : ∀ j ≤ 7, ScalarBlockOK 3 3 j (s3.getD j 0) := by
  intro j hj
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s3_0_ok
  · exact s3_1_ok
  · exact s3_2_ok
  · exact s3_3_ok
  · exact s3_4_ok
  · exact s3_5_ok
  · exact s3_6_ok
  · exact s3_7_ok

theorem fits3 : Fits (PrimeAP.width 3) (PrimeAP.span 3 3) (SP3 3 3).coeff := by
  apply fits_of_blocks3 (B := 10) (by decide)
  intro t ht
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step_fits (k := 2) (k' := 3) rfl PrimeAP.Q3ScalarB.fits2 s3_0_ok s3_0_fit
  · exact step_fits (k := 2) (k' := 3) rfl PrimeAP.Q3ScalarB.fits2 s3_1_ok s3_1_fit
  · exact step_fits (k := 2) (k' := 3) rfl PrimeAP.Q3ScalarB.fits2 s3_2_ok s3_2_fit
  · exact step_fits (k := 2) (k' := 3) rfl PrimeAP.Q3ScalarB.fits2 s3_3_ok s3_3_fit
  · exact step_fits (k := 2) (k' := 3) rfl PrimeAP.Q3ScalarB.fits2 s3_4_ok s3_4_fit
  · exact step_fits (k := 2) (k' := 3) rfl PrimeAP.Q3ScalarB.fits2 s3_5_ok s3_5_fit
  · exact step_fits (k := 2) (k' := 3) rfl PrimeAP.Q3ScalarB.fits2 s3_6_ok s3_6_fit
  · exact step_fits (k := 2) (k' := 3) rfl PrimeAP.Q3ScalarB.fits2 s3_7_ok s3_7_fit
  · exact step_fits (k := 2) (k' := 3) rfl PrimeAP.Q3ScalarB.fits2 s3_8_ok s3_8_fit
  · exact step_fits (k := 2) (k' := 3) rfl PrimeAP.Q3ScalarB.fits2 s3_9_ok s3_9_fit

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s4_0_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 s3 0} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s4_0 : ℕ := s4_0_val.val
private theorem s4_0_ok : ScalarBlockOK 3 4 0 s4_0 := by
  unfold s4_0; rw [s4_0_val.property]
  exact step_ok (k := 3) (k' := 4) rfl (blockConv3_ok (q := 3) (k := 3) (t := 0) hm fits3 (by decide) PrimeAP.Q3Pages.s1 s3 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s3_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s4_0_fit : checkBlockFits3 3 4 0 s4_0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s4_1_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 s3 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s4_1 : ℕ := s4_1_val.val
private theorem s4_1_ok : ScalarBlockOK 3 4 1 s4_1 := by
  unfold s4_1; rw [s4_1_val.property]
  exact step_ok (k := 3) (k' := 4) rfl (blockConv3_ok (q := 3) (k := 3) (t := 1) hm fits3 (by decide) PrimeAP.Q3Pages.s1 s3 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s3_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s4_1_fit : checkBlockFits3 3 4 1 s4_1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s4_2_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 s3 2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s4_2 : ℕ := s4_2_val.val
private theorem s4_2_ok : ScalarBlockOK 3 4 2 s4_2 := by
  unfold s4_2; rw [s4_2_val.property]
  exact step_ok (k := 3) (k' := 4) rfl (blockConv3_ok (q := 3) (k := 3) (t := 2) hm fits3 (by decide) PrimeAP.Q3Pages.s1 s3 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s3_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s4_2_fit : checkBlockFits3 3 4 2 s4_2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s4_3_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 s3 3} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s4_3 : ℕ := s4_3_val.val
private theorem s4_3_ok : ScalarBlockOK 3 4 3 s4_3 := by
  unfold s4_3; rw [s4_3_val.property]
  exact step_ok (k := 3) (k' := 4) rfl (blockConv3_ok (q := 3) (k := 3) (t := 3) hm fits3 (by decide) PrimeAP.Q3Pages.s1 s3 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s3_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s4_3_fit : checkBlockFits3 3 4 3 s4_3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s4_4_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 s3 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s4_4 : ℕ := s4_4_val.val
private theorem s4_4_ok : ScalarBlockOK 3 4 4 s4_4 := by
  unfold s4_4; rw [s4_4_val.property]
  exact step_ok (k := 3) (k' := 4) rfl (blockConv3_ok (q := 3) (k := 3) (t := 4) hm fits3 (by decide) PrimeAP.Q3Pages.s1 s3 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s3_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s4_4_fit : checkBlockFits3 3 4 4 s4_4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s4_5_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 s3 5} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s4_5 : ℕ := s4_5_val.val
private theorem s4_5_ok : ScalarBlockOK 3 4 5 s4_5 := by
  unfold s4_5; rw [s4_5_val.property]
  exact step_ok (k := 3) (k' := 4) rfl (blockConv3_ok (q := 3) (k := 3) (t := 5) hm fits3 (by decide) PrimeAP.Q3Pages.s1 s3 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s3_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s4_5_fit : checkBlockFits3 3 4 5 s4_5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s4_6_fitv : {b : Bool // b = checkBlockFits3 3 4 6 (blockConv3 PrimeAP.Q3Pages.s1 s3 6)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s4_6_fit : checkBlockFits3 3 4 6 (blockConv3 PrimeAP.Q3Pages.s1 s3 6) = true := by
  rw [← s4_6_fitv.property]; rfl
private theorem s4_6_ok : ScalarBlockOK 3 4 6 (blockConv3 PrimeAP.Q3Pages.s1 s3 6) :=
  step_ok (k := 3) (k' := 4) rfl (blockConv3_ok (q := 3) (k := 3) (t := 6) hm fits3 (by decide) PrimeAP.Q3Pages.s1 s3 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s3_ok j (by omega)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s4_7_fitv : {b : Bool // b = checkBlockFits3 3 4 7 (blockConv3 PrimeAP.Q3Pages.s1 s3 7)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s4_7_fit : checkBlockFits3 3 4 7 (blockConv3 PrimeAP.Q3Pages.s1 s3 7) = true := by
  rw [← s4_7_fitv.property]; rfl
private theorem s4_7_ok : ScalarBlockOK 3 4 7 (blockConv3 PrimeAP.Q3Pages.s1 s3 7) :=
  step_ok (k := 3) (k' := 4) rfl (blockConv3_ok (q := 3) (k := 3) (t := 7) hm fits3 (by decide) PrimeAP.Q3Pages.s1 s3 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s3_ok j (by omega)))

noncomputable def s4 : List ℕ := [s4_0, s4_1, s4_2, s4_3, s4_4, s4_5]
theorem s4_ok : ∀ j ≤ 5, ScalarBlockOK 3 4 j (s4.getD j 0) := by
  intro j hj
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s4_0_ok
  · exact s4_1_ok
  · exact s4_2_ok
  · exact s4_3_ok
  · exact s4_4_ok
  · exact s4_5_ok

theorem fits4 : Fits (PrimeAP.width 3) (PrimeAP.span 3 4) (SP3 3 4).coeff := by
  apply fits_of_blocks3 (B := 8) (by decide)
  intro t ht
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step_fits (k := 3) (k' := 4) rfl fits3 s4_0_ok s4_0_fit
  · exact step_fits (k := 3) (k' := 4) rfl fits3 s4_1_ok s4_1_fit
  · exact step_fits (k := 3) (k' := 4) rfl fits3 s4_2_ok s4_2_fit
  · exact step_fits (k := 3) (k' := 4) rfl fits3 s4_3_ok s4_3_fit
  · exact step_fits (k := 3) (k' := 4) rfl fits3 s4_4_ok s4_4_fit
  · exact step_fits (k := 3) (k' := 4) rfl fits3 s4_5_ok s4_5_fit
  · exact step_fits (k := 3) (k' := 4) rfl fits3 s4_6_ok s4_6_fit
  · exact step_fits (k := 3) (k' := 4) rfl fits3 s4_7_ok s4_7_fit

end PrimeAP.Q3ScalarC
