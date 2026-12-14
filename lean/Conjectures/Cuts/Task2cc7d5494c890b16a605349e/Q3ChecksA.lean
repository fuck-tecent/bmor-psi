import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3KnotsG
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3LC
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3Pages
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3ScalarB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3ScalarC

namespace PrimeAP.Q3ChecksA
open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimeAP.PackedPower3 PrimeAP.ScalarLayers3 PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.Assemble3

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
private noncomputable def s5_0_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 0} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s5_0 : ℕ := s5_0_val.val
private theorem s5_0_ok : ScalarBlockOK 3 5 0 s5_0 := by
  unfold s5_0; rw [s5_0_val.property]
  exact step_ok (k := 4) (k' := 5) rfl (blockConv3_ok (q := 3) (k := 4) (t := 0) hm PrimeAP.Q3ScalarC.fits4 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarC.s4_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s5_0_fit : checkBlockFits3 3 5 0 s5_0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s5_1_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s5_1 : ℕ := s5_1_val.val
private theorem s5_1_ok : ScalarBlockOK 3 5 1 s5_1 := by
  unfold s5_1; rw [s5_1_val.property]
  exact step_ok (k := 4) (k' := 5) rfl (blockConv3_ok (q := 3) (k := 4) (t := 1) hm PrimeAP.Q3ScalarC.fits4 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarC.s4_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s5_1_fit : checkBlockFits3 3 5 1 s5_1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s5_2_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s5_2 : ℕ := s5_2_val.val
private theorem s5_2_ok : ScalarBlockOK 3 5 2 s5_2 := by
  unfold s5_2; rw [s5_2_val.property]
  exact step_ok (k := 4) (k' := 5) rfl (blockConv3_ok (q := 3) (k := 4) (t := 2) hm PrimeAP.Q3ScalarC.fits4 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarC.s4_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s5_2_fit : checkBlockFits3 3 5 2 s5_2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s5_3_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 3} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s5_3 : ℕ := s5_3_val.val
private theorem s5_3_ok : ScalarBlockOK 3 5 3 s5_3 := by
  unfold s5_3; rw [s5_3_val.property]
  exact step_ok (k := 4) (k' := 5) rfl (blockConv3_ok (q := 3) (k := 4) (t := 3) hm PrimeAP.Q3ScalarC.fits4 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarC.s4_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s5_3_fit : checkBlockFits3 3 5 3 s5_3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s5_4_fitv : {b : Bool // b = checkBlockFits3 3 5 4 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 4)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s5_4_fit : checkBlockFits3 3 5 4 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 4) = true := by
  rw [← s5_4_fitv.property]; rfl
private theorem s5_4_ok : ScalarBlockOK 3 5 4 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 4) :=
  step_ok (k := 4) (k' := 5) rfl (blockConv3_ok (q := 3) (k := 4) (t := 4) hm PrimeAP.Q3ScalarC.fits4 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarC.s4_ok j (by omega)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s5_5_fitv : {b : Bool // b = checkBlockFits3 3 5 5 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 5)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s5_5_fit : checkBlockFits3 3 5 5 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 5) = true := by
  rw [← s5_5_fitv.property]; rfl
private theorem s5_5_ok : ScalarBlockOK 3 5 5 (blockConv3 PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 5) :=
  step_ok (k := 4) (k' := 5) rfl (blockConv3_ok (q := 3) (k := 4) (t := 5) hm PrimeAP.Q3ScalarC.fits4 (by decide) PrimeAP.Q3Pages.s1 PrimeAP.Q3ScalarC.s4 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => PrimeAP.Q3ScalarC.s4_ok j (by omega)))

noncomputable def s5 : List ℕ := [s5_0, s5_1, s5_2, s5_3]
theorem s5_ok : ∀ j ≤ 3, ScalarBlockOK 3 5 j (s5.getD j 0) := by
  intro j hj
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact s5_0_ok
  · exact s5_1_ok
  · exact s5_2_ok
  · exact s5_3_ok

theorem fits5 : Fits (PrimeAP.width 3) (PrimeAP.span 3 5) (SP3 3 5).coeff := by
  apply fits_of_blocks3 (B := 6) (by decide)
  intro t ht
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact step_fits (k := 4) (k' := 5) rfl PrimeAP.Q3ScalarC.fits4 s5_0_ok s5_0_fit
  · exact step_fits (k := 4) (k' := 5) rfl PrimeAP.Q3ScalarC.fits4 s5_1_ok s5_1_fit
  · exact step_fits (k := 4) (k' := 5) rfl PrimeAP.Q3ScalarC.fits4 s5_2_ok s5_2_fit
  · exact step_fits (k := 4) (k' := 5) rfl PrimeAP.Q3ScalarC.fits4 s5_3_ok s5_3_fit
  · exact step_fits (k := 4) (k' := 5) rfl PrimeAP.Q3ScalarC.fits4 s5_4_ok s5_4_fit
  · exact step_fits (k := 4) (k' := 5) rfl PrimeAP.Q3ScalarC.fits4 s5_5_ok s5_5_fit

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s6_0_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 s5 0} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s6_0 : ℕ := s6_0_val.val
private theorem s6_0_ok : ScalarBlockOK 3 6 0 s6_0 := by
  unfold s6_0; rw [s6_0_val.property]
  exact step_ok (k := 5) (k' := 6) rfl (blockConv3_ok (q := 3) (k := 5) (t := 0) hm fits5 (by decide) PrimeAP.Q3Pages.s1 s5 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s5_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s6_0_fit : checkBlockFits3 3 6 0 s6_0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s6_1_val : {v : ℕ // v = blockConv3 PrimeAP.Q3Pages.s1 s5 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s6_1 : ℕ := s6_1_val.val
private theorem s6_1_ok : ScalarBlockOK 3 6 1 s6_1 := by
  unfold s6_1; rw [s6_1_val.property]
  exact step_ok (k := 5) (k' := 6) rfl (blockConv3_ok (q := 3) (k := 5) (t := 1) hm fits5 (by decide) PrimeAP.Q3Pages.s1 s5 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s5_ok j (by omega)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem s6_1_fit : checkBlockFits3 3 6 1 s6_1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s6_2_fitv : {b : Bool // b = checkBlockFits3 3 6 2 (blockConv3 PrimeAP.Q3Pages.s1 s5 2)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s6_2_fit : checkBlockFits3 3 6 2 (blockConv3 PrimeAP.Q3Pages.s1 s5 2) = true := by
  rw [← s6_2_fitv.property]; rfl
private theorem s6_2_ok : ScalarBlockOK 3 6 2 (blockConv3 PrimeAP.Q3Pages.s1 s5 2) :=
  step_ok (k := 5) (k' := 6) rfl (blockConv3_ok (q := 3) (k := 5) (t := 2) hm fits5 (by decide) PrimeAP.Q3Pages.s1 s5 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s5_ok j (by omega)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s6_3_fitv : {b : Bool // b = checkBlockFits3 3 6 3 (blockConv3 PrimeAP.Q3Pages.s1 s5 3)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s6_3_fit : checkBlockFits3 3 6 3 (blockConv3 PrimeAP.Q3Pages.s1 s5 3) = true := by
  rw [← s6_3_fitv.property]; rfl
private theorem s6_3_ok : ScalarBlockOK 3 6 3 (blockConv3 PrimeAP.Q3Pages.s1 s5 3) :=
  step_ok (k := 5) (k' := 6) rfl (blockConv3_ok (q := 3) (k := 5) (t := 3) hm fits5 (by decide) PrimeAP.Q3Pages.s1 s5 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s5_ok j (by omega)))

noncomputable def s6 : List ℕ := [s6_0, s6_1]
theorem s6_ok : ∀ j ≤ 1, ScalarBlockOK 3 6 j (s6.getD j 0) := by
  intro j hj
  have hc : j = 0 ∨ j = 1 := by omega
  rcases hc with rfl | rfl
  · exact s6_0_ok
  · exact s6_1_ok

theorem fits6 : Fits (PrimeAP.width 3) (PrimeAP.span 3 6) (SP3 3 6).coeff := by
  apply fits_of_blocks3 (B := 4) (by decide)
  intro t ht
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact step_fits (k := 5) (k' := 6) rfl fits5 s6_0_ok s6_0_fit
  · exact step_fits (k := 5) (k' := 6) rfl fits5 s6_1_ok s6_1_fit
  · exact step_fits (k := 5) (k' := 6) rfl fits5 s6_2_ok s6_2_fit
  · exact step_fits (k := 5) (k' := 6) rfl fits5 s6_3_ok s6_3_fit

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s7_0_fitv : {b : Bool // b = checkBlockFits3 3 7 0 (blockConv3 PrimeAP.Q3Pages.s1 s6 0)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s7_0_fit : checkBlockFits3 3 7 0 (blockConv3 PrimeAP.Q3Pages.s1 s6 0) = true := by
  rw [← s7_0_fitv.property]; rfl
private theorem s7_0_ok : ScalarBlockOK 3 7 0 (blockConv3 PrimeAP.Q3Pages.s1 s6 0) :=
  step_ok (k := 6) (k' := 7) rfl (blockConv3_ok (q := 3) (k := 6) (t := 0) hm fits6 (by decide) PrimeAP.Q3Pages.s1 s6 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s6_ok j (by omega)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s7_1_fitv : {b : Bool // b = checkBlockFits3 3 7 1 (blockConv3 PrimeAP.Q3Pages.s1 s6 1)} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
private theorem s7_1_fit : checkBlockFits3 3 7 1 (blockConv3 PrimeAP.Q3Pages.s1 s6 1) = true := by
  rw [← s7_1_fitv.property]; rfl
private theorem s7_1_ok : ScalarBlockOK 3 7 1 (blockConv3 PrimeAP.Q3Pages.s1 s6 1) :=
  step_ok (k := 6) (k' := 7) rfl (blockConv3_ok (q := 3) (k := 6) (t := 1) hm fits6 (by decide) PrimeAP.Q3Pages.s1 s6 (fun i hi => PrimeAP.Q3Pages.s1_ok i (by omega)) (fun j hj => s6_ok j (by omega)))

theorem fits7 : Fits (PrimeAP.width 3) (PrimeAP.span 3 7) (SP3 3 7).coeff := by
  apply fits_of_blocks3 (B := 2) (by decide)
  intro t ht
  have hc : t = 0 ∨ t = 1 := by omega
  rcases hc with rfl | rfl
  · exact step_fits (k := 6) (k' := 7) rfl fits6 s7_0_ok s7_0_fit
  · exact step_fits (k := 6) (k' := 7) rfl fits6 s7_1_ok s7_1_fit

theorem scalar : ScalarFits3 3 :=
  scalarFits3_of_layers PrimeAP.Q3Pages.fits1 PrimeAP.Q3ScalarB.fits2 PrimeAP.Q3ScalarC.fits3 PrimeAP.Q3ScalarC.fits4 fits5 fits6 fits7

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem sl0_dec : checkPrecompSlice3 3 PrimeAP.Q3Pages.gLo PrimeAP.Q3Pages.gHi 0 1 (Streaming3.readAt PrimeAP.Q3Part.merged) PrimeAP.Q3LA.L2 PrimeAP.Q3LB.L3 PrimeAP.Q3LB.L4 PrimeAP.Q3LC.L5 PrimeAP.Q3LC.L6 PrimeAP.Q3LC.L7 = true := by decide +kernel

theorem sl0 : ClassRangeOK3 3 0 1 :=
  verifyPrecompDirect3_sound (q := 3) hm (by decide) scalar PrimeAP.Q3KnotsG.knots PrimeAP.Q3Pages.ok PrimeAP.Q3Pages.gLo PrimeAP.Q3Pages.gHi PrimeAP.Q3Pages.gLo_eq PrimeAP.Q3Pages.gHi_eq PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.2 PrimeAP.Q3LA.L2 PrimeAP.Q3LB.L3 PrimeAP.Q3LB.L4 PrimeAP.Q3LC.L5 PrimeAP.Q3LC.L6 PrimeAP.Q3LC.L7 PrimeAP.Q3LA.L2_valid PrimeAP.Q3LB.L3_valid PrimeAP.Q3LB.L4_valid PrimeAP.Q3LC.L5_valid PrimeAP.Q3LC.L6_valid PrimeAP.Q3LC.L7_valid sl0_dec

end PrimeAP.Q3ChecksA
