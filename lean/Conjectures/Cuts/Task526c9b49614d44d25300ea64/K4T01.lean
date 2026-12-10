import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1B
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.BpAll
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4

noncomputable section
namespace Ap2PowK4T01
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowBpAll Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

private theorem hlt28_4 :
    ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS 4 p, stageFn 4 p m < 2 ^ 28 :=
  fun p hp m hm => (scalar_bounds_all 4 (by decide)).stage_lt p (by clear hm; revert p hp; decide) m hm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s0_t0_b1_raw : {xs : List ℕ // xs = mkB1_0 4 0 c1_4.1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s0_t0_b1 : List ℕ := k4_s0_t0_b1_raw.1

private theorem k4_s0_t0_b1_eq : k4_s0_t0_b1 = mkB1_0 4 0 c1_4.1 := by
  exact k4_s0_t0_b1_raw.2

private theorem k4_s0_t0_b1_emp : k4_s0_t0_b1.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have h := (mkB1_0_sound (k := 4) (σ := 0) (by decide) (atom_logBin_supp 4 (by decide)) hrow hfit hget).1
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s0_t0_b1_eq, h]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s0_t0_b2_raw : {xs : List ℕ // xs = cond k4_s0_t0_b1.isEmpty [] (runStage2_0_trim 4 k4_s0_t0_b1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s0_t0_b2 : List ℕ := k4_s0_t0_b2_raw.1

private theorem k4_s0_t0_b2_eq : k4_s0_t0_b2 = runStage2_0_trim 4 k4_s0_t0_b1 := by
  refine k4_s0_t0_b2_raw.2.trans ?_
  rw [k4_s0_t0_b1_emp]; rfl

private theorem k4_s0_t0_b2_emp : k4_s0_t0_b2.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have hb1 : BlockStage0 4 0 1 k4_s0_t0_b1 := by
    rw [k4_s0_t0_b1_eq]
    exact mkB1_0_sound (by decide) (atom_logBin_supp 4 (by decide)) hrow hfit hget
  have hb2 := (stage2_0_trim_sound (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide)) hb1).1
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s0_t0_b2_eq, hb2]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s0_t0_s3_raw : {xs : List (List ℕ) // xs = cond k4_s0_t0_b2.isEmpty [] (stage3Out0 4 k4_s0_t0_b1 k4_s0_t0_b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s0_t0_s3 : List (List ℕ) := k4_s0_t0_s3_raw.1

private theorem k4_s0_t0_s3_eq : k4_s0_t0_s3 = stage3Out0 4 k4_s0_t0_b1 k4_s0_t0_b2 := by
  refine k4_s0_t0_s3_raw.2.trans ?_
  rw [k4_s0_t0_b2_emp]; rfl

private theorem k4_s0_t0_s3_emp : k4_s0_t0_s3.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s0_t0_s3_eq, stage3Out0_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s0_t0_s4_raw : {xs : List (List ℕ) // xs = cond k4_s0_t0_s3.isEmpty [] (stage4Out0 4 k4_s0_t0_b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s0_t0_s4 : List (List ℕ) := k4_s0_t0_s4_raw.1

private theorem k4_s0_t0_s4_eq : k4_s0_t0_s4 = stage4Out0 4 k4_s0_t0_b2 := by
  refine k4_s0_t0_s4_raw.2.trans ?_
  rw [k4_s0_t0_s3_emp]; rfl

private theorem k4_s0_t0_s4_emp : k4_s0_t0_s4.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s0_t0_s4_eq, stage4Out0_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p00_val_raw :
    {xs : List (ℕ × ℕ) //
      xs = cond k4_s0_t0_s4.isEmpty []
        (let m3 := k4_s0_t0_s3.getD 0 []
         let m4 := k4_s0_t0_s4.getD 0 []
         let b1_4 := coarsenTruncListZ 2 44 (Kchunk 4 / 4) (limStage 4 5) k4_s0_t0_b1
         let b2_16 := coarsenTruncListZ 4 44 (Kchunk 4 / 16) (limStage 4 6) k4_s0_t0_b2
         let b5 := runStage5_0_of_co 4 b1_4 (k4_s0_t0_s4.getD 1 [])
         let b6 := runStage6_0_of_co 4 b2_16 (k4_s0_t0_s4.getD 2 [])
         let b7 := runStage7_0_of_co 4 (k4_s0_t0_s3.getD 1 []) (k4_s0_t0_s4.getD 3 [])
         [combineStageMoms0 bp4.1 (stageMom0 4 1 k4_s0_t0_b1) (stageMom0 4 2 k4_s0_t0_b2)
           (m3.getD 0 0, m3.getD 1 0) (m4.getD 0 0, m4.getD 1 0)
           (stageMom0 4 5 b5) (stageMom0 4 6 b6) (stageMom0 4 7 b7)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p00_val : List (ℕ × ℕ) := p00_val_raw.1

theorem p00_val_emp : p00_val.isEmpty = false := by
  rw [show p00_val = p00_val_raw.1 from rfl, p00_val_raw.2, k4_s0_t0_s4_emp, cond_false_eq]; rfl

theorem p00_sound : PairSoundAt 4 0 0 p00_val := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have hsupp := atom_logBin_supp 4 (by decide)
  have hbd := scalar_bounds_all 4 (by decide)
  have hb1 : BlockStage0 4 0 1 k4_s0_t0_b1 := by
    rw [k4_s0_t0_b1_eq]; exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 4 0 2 k4_s0_t0_b2 := by
    rw [k4_s0_t0_b2_eq]; exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hs3 := stage3Out0_sound (by decide) hsupp hbd hb1 hb2
  have hs4 := stage4Out0_sound (by decide) hsupp hbd hb2
  rw [← k4_s0_t0_s3_eq] at hs3
  rw [← k4_s0_t0_s4_eq] at hs4
  have hb5 := stage5_1D_of_co_sound (by decide) hsupp hbd hb1 hs4.2.1 rfl hs4.2.2.1
  have hb6 := stage6_1D_of_co_sound (by decide) hsupp hbd hb2 hs4.2.1 rfl hs4.2.2.2.1
  have hb7 := stage7_1D_of_co_sound (by decide) hsupp hbd hs3.2.1 hs4.2.1 hs3.2.2 hs4.2.2.2.2.1
  have hm1 := stageMom0_sound (by decide) (by decide) hb1 (hlt28_4 1 (by decide))
  have hm2 := stageMom0_sound (by decide) (by decide) hb2 (hlt28_4 2 (by decide))
  have hm5 := stageMom0_sound (by decide) (by decide) hb5 (hlt28_4 5 (by decide))
  have hm6 := stageMom0_sound (by decide) (by decide) hb6 (hlt28_4 6 (by decide))
  have hm7 := stageMom0_sound (by decide) (by decide) hb7 (hlt28_4 7 (by decide))
  have hp := combineStageMoms0_sound (by decide) hsupp hm1 hm2 hs3.1 hs4.1 hm5 hm6 hm7 hlt28_4
  rw [show p00_val = p00_val_raw.1 from rfl, p00_val_raw.2, k4_s0_t0_s4_emp, cond_false_eq, bp4.2]
  exact hp


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s1_t0_b1_raw : {xs : List ℕ // xs = cond p00_val.isEmpty [] (mkB1_0 4 1 c1_4.1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s1_t0_b1 : List ℕ := k4_s1_t0_b1_raw.1

private theorem k4_s1_t0_b1_eq : k4_s1_t0_b1 = mkB1_0 4 1 c1_4.1 := by
  refine k4_s1_t0_b1_raw.2.trans ?_
  rw [p00_val_emp]; rfl

private theorem k4_s1_t0_b1_emp : k4_s1_t0_b1.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have h := (mkB1_0_sound (k := 4) (σ := 1) (by decide) (atom_logBin_supp 4 (by decide)) hrow hfit hget).1
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s1_t0_b1_eq, h]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s1_t0_b2_raw : {xs : List ℕ // xs = cond k4_s1_t0_b1.isEmpty [] (runStage2_0_trim 4 k4_s1_t0_b1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s1_t0_b2 : List ℕ := k4_s1_t0_b2_raw.1

private theorem k4_s1_t0_b2_eq : k4_s1_t0_b2 = runStage2_0_trim 4 k4_s1_t0_b1 := by
  refine k4_s1_t0_b2_raw.2.trans ?_
  rw [k4_s1_t0_b1_emp]; rfl

private theorem k4_s1_t0_b2_emp : k4_s1_t0_b2.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have hb1 : BlockStage0 4 1 1 k4_s1_t0_b1 := by
    rw [k4_s1_t0_b1_eq]
    exact mkB1_0_sound (by decide) (atom_logBin_supp 4 (by decide)) hrow hfit hget
  have hb2 := (stage2_0_trim_sound (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide)) hb1).1
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s1_t0_b2_eq, hb2]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s1_t0_s3_raw : {xs : List (List ℕ) // xs = cond k4_s1_t0_b2.isEmpty [] (stage3Out0 4 k4_s1_t0_b1 k4_s1_t0_b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s1_t0_s3 : List (List ℕ) := k4_s1_t0_s3_raw.1

private theorem k4_s1_t0_s3_eq : k4_s1_t0_s3 = stage3Out0 4 k4_s1_t0_b1 k4_s1_t0_b2 := by
  refine k4_s1_t0_s3_raw.2.trans ?_
  rw [k4_s1_t0_b2_emp]; rfl

private theorem k4_s1_t0_s3_emp : k4_s1_t0_s3.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s1_t0_s3_eq, stage3Out0_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s1_t0_s4_raw : {xs : List (List ℕ) // xs = cond k4_s1_t0_s3.isEmpty [] (stage4Out0 4 k4_s1_t0_b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s1_t0_s4 : List (List ℕ) := k4_s1_t0_s4_raw.1

private theorem k4_s1_t0_s4_eq : k4_s1_t0_s4 = stage4Out0 4 k4_s1_t0_b2 := by
  refine k4_s1_t0_s4_raw.2.trans ?_
  rw [k4_s1_t0_s3_emp]; rfl

private theorem k4_s1_t0_s4_emp : k4_s1_t0_s4.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s1_t0_s4_eq, stage4Out0_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p10_val_raw :
    {xs : List (ℕ × ℕ) //
      xs = cond k4_s1_t0_s4.isEmpty []
        (let m3 := k4_s1_t0_s3.getD 0 []
         let m4 := k4_s1_t0_s4.getD 0 []
         let b1_4 := coarsenTruncListZ 2 44 (Kchunk 4 / 4) (limStage 4 5) k4_s1_t0_b1
         let b2_16 := coarsenTruncListZ 4 44 (Kchunk 4 / 16) (limStage 4 6) k4_s1_t0_b2
         let b5 := runStage5_0_of_co 4 b1_4 (k4_s1_t0_s4.getD 1 [])
         let b6 := runStage6_0_of_co 4 b2_16 (k4_s1_t0_s4.getD 2 [])
         let b7 := runStage7_0_of_co 4 (k4_s1_t0_s3.getD 1 []) (k4_s1_t0_s4.getD 3 [])
         [combineStageMoms0 bp4.1 (stageMom0 4 1 k4_s1_t0_b1) (stageMom0 4 2 k4_s1_t0_b2)
           (m3.getD 0 0, m3.getD 1 0) (m4.getD 0 0, m4.getD 1 0)
           (stageMom0 4 5 b5) (stageMom0 4 6 b6) (stageMom0 4 7 b7)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p10_val : List (ℕ × ℕ) := p10_val_raw.1

theorem p10_val_emp : p10_val.isEmpty = false := by
  rw [show p10_val = p10_val_raw.1 from rfl, p10_val_raw.2, k4_s1_t0_s4_emp, cond_false_eq]; rfl

theorem p10_sound : PairSoundAt 4 1 0 p10_val := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have hsupp := atom_logBin_supp 4 (by decide)
  have hbd := scalar_bounds_all 4 (by decide)
  have hb1 : BlockStage0 4 1 1 k4_s1_t0_b1 := by
    rw [k4_s1_t0_b1_eq]; exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 4 1 2 k4_s1_t0_b2 := by
    rw [k4_s1_t0_b2_eq]; exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hs3 := stage3Out0_sound (by decide) hsupp hbd hb1 hb2
  have hs4 := stage4Out0_sound (by decide) hsupp hbd hb2
  rw [← k4_s1_t0_s3_eq] at hs3
  rw [← k4_s1_t0_s4_eq] at hs4
  have hb5 := stage5_1D_of_co_sound (by decide) hsupp hbd hb1 hs4.2.1 rfl hs4.2.2.1
  have hb6 := stage6_1D_of_co_sound (by decide) hsupp hbd hb2 hs4.2.1 rfl hs4.2.2.2.1
  have hb7 := stage7_1D_of_co_sound (by decide) hsupp hbd hs3.2.1 hs4.2.1 hs3.2.2 hs4.2.2.2.2.1
  have hm1 := stageMom0_sound (by decide) (by decide) hb1 (hlt28_4 1 (by decide))
  have hm2 := stageMom0_sound (by decide) (by decide) hb2 (hlt28_4 2 (by decide))
  have hm5 := stageMom0_sound (by decide) (by decide) hb5 (hlt28_4 5 (by decide))
  have hm6 := stageMom0_sound (by decide) (by decide) hb6 (hlt28_4 6 (by decide))
  have hm7 := stageMom0_sound (by decide) (by decide) hb7 (hlt28_4 7 (by decide))
  have hp := combineStageMoms0_sound (by decide) hsupp hm1 hm2 hs3.1 hs4.1 hm5 hm6 hm7 hlt28_4
  rw [show p10_val = p10_val_raw.1 from rfl, p10_val_raw.2, k4_s1_t0_s4_emp, cond_false_eq, bp4.2]
  exact hp


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s0_t1_b1_raw : {xs : List (List ℕ) // xs = cond p10_val.isEmpty [] (mkB1_pos 4 0 1 c1_4.1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s0_t1_b1 : List (List ℕ) := k4_s0_t1_b1_raw.1

private theorem k4_s0_t1_b1_eq : k4_s0_t1_b1 = mkB1_pos 4 0 1 c1_4.1 := by
  refine k4_s0_t1_b1_raw.2.trans ?_
  rw [p10_val_emp]; rfl

private theorem k4_s0_t1_b1_emp : k4_s0_t1_b1.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have h := (mkB1_pos_sound (k := 4) (σ := 0) (t := 1) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) hrow hfit hget).1
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s0_t1_b1_eq, h]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s0_t1_b2_raw : {xs : List (List ℕ) // xs = cond k4_s0_t1_b1.isEmpty [] (runStage2_pos_trim 4 1 k4_s0_t1_b1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s0_t1_b2 : List (List ℕ) := k4_s0_t1_b2_raw.1

private theorem k4_s0_t1_b2_eq : k4_s0_t1_b2 = runStage2_pos_trim 4 1 k4_s0_t1_b1 := by
  refine k4_s0_t1_b2_raw.2.trans ?_
  rw [k4_s0_t1_b1_emp]; rfl

private theorem k4_s0_t1_b2_emp : k4_s0_t1_b2.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have hb1 : BlockStagePos 4 0 1 1 k4_s0_t1_b1 := by
    rw [k4_s0_t1_b1_eq]
    exact mkB1_pos_sound (by decide) (by decide) (atom_logBin_supp 4 (by decide)) hrow hfit hget
  have hb2 := (stage2_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide)) hb1).1
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s0_t1_b2_eq, hb2]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s0_t1_s3_raw : {xs : List (List ℕ) // xs = cond k4_s0_t1_b2.isEmpty [] (stage3OutPos 4 1 k4_s0_t1_b1 k4_s0_t1_b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s0_t1_s3 : List (List ℕ) := k4_s0_t1_s3_raw.1

private theorem k4_s0_t1_s3_eq : k4_s0_t1_s3 = stage3OutPos 4 1 k4_s0_t1_b1 k4_s0_t1_b2 := by
  refine k4_s0_t1_s3_raw.2.trans ?_
  rw [k4_s0_t1_b2_emp]; rfl

private theorem k4_s0_t1_s3_emp : k4_s0_t1_s3.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s0_t1_s3_eq]
  exact stage3OutPos_len _ _ _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s0_t1_s4_raw : {xs : List (List (List ℕ)) // xs = cond k4_s0_t1_s3.isEmpty [] (stage4OutPos 4 1 k4_s0_t1_b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s0_t1_s4 : List (List (List ℕ)) := k4_s0_t1_s4_raw.1

private theorem k4_s0_t1_s4_eq : k4_s0_t1_s4 = stage4OutPos 4 1 k4_s0_t1_b2 := by
  refine k4_s0_t1_s4_raw.2.trans ?_
  rw [k4_s0_t1_s3_emp]; rfl

private theorem k4_s0_t1_s4_emp : k4_s0_t1_s4.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s0_t1_s4_eq, stage4OutPos_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p01_val_raw :
    {xs : List (ℕ × ℕ) //
      xs = cond k4_s0_t1_s4.isEmpty []
        (let b1_4 := coarsenTruncVecZ 2 44 (Kchunk 4 / 4) (limStage 4 5) k4_s0_t1_b1
         let b2_16 := coarsenTruncVecZ 4 44 (Kchunk 4 / 16) (limStage 4 6) k4_s0_t1_b2
         let b5 := runStage5_pos_of_co 4 1 b1_4 (k4_s0_t1_s4.getD 1 [])
         let b6 := runStage6_pos_of_co 4 1 b2_16 (k4_s0_t1_s4.getD 2 [])
         let b7 := runStage7_pos_of_co 4 1 (k4_s0_t1_s3.tail) (k4_s0_t1_s4.getD 3 [])
         combineFlatMomsPos 1 bp4.1
           (stageMomPosRange 4 1 0 1 k4_s0_t1_b1)
           (stageMomPosRange 4 2 0 1 k4_s0_t1_b2)
           (k4_s0_t1_s3.getD 0 [])
           ((k4_s0_t1_s4.getD 0 []).getD 0 [])
           (stageMomPosRange 4 5 0 1 b5)
           (stageMomPosRange 4 6 0 1 b6)
           (stageMomPosRange 4 7 0 1 b7))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p01_val : List (ℕ × ℕ) := p01_val_raw.1

theorem p01_val_emp : p01_val.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [show p01_val = p01_val_raw.1 from rfl, p01_val_raw.2, k4_s0_t1_s4_emp, cond_false_eq]
  simp only [combineFlatMomsPos, List.length_map, List.length_range]
  exact Nat.two_pow_pos _

theorem p01_sound : PairSoundAt 4 0 1 p01_val := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have hsupp := atom_logBin_supp 4 (by decide)
  have hbd := scalar_bounds_all 4 (by decide)
  have hb1 : BlockStagePos 4 0 1 1 k4_s0_t1_b1 := by
    rw [k4_s0_t1_b1_eq]; exact mkB1_pos_sound (by decide) (by decide) hsupp hrow hfit hget
  have hb2 : BlockStagePos 4 0 1 2 k4_s0_t1_b2 := by
    rw [k4_s0_t1_b2_eq]; exact stage2_pos_trim_sound (by decide) (by decide) (by decide) hsupp hbd hb1
  have hs3 := stage3OutPos_sound (by decide) (by decide) (by decide) hsupp hbd hb1 hb2
  have hs4 := stage4OutPos_sound (by decide) (by decide) (by decide) hsupp hbd hb2
  rw [← k4_s0_t1_s3_eq] at hs3
  rw [← k4_s0_t1_s4_eq] at hs4
  have hb5 := stage5Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd hb1 hs4.2.1 rfl hs4.2.2.1
  have hb6 := stage6Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd hb2 hs4.2.1 rfl hs4.2.2.2.1
  have hb7 := stage7Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd hs3.2.1 hs4.2.1 hs3.2.2 hs4.2.2.2.2
  have hm1 := stageMomPosRange_sound (k := 4) (σ := 0) (t := 1) (p := 1) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 1) (by decide) hb1 (hlt28_4 1 (by decide))
  simp only [Nat.zero_add] at hm1
  have hm2 := stageMomPosRange_sound (k := 4) (σ := 0) (t := 1) (p := 2) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 1) (by decide) hb2 (hlt28_4 2 (by decide))
  simp only [Nat.zero_add] at hm2
  have hm5 := stageMomPosRange_sound (k := 4) (σ := 0) (t := 1) (p := 5) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 1) (by decide) hb5 (hlt28_4 5 (by decide))
  simp only [Nat.zero_add] at hm5
  have hm6 := stageMomPosRange_sound (k := 4) (σ := 0) (t := 1) (p := 6) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 1) (by decide) hb6 (hlt28_4 6 (by decide))
  simp only [Nat.zero_add] at hm6
  have hm7 := stageMomPosRange_sound (k := 4) (σ := 0) (t := 1) (p := 7) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 1) (by decide) hb7 (hlt28_4 7 (by decide))
  simp only [Nat.zero_add] at hm7
  have hp := combineFlatMomsPos_sound (by decide) (by decide) (by decide) hsupp hm1 hm2 hs3.1 hs4.1 hm5 hm6 hm7 hlt28_4
  rw [show p01_val = p01_val_raw.1 from rfl, p01_val_raw.2, k4_s0_t1_s4_emp, cond_false_eq, bp4.2]
  exact hp


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s1_t1_b1_raw : {xs : List (List ℕ) // xs = cond p01_val.isEmpty [] (mkB1_pos 4 1 1 c1_4.1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s1_t1_b1 : List (List ℕ) := k4_s1_t1_b1_raw.1

private theorem k4_s1_t1_b1_eq : k4_s1_t1_b1 = mkB1_pos 4 1 1 c1_4.1 := by
  refine k4_s1_t1_b1_raw.2.trans ?_
  rw [p01_val_emp]; rfl

private theorem k4_s1_t1_b1_emp : k4_s1_t1_b1.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have h := (mkB1_pos_sound (k := 4) (σ := 1) (t := 1) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) hrow hfit hget).1
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s1_t1_b1_eq, h]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s1_t1_b2_raw : {xs : List (List ℕ) // xs = cond k4_s1_t1_b1.isEmpty [] (runStage2_pos_trim 4 1 k4_s1_t1_b1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s1_t1_b2 : List (List ℕ) := k4_s1_t1_b2_raw.1

private theorem k4_s1_t1_b2_eq : k4_s1_t1_b2 = runStage2_pos_trim 4 1 k4_s1_t1_b1 := by
  refine k4_s1_t1_b2_raw.2.trans ?_
  rw [k4_s1_t1_b1_emp]; rfl

private theorem k4_s1_t1_b2_emp : k4_s1_t1_b2.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have hb1 : BlockStagePos 4 1 1 1 k4_s1_t1_b1 := by
    rw [k4_s1_t1_b1_eq]
    exact mkB1_pos_sound (by decide) (by decide) (atom_logBin_supp 4 (by decide)) hrow hfit hget
  have hb2 := (stage2_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide)) hb1).1
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s1_t1_b2_eq, hb2]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s1_t1_s3_raw : {xs : List (List ℕ) // xs = cond k4_s1_t1_b2.isEmpty [] (stage3OutPos 4 1 k4_s1_t1_b1 k4_s1_t1_b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s1_t1_s3 : List (List ℕ) := k4_s1_t1_s3_raw.1

private theorem k4_s1_t1_s3_eq : k4_s1_t1_s3 = stage3OutPos 4 1 k4_s1_t1_b1 k4_s1_t1_b2 := by
  refine k4_s1_t1_s3_raw.2.trans ?_
  rw [k4_s1_t1_b2_emp]; rfl

private theorem k4_s1_t1_s3_emp : k4_s1_t1_s3.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s1_t1_s3_eq]
  exact stage3OutPos_len _ _ _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k4_s1_t1_s4_raw : {xs : List (List (List ℕ)) // xs = cond k4_s1_t1_s3.isEmpty [] (stage4OutPos 4 1 k4_s1_t1_b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k4_s1_t1_s4 : List (List (List ℕ)) := k4_s1_t1_s4_raw.1

private theorem k4_s1_t1_s4_eq : k4_s1_t1_s4 = stage4OutPos 4 1 k4_s1_t1_b2 := by
  refine k4_s1_t1_s4_raw.2.trans ?_
  rw [k4_s1_t1_s3_emp]; rfl

private theorem k4_s1_t1_s4_emp : k4_s1_t1_s4.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k4_s1_t1_s4_eq, stage4OutPos_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p11_val_raw :
    {xs : List (ℕ × ℕ) //
      xs = cond k4_s1_t1_s4.isEmpty []
        (let b1_4 := coarsenTruncVecZ 2 44 (Kchunk 4 / 4) (limStage 4 5) k4_s1_t1_b1
         let b2_16 := coarsenTruncVecZ 4 44 (Kchunk 4 / 16) (limStage 4 6) k4_s1_t1_b2
         let b5 := runStage5_pos_of_co 4 1 b1_4 (k4_s1_t1_s4.getD 1 [])
         let b6 := runStage6_pos_of_co 4 1 b2_16 (k4_s1_t1_s4.getD 2 [])
         let b7 := runStage7_pos_of_co 4 1 (k4_s1_t1_s3.tail) (k4_s1_t1_s4.getD 3 [])
         combineFlatMomsPos 1 bp4.1
           (stageMomPosRange 4 1 0 1 k4_s1_t1_b1)
           (stageMomPosRange 4 2 0 1 k4_s1_t1_b2)
           (k4_s1_t1_s3.getD 0 [])
           ((k4_s1_t1_s4.getD 0 []).getD 0 [])
           (stageMomPosRange 4 5 0 1 b5)
           (stageMomPosRange 4 6 0 1 b6)
           (stageMomPosRange 4 7 0 1 b7))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p11_val : List (ℕ × ℕ) := p11_val_raw.1

theorem p11_val_emp : p11_val.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [show p11_val = p11_val_raw.1 from rfl, p11_val_raw.2, k4_s1_t1_s4_emp, cond_false_eq]
  simp only [combineFlatMomsPos, List.length_map, List.length_range]
  exact Nat.two_pow_pos _

theorem p11_sound : PairSoundAt 4 1 1 p11_val := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have hsupp := atom_logBin_supp 4 (by decide)
  have hbd := scalar_bounds_all 4 (by decide)
  have hb1 : BlockStagePos 4 1 1 1 k4_s1_t1_b1 := by
    rw [k4_s1_t1_b1_eq]; exact mkB1_pos_sound (by decide) (by decide) hsupp hrow hfit hget
  have hb2 : BlockStagePos 4 1 1 2 k4_s1_t1_b2 := by
    rw [k4_s1_t1_b2_eq]; exact stage2_pos_trim_sound (by decide) (by decide) (by decide) hsupp hbd hb1
  have hs3 := stage3OutPos_sound (by decide) (by decide) (by decide) hsupp hbd hb1 hb2
  have hs4 := stage4OutPos_sound (by decide) (by decide) (by decide) hsupp hbd hb2
  rw [← k4_s1_t1_s3_eq] at hs3
  rw [← k4_s1_t1_s4_eq] at hs4
  have hb5 := stage5Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd hb1 hs4.2.1 rfl hs4.2.2.1
  have hb6 := stage6Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd hb2 hs4.2.1 rfl hs4.2.2.2.1
  have hb7 := stage7Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd hs3.2.1 hs4.2.1 hs3.2.2 hs4.2.2.2.2
  have hm1 := stageMomPosRange_sound (k := 4) (σ := 1) (t := 1) (p := 1) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 1) (by decide) hb1 (hlt28_4 1 (by decide))
  simp only [Nat.zero_add] at hm1
  have hm2 := stageMomPosRange_sound (k := 4) (σ := 1) (t := 1) (p := 2) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 1) (by decide) hb2 (hlt28_4 2 (by decide))
  simp only [Nat.zero_add] at hm2
  have hm5 := stageMomPosRange_sound (k := 4) (σ := 1) (t := 1) (p := 5) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 1) (by decide) hb5 (hlt28_4 5 (by decide))
  simp only [Nat.zero_add] at hm5
  have hm6 := stageMomPosRange_sound (k := 4) (σ := 1) (t := 1) (p := 6) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 1) (by decide) hb6 (hlt28_4 6 (by decide))
  simp only [Nat.zero_add] at hm6
  have hm7 := stageMomPosRange_sound (k := 4) (σ := 1) (t := 1) (p := 7) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 1) (by decide) hb7 (hlt28_4 7 (by decide))
  simp only [Nat.zero_add] at hm7
  have hp := combineFlatMomsPos_sound (by decide) (by decide) (by decide) hsupp hm1 hm2 hs3.1 hs4.1 hm5 hm6 hm7 hlt28_4
  rw [show p11_val = p11_val_raw.1 from rfl, p11_val_raw.2, k4_s1_t1_s4_emp, cond_false_eq, bp4.2]
  exact hp


end Ap2PowK4T01
end
