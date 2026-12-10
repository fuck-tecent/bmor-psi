import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.BpAll
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T3B1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T3B2s1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T3B34s1

noncomputable section
namespace Ap2PowK3T3Ends1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowBpAll Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

private theorem hlt28_3 :
    ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS 3 p, stageFn 3 p m < 2 ^ 28 :=
  fun p hp m hm => (scalar_bounds_all 3 (by decide)).stage_lt p (by clear hm; revert p hp; decide) m hm

private theorem split_ch_sound {p : ℕ}
    (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    {xs : List (List ℕ)} (hxs : BlockStagePos 3 1 3 p xs)
    {lo hi : List ℕ}
    (hlo : lo = stageMomPosRange 3 p 0 2 xs)
    (hhi : hi = stageMomPosRange 3 p 2 2 xs) :
    ∀ u < 2 ^ (3 - 1), StageMomPosChSound 3 1 3 p u
      ((lo ++ hi).getD (2 * u) 0, (lo ++ hi).getD (2 * u + 1) 0) := by
  intro u hu
  rw [hlo, hhi]
  have hlen : (stageMomPosRange 3 p 0 2 xs).length = 2 * 2 := stageMomPosRange_len 3 p 0 2 xs
  have h28 := hlt28_3 p hp
  by_cases hlt : u < 2
  · have h1 : 2 * u < (stageMomPosRange 3 p 0 2 xs).length := by omega
    have h2 : 2 * u + 1 < (stageMomPosRange 3 p 0 2 xs).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h1, List.getElem?_append_left h2]
    have h := stageMomPosRange_sound (k := 3) (σ := 1) (t := 3) (by decide) (by decide) (by decide) hp
      (u0 := 0) (len := 2) (by decide) hxs h28 u hlt
    simp only [List.getD_eq_getElem?_getD, Nat.zero_add] at h
    exact h
  · have hu' : u - 2 < 2 := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
    rw [show 2 * u - 2 * 2 = 2 * (u - 2) by omega, show 2 * u + 1 - 2 * 2 = 2 * (u - 2) + 1 by omega]
    have h := stageMomPosRange_sound (k := 3) (σ := 1) (t := 3) (by decide) (by decide) (by decide) hp
      (u0 := 2) (len := 2) (by decide) hxs h28 (u - 2) hu'
    simp only [List.getD_eq_getElem?_getD, show 2 + (u - 2) = u by omega] at h
    exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b1_4_raw : {xs : List (List ℕ) // xs = coarsenTruncVecZ 2 44 (Kchunk 3 / 4) (limStage 3 5) Ap2PowK3T3B1.b1_s1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b1_4 : List (List ℕ) := b1_4_raw.1

private theorem b1_4_eq : b1_4 = coarsenTruncVecZ 2 44 (Kchunk 3 / 4) (limStage 3 5) Ap2PowK3T3B1.b1_s1 := by
  exact b1_4_raw.2

private theorem b1_4_emp : b1_4.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b1_4_eq, coarsenTruncVecZ_len, Ap2PowK3T3B1.b1_s1_sound.1]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m1_lo_raw : {xs : List ℕ // xs = cond b1_4.isEmpty [] (stageMomPosRange 3 1 0 2 Ap2PowK3T3B1.b1_s1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m1_lo : List ℕ := m1_lo_raw.1

private theorem m1_lo_eq : m1_lo = stageMomPosRange 3 1 0 2 Ap2PowK3T3B1.b1_s1 := by
  refine m1_lo_raw.2.trans ?_
  rw [b1_4_emp]; rfl

private theorem m1_lo_emp : m1_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m1_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m1_hi_raw : {xs : List ℕ // xs = cond m1_lo.isEmpty [] (stageMomPosRange 3 1 2 2 Ap2PowK3T3B1.b1_s1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m1_hi : List ℕ := m1_hi_raw.1

private theorem m1_hi_eq : m1_hi = stageMomPosRange 3 1 2 2 Ap2PowK3T3B1.b1_s1 := by
  refine m1_hi_raw.2.trans ?_
  rw [m1_lo_emp]; rfl

private theorem m1_hi_emp : m1_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m1_hi_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b4_4_raw : {xs : List (List ℕ) // xs = cond m1_hi.isEmpty [] (coarsenTruncVecZ 2 44 (Kchunk 3 / 4) (limStage 3 5) Ap2PowK3T3B34s1.b4)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b4_4 : List (List ℕ) := b4_4_raw.1

private theorem b4_4_eq : b4_4 = coarsenTruncVecZ 2 44 (Kchunk 3 / 4) (limStage 3 5) Ap2PowK3T3B34s1.b4 := by
  refine b4_4_raw.2.trans ?_
  rw [m1_hi_emp]; rfl

private theorem b4_4_emp : b4_4.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b4_4_eq, coarsenTruncVecZ_len, Ap2PowK3T3B34s1.b4_sound.1]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m2_lo_raw : {xs : List ℕ // xs = cond b4_4.isEmpty [] (stageMomPosRange 3 2 0 2 Ap2PowK3T3B2s1.b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m2_lo : List ℕ := m2_lo_raw.1

private theorem m2_lo_eq : m2_lo = stageMomPosRange 3 2 0 2 Ap2PowK3T3B2s1.b2 := by
  refine m2_lo_raw.2.trans ?_
  rw [b4_4_emp]; rfl

private theorem m2_lo_emp : m2_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m2_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m2_hi_raw : {xs : List ℕ // xs = cond m2_lo.isEmpty [] (stageMomPosRange 3 2 2 2 Ap2PowK3T3B2s1.b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m2_hi : List ℕ := m2_hi_raw.1

private theorem m2_hi_eq : m2_hi = stageMomPosRange 3 2 2 2 Ap2PowK3T3B2s1.b2 := by
  refine m2_hi_raw.2.trans ?_
  rw [m2_lo_emp]; rfl

private theorem m2_hi_emp : m2_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m2_hi_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b2_16_raw : {xs : List (List ℕ) // xs = cond m2_hi.isEmpty [] (coarsenTruncVecZ 4 44 (Kchunk 3 / 16) (limStage 3 6) Ap2PowK3T3B2s1.b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b2_16 : List (List ℕ) := b2_16_raw.1

private theorem b2_16_eq : b2_16 = coarsenTruncVecZ 4 44 (Kchunk 3 / 16) (limStage 3 6) Ap2PowK3T3B2s1.b2 := by
  refine b2_16_raw.2.trans ?_
  rw [m2_hi_emp]; rfl

private theorem b2_16_emp : b2_16.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b2_16_eq, coarsenTruncVecZ_len, Ap2PowK3T3B2s1.b2_sound.1]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m3_lo_raw : {xs : List ℕ // xs = cond b2_16.isEmpty [] (stageMomPosRange 3 3 0 2 Ap2PowK3T3B34s1.b3)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m3_lo : List ℕ := m3_lo_raw.1

private theorem m3_lo_eq : m3_lo = stageMomPosRange 3 3 0 2 Ap2PowK3T3B34s1.b3 := by
  refine m3_lo_raw.2.trans ?_
  rw [b2_16_emp]; rfl

private theorem m3_lo_emp : m3_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m3_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m3_hi_raw : {xs : List ℕ // xs = cond m3_lo.isEmpty [] (stageMomPosRange 3 3 2 2 Ap2PowK3T3B34s1.b3)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m3_hi : List ℕ := m3_hi_raw.1

private theorem m3_hi_eq : m3_hi = stageMomPosRange 3 3 2 2 Ap2PowK3T3B34s1.b3 := by
  refine m3_hi_raw.2.trans ?_
  rw [m3_lo_emp]; rfl

private theorem m3_hi_emp : m3_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m3_hi_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b4_16_raw : {xs : List (List ℕ) // xs = cond m3_hi.isEmpty [] (coarsenTruncVecZ 4 44 (Kchunk 3 / 16) (limStage 3 6) Ap2PowK3T3B34s1.b4)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b4_16 : List (List ℕ) := b4_16_raw.1

private theorem b4_16_eq : b4_16 = coarsenTruncVecZ 4 44 (Kchunk 3 / 16) (limStage 3 6) Ap2PowK3T3B34s1.b4 := by
  refine b4_16_raw.2.trans ?_
  rw [m3_hi_emp]; rfl

private theorem b4_16_emp : b4_16.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b4_16_eq, coarsenTruncVecZ_len, Ap2PowK3T3B34s1.b4_sound.1]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m4_lo_raw : {xs : List ℕ // xs = cond b4_16.isEmpty [] (stageMomPosRange 3 4 0 2 Ap2PowK3T3B34s1.b4)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m4_lo : List ℕ := m4_lo_raw.1

private theorem m4_lo_eq : m4_lo = stageMomPosRange 3 4 0 2 Ap2PowK3T3B34s1.b4 := by
  refine m4_lo_raw.2.trans ?_
  rw [b4_16_emp]; rfl

private theorem m4_lo_emp : m4_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m4_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m4_hi_raw : {xs : List ℕ // xs = cond m4_lo.isEmpty [] (stageMomPosRange 3 4 2 2 Ap2PowK3T3B34s1.b4)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m4_hi : List ℕ := m4_hi_raw.1

private theorem m4_hi_eq : m4_hi = stageMomPosRange 3 4 2 2 Ap2PowK3T3B34s1.b4 := by
  refine m4_hi_raw.2.trans ?_
  rw [m4_lo_emp]; rfl

private theorem m4_hi_emp : m4_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m4_hi_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b3_64_raw : {xs : List (List ℕ) // xs = cond m4_hi.isEmpty [] (coarsenTruncVecZ 6 44 (Kchunk 3 / 64) (limStage 3 7) Ap2PowK3T3B34s1.b3)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b3_64 : List (List ℕ) := b3_64_raw.1

private theorem b3_64_eq : b3_64 = coarsenTruncVecZ 6 44 (Kchunk 3 / 64) (limStage 3 7) Ap2PowK3T3B34s1.b3 := by
  refine b3_64_raw.2.trans ?_
  rw [m4_hi_emp]; rfl

private theorem b3_64_emp : b3_64.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b3_64_eq, coarsenTruncVecZ_len, Ap2PowK3T3B34s1.b3_sound.1]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m5_raw : {xs : List ℕ // xs = cond b3_64.isEmpty [] (stageMomPosRange 3 5 0 4 (runStage5_pos_of_co 3 3 b1_4 b4_4))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m5 : List ℕ := m5_raw.1

private theorem m5_eq : m5 = stageMomPosRange 3 5 0 4 (runStage5_pos_of_co 3 3 b1_4 b4_4) := by
  refine m5_raw.2.trans ?_
  rw [b3_64_emp]; rfl

private theorem m5_emp : m5.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m5_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b4_64_raw : {xs : List (List ℕ) // xs = cond m5.isEmpty [] (coarsenTruncVecZ 6 44 (Kchunk 3 / 64) (limStage 3 7) Ap2PowK3T3B34s1.b4)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b4_64 : List (List ℕ) := b4_64_raw.1

private theorem b4_64_eq : b4_64 = coarsenTruncVecZ 6 44 (Kchunk 3 / 64) (limStage 3 7) Ap2PowK3T3B34s1.b4 := by
  refine b4_64_raw.2.trans ?_
  rw [m5_emp]; rfl

private theorem b4_64_emp : b4_64.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b4_64_eq, coarsenTruncVecZ_len, Ap2PowK3T3B34s1.b4_sound.1]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m6_raw : {xs : List ℕ // xs = cond b4_64.isEmpty [] (stageMomPosRange 3 6 0 4 (runStage6_pos_of_co 3 3 b2_16 b4_16))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m6 : List ℕ := m6_raw.1

private theorem m6_eq : m6 = stageMomPosRange 3 6 0 4 (runStage6_pos_of_co 3 3 b2_16 b4_16) := by
  refine m6_raw.2.trans ?_
  rw [b4_64_emp]; rfl

private theorem m6_emp : m6.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m6_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m7_raw : {xs : List ℕ // xs = cond m6.isEmpty [] (stageMomPosRange 3 7 0 4 (runStage7_pos_of_co 3 3 b3_64 b4_64))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m7 : List ℕ := m7_raw.1

private theorem m7_eq : m7 = stageMomPosRange 3 7 0 4 (runStage7_pos_of_co 3 3 b3_64 b4_64) := by
  refine m7_raw.2.trans ?_
  rw [m6_emp]; rfl

private theorem m7_emp : m7.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m7_eq, stageMomPosRange_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p13_val_raw : {xs : List (ℕ × ℕ) // xs = cond m7.isEmpty []
    (combineFlatMomsPos 3 bp3.1 (m1_lo ++ m1_hi) (m2_lo ++ m2_hi) (m3_lo ++ m3_hi)
      (m4_lo ++ m4_hi) m5 m6 m7)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p13_val : List (ℕ × ℕ) := p13_val_raw.1

theorem p13_sound : PairSoundAt 3 1 3 p13_val := by
  have hsupp := atom_logBin_supp 3 (by decide)
  have hbd := scalar_bounds_all 3 (by decide)
  have hb5 := stage5Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd Ap2PowK3T3B1.b1_s1_sound Ap2PowK3T3B34s1.b4_sound b1_4_eq b4_4_eq
  have hb6 := stage6Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd Ap2PowK3T3B2s1.b2_sound Ap2PowK3T3B34s1.b4_sound b2_16_eq b4_16_eq
  have hb7 := stage7Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd Ap2PowK3T3B34s1.b3_sound Ap2PowK3T3B34s1.b4_sound b3_64_eq b4_64_eq
  have hm1 := split_ch_sound (by decide) Ap2PowK3T3B1.b1_s1_sound m1_lo_eq m1_hi_eq
  have hm2 := split_ch_sound (by decide) Ap2PowK3T3B2s1.b2_sound m2_lo_eq m2_hi_eq
  have hm3 := split_ch_sound (by decide) Ap2PowK3T3B34s1.b3_sound m3_lo_eq m3_hi_eq
  have hm4 := split_ch_sound (by decide) Ap2PowK3T3B34s1.b4_sound m4_lo_eq m4_hi_eq
  have hm5 := stageMomPosRange_sound (k := 3) (σ := 1) (t := 3) (p := 5) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 4) (by decide) hb5 (hlt28_3 5 (by decide))
  simp only [Nat.zero_add] at hm5
  have hm6 := stageMomPosRange_sound (k := 3) (σ := 1) (t := 3) (p := 6) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 4) (by decide) hb6 (hlt28_3 6 (by decide))
  simp only [Nat.zero_add] at hm6
  have hm7 := stageMomPosRange_sound (k := 3) (σ := 1) (t := 3) (p := 7) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 4) (by decide) hb7 (hlt28_3 7 (by decide))
  simp only [Nat.zero_add] at hm7
  have hp := combineFlatMomsPos_sound (by decide) (by decide) (by decide) hsupp
    hm1 hm2 hm3 hm4 hm5 hm6 hm7 hlt28_3
  rw [show p13_val = p13_val_raw.1 from rfl, p13_val_raw.2, m7_emp, cond_false_eq, bp3.2, m5_eq, m6_eq, m7_eq]
  exact hp

end Ap2PowK3T3Ends1
end
