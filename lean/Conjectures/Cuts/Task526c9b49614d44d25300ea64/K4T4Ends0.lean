import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.BpAll
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B2s0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B3s0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B4s0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4Co0

noncomputable section
namespace Ap2PowK4T4Ends0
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

private theorem split_ch_sound {p : ℕ}
    (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    {xs : List (List ℕ)} (hxs : BlockStagePos 4 0 4 p xs)
    {lo hi : List ℕ}
    (hlo : lo = stageMomPosRange 4 p 0 4 xs)
    (hhi : hi = stageMomPosRange 4 p 4 4 xs) :
    ∀ u < 2 ^ (4 - 1), StageMomPosChSound 4 0 4 p u
      ((lo ++ hi).getD (2 * u) 0, (lo ++ hi).getD (2 * u + 1) 0) := by
  intro u hu
  rw [hlo, hhi]
  have hlen : (stageMomPosRange 4 p 0 4 xs).length = 2 * 4 := stageMomPosRange_len 4 p 0 4 xs
  have h28 := hlt28_4 p hp
  by_cases hlt : u < 4
  · have h1 : 2 * u < (stageMomPosRange 4 p 0 4 xs).length := by omega
    have h2 : 2 * u + 1 < (stageMomPosRange 4 p 0 4 xs).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h1, List.getElem?_append_left h2]
    have h := stageMomPosRange_sound (k := 4) (σ := 0) (t := 4) (by decide) (by decide) (by decide) hp
      (u0 := 0) (len := 4) (by decide) hxs h28 u hlt
    simp only [List.getD_eq_getElem?_getD, Nat.zero_add] at h
    exact h
  · have hu' : u - 4 < 4 := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
    rw [show 2 * u - 2 * 4 = 2 * (u - 4) by omega, show 2 * u + 1 - 2 * 4 = 2 * (u - 4) + 1 by omega]
    have h := stageMomPosRange_sound (k := 4) (σ := 0) (t := 4) (by decide) (by decide) (by decide) hp
      (u0 := 4) (len := 4) (by decide) hxs h28 (u - 4) hu'
    simp only [List.getD_eq_getElem?_getD, show 4 + (u - 4) = u by omega] at h
    exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b5_raw : {xs : List (List ℕ) // xs = runStage5_pos_of_co 4 4 Ap2PowK4T4Co0.b1_4 Ap2PowK4T4Co0.b4_4} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b5 : List (List ℕ) := b5_raw.1

private theorem hb5 : BlockStagePos 4 0 4 5 b5 := by
  rw [show b5 = b5_raw.1 from rfl, b5_raw.2]
  exact stage5Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide)) Ap2PowK4T4B1.b1_s0_sound Ap2PowK4T4B4s0.b4_sound Ap2PowK4T4Co0.b1_4_eq Ap2PowK4T4Co0.b4_4_eq

private theorem b5_emp : b5.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [hb5.1]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b6_raw : {xs : List (List ℕ) // xs = cond b5.isEmpty [] (runStage6_pos_of_co 4 4 Ap2PowK4T4Co0.b2_16 Ap2PowK4T4Co0.b4_16)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b6 : List (List ℕ) := b6_raw.1

private theorem hb6 : BlockStagePos 4 0 4 6 b6 := by
  rw [show b6 = b6_raw.1 from rfl, b6_raw.2, b5_emp, cond_false_eq]
  exact stage6Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide)) Ap2PowK4T4B2s0.b2_sound Ap2PowK4T4B4s0.b4_sound Ap2PowK4T4Co0.b2_16_eq Ap2PowK4T4Co0.b4_16_eq

private theorem b6_emp : b6.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [hb6.1]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b7_raw : {xs : List (List ℕ) // xs = cond b6.isEmpty [] (runStage7_pos_of_co 4 4 Ap2PowK4T4Co0.b3_64 Ap2PowK4T4Co0.b4_64)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b7 : List (List ℕ) := b7_raw.1

private theorem hb7 : BlockStagePos 4 0 4 7 b7 := by
  rw [show b7 = b7_raw.1 from rfl, b7_raw.2, b6_emp, cond_false_eq]
  exact stage7Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide)) Ap2PowK4T4B3s0.b3_sound Ap2PowK4T4B4s0.b4_sound Ap2PowK4T4Co0.b3_64_eq Ap2PowK4T4Co0.b4_64_eq

private theorem b7_emp : b7.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [hb7.1]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m1_lo_raw : {xs : List ℕ // xs = cond b7.isEmpty [] (stageMomPosRange 4 1 0 4 Ap2PowK4T4B1.b1_s0)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m1_lo : List ℕ := m1_lo_raw.1

private theorem m1_lo_eq : m1_lo = stageMomPosRange 4 1 0 4 Ap2PowK4T4B1.b1_s0 := by
  refine m1_lo_raw.2.trans ?_
  rw [b7_emp]; rfl

private theorem m1_lo_emp : m1_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m1_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m1_hi_raw : {xs : List ℕ // xs = cond m1_lo.isEmpty [] (stageMomPosRange 4 1 4 4 Ap2PowK4T4B1.b1_s0)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m1_hi : List ℕ := m1_hi_raw.1

private theorem m1_hi_eq : m1_hi = stageMomPosRange 4 1 4 4 Ap2PowK4T4B1.b1_s0 := by
  refine m1_hi_raw.2.trans ?_
  rw [m1_lo_emp]; rfl

private theorem m1_hi_emp : m1_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m1_hi_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m2_lo_raw : {xs : List ℕ // xs = cond m1_hi.isEmpty [] (stageMomPosRange 4 2 0 4 Ap2PowK4T4B2s0.b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m2_lo : List ℕ := m2_lo_raw.1

private theorem m2_lo_eq : m2_lo = stageMomPosRange 4 2 0 4 Ap2PowK4T4B2s0.b2 := by
  refine m2_lo_raw.2.trans ?_
  rw [m1_hi_emp]; rfl

private theorem m2_lo_emp : m2_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m2_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m2_hi_raw : {xs : List ℕ // xs = cond m2_lo.isEmpty [] (stageMomPosRange 4 2 4 4 Ap2PowK4T4B2s0.b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m2_hi : List ℕ := m2_hi_raw.1

private theorem m2_hi_eq : m2_hi = stageMomPosRange 4 2 4 4 Ap2PowK4T4B2s0.b2 := by
  refine m2_hi_raw.2.trans ?_
  rw [m2_lo_emp]; rfl

private theorem m2_hi_emp : m2_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m2_hi_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m3_lo_raw : {xs : List ℕ // xs = cond m2_hi.isEmpty [] (stageMomPosRange 4 3 0 4 Ap2PowK4T4B3s0.b3)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m3_lo : List ℕ := m3_lo_raw.1

private theorem m3_lo_eq : m3_lo = stageMomPosRange 4 3 0 4 Ap2PowK4T4B3s0.b3 := by
  refine m3_lo_raw.2.trans ?_
  rw [m2_hi_emp]; rfl

private theorem m3_lo_emp : m3_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m3_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m3_hi_raw : {xs : List ℕ // xs = cond m3_lo.isEmpty [] (stageMomPosRange 4 3 4 4 Ap2PowK4T4B3s0.b3)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m3_hi : List ℕ := m3_hi_raw.1

private theorem m3_hi_eq : m3_hi = stageMomPosRange 4 3 4 4 Ap2PowK4T4B3s0.b3 := by
  refine m3_hi_raw.2.trans ?_
  rw [m3_lo_emp]; rfl

private theorem m3_hi_emp : m3_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m3_hi_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m4_lo_raw : {xs : List ℕ // xs = cond m3_hi.isEmpty [] (stageMomPosRange 4 4 0 4 Ap2PowK4T4B4s0.b4)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m4_lo : List ℕ := m4_lo_raw.1

private theorem m4_lo_eq : m4_lo = stageMomPosRange 4 4 0 4 Ap2PowK4T4B4s0.b4 := by
  refine m4_lo_raw.2.trans ?_
  rw [m3_hi_emp]; rfl

private theorem m4_lo_emp : m4_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m4_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m4_hi_raw : {xs : List ℕ // xs = cond m4_lo.isEmpty [] (stageMomPosRange 4 4 4 4 Ap2PowK4T4B4s0.b4)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m4_hi : List ℕ := m4_hi_raw.1

private theorem m4_hi_eq : m4_hi = stageMomPosRange 4 4 4 4 Ap2PowK4T4B4s0.b4 := by
  refine m4_hi_raw.2.trans ?_
  rw [m4_lo_emp]; rfl

private theorem m4_hi_emp : m4_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m4_hi_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m5_lo_raw : {xs : List ℕ // xs = cond m4_hi.isEmpty [] (stageMomPosRange 4 5 0 4 b5)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m5_lo : List ℕ := m5_lo_raw.1

private theorem m5_lo_eq : m5_lo = stageMomPosRange 4 5 0 4 b5 := by
  refine m5_lo_raw.2.trans ?_
  rw [m4_hi_emp]; rfl

private theorem m5_lo_emp : m5_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m5_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m5_hi_raw : {xs : List ℕ // xs = cond m5_lo.isEmpty [] (stageMomPosRange 4 5 4 4 b5)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m5_hi : List ℕ := m5_hi_raw.1

private theorem m5_hi_eq : m5_hi = stageMomPosRange 4 5 4 4 b5 := by
  refine m5_hi_raw.2.trans ?_
  rw [m5_lo_emp]; rfl

private theorem m5_hi_emp : m5_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m5_hi_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m6_lo_raw : {xs : List ℕ // xs = cond m5_hi.isEmpty [] (stageMomPosRange 4 6 0 4 b6)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m6_lo : List ℕ := m6_lo_raw.1

private theorem m6_lo_eq : m6_lo = stageMomPosRange 4 6 0 4 b6 := by
  refine m6_lo_raw.2.trans ?_
  rw [m5_hi_emp]; rfl

private theorem m6_lo_emp : m6_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m6_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m6_hi_raw : {xs : List ℕ // xs = cond m6_lo.isEmpty [] (stageMomPosRange 4 6 4 4 b6)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m6_hi : List ℕ := m6_hi_raw.1

private theorem m6_hi_eq : m6_hi = stageMomPosRange 4 6 4 4 b6 := by
  refine m6_hi_raw.2.trans ?_
  rw [m6_lo_emp]; rfl

private theorem m6_hi_emp : m6_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m6_hi_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m7_lo_raw : {xs : List ℕ // xs = cond m6_hi.isEmpty [] (stageMomPosRange 4 7 0 4 b7)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m7_lo : List ℕ := m7_lo_raw.1

private theorem m7_lo_eq : m7_lo = stageMomPosRange 4 7 0 4 b7 := by
  refine m7_lo_raw.2.trans ?_
  rw [m6_hi_emp]; rfl

private theorem m7_lo_emp : m7_lo.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m7_lo_eq, stageMomPosRange_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m7_hi_raw : {xs : List ℕ // xs = cond m7_lo.isEmpty [] (stageMomPosRange 4 7 4 4 b7)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m7_hi : List ℕ := m7_hi_raw.1

private theorem m7_hi_eq : m7_hi = stageMomPosRange 4 7 4 4 b7 := by
  refine m7_hi_raw.2.trans ?_
  rw [m7_lo_emp]; rfl

private theorem m7_hi_emp : m7_hi.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m7_hi_eq, stageMomPosRange_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p04_val_raw : {xs : List (ℕ × ℕ) // xs = cond m7_hi.isEmpty []
    (combineFlatMomsPos 4 bp4.1 (m1_lo ++ m1_hi) (m2_lo ++ m2_hi) (m3_lo ++ m3_hi)
      (m4_lo ++ m4_hi) (m5_lo ++ m5_hi) (m6_lo ++ m6_hi) (m7_lo ++ m7_hi))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p04_val : List (ℕ × ℕ) := p04_val_raw.1

theorem p04_sound : PairSoundAt 4 0 4 p04_val := by
  have hm1 := split_ch_sound (by decide) Ap2PowK4T4B1.b1_s0_sound m1_lo_eq m1_hi_eq
  have hm2 := split_ch_sound (by decide) Ap2PowK4T4B2s0.b2_sound m2_lo_eq m2_hi_eq
  have hm3 := split_ch_sound (by decide) Ap2PowK4T4B3s0.b3_sound m3_lo_eq m3_hi_eq
  have hm4 := split_ch_sound (by decide) Ap2PowK4T4B4s0.b4_sound m4_lo_eq m4_hi_eq
  have hm5 := split_ch_sound (by decide) hb5 m5_lo_eq m5_hi_eq
  have hm6 := split_ch_sound (by decide) hb6 m6_lo_eq m6_hi_eq
  have hm7 := split_ch_sound (by decide) hb7 m7_lo_eq m7_hi_eq
  have hp := combineFlatMomsPos_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide))
    hm1 hm2 hm3 hm4 hm5 hm6 hm7 hlt28_4
  rw [show p04_val = p04_val_raw.1 from rfl, p04_val_raw.2, m7_hi_emp, cond_false_eq, bp4.2]
  exact hp

end Ap2PowK4T4Ends0
end
