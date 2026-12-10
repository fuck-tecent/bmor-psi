import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T2B1

noncomputable section
namespace Ap2PowK2T2B2s1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1A Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

private theorem getD_cons_zero {α : Type*} (a : α) (xs : List α) (d : α) : (a :: xs).getD 0 d = a := rfl
private theorem getD_cons_succ {α : Type*} (a : α) (xs : List α) (n : ℕ) (d : α) : (a :: xs).getD (n + 1) d = xs.getD n d := rfl
private theorem getD_singleton_zero {α : Type*} (x d : α) : ([x] : List α).getD 0 d = x := rfl
private theorem getD_pair_zero {α : Type*} (a b d : α) : ([a, b] : List α).getD 0 d = a := rfl
private theorem getD_pair_one {α : Type*} (a b d : α) : ([a, b] : List α).getD 1 d = b := rfl
private theorem getD_triple_0 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 0 d = a := rfl
private theorem getD_triple_1 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 1 d = b := rfl
private theorem getD_triple_2 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 2 d = c := rfl
private theorem getD_quad_0 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 0 d = a := rfl
private theorem getD_quad_1 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 1 d = b := rfl
private theorem getD_quad_2 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 2 d = c := rfl
private theorem getD_quad_3 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 3 d = e := rfl
private theorem getD_pent_0 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 0 d = a := rfl
private theorem getD_pent_1 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 1 d = b := rfl
private theorem getD_pent_2 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 2 d = c := rfl
private theorem getD_pent_3 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 3 d = e := rfl
private theorem getD_pent_4 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 4 d = f := rfl
private theorem sum_map_range_one (f : ℕ → ℕ) : ((List.range 1).map f).sum = f 0 := by simp
private theorem sum_map_range_two (f : ℕ → ℕ) : ((List.range 2).map f).sum = f 0 + f 1 := by simp [List.range_succ]

def streamChunkMomLit (K W0 len c x : ℕ) : List ℕ :=
  let s := if c < W0 / K then lowSumsChunk44 K x else (0, 0)
  let r := if c = W0 / K then lowSumsRem44 K W0 x else (0, 0)
  let seg := extractWinSeg44to30 K W0 len c x
  [s.1, s.2, r.1, r.2, seg]

theorem streamChunkMomLit_get0 (K W0 len c x : ℕ) (h : c < W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 0 0 = (lowSumsChunk44 K x).1 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get1 (K W0 len c x : ℕ) (h : c < W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 1 0 = (lowSumsChunk44 K x).2 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get2 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 2 0 = (lowSumsRem44 K W0 x).1 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get3 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 3 0 = (lowSumsRem44 K W0 x).2 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get4 (K W0 len c x : ℕ) :
    (streamChunkMomLit K W0 len c x).getD 4 0 = extractWinSeg44to30 K W0 len c x := by
  unfold streamChunkMomLit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

def streamChunk3Mom (k c x : ℕ) : List ℕ :=
  streamChunkMomLit (KStage k 3) (stageW0 k 3 false) (evalStageMom44PairSplitLen k 3) c x

def streamChunk4Mom (k c x : ℕ) : List ℕ :=
  streamChunkMomLit (KStage k 4) (stageW0 k 4 false) (evalStageMom44PairSplitLen k 4) c x

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def b2_raw : {xs : List (List ℕ) // xs = runStage2_pos 2 2 Ap2PowK2T2B1.b1_s1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b2 : List (List ℕ) := b2_raw.1

theorem b2_sound : BlockStagePos 2 1 2 2 b2 := by
  rw [show b2 = b2_raw.1 from rfl, b2_raw.2]
  exact stage2Vec_sound (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide)) (scalar_bounds_all 2 (by decide)) Ap2PowK2T2B1.b1_s1_sound

theorem b2_emp : b2.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b2_sound.1]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def b1_4_0_raw : {xs : List (List ℕ) // xs = cond b2.isEmpty [] ([coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 0 (Ap2PowK2T2B1.b1_s1.getD 0 [])])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b1_4_0 : List (List ℕ) := b1_4_0_raw.1

theorem b1_4_0_eq : b1_4_0 = [coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 0 (Ap2PowK2T2B1.b1_s1.getD 0 [])] := by
  refine b1_4_0_raw.2.trans ?_
  rw [b2_emp]; rfl

theorem b1_4_0_emp : b1_4_0.isEmpty = false := by
  rw [show b1_4_0 = b1_4_0_raw.1 from rfl, b1_4_0_raw.2, b2_emp, cond_false_eq]; rfl

end Ap2PowK2T2B2s1
end
