import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1A
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.BpAll
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1B1T0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1B2T0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1S34Base
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1S34t0s0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1S34t0s1

noncomputable section
namespace Ap2PowK1EndT0
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1A Ap2PowBpAll Ap2PowScalar4 Ap2PowSignedOps

private def streamChunk2TailLit (K W0 len c x : ℕ) : List ℕ :=
  let r := if c = W0 / K then lowSumsRem44 K W0 x else (0, 0)
  let seg := extractWinSeg44to30 K W0 len c x
  [r.1, r.2, seg]

private theorem streamChunk2TailLit_get0 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunk2TailLit K W0 len c x).getD 0 0 = (lowSumsRem44 K W0 x).1 := by
  unfold streamChunk2TailLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]

private theorem streamChunk2TailLit_get1 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunk2TailLit K W0 len c x).getD 1 0 = (lowSumsRem44 K W0 x).2 := by
  unfold streamChunk2TailLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private theorem streamChunk2TailLit_get2 (K W0 len c x : ℕ) :
    (streamChunk2TailLit K W0 len c x).getD 2 0 = extractWinSeg44to30 K W0 len c x := by
  unfold streamChunk2TailLit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private def streamChunk2Tail (k c x : ℕ) : List ℕ :=
  streamChunk2TailLit (KStage k 2) (stageW0 k 2 false) (evalStageMom44PairSplitLen k 2) c x

private theorem hlt28_1 :
    ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS 1 p, stageFn 1 p m < 2 ^ 28 :=
  fun p hp m hm => (scalar_bounds_all 1 (by decide)).stage_lt p (by clear hm; revert p hp; decide) m hm

private noncomputable def s0_b2_full : List ℕ :=
  Ap2PowK1B2T0.b2_pre_s0 ++ [truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s0 4)]

private theorem s0_b2_trunc3_eq :
    truncChunksZ 44 (Kchunk 1) (limStage 1 3) s0_b2_full =
    truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0 := by
  have hpre : Ap2PowK1B2T0.b2_pre_s0.length = 4 := Ap2PowK1B2T0.b2_pre_s0_len
  have hfull : s0_b2_full.length = 5 := by simp [s0_b2_full, hpre]
  unfold truncChunksZ
  rw [hfull, hpre, show List.range 5 = List.range 4 ++ [4] by decide]
  rw [show s0_b2_full = Ap2PowK1B2T0.b2_pre_s0 ++ [truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s0 4)] from rfl]
  rw [List.zip_append (by rw [hpre, List.length_range])]
  rw [List.filterMap_append]
  have hnot : ¬ (4 * Kchunk 1 < limStage 1 3) := by decide
  simp only [List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, List.filterMap_nil, hnot, ite_false, List.append_nil]

private theorem s0_b2_trunc4_eq :
    truncChunksZ 44 (Kchunk 1) (limStage 1 4) s0_b2_full =
    truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0 := by
  have hpre : Ap2PowK1B2T0.b2_pre_s0.length = 4 := Ap2PowK1B2T0.b2_pre_s0_len
  have hfull : s0_b2_full.length = 5 := by simp [s0_b2_full, hpre]
  unfold truncChunksZ
  rw [hfull, hpre, show List.range 5 = List.range 4 ++ [4] by decide]
  rw [show s0_b2_full = Ap2PowK1B2T0.b2_pre_s0 ++ [truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s0 4)] from rfl]
  rw [List.zip_append (by rw [hpre, List.length_range])]
  rw [List.filterMap_append]
  have hnot : ¬ (4 * Kchunk 1 < limStage 1 4) := by decide
  simp only [List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, List.filterMap_nil, hnot, ite_false, List.append_nil]

private theorem s0_b2_co16_eq :
    coarsenTruncListZ 4 44 (Kchunk 1 / 16) (limStage 1 6) s0_b2_full =
    coarsenTruncListZ 4 44 (Kchunk 1 / 16) (limStage 1 6) Ap2PowK1B2T0.b2_pre_s0 := by
  have hpre : Ap2PowK1B2T0.b2_pre_s0.length = 4 := Ap2PowK1B2T0.b2_pre_s0_len
  have hn : nChunks (Kchunk 1 / 16) (limStage 1 6) = 2 := by decide
  have hfull : s0_b2_full.length = 5 := by simp [s0_b2_full, hpre]
  unfold coarsenTruncListZ
  rw [hpre, hfull, hn, show min 5 2 = 2 from rfl, show min 4 2 = 2 from rfl]
  refine List.map_congr_left fun c hc => ?_
  have hc' : c < 2 := List.mem_range.mp hc
  rw [show s0_b2_full.getD c 0 = Ap2PowK1B2T0.b2_pre_s0.getD c 0 by
    simp only [s0_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : c < Ap2PowK1B2T0.b2_pre_s0.length)]]

private noncomputable def s0_b3_full : List ℕ :=
  [truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 0), truncChunkZ 44 (Kchunk 1) (limStage 1 3) 1 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 1), truncChunkZ 44 (Kchunk 1) (limStage 1 3) 2 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 2), truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 3)]

private noncomputable def s0_b4_full : List ℕ :=
  [truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 0), truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 1), truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 2), truncChunkZ 44 (Kchunk 1) (limStage 1 4) 3 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 3)]

private theorem s0_b2_sound : BlockStage0 1 0 2 s0_b2_full := by
  have hsupp := atom_logBin_supp 1 (by decide)
  have hbd := scalar_bounds_all 1 (by decide)
  exact stage2_1D_chunks_sound (by decide) hsupp hbd Ap2PowK1B1T0.b1_s0_sound (by simp [s0_b2_full, Ap2PowK1B2T0.b2_pre_s0_len]; decide) fun c hc => by
    have hn : nOutStage 1 2 = 5 := by decide
    if h4 : c < 4 then
      rw [show s0_b2_full.getD c 0 = Ap2PowK1B2T0.b2_pre_s0.getD c 0 by
        simp only [s0_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [Ap2PowK1B2T0.b2_pre_s0_len]; exact h4)]]
      exact Ap2PowK1B2T0.b2_pre_s0_getD c h4
    else
      have hc4 : c = 4 := by omega
      subst hc4
      simp only [s0_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [Ap2PowK1B2T0.b2_pre_s0_len]), Ap2PowK1B2T0.b2_pre_s0_len, Nat.sub_self]
      rfl

private theorem s0_b3_sound : BlockStage0 1 0 3 s0_b3_full := by
  have hsupp := atom_logBin_supp 1 (by decide)
  have hbd := scalar_bounds_all 1 (by decide)
  refine stage3_1D_chunks_sound (by decide) hsupp hbd Ap2PowK1B1T0.b1_s0_sound s0_b2_sound (by change 4 = nOutStage 1 3; decide) fun c hc => ?_
  have hn : nOutStage 1 3 = 4 := by decide
  rw [s0_b2_trunc3_eq]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
  · unfold s0_b3_full; exact getD_quad_0 _ _ _ _ _
  · unfold s0_b3_full; exact getD_quad_1 _ _ _ _ _
  · unfold s0_b3_full; exact getD_quad_2 _ _ _ _ _
  · unfold s0_b3_full; exact getD_quad_3 _ _ _ _ _

private theorem s0_b4_sound : BlockStage0 1 0 4 s0_b4_full := by
  have hsupp := atom_logBin_supp 1 (by decide)
  have hbd := scalar_bounds_all 1 (by decide)
  refine stage4_1D_chunks_sound (by decide) hsupp hbd s0_b2_sound (by change 4 = nOutStage 1 4; decide) fun c hc => ?_
  have hn : nOutStage 1 4 = 4 := by decide
  rw [s0_b2_trunc4_eq]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
  · unfold s0_b4_full; exact getD_quad_0 _ _ _ _ _
  · unfold s0_b4_full; exact getD_quad_1 _ _ _ _ _
  · unfold s0_b4_full; exact getD_quad_2 _ _ _ _ _
  · unfold s0_b4_full; exact getD_quad_3 _ _ _ _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_m1_raw : {xs : List ℕ // xs = stageMomP1FromPre 1 Ap2PowK1S34.t0_s0_p1_part} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_m1 : List ℕ := s0_m1_raw.1

private theorem s0_m1_eq : s0_m1 = stageMomP1FromPre 1 Ap2PowK1S34.t0_s0_p1_part := by
  exact s0_m1_raw.2

private theorem s0_m1_emp : s0_m1.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [s0_m1_eq, stageMomP1FromPre_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_b1_4_0_raw : {xs : List ℕ // xs = cond s0_m1.isEmpty []
    ([coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 0 (Ap2PowK1B1T0.b1_s0.getD 0 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_b1_4_0 : List ℕ := s0_b1_4_0_raw.1

private theorem s0_b1_4_0_eq : s0_b1_4_0 = [coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 0 (Ap2PowK1B1T0.b1_s0.getD 0 0)] := by
  refine s0_b1_4_0_raw.2.trans ?_
  rw [s0_m1_emp]; rfl

private theorem s0_b1_4_0_emp : s0_b1_4_0.isEmpty = false := by
  rw [show s0_b1_4_0 = s0_b1_4_0_raw.1 from rfl, s0_b1_4_0_raw.2, s0_m1_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_b2_4_raw : {xs : List ℕ // xs = cond s0_b1_4_0.isEmpty []
    (streamChunk2TailLit 10485760 42803535 5313554 4 (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s0 4)))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_b2_4 : List ℕ := s0_b2_4_raw.1

private theorem s0_b2_4_eq : s0_b2_4 = streamChunk2Tail 1 4 (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s0 4)) := by
  refine s0_b2_4_raw.2.trans ?_
  rw [s0_b1_4_0_emp, cond_false_eq]
  unfold streamChunk2Tail
  rw [show KStage 1 2 = 10485760 by decide, show stageW0 1 2 false = 42803535 by decide, show evalStageMom44PairSplitLen 1 2 = 5313554 by decide]

private theorem s0_b2_4_emp : s0_b2_4.isEmpty = false := by
  rw [show s0_b2_4 = s0_b2_4_raw.1 from rfl, s0_b2_4_raw.2, s0_b1_4_0_emp, cond_false_eq]; unfold streamChunk2TailLit; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_m2_raw : {xs : List ℕ // xs = cond s0_b2_4.isEmpty []
    (let low := lowSumsRange44to30FromPre (10485760) (42803535) Ap2PowK1S34.t0_s0_p2_part (s0_b2_4.getD 0 0) (s0_b2_4.getD 1 0)
     let winU := s0_b2_4.getD 2 0
     [evalStageMom44SideSplitFast 1 16 2 false low.1 low.2 winU, evalStageMom44SideSplitFast 1 16 2 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_m2 : List ℕ := s0_m2_raw.1

private theorem s0_m2_eq : s0_m2 = let low := lowSumsRange44to30FromPre (KStage 1 2) (stageW0 1 2 false) Ap2PowK1S34.t0_s0_p2_part (s0_b2_4.getD 0 0) (s0_b2_4.getD 1 0)
     let winU := s0_b2_4.getD 2 0
     [evalStageMom44SideSplit 1 2 false low.1 low.2 winU, evalStageMom44SideSplit 1 2 true low.1 low.2 winU] := by
  refine s0_m2_raw.2.trans ?_
  rw [s0_b2_4_emp, cond_false_eq]
  rw [show KStage 1 2 = 10485760 by decide, show stageW0 1 2 false = 42803535 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem s0_m2_emp : s0_m2.isEmpty = false := by
  rw [show s0_m2 = s0_m2_raw.1 from rfl, s0_m2_raw.2, s0_b2_4_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_b1_4_1_raw : {xs : List ℕ // xs = cond s0_m2.isEmpty []
    ([coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 1 (Ap2PowK1B1T0.b1_s0.getD 1 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_b1_4_1 : List ℕ := s0_b1_4_1_raw.1

private theorem s0_b1_4_1_eq : s0_b1_4_1 = [coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 1 (Ap2PowK1B1T0.b1_s0.getD 1 0)] := by
  refine s0_b1_4_1_raw.2.trans ?_
  rw [s0_m2_emp]; rfl

private theorem s0_b1_4_1_emp : s0_b1_4_1.isEmpty = false := by
  rw [show s0_b1_4_1 = s0_b1_4_1_raw.1 from rfl, s0_b1_4_1_raw.2, s0_m2_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_m3_raw : {xs : List ℕ // xs = cond s0_b1_4_1.isEmpty []
    (let low := lowSumsRange44to30FromPre (10485760) (35232078) [Ap2PowK1S34.t0_s0_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b3_mom_1, Ap2PowK1S34.t0_s0_b3_mom_2] (Ap2PowK1S34.t0_s0_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s0_b3_mom_3.getD 3 0)
     let winU := Ap2PowK1S34.t0_s0_b3_mom_3.getD 4 0
     [evalStageMom44SideSplitFast 1 16 3 false low.1 low.2 winU, evalStageMom44SideSplitFast 1 16 3 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_m3 : List ℕ := s0_m3_raw.1

private theorem s0_m3_eq : s0_m3 = let low := lowSumsRange44to30FromPre (KStage 1 3) (stageW0 1 3 false) [Ap2PowK1S34.t0_s0_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b3_mom_1, Ap2PowK1S34.t0_s0_b3_mom_2] (Ap2PowK1S34.t0_s0_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s0_b3_mom_3.getD 3 0)
     let winU := Ap2PowK1S34.t0_s0_b3_mom_3.getD 4 0
     [evalStageMom44SideSplit 1 3 false low.1 low.2 winU, evalStageMom44SideSplit 1 3 true low.1 low.2 winU] := by
  refine s0_m3_raw.2.trans ?_
  rw [s0_b1_4_1_emp, cond_false_eq]
  rw [show KStage 1 3 = 10485760 by decide, show stageW0 1 3 false = 35232078 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem s0_m3_emp : s0_m3.isEmpty = false := by
  rw [show s0_m3 = s0_m3_raw.1 from rfl, s0_m3_raw.2, s0_b1_4_1_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_b1_4_2_raw : {xs : List ℕ // xs = cond s0_m3.isEmpty []
    ([coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 2 (Ap2PowK1B1T0.b1_s0.getD 2 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_b1_4_2 : List ℕ := s0_b1_4_2_raw.1

private theorem s0_b1_4_2_eq : s0_b1_4_2 = [coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 2 (Ap2PowK1B1T0.b1_s0.getD 2 0)] := by
  refine s0_b1_4_2_raw.2.trans ?_
  rw [s0_m3_emp]; rfl

private theorem s0_b1_4_2_emp : s0_b1_4_2.isEmpty = false := by
  rw [show s0_b1_4_2 = s0_b1_4_2_raw.1 from rfl, s0_b1_4_2_raw.2, s0_m3_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_m4_raw : {xs : List ℕ // xs = cond s0_b1_4_2.isEmpty []
    (let low := lowSumsRange44to30FromPre (10485760) (27660621) [Ap2PowK1S34.t0_s0_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b4_bun_1.getD 0 []] ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 3 0)
     let winU := (Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 4 0 + Ap2PowK1S34.t0_s0_b4_mom_3.getD 4 0
     [evalStageMom44SideSplitFast 1 16 4 false low.1 low.2 winU, evalStageMom44SideSplitFast 1 16 4 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_m4 : List ℕ := s0_m4_raw.1

private theorem s0_m4_eq : s0_m4 = let low := lowSumsRange44to30FromPre (KStage 1 4) (stageW0 1 4 false) [Ap2PowK1S34.t0_s0_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b4_bun_1.getD 0 []] ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 3 0)
     let winU := (Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 4 0 + Ap2PowK1S34.t0_s0_b4_mom_3.getD 4 0
     [evalStageMom44SideSplit 1 4 false low.1 low.2 winU, evalStageMom44SideSplit 1 4 true low.1 low.2 winU] := by
  refine s0_m4_raw.2.trans ?_
  rw [s0_b1_4_2_emp, cond_false_eq]
  rw [show KStage 1 4 = 10485760 by decide, show stageW0 1 4 false = 27660621 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem s0_m4_emp : s0_m4.isEmpty = false := by
  rw [show s0_m4 = s0_m4_raw.1 from rfl, s0_m4_raw.2, s0_b1_4_2_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_b2_16_0_raw : {xs : List ℕ // xs = cond s0_m4.isEmpty []
    ([coarsenTruncChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 0 (Ap2PowK1B2T0.b2_pre_s0.getD 0 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_b2_16_0 : List ℕ := s0_b2_16_0_raw.1

private theorem s0_b2_16_0_eq : s0_b2_16_0 = [coarsenTruncChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 0 (Ap2PowK1B2T0.b2_pre_s0.getD 0 0)] := by
  refine s0_b2_16_0_raw.2.trans ?_
  rw [s0_m4_emp]; rfl

private theorem s0_b2_16_0_emp : s0_b2_16_0.isEmpty = false := by
  rw [show s0_b2_16_0 = s0_b2_16_0_raw.1 from rfl, s0_b2_16_0_raw.2, s0_m4_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_m5_raw : {xs : List ℕ // xs = cond s0_b2_16_0.isEmpty []
    (let s0_b5 := runStage5_0_of_co 1 [s0_b1_4_0.getD 0 0, s0_b1_4_1.getD 0 0, s0_b1_4_2.getD 0 0] [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_2.getD 1 []).getD 0 0]
     let K5 := 2621440; let W05 := 5022290; let len5 := 1328391
     let rem := lowSumsRem44 K5 W05 (s0_b5.getD (1) 0)
     let low := lowSumsRange44to30FromPre K5 W05 (let pr := lowSumsChunk44 K5 (s0_b5.getD (0) 0); [[pr.1, pr.2]]) rem.1 rem.2
     let winU := extractWinSeg44to30 K5 W05 len5 1 (s0_b5.getD (1) 0) + extractWinSeg44to30 K5 W05 len5 2 (s0_b5.getD (2) 0)
     [evalStageMom44SideSplit 1 5 false low.1 low.2 winU, evalStageMom44SideSplit 1 5 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_m5 : List ℕ := s0_m5_raw.1

private theorem s0_m5_eq : s0_m5 = let s0_b5 := runStage5_0_of_co 1 [s0_b1_4_0.getD 0 0, s0_b1_4_1.getD 0 0, s0_b1_4_2.getD 0 0] [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_2.getD 1 []).getD 0 0]
     let K5 := KStage 1 5; let W05 := stageW0 1 5 false; let len5 := evalStageMom44PairSplitLen 1 5
     let rem := lowSumsRem44 K5 W05 (s0_b5.getD (1) 0)
     let low := lowSumsRange44to30FromPre K5 W05 (let pr := lowSumsChunk44 K5 (s0_b5.getD (0) 0); [[pr.1, pr.2]]) rem.1 rem.2
     let winU := extractWinSeg44to30 K5 W05 len5 1 (s0_b5.getD (1) 0) + extractWinSeg44to30 K5 W05 len5 2 (s0_b5.getD (2) 0)
     [evalStageMom44SideSplit 1 5 false low.1 low.2 winU, evalStageMom44SideSplit 1 5 true low.1 low.2 winU] := by
  refine s0_m5_raw.2.trans ?_
  rw [s0_b2_16_0_emp, cond_false_eq]
  rw [show KStage 1 5 = 2621440 by decide, show stageW0 1 5 false = 5022290 by decide, show evalStageMom44PairSplitLen 1 5 = 1328391 by decide]

private theorem s0_m5_emp : s0_m5.isEmpty = false := by
  rw [show s0_m5 = s0_m5_raw.1 from rfl, s0_m5_raw.2, s0_b2_16_0_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_b2_16_1_raw : {xs : List ℕ // xs = cond s0_m5.isEmpty []
    ([coarsenTruncChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 1 (Ap2PowK1B2T0.b2_pre_s0.getD 1 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_b2_16_1 : List ℕ := s0_b2_16_1_raw.1

private theorem s0_b2_16_1_eq : s0_b2_16_1 = [coarsenTruncChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 1 (Ap2PowK1B2T0.b2_pre_s0.getD 1 0)] := by
  refine s0_b2_16_1_raw.2.trans ?_
  rw [s0_m5_emp]; rfl

private theorem s0_b2_16_1_emp : s0_b2_16_1.isEmpty = false := by
  rw [show s0_b2_16_1 = s0_b2_16_1_raw.1 from rfl, s0_b2_16_1_raw.2, s0_m5_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_m6_raw : {xs : List ℕ // xs = cond s0_b2_16_1.isEmpty []
    (let s0_b6 := runStage6_0_of_co 1 [s0_b2_16_0.getD 0 0, s0_b2_16_1.getD 0 0] [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_1.getD 2 []).getD 0 0]
     let K6 := 655360; let W06 := 782355; let len6 := 332100
     let rem := lowSumsRem44 K6 W06 (s0_b6.getD (1) 0)
     let low := lowSumsRange44to30FromPre K6 W06 (let pr := lowSumsChunk44 K6 (s0_b6.getD (0) 0); [[pr.1, pr.2]]) rem.1 rem.2
     let winU := extractWinSeg44to30 K6 W06 len6 1 (s0_b6.getD (1) 0)
     [evalStageMom44SideSplit 1 6 false low.1 low.2 winU, evalStageMom44SideSplit 1 6 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_m6 : List ℕ := s0_m6_raw.1

private theorem s0_m6_eq : s0_m6 = let s0_b6 := runStage6_0_of_co 1 [s0_b2_16_0.getD 0 0, s0_b2_16_1.getD 0 0] [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_1.getD 2 []).getD 0 0]
     let K6 := KStage 1 6; let W06 := stageW0 1 6 false; let len6 := evalStageMom44PairSplitLen 1 6
     let rem := lowSumsRem44 K6 W06 (s0_b6.getD (1) 0)
     let low := lowSumsRange44to30FromPre K6 W06 (let pr := lowSumsChunk44 K6 (s0_b6.getD (0) 0); [[pr.1, pr.2]]) rem.1 rem.2
     let winU := extractWinSeg44to30 K6 W06 len6 1 (s0_b6.getD (1) 0)
     [evalStageMom44SideSplit 1 6 false low.1 low.2 winU, evalStageMom44SideSplit 1 6 true low.1 low.2 winU] := by
  refine s0_m6_raw.2.trans ?_
  rw [s0_b2_16_1_emp, cond_false_eq]
  rw [show KStage 1 6 = 655360 by decide, show stageW0 1 6 false = 782355 by decide, show evalStageMom44PairSplitLen 1 6 = 332100 by decide]

private theorem s0_m6_emp : s0_m6.isEmpty = false := by
  rw [show s0_m6 = s0_m6_raw.1 from rfl, s0_m6_raw.2, s0_b2_16_1_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s0_m7_raw : {xs : List ℕ // xs = cond s0_m6.isEmpty []
    (let s0_b7 := runStage7_0_of_co 1 [(Ap2PowK1S34.t0_s0_b3_bun_0.getD 1 []).getD 0 0] [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 3 []).getD 0 0]
     let K7 := 163840; let W07 := 77284; let len7 := 83026
     let rem := lowSumsRem44 K7 W07 (s0_b7.getD (0) 0)
     let low := lowSumsRange44to30FromPre K7 W07 [] rem.1 rem.2
     let winU := extractWinSeg44to30 K7 W07 len7 0 (s0_b7.getD (0) 0)
     [evalStageMom44SideSplit 1 7 false low.1 low.2 winU, evalStageMom44SideSplit 1 7 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s0_m7 : List ℕ := s0_m7_raw.1

private theorem s0_m7_eq : s0_m7 = let s0_b7 := runStage7_0_of_co 1 [(Ap2PowK1S34.t0_s0_b3_bun_0.getD 1 []).getD 0 0] [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 3 []).getD 0 0]
     let K7 := KStage 1 7; let W07 := stageW0 1 7 false; let len7 := evalStageMom44PairSplitLen 1 7
     let rem := lowSumsRem44 K7 W07 (s0_b7.getD (0) 0)
     let low := lowSumsRange44to30FromPre K7 W07 [] rem.1 rem.2
     let winU := extractWinSeg44to30 K7 W07 len7 0 (s0_b7.getD (0) 0)
     [evalStageMom44SideSplit 1 7 false low.1 low.2 winU, evalStageMom44SideSplit 1 7 true low.1 low.2 winU] := by
  refine s0_m7_raw.2.trans ?_
  rw [s0_m6_emp, cond_false_eq]
  rw [show KStage 1 7 = 163840 by decide, show stageW0 1 7 false = 77284 by decide, show evalStageMom44PairSplitLen 1 7 = 83026 by decide]

private theorem s0_m7_emp : s0_m7.isEmpty = false := by
  rw [show s0_m7 = s0_m7_raw.1 from rfl, s0_m7_raw.2, s0_m6_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p00_val_raw : {xs : List (ℕ × ℕ) // xs = cond s0_m7.isEmpty []
    ([combineStageMoms0 bp1.1 (s0_m1.getD 0 0, s0_m1.getD 1 0) (s0_m2.getD 0 0, s0_m2.getD 1 0) (s0_m3.getD 0 0, s0_m3.getD 1 0) (s0_m4.getD 0 0, s0_m4.getD 1 0) (s0_m5.getD 0 0, s0_m5.getD 1 0) (s0_m6.getD 0 0, s0_m6.getD 1 0) (s0_m7.getD 0 0, s0_m7.getD 1 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p00_val : List (ℕ × ℕ) := p00_val_raw.1

theorem p00_val_emp : p00_val.isEmpty = false := by
  rw [show p00_val = p00_val_raw.1 from rfl, p00_val_raw.2, s0_m7_emp, cond_false_eq]; rfl

theorem p00_sound : PairSoundAt 1 0 0 p00_val := by
  have hsupp := atom_logBin_supp 1 (by decide)
  have hbd := scalar_bounds_all 1 (by decide)
  have hb1_4 : [s0_b1_4_0.getD 0 0, s0_b1_4_1.getD 0 0, s0_b1_4_2.getD 0 0] = coarsenTruncListZ 2 44 (Kchunk 1 / 4) (limStage 1 5) Ap2PowK1B1T0.b1_s0 := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [Ap2PowK1B1T0.b1_s0_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 1 / 4) (limStage 1 5) = 3 := by decide
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · rw [getD_triple_0, s0_b1_4_0_eq]; exact getD_singleton_zero _ _
    · rw [getD_triple_1, s0_b1_4_1_eq]; exact getD_singleton_zero _ _
    · rw [getD_triple_2, s0_b1_4_2_eq]; exact getD_singleton_zero _ _
  have hb2_16_pre : [s0_b2_16_0.getD 0 0, s0_b2_16_1.getD 0 0] = coarsenTruncListZ 4 44 (Kchunk 1 / 16) (limStage 1 6) Ap2PowK1B2T0.b2_pre_s0 := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [Ap2PowK1B2T0.b2_pre_s0_len]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 1 / 16) (limStage 1 6) = 2 := by decide
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_pair_zero, s0_b2_16_0_eq]; exact getD_singleton_zero _ _
    · rw [getD_pair_one, s0_b2_16_1_eq]; exact getD_singleton_zero _ _
  have hb4_4 : [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_2.getD 1 []).getD 0 0] = coarsenTruncListZ 2 44 (Kchunk 1 / 4) (limStage 1 5) s0_b4_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [s0_b4_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have h40 : s0_b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 0) := by unfold s0_b4_full; exact getD_quad_0 _ _ _ _ _
    have h41 : s0_b4_full.getD 1 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 1) := by unfold s0_b4_full; exact getD_quad_1 _ _ _ _ _
    have h42 : s0_b4_full.getD 2 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 2) := by unfold s0_b4_full; exact getD_quad_2 _ _ _ _ _
    have hn : nChunks (Kchunk 1 / 4) (limStage 1 5) = 3 := by decide
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · rw [getD_triple_0, Ap2PowK1S34.t0_s0_b4_bun_0_eq, ← h40]; dsimp only
      rw [getD_pent_1]
      exact getD_singleton_zero _ _
    · rw [getD_triple_1, Ap2PowK1S34.t0_s0_b4_bun_1_eq, ← h41]; dsimp only
      rw [getD_triple_1]
      exact getD_singleton_zero _ _
    · rw [getD_triple_2, Ap2PowK1S34.t0_s0_b4_bun_2_eq, ← h42]; dsimp only
      rw [getD_pair_one]
      exact getD_singleton_zero _ _
  have hb4_16 : [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_1.getD 2 []).getD 0 0] = coarsenTruncListZ 4 44 (Kchunk 1 / 16) (limStage 1 6) s0_b4_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [s0_b4_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have h40 : s0_b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 0) := by unfold s0_b4_full; exact getD_quad_0 _ _ _ _ _
    have h41 : s0_b4_full.getD 1 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 1) := by unfold s0_b4_full; exact getD_quad_1 _ _ _ _ _
    have hn : nChunks (Kchunk 1 / 16) (limStage 1 6) = 2 := by decide
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_pair_zero, Ap2PowK1S34.t0_s0_b4_bun_0_eq, ← h40]; dsimp only
      rw [getD_pent_2, getD_singleton_zero]
      exact b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_1 4 (by decide)) s0_b4_sound
    · rw [getD_pair_one, Ap2PowK1S34.t0_s0_b4_bun_1_eq, ← h41]; dsimp only
      rw [getD_triple_2, getD_singleton_zero]
      exact b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_1 4 (by decide)) s0_b4_sound
  have hb3_64 : [(Ap2PowK1S34.t0_s0_b3_bun_0.getD 1 []).getD 0 0] = coarsenTruncListZ 6 44 (Kchunk 1 / 64) (limStage 1 7) s0_b3_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [s0_b3_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hc0 : c = 0 := by (have : nChunks (Kchunk 1 / 64) (limStage 1 7) = 1 := by decide); omega
    subst hc0
    have h30 : s0_b3_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 0) := by unfold s0_b3_full; exact getD_quad_0 _ _ _ _ _
    rw [getD_singleton_zero, Ap2PowK1S34.t0_s0_b3_bun_0_eq, ← h30]; dsimp only
    rw [getD_pair_one]
    exact getD_singleton_zero _ _
  have hb4_64 : [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 3 []).getD 0 0] = coarsenTruncListZ 6 44 (Kchunk 1 / 64) (limStage 1 7) s0_b4_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [s0_b4_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hc0 : c = 0 := by (have : nChunks (Kchunk 1 / 64) (limStage 1 7) = 1 := by decide); omega
    subst hc0
    have h40 : s0_b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 0) := by unfold s0_b4_full; exact getD_quad_0 _ _ _ _ _
    rw [getD_singleton_zero, Ap2PowK1S34.t0_s0_b4_bun_0_eq, ← h40]; dsimp only
    rw [getD_pent_3, getD_singleton_zero]
    rw [b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_1 4 (by decide)) s0_b4_sound]
    exact b4_chunk_co64_of_co16_0 (by decide) (by decide) (hlt28_1 4 (by decide)) s0_b4_sound
  set s0_b5 := runStage5_0_of_co 1 [s0_b1_4_0.getD 0 0, s0_b1_4_1.getD 0 0, s0_b1_4_2.getD 0 0] [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_2.getD 1 []).getD 0 0]
  set s0_b6 := runStage6_0_of_co 1 [s0_b2_16_0.getD 0 0, s0_b2_16_1.getD 0 0] [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK1S34.t0_s0_b4_bun_1.getD 2 []).getD 0 0]
  set s0_b7 := runStage7_0_of_co 1 [(Ap2PowK1S34.t0_s0_b3_bun_0.getD 1 []).getD 0 0] [(Ap2PowK1S34.t0_s0_b4_bun_0.getD 3 []).getD 0 0]
  have hb5 : BlockStage0 1 0 5 s0_b5 := stage5_1D_of_co_sound (by decide) hsupp hbd Ap2PowK1B1T0.b1_s0_sound s0_b4_sound hb1_4 hb4_4
  have hb6 : BlockStage0 1 0 6 s0_b6 := stage6_1D_of_co_sound (by decide) hsupp hbd s0_b2_sound s0_b4_sound (hb2_16_pre.trans s0_b2_co16_eq.symm) hb4_16
  have hb7 : BlockStage0 1 0 7 s0_b7 := stage7_1D_of_co_sound (by decide) hsupp hbd s0_b3_sound s0_b4_sound hb3_64 hb4_64
  have hpart1 : ∀ c < c1NumChunks 1,
      (Ap2PowK1S34.t0_s0_p1_part.getD c []).getD 0 0 = (lowSumsChunk44 (KStage 1 1) (Ap2PowK1B1T0.b1_s0.getD (c) 0)).1 ∧
      (Ap2PowK1S34.t0_s0_p1_part.getD c []).getD 1 0 = (lowSumsChunk44 (KStage 1 1) (Ap2PowK1B1T0.b1_s0.getD (c) 0)).2 := by
    intro c hc
    have hc4 : c < 4 := lt_of_lt_of_le hc (by decide)
    rw [Ap2PowK1S34.t0_s0_p1_part_eq, map_range_getD 4 c _ _ hc4]
    exact ⟨rfl, rfl⟩
  have hm1 := stageMom0P1FromPre_sound (by decide) Ap2PowK1B1T0.b1_s0_sound (hlt28_1 1 (by decide)) hpart1
  dsimp only at hm1
  have hm1_e : Ap2PowK1EndT0.s0_m1 = stageMomP1FromPre 1 Ap2PowK1S34.t0_s0_p1_part := s0_m1_eq
  rw [← hm1_e] at hm1
  
  have hpart2 : ∀ c < stageW0 1 2 false / KStage 1 2,
      (Ap2PowK1S34.t0_s0_p2_part.getD c []).getD 0 0 = (lowSumsChunk44 (KStage 1 2) (s0_b2_full.getD (c) 0)).1 ∧
      (Ap2PowK1S34.t0_s0_p2_part.getD c []).getD 1 0 = (lowSumsChunk44 (KStage 1 2) (s0_b2_full.getD (c) 0)).2 := by
    intro c hc
    have hc4 : c < 4 := lt_of_lt_of_le hc (by decide)
    have hpre : s0_b2_full.getD (c) 0 = Ap2PowK1B2T0.b2_pre_s0.getD (c) 0 := by
      simp only [s0_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [Ap2PowK1B2T0.b2_pre_s0_len]; exact hc4)]
    rw [Ap2PowK1S34.t0_s0_p2_part_eq, map_range_getD 4 c _ _ hc4, hpre]
    exact ⟨rfl, rfl⟩
  have hrem2 : stageW0 1 2 false % KStage 1 2 ≠ 0 →
      s0_b2_4.getD 0 0 = (lowSumsRem44 (KStage 1 2) (stageW0 1 2 false) (s0_b2_full.getD (stageW0 1 2 false / KStage 1 2) 0)).1 ∧
      s0_b2_4.getD 1 0 = (lowSumsRem44 (KStage 1 2) (stageW0 1 2 false) (s0_b2_full.getD (stageW0 1 2 false / KStage 1 2) 0)).2 := by
    intro _
    have hdiv : stageW0 1 2 false / KStage 1 2 = 4 := by decide
    rw [hdiv, s0_b2_4_eq]
    have h24 : s0_b2_full.getD (4) 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s0 4) := by
      simp only [s0_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [Ap2PowK1B2T0.b2_pre_s0_len]), Ap2PowK1B2T0.b2_pre_s0_len, Nat.sub_self]
      rfl
    rw [h24]
    generalize truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s0 4) = cv2
    unfold streamChunk2Tail
    rw [streamChunk2TailLit_get0 _ _ _ _ _ (by decide), streamChunk2TailLit_get1 _ _ _ _ _ (by decide)]
    exact ⟨rfl, rfl⟩
  have hwin2 : s0_b2_4.getD 2 0 =
      (if evalStageMom44PairSplitLen 1 2 = 0 then 0
       else
         let K := KStage 1 2
         let start := stageW0 1 2 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 2 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 2) (c0 + i) (s0_b2_full.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 2 ≠ 0 := by decide
    have hc0 : stageW0 1 2 false / KStage 1 2 = 4 := by decide
    have hc1 : (stageW0 1 2 false + evalStageMom44PairSplitLen 1 2 - 1) / KStage 1 2 = 4 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (4 + 1 - 4 : ℕ) = 1 from rfl, sum_map_range_one]
    rw [Nat.add_zero]
    rw [s0_b2_4_eq]
    have h24 : s0_b2_full.getD (4) 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s0 4) := by
      simp only [s0_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [Ap2PowK1B2T0.b2_pre_s0_len]), Ap2PowK1B2T0.b2_pre_s0_len, Nat.sub_self]
      rfl
    rw [h24]
    generalize truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s0 4) = cv2
    rw [streamChunk2Tail, streamChunk2TailLit_get2]
  have hm2 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) s0_b2_sound (hlt28_1 2 (by decide)) hpart2 hrem2 hwin2
  dsimp only at hm2
  have hm2_F : s0_m2.getD 0 0 =
      evalStageMom44SideSplit 1 2 false
        (lowSumsRange44to30FromPre (KStage 1 2) (stageW0 1 2 false) (Ap2PowK1S34.t0_s0_p2_part) (s0_b2_4.getD 0 0) (s0_b2_4.getD 1 0)).1
        (lowSumsRange44to30FromPre (KStage 1 2) (stageW0 1 2 false) (Ap2PowK1S34.t0_s0_p2_part) (s0_b2_4.getD 0 0) (s0_b2_4.getD 1 0)).2
        (s0_b2_4.getD 2 0) := by
    rw [s0_m2_eq]; exact getD_pair_zero _ _ _
  have hm2_T : s0_m2.getD 1 0 =
      evalStageMom44SideSplit 1 2 true
        (lowSumsRange44to30FromPre (KStage 1 2) (stageW0 1 2 false) (Ap2PowK1S34.t0_s0_p2_part) (s0_b2_4.getD 0 0) (s0_b2_4.getD 1 0)).1
        (lowSumsRange44to30FromPre (KStage 1 2) (stageW0 1 2 false) (Ap2PowK1S34.t0_s0_p2_part) (s0_b2_4.getD 0 0) (s0_b2_4.getD 1 0)).2
        (s0_b2_4.getD 2 0) := by
    rw [s0_m2_eq]; exact getD_pair_one _ _ _
  rw [← hm2_F, ← hm2_T] at hm2
  have hpart3 : ∀ c < stageW0 1 3 false / KStage 1 3,
      (([Ap2PowK1S34.t0_s0_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b3_mom_1, Ap2PowK1S34.t0_s0_b3_mom_2] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 1 3) (s0_b3_full.getD (c) 0)).1 ∧
      (([Ap2PowK1S34.t0_s0_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b3_mom_1, Ap2PowK1S34.t0_s0_b3_mom_2] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 1 3) (s0_b3_full.getD (c) 0)).2 := by
    intro c hc
    have hc3 : c < 3 := lt_of_lt_of_le hc (by decide)
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · rw [getD_triple_0, Ap2PowK1S34.t0_s0_b3_bun_0_eq]
      have h30 : s0_b3_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 0) := by unfold s0_b3_full; exact getD_quad_0 _ _ _ _ _
      rw [h30]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 0) = row30; dsimp only; rw [getD_pair_zero]; unfold Ap2PowK1S34.streamChunk3Mom
      rw [Ap2PowK1S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_triple_1, Ap2PowK1S34.t0_s0_b3_mom_1_eq]
      have h31 : s0_b3_full.getD 1 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 1 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 1) := by unfold s0_b3_full; exact getD_quad_1 _ _ _ _ _
      rw [h31]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 3) 1 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 1) = cv31; unfold Ap2PowK1S34.streamChunk3Mom
      rw [Ap2PowK1S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_triple_2, Ap2PowK1S34.t0_s0_b3_mom_2_eq]
      have h32 : s0_b3_full.getD 2 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 2 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 2) := by unfold s0_b3_full; exact getD_quad_2 _ _ _ _ _
      rw [h32]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 3) 2 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 2) = cv32; unfold Ap2PowK1S34.streamChunk3Mom
      rw [Ap2PowK1S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hrem3 : stageW0 1 3 false % KStage 1 3 ≠ 0 →
      Ap2PowK1S34.t0_s0_b3_mom_3.getD 2 0 = (lowSumsRem44 (KStage 1 3) (stageW0 1 3 false) (s0_b3_full.getD (stageW0 1 3 false / KStage 1 3) 0)).1 ∧
      Ap2PowK1S34.t0_s0_b3_mom_3.getD 3 0 = (lowSumsRem44 (KStage 1 3) (stageW0 1 3 false) (s0_b3_full.getD (stageW0 1 3 false / KStage 1 3) 0)).2 := by
    intro _
    have hdiv : stageW0 1 3 false / KStage 1 3 = 3 := by decide
    have h33 : s0_b3_full.getD 3 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 3) := by unfold s0_b3_full; exact getD_quad_3 _ _ _ _ _
    rw [hdiv, Ap2PowK1S34.t0_s0_b3_mom_3_eq, h33]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 3) = cv33; unfold Ap2PowK1S34.streamChunk3Mom
    rw [Ap2PowK1S34.streamChunkMomLit_get2 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get3 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hwin3 : Ap2PowK1S34.t0_s0_b3_mom_3.getD 4 0 =
      (if evalStageMom44PairSplitLen 1 3 = 0 then 0
       else
         let K := KStage 1 3
         let start := stageW0 1 3 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 3 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 3) (c0 + i) (s0_b3_full.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 3 ≠ 0 := by decide
    have hc0 : stageW0 1 3 false / KStage 1 3 = 3 := by decide
    have hc1 : (stageW0 1 3 false + evalStageMom44PairSplitLen 1 3 - 1) / KStage 1 3 = 3 := by decide
    have h33 : s0_b3_full.getD 3 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 3) := by unfold s0_b3_full; exact getD_quad_3 _ _ _ _ _
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (3 + 1 - 3 : ℕ) = 1 from rfl, sum_map_range_one]
    rw [Nat.add_zero]
    rw [Ap2PowK1S34.t0_s0_b3_mom_3_eq, h33]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 3) = cv33; rw [Ap2PowK1S34.streamChunk3Mom, Ap2PowK1S34.streamChunkMomLit_get4]
  have hm3 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) s0_b3_sound (hlt28_1 3 (by decide)) hpart3 hrem3 hwin3
  dsimp only at hm3
  have hm3_F : s0_m3.getD 0 0 =
      evalStageMom44SideSplit 1 3 false
        (lowSumsRange44to30FromPre (KStage 1 3) (stageW0 1 3 false) ([Ap2PowK1S34.t0_s0_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b3_mom_1, Ap2PowK1S34.t0_s0_b3_mom_2]) (Ap2PowK1S34.t0_s0_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s0_b3_mom_3.getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 1 3) (stageW0 1 3 false) ([Ap2PowK1S34.t0_s0_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b3_mom_1, Ap2PowK1S34.t0_s0_b3_mom_2]) (Ap2PowK1S34.t0_s0_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s0_b3_mom_3.getD 3 0)).2
        (Ap2PowK1S34.t0_s0_b3_mom_3.getD 4 0) := by
    rw [s0_m3_eq]; exact getD_pair_zero _ _ _
  have hm3_T : s0_m3.getD 1 0 =
      evalStageMom44SideSplit 1 3 true
        (lowSumsRange44to30FromPre (KStage 1 3) (stageW0 1 3 false) ([Ap2PowK1S34.t0_s0_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b3_mom_1, Ap2PowK1S34.t0_s0_b3_mom_2]) (Ap2PowK1S34.t0_s0_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s0_b3_mom_3.getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 1 3) (stageW0 1 3 false) ([Ap2PowK1S34.t0_s0_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b3_mom_1, Ap2PowK1S34.t0_s0_b3_mom_2]) (Ap2PowK1S34.t0_s0_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s0_b3_mom_3.getD 3 0)).2
        (Ap2PowK1S34.t0_s0_b3_mom_3.getD 4 0) := by
    rw [s0_m3_eq]; exact getD_pair_one _ _ _
  rw [← hm3_F, ← hm3_T] at hm3
  have hpart4 : ∀ c < stageW0 1 4 false / KStage 1 4,
      (([Ap2PowK1S34.t0_s0_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b4_bun_1.getD 0 []] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 1 4) (s0_b4_full.getD (c) 0)).1 ∧
      (([Ap2PowK1S34.t0_s0_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b4_bun_1.getD 0 []] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 1 4) (s0_b4_full.getD (c) 0)).2 := by
    intro c hc
    have hc2 : c < 2 := lt_of_lt_of_le hc (by decide)
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_pair_zero, Ap2PowK1S34.t0_s0_b4_bun_0_eq]
      have h40 : s0_b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 0) := by unfold s0_b4_full; exact getD_quad_0 _ _ _ _ _
      rw [h40]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 0) = row40; dsimp only
      rw [getD_pent_0]; unfold Ap2PowK1S34.streamChunk4Mom
      rw [Ap2PowK1S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_pair_one, Ap2PowK1S34.t0_s0_b4_bun_1_eq]
      have h41 : s0_b4_full.getD 1 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 1) := by unfold s0_b4_full; exact getD_quad_1 _ _ _ _ _
      rw [h41]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 1) = row41; dsimp only; rw [getD_triple_0]; unfold Ap2PowK1S34.streamChunk4Mom
      rw [Ap2PowK1S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hrem4 : stageW0 1 4 false % KStage 1 4 ≠ 0 →
      (Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 2 0 = (lowSumsRem44 (KStage 1 4) (stageW0 1 4 false) (s0_b4_full.getD (stageW0 1 4 false / KStage 1 4) 0)).1 ∧
      (Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 3 0 = (lowSumsRem44 (KStage 1 4) (stageW0 1 4 false) (s0_b4_full.getD (stageW0 1 4 false / KStage 1 4) 0)).2 := by
    intro _
    have hdiv : stageW0 1 4 false / KStage 1 4 = 2 := by decide
    have h42 : s0_b4_full.getD 2 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 2) := by unfold s0_b4_full; exact getD_quad_2 _ _ _ _ _
    rw [hdiv, Ap2PowK1S34.t0_s0_b4_bun_2_eq, h42]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 2) = row42; dsimp only; rw [getD_pair_zero]; unfold Ap2PowK1S34.streamChunk4Mom
    rw [Ap2PowK1S34.streamChunkMomLit_get2 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get3 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hwin4 : (Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 4 0 + Ap2PowK1S34.t0_s0_b4_mom_3.getD 4 0 =
      (if evalStageMom44PairSplitLen 1 4 = 0 then 0
       else
         let K := KStage 1 4
         let start := stageW0 1 4 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 4 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 4) (c0 + i) (s0_b4_full.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 4 ≠ 0 := by decide
    have hc0 : stageW0 1 4 false / KStage 1 4 = 2 := by decide
    have hc1 : (stageW0 1 4 false + evalStageMom44PairSplitLen 1 4 - 1) / KStage 1 4 = 3 := by decide
    have h42 : s0_b4_full.getD 2 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 2) := by unfold s0_b4_full; exact getD_quad_2 _ _ _ _ _
    have h43 : s0_b4_full.getD 3 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 3 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 3) := by unfold s0_b4_full; exact getD_quad_3 _ _ _ _ _
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (3 + 1 - 2 : ℕ) = 2 from rfl, sum_map_range_two]
    rw [Nat.add_zero, show (2 + 1 : ℕ) = 3 from rfl, Ap2PowK1S34.t0_s0_b4_bun_2_eq, Ap2PowK1S34.t0_s0_b4_mom_3_eq, h42, h43]
    generalize truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 2) = row42
    generalize truncChunkZ 44 (Kchunk 1) (limStage 1 4) 3 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 3) = cv43
    dsimp only; rw [getD_pair_zero]
    unfold Ap2PowK1S34.streamChunk4Mom
    rw [Ap2PowK1S34.streamChunkMomLit_get4, Ap2PowK1S34.streamChunkMomLit_get4]
  have hm4 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) s0_b4_sound (hlt28_1 4 (by decide)) hpart4 hrem4 hwin4
  dsimp only at hm4
  have hm4_F : s0_m4.getD 0 0 =
      evalStageMom44SideSplit 1 4 false
        (lowSumsRange44to30FromPre (KStage 1 4) (stageW0 1 4 false) ([Ap2PowK1S34.t0_s0_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b4_bun_1.getD 0 []]) ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 1 4) (stageW0 1 4 false) ([Ap2PowK1S34.t0_s0_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b4_bun_1.getD 0 []]) ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 3 0)).2
        ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 4 0 + Ap2PowK1S34.t0_s0_b4_mom_3.getD 4 0) := by
    rw [s0_m4_eq]; exact getD_pair_zero _ _ _
  have hm4_T : s0_m4.getD 1 0 =
      evalStageMom44SideSplit 1 4 true
        (lowSumsRange44to30FromPre (KStage 1 4) (stageW0 1 4 false) ([Ap2PowK1S34.t0_s0_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b4_bun_1.getD 0 []]) ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 1 4) (stageW0 1 4 false) ([Ap2PowK1S34.t0_s0_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s0_b4_bun_1.getD 0 []]) ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 3 0)).2
        ((Ap2PowK1S34.t0_s0_b4_bun_2.getD 0 []).getD 4 0 + Ap2PowK1S34.t0_s0_b4_mom_3.getD 4 0) := by
    rw [s0_m4_eq]; exact getD_pair_one _ _ _
  rw [← hm4_F, ← hm4_T] at hm4
  have hpart5 : ∀ c < stageW0 1 5 false / KStage 1 5,
      (([[(lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).2]] : List (List ℕ)).getD c []).getD 0 0 =
        (lowSumsChunk44 (KStage 1 5) (s0_b5.getD (c) 0)).1 ∧
      (([[(lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).2]] : List (List ℕ)).getD c []).getD 1 0 =
        (lowSumsChunk44 (KStage 1 5) (s0_b5.getD (c) 0)).2 := by
    intro c hc
    have hc0 : c = 0 := by (have : stageW0 1 5 false / KStage 1 5 = 1 := by decide); omega
    subst hc0; rw [getD_singleton_zero, getD_pair_zero, getD_pair_one]; exact ⟨rfl, rfl⟩
  have hrem5 : stageW0 1 5 false % KStage 1 5 ≠ 0 →
      (lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (1) 0)).1 =
        (lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (stageW0 1 5 false / KStage 1 5) 0)).1 ∧
      (lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (1) 0)).2 =
        (lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (stageW0 1 5 false / KStage 1 5) 0)).2 := by
    intro _; have hdiv : stageW0 1 5 false / KStage 1 5 = 1 := by decide
    rw [hdiv]; exact ⟨rfl, rfl⟩
  have hwin5 : extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 1 (s0_b5.getD (1) 0) +
      extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 2 (s0_b5.getD (2) 0) =
      (if evalStageMom44PairSplitLen 1 5 = 0 then 0
       else
         let K := KStage 1 5
         let start := stageW0 1 5 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 5 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 5) (c0 + i) (s0_b5.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 5 ≠ 0 := by decide
    have hc0 : stageW0 1 5 false / KStage 1 5 = 1 := by decide
    have hc1 : (stageW0 1 5 false + evalStageMom44PairSplitLen 1 5 - 1) / KStage 1 5 = 2 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (2 + 1 - 1 : ℕ) = 2 from rfl, sum_map_range_two]
  have hm5 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) hb5 (hlt28_1 5 (by decide)) hpart5 hrem5 hwin5
  dsimp only at hm5
  have hm5_F : s0_m5.getD 0 0 =
      evalStageMom44SideSplit 1 5 false
        (lowSumsRange44to30FromPre (KStage 1 5) (stageW0 1 5 false) ([[(lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (1) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 5) (stageW0 1 5 false) ([[(lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (1) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 1 (s0_b5.getD (1) 0) + extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 2 (s0_b5.getD (2) 0)) := by
    rw [s0_m5_eq]; dsimp only [s0_b5]; exact getD_pair_zero _ _ _
  have hm5_T : s0_m5.getD 1 0 =
      evalStageMom44SideSplit 1 5 true
        (lowSumsRange44to30FromPre (KStage 1 5) (stageW0 1 5 false) ([[(lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (1) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 5) (stageW0 1 5 false) ([[(lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s0_b5.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s0_b5.getD (1) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 1 (s0_b5.getD (1) 0) + extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 2 (s0_b5.getD (2) 0)) := by
    rw [s0_m5_eq]; dsimp only [s0_b5]; exact getD_pair_one _ _ _
  rw [← hm5_F, ← hm5_T] at hm5
  have hpart6 : ∀ c < stageW0 1 6 false / KStage 1 6,
      (([[(lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).2]] : List (List ℕ)).getD c []).getD 0 0 =
        (lowSumsChunk44 (KStage 1 6) (s0_b6.getD (c) 0)).1 ∧
      (([[(lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).2]] : List (List ℕ)).getD c []).getD 1 0 =
        (lowSumsChunk44 (KStage 1 6) (s0_b6.getD (c) 0)).2 := by
    intro c hc
    have hc0 : c = 0 := by (have : stageW0 1 6 false / KStage 1 6 = 1 := by decide); omega
    subst hc0; rw [getD_singleton_zero, getD_pair_zero, getD_pair_one]; exact ⟨rfl, rfl⟩
  have hrem6 : stageW0 1 6 false % KStage 1 6 ≠ 0 →
      (lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (1) 0)).1 =
        (lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (stageW0 1 6 false / KStage 1 6) 0)).1 ∧
      (lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (1) 0)).2 =
        (lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (stageW0 1 6 false / KStage 1 6) 0)).2 := by
    intro _; have hdiv : stageW0 1 6 false / KStage 1 6 = 1 := by decide
    rw [hdiv]; exact ⟨rfl, rfl⟩
  have hwin6 : extractWinSeg44to30 (KStage 1 6) (stageW0 1 6 false) (evalStageMom44PairSplitLen 1 6) 1 (s0_b6.getD (1) 0) =
      (if evalStageMom44PairSplitLen 1 6 = 0 then 0
       else
         let K := KStage 1 6
         let start := stageW0 1 6 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 6 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 6) (c0 + i) (s0_b6.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 6 ≠ 0 := by decide
    have hc0 : stageW0 1 6 false / KStage 1 6 = 1 := by decide
    have hc1 : (stageW0 1 6 false + evalStageMom44PairSplitLen 1 6 - 1) / KStage 1 6 = 1 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (1 + 1 - 1 : ℕ) = 1 from rfl, sum_map_range_one]
  have hm6 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) hb6 (hlt28_1 6 (by decide)) hpart6 hrem6 hwin6
  dsimp only at hm6
  have hm6_F : s0_m6.getD 0 0 =
      evalStageMom44SideSplit 1 6 false
        (lowSumsRange44to30FromPre (KStage 1 6) (stageW0 1 6 false) ([[(lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (1) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 6) (stageW0 1 6 false) ([[(lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (1) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 6) (stageW0 1 6 false) (evalStageMom44PairSplitLen 1 6) 1 (s0_b6.getD (1) 0)) := by
    rw [s0_m6_eq]; dsimp only [s0_b6]; exact getD_pair_zero _ _ _
  have hm6_T : s0_m6.getD 1 0 =
      evalStageMom44SideSplit 1 6 true
        (lowSumsRange44to30FromPre (KStage 1 6) (stageW0 1 6 false) ([[(lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (1) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 6) (stageW0 1 6 false) ([[(lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s0_b6.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s0_b6.getD (1) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 6) (stageW0 1 6 false) (evalStageMom44PairSplitLen 1 6) 1 (s0_b6.getD (1) 0)) := by
    rw [s0_m6_eq]; dsimp only [s0_b6]; exact getD_pair_one _ _ _
  rw [← hm6_F, ← hm6_T] at hm6
  have hpart7 : ∀ c < stageW0 1 7 false / KStage 1 7,
      (([] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 1 7) (s0_b7.getD (c) 0)).1 ∧
      (([] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 1 7) (s0_b7.getD (c) 0)).2 := by
    intro c hc; (have hdiv0 : stageW0 1 7 false / KStage 1 7 = 0 := by decide); omega
  have hrem7 : stageW0 1 7 false % KStage 1 7 ≠ 0 →
      (lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (0) 0)).1 =
        (lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (stageW0 1 7 false / KStage 1 7) 0)).1 ∧
      (lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (0) 0)).2 =
        (lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (stageW0 1 7 false / KStage 1 7) 0)).2 := by
    intro _; have hdiv0 : stageW0 1 7 false / KStage 1 7 = 0 := by decide
    rw [hdiv0]; exact ⟨rfl, rfl⟩
  have hwin7 : extractWinSeg44to30 (KStage 1 7) (stageW0 1 7 false) (evalStageMom44PairSplitLen 1 7) 0 (s0_b7.getD (0) 0) =
      (if evalStageMom44PairSplitLen 1 7 = 0 then 0
       else
         let K := KStage 1 7
         let start := stageW0 1 7 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 7 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 7) (c0 + i) (s0_b7.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 7 ≠ 0 := by decide
    have hc0 : stageW0 1 7 false / KStage 1 7 = 0 := by decide
    have hc1 : (stageW0 1 7 false + evalStageMom44PairSplitLen 1 7 - 1) / KStage 1 7 = 0 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (0 + 1 - 0 : ℕ) = 1 from rfl, sum_map_range_one]
  have hm7 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) hb7 (hlt28_1 7 (by decide)) hpart7 hrem7 hwin7
  dsimp only at hm7
  have hm7_F : s0_m7.getD 0 0 =
      evalStageMom44SideSplit 1 7 false
        (lowSumsRange44to30FromPre (KStage 1 7) (stageW0 1 7 false) ([]) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (0) 0)).1) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (0) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 7) (stageW0 1 7 false) ([]) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (0) 0)).1) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (0) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 7) (stageW0 1 7 false) (evalStageMom44PairSplitLen 1 7) 0 (s0_b7.getD (0) 0)) := by
    rw [s0_m7_eq]; dsimp only [s0_b7]; exact getD_pair_zero _ _ _
  have hm7_T : s0_m7.getD 1 0 =
      evalStageMom44SideSplit 1 7 true
        (lowSumsRange44to30FromPre (KStage 1 7) (stageW0 1 7 false) ([]) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (0) 0)).1) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (0) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 7) (stageW0 1 7 false) ([]) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (0) 0)).1) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s0_b7.getD (0) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 7) (stageW0 1 7 false) (evalStageMom44PairSplitLen 1 7) 0 (s0_b7.getD (0) 0)) := by
    rw [s0_m7_eq]; dsimp only [s0_b7]; exact getD_pair_one _ _ _
  rw [← hm7_F, ← hm7_T] at hm7
  have hp := combineStageMoms0_sound (by decide) hsupp hm1 hm2 hm3 hm4 hm5 hm6 hm7 hlt28_1
  rw [show p00_val = p00_val_raw.1 from rfl, p00_val_raw.2, s0_m7_emp, cond_false_eq, bp1.2]
  exact hp

def s8_0_1 : ℕ :=
  s8FromB4_of_co 1 ((Ap2PowK1S34.t0_s0_b4_bun_0.getD 4 []).getD 0 0)

theorem s8_0_1_eq :
    s8_0_1 = Ap2PowMomentLaw.packed 96 (nOutStage 1 8 * KStage 1 8) (fun i => truncFn (limStage 1 8) (stageFn 1 8) i) := by
  have hsupp := atom_logBin_supp 1 (by decide)
  have hbd := scalar_bounds_all 1 (by decide)
  have hb4 := s0_b4_sound
  have h40 : s0_b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 0) := by unfold s0_b4_full; exact getD_quad_0 _ _ _ _ _
  have hco : (Ap2PowK1S34.t0_s0_b4_bun_0.getD 4 []).getD 0 0 =
      coarsenTruncChunkZ 8 44 (Kchunk 1 / 256) (limStage 1 8) 0 (s0_b4_full.getD 0 0) := by
    rw [Ap2PowK1S34.t0_s0_b4_bun_0_eq, ← h40]; dsimp only
    rw [getD_pent_4, getD_singleton_zero]
    rw [b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_1 4 (by decide)) hb4]
    rw [b4_chunk_co64_of_co16_0 (by decide) (by decide) (hlt28_1 4 (by decide)) hb4]
    exact b4_co256_of_co64_0 (by decide) (hlt28_1 4 (by decide)) hb4
  exact s8FromB4_of_co_sound (by decide) hsupp hbd hb4 hco

private noncomputable def s1_b2_full : List ℕ :=
  Ap2PowK1B2T0.b2_pre_s1 ++ [truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s1 4)]

private theorem s1_b2_trunc3_eq :
    truncChunksZ 44 (Kchunk 1) (limStage 1 3) s1_b2_full =
    truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1 := by
  have hpre : Ap2PowK1B2T0.b2_pre_s1.length = 4 := Ap2PowK1B2T0.b2_pre_s1_len
  have hfull : s1_b2_full.length = 5 := by simp [s1_b2_full, hpre]
  unfold truncChunksZ
  rw [hfull, hpre, show List.range 5 = List.range 4 ++ [4] by decide]
  rw [show s1_b2_full = Ap2PowK1B2T0.b2_pre_s1 ++ [truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s1 4)] from rfl]
  rw [List.zip_append (by rw [hpre, List.length_range])]
  rw [List.filterMap_append]
  have hnot : ¬ (4 * Kchunk 1 < limStage 1 3) := by decide
  simp only [List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, List.filterMap_nil, hnot, ite_false, List.append_nil]

private theorem s1_b2_trunc4_eq :
    truncChunksZ 44 (Kchunk 1) (limStage 1 4) s1_b2_full =
    truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1 := by
  have hpre : Ap2PowK1B2T0.b2_pre_s1.length = 4 := Ap2PowK1B2T0.b2_pre_s1_len
  have hfull : s1_b2_full.length = 5 := by simp [s1_b2_full, hpre]
  unfold truncChunksZ
  rw [hfull, hpre, show List.range 5 = List.range 4 ++ [4] by decide]
  rw [show s1_b2_full = Ap2PowK1B2T0.b2_pre_s1 ++ [truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s1 4)] from rfl]
  rw [List.zip_append (by rw [hpre, List.length_range])]
  rw [List.filterMap_append]
  have hnot : ¬ (4 * Kchunk 1 < limStage 1 4) := by decide
  simp only [List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, List.filterMap_nil, hnot, ite_false, List.append_nil]

private theorem s1_b2_co16_eq :
    coarsenTruncListZ 4 44 (Kchunk 1 / 16) (limStage 1 6) s1_b2_full =
    coarsenTruncListZ 4 44 (Kchunk 1 / 16) (limStage 1 6) Ap2PowK1B2T0.b2_pre_s1 := by
  have hpre : Ap2PowK1B2T0.b2_pre_s1.length = 4 := Ap2PowK1B2T0.b2_pre_s1_len
  have hn : nChunks (Kchunk 1 / 16) (limStage 1 6) = 2 := by decide
  have hfull : s1_b2_full.length = 5 := by simp [s1_b2_full, hpre]
  unfold coarsenTruncListZ
  rw [hpre, hfull, hn, show min 5 2 = 2 from rfl, show min 4 2 = 2 from rfl]
  refine List.map_congr_left fun c hc => ?_
  have hc' : c < 2 := List.mem_range.mp hc
  rw [show s1_b2_full.getD c 0 = Ap2PowK1B2T0.b2_pre_s1.getD c 0 by
    simp only [s1_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : c < Ap2PowK1B2T0.b2_pre_s1.length)]]

private noncomputable def s1_b3_full : List ℕ :=
  [truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 0), truncChunkZ 44 (Kchunk 1) (limStage 1 3) 1 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 1), truncChunkZ 44 (Kchunk 1) (limStage 1 3) 2 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 2), truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 3)]

private noncomputable def s1_b4_full : List ℕ :=
  [truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 0), truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 1), truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 2), truncChunkZ 44 (Kchunk 1) (limStage 1 4) 3 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 3)]

private theorem s1_b2_sound : BlockStage0 1 1 2 s1_b2_full := by
  have hsupp := atom_logBin_supp 1 (by decide)
  have hbd := scalar_bounds_all 1 (by decide)
  exact stage2_1D_chunks_sound (by decide) hsupp hbd Ap2PowK1B1T0.b1_s1_sound (by simp [s1_b2_full, Ap2PowK1B2T0.b2_pre_s1_len]; decide) fun c hc => by
    have hn : nOutStage 1 2 = 5 := by decide
    if h4 : c < 4 then
      rw [show s1_b2_full.getD c 0 = Ap2PowK1B2T0.b2_pre_s1.getD c 0 by
        simp only [s1_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [Ap2PowK1B2T0.b2_pre_s1_len]; exact h4)]]
      exact Ap2PowK1B2T0.b2_pre_s1_getD c h4
    else
      have hc4 : c = 4 := by omega
      subst hc4
      simp only [s1_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [Ap2PowK1B2T0.b2_pre_s1_len]), Ap2PowK1B2T0.b2_pre_s1_len, Nat.sub_self]
      rfl

private theorem s1_b3_sound : BlockStage0 1 1 3 s1_b3_full := by
  have hsupp := atom_logBin_supp 1 (by decide)
  have hbd := scalar_bounds_all 1 (by decide)
  refine stage3_1D_chunks_sound (by decide) hsupp hbd Ap2PowK1B1T0.b1_s1_sound s1_b2_sound (by change 4 = nOutStage 1 3; decide) fun c hc => ?_
  have hn : nOutStage 1 3 = 4 := by decide
  rw [s1_b2_trunc3_eq]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
  · unfold s1_b3_full; exact getD_quad_0 _ _ _ _ _
  · unfold s1_b3_full; exact getD_quad_1 _ _ _ _ _
  · unfold s1_b3_full; exact getD_quad_2 _ _ _ _ _
  · unfold s1_b3_full; exact getD_quad_3 _ _ _ _ _

private theorem s1_b4_sound : BlockStage0 1 1 4 s1_b4_full := by
  have hsupp := atom_logBin_supp 1 (by decide)
  have hbd := scalar_bounds_all 1 (by decide)
  refine stage4_1D_chunks_sound (by decide) hsupp hbd s1_b2_sound (by change 4 = nOutStage 1 4; decide) fun c hc => ?_
  have hn : nOutStage 1 4 = 4 := by decide
  rw [s1_b2_trunc4_eq]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
  · unfold s1_b4_full; exact getD_quad_0 _ _ _ _ _
  · unfold s1_b4_full; exact getD_quad_1 _ _ _ _ _
  · unfold s1_b4_full; exact getD_quad_2 _ _ _ _ _
  · unfold s1_b4_full; exact getD_quad_3 _ _ _ _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_m1_raw : {xs : List ℕ // xs = cond p00_val.isEmpty [] (stageMomP1FromPre 1 Ap2PowK1S34.t0_s1_p1_part)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_m1 : List ℕ := s1_m1_raw.1

private theorem s1_m1_eq : s1_m1 = stageMomP1FromPre 1 Ap2PowK1S34.t0_s1_p1_part := by
  refine s1_m1_raw.2.trans ?_
  rw [p00_val_emp]; rfl

private theorem s1_m1_emp : s1_m1.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [s1_m1_eq, stageMomP1FromPre_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_b1_4_0_raw : {xs : List ℕ // xs = cond s1_m1.isEmpty []
    ([coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 0 (Ap2PowK1B1T0.b1_s1.getD 0 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_b1_4_0 : List ℕ := s1_b1_4_0_raw.1

private theorem s1_b1_4_0_eq : s1_b1_4_0 = [coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 0 (Ap2PowK1B1T0.b1_s1.getD 0 0)] := by
  refine s1_b1_4_0_raw.2.trans ?_
  rw [s1_m1_emp]; rfl

private theorem s1_b1_4_0_emp : s1_b1_4_0.isEmpty = false := by
  rw [show s1_b1_4_0 = s1_b1_4_0_raw.1 from rfl, s1_b1_4_0_raw.2, s1_m1_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_b2_4_raw : {xs : List ℕ // xs = cond s1_b1_4_0.isEmpty []
    (streamChunk2TailLit 10485760 42803535 5313554 4 (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s1 4)))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_b2_4 : List ℕ := s1_b2_4_raw.1

private theorem s1_b2_4_eq : s1_b2_4 = streamChunk2Tail 1 4 (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s1 4)) := by
  refine s1_b2_4_raw.2.trans ?_
  rw [s1_b1_4_0_emp, cond_false_eq]
  unfold streamChunk2Tail
  rw [show KStage 1 2 = 10485760 by decide, show stageW0 1 2 false = 42803535 by decide, show evalStageMom44PairSplitLen 1 2 = 5313554 by decide]

private theorem s1_b2_4_emp : s1_b2_4.isEmpty = false := by
  rw [show s1_b2_4 = s1_b2_4_raw.1 from rfl, s1_b2_4_raw.2, s1_b1_4_0_emp, cond_false_eq]; unfold streamChunk2TailLit; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_m2_raw : {xs : List ℕ // xs = cond s1_b2_4.isEmpty []
    (let low := lowSumsRange44to30FromPre (10485760) (42803535) Ap2PowK1S34.t0_s1_p2_part (s1_b2_4.getD 0 0) (s1_b2_4.getD 1 0)
     let winU := s1_b2_4.getD 2 0
     [evalStageMom44SideSplitFast 1 16 2 false low.1 low.2 winU, evalStageMom44SideSplitFast 1 16 2 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_m2 : List ℕ := s1_m2_raw.1

private theorem s1_m2_eq : s1_m2 = let low := lowSumsRange44to30FromPre (KStage 1 2) (stageW0 1 2 false) Ap2PowK1S34.t0_s1_p2_part (s1_b2_4.getD 0 0) (s1_b2_4.getD 1 0)
     let winU := s1_b2_4.getD 2 0
     [evalStageMom44SideSplit 1 2 false low.1 low.2 winU, evalStageMom44SideSplit 1 2 true low.1 low.2 winU] := by
  refine s1_m2_raw.2.trans ?_
  rw [s1_b2_4_emp, cond_false_eq]
  rw [show KStage 1 2 = 10485760 by decide, show stageW0 1 2 false = 42803535 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem s1_m2_emp : s1_m2.isEmpty = false := by
  rw [show s1_m2 = s1_m2_raw.1 from rfl, s1_m2_raw.2, s1_b2_4_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_b1_4_1_raw : {xs : List ℕ // xs = cond s1_m2.isEmpty []
    ([coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 1 (Ap2PowK1B1T0.b1_s1.getD 1 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_b1_4_1 : List ℕ := s1_b1_4_1_raw.1

private theorem s1_b1_4_1_eq : s1_b1_4_1 = [coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 1 (Ap2PowK1B1T0.b1_s1.getD 1 0)] := by
  refine s1_b1_4_1_raw.2.trans ?_
  rw [s1_m2_emp]; rfl

private theorem s1_b1_4_1_emp : s1_b1_4_1.isEmpty = false := by
  rw [show s1_b1_4_1 = s1_b1_4_1_raw.1 from rfl, s1_b1_4_1_raw.2, s1_m2_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_m3_raw : {xs : List ℕ // xs = cond s1_b1_4_1.isEmpty []
    (let low := lowSumsRange44to30FromPre (10485760) (35232078) [Ap2PowK1S34.t0_s1_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b3_mom_1, Ap2PowK1S34.t0_s1_b3_mom_2] (Ap2PowK1S34.t0_s1_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s1_b3_mom_3.getD 3 0)
     let winU := Ap2PowK1S34.t0_s1_b3_mom_3.getD 4 0
     [evalStageMom44SideSplitFast 1 16 3 false low.1 low.2 winU, evalStageMom44SideSplitFast 1 16 3 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_m3 : List ℕ := s1_m3_raw.1

private theorem s1_m3_eq : s1_m3 = let low := lowSumsRange44to30FromPre (KStage 1 3) (stageW0 1 3 false) [Ap2PowK1S34.t0_s1_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b3_mom_1, Ap2PowK1S34.t0_s1_b3_mom_2] (Ap2PowK1S34.t0_s1_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s1_b3_mom_3.getD 3 0)
     let winU := Ap2PowK1S34.t0_s1_b3_mom_3.getD 4 0
     [evalStageMom44SideSplit 1 3 false low.1 low.2 winU, evalStageMom44SideSplit 1 3 true low.1 low.2 winU] := by
  refine s1_m3_raw.2.trans ?_
  rw [s1_b1_4_1_emp, cond_false_eq]
  rw [show KStage 1 3 = 10485760 by decide, show stageW0 1 3 false = 35232078 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem s1_m3_emp : s1_m3.isEmpty = false := by
  rw [show s1_m3 = s1_m3_raw.1 from rfl, s1_m3_raw.2, s1_b1_4_1_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_b1_4_2_raw : {xs : List ℕ // xs = cond s1_m3.isEmpty []
    ([coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 2 (Ap2PowK1B1T0.b1_s1.getD 2 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_b1_4_2 : List ℕ := s1_b1_4_2_raw.1

private theorem s1_b1_4_2_eq : s1_b1_4_2 = [coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 2 (Ap2PowK1B1T0.b1_s1.getD 2 0)] := by
  refine s1_b1_4_2_raw.2.trans ?_
  rw [s1_m3_emp]; rfl

private theorem s1_b1_4_2_emp : s1_b1_4_2.isEmpty = false := by
  rw [show s1_b1_4_2 = s1_b1_4_2_raw.1 from rfl, s1_b1_4_2_raw.2, s1_m3_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_m4_raw : {xs : List ℕ // xs = cond s1_b1_4_2.isEmpty []
    (let low := lowSumsRange44to30FromPre (10485760) (27660621) [Ap2PowK1S34.t0_s1_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b4_bun_1.getD 0 []] ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 3 0)
     let winU := (Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 4 0 + Ap2PowK1S34.t0_s1_b4_mom_3.getD 4 0
     [evalStageMom44SideSplitFast 1 16 4 false low.1 low.2 winU, evalStageMom44SideSplitFast 1 16 4 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_m4 : List ℕ := s1_m4_raw.1

private theorem s1_m4_eq : s1_m4 = let low := lowSumsRange44to30FromPre (KStage 1 4) (stageW0 1 4 false) [Ap2PowK1S34.t0_s1_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b4_bun_1.getD 0 []] ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 3 0)
     let winU := (Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 4 0 + Ap2PowK1S34.t0_s1_b4_mom_3.getD 4 0
     [evalStageMom44SideSplit 1 4 false low.1 low.2 winU, evalStageMom44SideSplit 1 4 true low.1 low.2 winU] := by
  refine s1_m4_raw.2.trans ?_
  rw [s1_b1_4_2_emp, cond_false_eq]
  rw [show KStage 1 4 = 10485760 by decide, show stageW0 1 4 false = 27660621 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem s1_m4_emp : s1_m4.isEmpty = false := by
  rw [show s1_m4 = s1_m4_raw.1 from rfl, s1_m4_raw.2, s1_b1_4_2_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_b2_16_0_raw : {xs : List ℕ // xs = cond s1_m4.isEmpty []
    ([coarsenTruncChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 0 (Ap2PowK1B2T0.b2_pre_s1.getD 0 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_b2_16_0 : List ℕ := s1_b2_16_0_raw.1

private theorem s1_b2_16_0_eq : s1_b2_16_0 = [coarsenTruncChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 0 (Ap2PowK1B2T0.b2_pre_s1.getD 0 0)] := by
  refine s1_b2_16_0_raw.2.trans ?_
  rw [s1_m4_emp]; rfl

private theorem s1_b2_16_0_emp : s1_b2_16_0.isEmpty = false := by
  rw [show s1_b2_16_0 = s1_b2_16_0_raw.1 from rfl, s1_b2_16_0_raw.2, s1_m4_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_m5_raw : {xs : List ℕ // xs = cond s1_b2_16_0.isEmpty []
    (let s1_b5 := runStage5_0_of_co 1 [s1_b1_4_0.getD 0 0, s1_b1_4_1.getD 0 0, s1_b1_4_2.getD 0 0] [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_2.getD 1 []).getD 0 0]
     let K5 := 2621440; let W05 := 5022290; let len5 := 1328391
     let rem := lowSumsRem44 K5 W05 (s1_b5.getD (1) 0)
     let low := lowSumsRange44to30FromPre K5 W05 (let pr := lowSumsChunk44 K5 (s1_b5.getD (0) 0); [[pr.1, pr.2]]) rem.1 rem.2
     let winU := extractWinSeg44to30 K5 W05 len5 1 (s1_b5.getD (1) 0) + extractWinSeg44to30 K5 W05 len5 2 (s1_b5.getD (2) 0)
     [evalStageMom44SideSplit 1 5 false low.1 low.2 winU, evalStageMom44SideSplit 1 5 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_m5 : List ℕ := s1_m5_raw.1

private theorem s1_m5_eq : s1_m5 = let s1_b5 := runStage5_0_of_co 1 [s1_b1_4_0.getD 0 0, s1_b1_4_1.getD 0 0, s1_b1_4_2.getD 0 0] [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_2.getD 1 []).getD 0 0]
     let K5 := KStage 1 5; let W05 := stageW0 1 5 false; let len5 := evalStageMom44PairSplitLen 1 5
     let rem := lowSumsRem44 K5 W05 (s1_b5.getD (1) 0)
     let low := lowSumsRange44to30FromPre K5 W05 (let pr := lowSumsChunk44 K5 (s1_b5.getD (0) 0); [[pr.1, pr.2]]) rem.1 rem.2
     let winU := extractWinSeg44to30 K5 W05 len5 1 (s1_b5.getD (1) 0) + extractWinSeg44to30 K5 W05 len5 2 (s1_b5.getD (2) 0)
     [evalStageMom44SideSplit 1 5 false low.1 low.2 winU, evalStageMom44SideSplit 1 5 true low.1 low.2 winU] := by
  refine s1_m5_raw.2.trans ?_
  rw [s1_b2_16_0_emp, cond_false_eq]
  rw [show KStage 1 5 = 2621440 by decide, show stageW0 1 5 false = 5022290 by decide, show evalStageMom44PairSplitLen 1 5 = 1328391 by decide]

private theorem s1_m5_emp : s1_m5.isEmpty = false := by
  rw [show s1_m5 = s1_m5_raw.1 from rfl, s1_m5_raw.2, s1_b2_16_0_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_b2_16_1_raw : {xs : List ℕ // xs = cond s1_m5.isEmpty []
    ([coarsenTruncChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 1 (Ap2PowK1B2T0.b2_pre_s1.getD 1 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_b2_16_1 : List ℕ := s1_b2_16_1_raw.1

private theorem s1_b2_16_1_eq : s1_b2_16_1 = [coarsenTruncChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 1 (Ap2PowK1B2T0.b2_pre_s1.getD 1 0)] := by
  refine s1_b2_16_1_raw.2.trans ?_
  rw [s1_m5_emp]; rfl

private theorem s1_b2_16_1_emp : s1_b2_16_1.isEmpty = false := by
  rw [show s1_b2_16_1 = s1_b2_16_1_raw.1 from rfl, s1_b2_16_1_raw.2, s1_m5_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_m6_raw : {xs : List ℕ // xs = cond s1_b2_16_1.isEmpty []
    (let s1_b6 := runStage6_0_of_co 1 [s1_b2_16_0.getD 0 0, s1_b2_16_1.getD 0 0] [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_1.getD 2 []).getD 0 0]
     let K6 := 655360; let W06 := 782355; let len6 := 332100
     let rem := lowSumsRem44 K6 W06 (s1_b6.getD (1) 0)
     let low := lowSumsRange44to30FromPre K6 W06 (let pr := lowSumsChunk44 K6 (s1_b6.getD (0) 0); [[pr.1, pr.2]]) rem.1 rem.2
     let winU := extractWinSeg44to30 K6 W06 len6 1 (s1_b6.getD (1) 0)
     [evalStageMom44SideSplit 1 6 false low.1 low.2 winU, evalStageMom44SideSplit 1 6 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_m6 : List ℕ := s1_m6_raw.1

private theorem s1_m6_eq : s1_m6 = let s1_b6 := runStage6_0_of_co 1 [s1_b2_16_0.getD 0 0, s1_b2_16_1.getD 0 0] [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_1.getD 2 []).getD 0 0]
     let K6 := KStage 1 6; let W06 := stageW0 1 6 false; let len6 := evalStageMom44PairSplitLen 1 6
     let rem := lowSumsRem44 K6 W06 (s1_b6.getD (1) 0)
     let low := lowSumsRange44to30FromPre K6 W06 (let pr := lowSumsChunk44 K6 (s1_b6.getD (0) 0); [[pr.1, pr.2]]) rem.1 rem.2
     let winU := extractWinSeg44to30 K6 W06 len6 1 (s1_b6.getD (1) 0)
     [evalStageMom44SideSplit 1 6 false low.1 low.2 winU, evalStageMom44SideSplit 1 6 true low.1 low.2 winU] := by
  refine s1_m6_raw.2.trans ?_
  rw [s1_b2_16_1_emp, cond_false_eq]
  rw [show KStage 1 6 = 655360 by decide, show stageW0 1 6 false = 782355 by decide, show evalStageMom44PairSplitLen 1 6 = 332100 by decide]

private theorem s1_m6_emp : s1_m6.isEmpty = false := by
  rw [show s1_m6 = s1_m6_raw.1 from rfl, s1_m6_raw.2, s1_b2_16_1_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s1_m7_raw : {xs : List ℕ // xs = cond s1_m6.isEmpty []
    (let s1_b7 := runStage7_0_of_co 1 [(Ap2PowK1S34.t0_s1_b3_bun_0.getD 1 []).getD 0 0] [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 3 []).getD 0 0]
     let K7 := 163840; let W07 := 77284; let len7 := 83026
     let rem := lowSumsRem44 K7 W07 (s1_b7.getD (0) 0)
     let low := lowSumsRange44to30FromPre K7 W07 [] rem.1 rem.2
     let winU := extractWinSeg44to30 K7 W07 len7 0 (s1_b7.getD (0) 0)
     [evalStageMom44SideSplit 1 7 false low.1 low.2 winU, evalStageMom44SideSplit 1 7 true low.1 low.2 winU])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s1_m7 : List ℕ := s1_m7_raw.1

private theorem s1_m7_eq : s1_m7 = let s1_b7 := runStage7_0_of_co 1 [(Ap2PowK1S34.t0_s1_b3_bun_0.getD 1 []).getD 0 0] [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 3 []).getD 0 0]
     let K7 := KStage 1 7; let W07 := stageW0 1 7 false; let len7 := evalStageMom44PairSplitLen 1 7
     let rem := lowSumsRem44 K7 W07 (s1_b7.getD (0) 0)
     let low := lowSumsRange44to30FromPre K7 W07 [] rem.1 rem.2
     let winU := extractWinSeg44to30 K7 W07 len7 0 (s1_b7.getD (0) 0)
     [evalStageMom44SideSplit 1 7 false low.1 low.2 winU, evalStageMom44SideSplit 1 7 true low.1 low.2 winU] := by
  refine s1_m7_raw.2.trans ?_
  rw [s1_m6_emp, cond_false_eq]
  rw [show KStage 1 7 = 163840 by decide, show stageW0 1 7 false = 77284 by decide, show evalStageMom44PairSplitLen 1 7 = 83026 by decide]

private theorem s1_m7_emp : s1_m7.isEmpty = false := by
  rw [show s1_m7 = s1_m7_raw.1 from rfl, s1_m7_raw.2, s1_m6_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p10_val_raw : {xs : List (ℕ × ℕ) // xs = cond s1_m7.isEmpty []
    ([combineStageMoms0 bp1.1 (s1_m1.getD 0 0, s1_m1.getD 1 0) (s1_m2.getD 0 0, s1_m2.getD 1 0) (s1_m3.getD 0 0, s1_m3.getD 1 0) (s1_m4.getD 0 0, s1_m4.getD 1 0) (s1_m5.getD 0 0, s1_m5.getD 1 0) (s1_m6.getD 0 0, s1_m6.getD 1 0) (s1_m7.getD 0 0, s1_m7.getD 1 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p10_val : List (ℕ × ℕ) := p10_val_raw.1

theorem p10_val_emp : p10_val.isEmpty = false := by
  rw [show p10_val = p10_val_raw.1 from rfl, p10_val_raw.2, s1_m7_emp, cond_false_eq]; rfl

theorem p10_sound : PairSoundAt 1 1 0 p10_val := by
  have hsupp := atom_logBin_supp 1 (by decide)
  have hbd := scalar_bounds_all 1 (by decide)
  have hb1_4 : [s1_b1_4_0.getD 0 0, s1_b1_4_1.getD 0 0, s1_b1_4_2.getD 0 0] = coarsenTruncListZ 2 44 (Kchunk 1 / 4) (limStage 1 5) Ap2PowK1B1T0.b1_s1 := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [Ap2PowK1B1T0.b1_s1_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 1 / 4) (limStage 1 5) = 3 := by decide
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · rw [getD_triple_0, s1_b1_4_0_eq]; exact getD_singleton_zero _ _
    · rw [getD_triple_1, s1_b1_4_1_eq]; exact getD_singleton_zero _ _
    · rw [getD_triple_2, s1_b1_4_2_eq]; exact getD_singleton_zero _ _
  have hb2_16_pre : [s1_b2_16_0.getD 0 0, s1_b2_16_1.getD 0 0] = coarsenTruncListZ 4 44 (Kchunk 1 / 16) (limStage 1 6) Ap2PowK1B2T0.b2_pre_s1 := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [Ap2PowK1B2T0.b2_pre_s1_len]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 1 / 16) (limStage 1 6) = 2 := by decide
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_pair_zero, s1_b2_16_0_eq]; exact getD_singleton_zero _ _
    · rw [getD_pair_one, s1_b2_16_1_eq]; exact getD_singleton_zero _ _
  have hb4_4 : [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_2.getD 1 []).getD 0 0] = coarsenTruncListZ 2 44 (Kchunk 1 / 4) (limStage 1 5) s1_b4_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [s1_b4_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have h40 : s1_b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 0) := by unfold s1_b4_full; exact getD_quad_0 _ _ _ _ _
    have h41 : s1_b4_full.getD 1 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 1) := by unfold s1_b4_full; exact getD_quad_1 _ _ _ _ _
    have h42 : s1_b4_full.getD 2 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 2) := by unfold s1_b4_full; exact getD_quad_2 _ _ _ _ _
    have hn : nChunks (Kchunk 1 / 4) (limStage 1 5) = 3 := by decide
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · rw [getD_triple_0, Ap2PowK1S34.t0_s1_b4_bun_0_eq, ← h40]; dsimp only
      rw [getD_quad_1]
      exact getD_singleton_zero _ _
    · rw [getD_triple_1, Ap2PowK1S34.t0_s1_b4_bun_1_eq, ← h41]; dsimp only
      rw [getD_triple_1]
      exact getD_singleton_zero _ _
    · rw [getD_triple_2, Ap2PowK1S34.t0_s1_b4_bun_2_eq, ← h42]; dsimp only
      rw [getD_pair_one]
      exact getD_singleton_zero _ _
  have hb4_16 : [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_1.getD 2 []).getD 0 0] = coarsenTruncListZ 4 44 (Kchunk 1 / 16) (limStage 1 6) s1_b4_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [s1_b4_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have h40 : s1_b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 0) := by unfold s1_b4_full; exact getD_quad_0 _ _ _ _ _
    have h41 : s1_b4_full.getD 1 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 1) := by unfold s1_b4_full; exact getD_quad_1 _ _ _ _ _
    have hn : nChunks (Kchunk 1 / 16) (limStage 1 6) = 2 := by decide
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_pair_zero, Ap2PowK1S34.t0_s1_b4_bun_0_eq, ← h40]; dsimp only
      rw [getD_quad_2, getD_singleton_zero]
      exact b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_1 4 (by decide)) s1_b4_sound
    · rw [getD_pair_one, Ap2PowK1S34.t0_s1_b4_bun_1_eq, ← h41]; dsimp only
      rw [getD_triple_2, getD_singleton_zero]
      exact b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_1 4 (by decide)) s1_b4_sound
  have hb3_64 : [(Ap2PowK1S34.t0_s1_b3_bun_0.getD 1 []).getD 0 0] = coarsenTruncListZ 6 44 (Kchunk 1 / 64) (limStage 1 7) s1_b3_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [s1_b3_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hc0 : c = 0 := by (have : nChunks (Kchunk 1 / 64) (limStage 1 7) = 1 := by decide); omega
    subst hc0
    have h30 : s1_b3_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 0) := by unfold s1_b3_full; exact getD_quad_0 _ _ _ _ _
    rw [getD_singleton_zero, Ap2PowK1S34.t0_s1_b3_bun_0_eq, ← h30]; dsimp only
    rw [getD_pair_one]
    exact getD_singleton_zero _ _
  have hb4_64 : [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 3 []).getD 0 0] = coarsenTruncListZ 6 44 (Kchunk 1 / 64) (limStage 1 7) s1_b4_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [s1_b4_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hc0 : c = 0 := by (have : nChunks (Kchunk 1 / 64) (limStage 1 7) = 1 := by decide); omega
    subst hc0
    have h40 : s1_b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 0) := by unfold s1_b4_full; exact getD_quad_0 _ _ _ _ _
    rw [getD_singleton_zero, Ap2PowK1S34.t0_s1_b4_bun_0_eq, ← h40]; dsimp only
    rw [getD_quad_3, getD_singleton_zero]
    rw [b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_1 4 (by decide)) s1_b4_sound]
    exact b4_chunk_co64_of_co16_0 (by decide) (by decide) (hlt28_1 4 (by decide)) s1_b4_sound
  set s1_b5 := runStage5_0_of_co 1 [s1_b1_4_0.getD 0 0, s1_b1_4_1.getD 0 0, s1_b1_4_2.getD 0 0] [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_2.getD 1 []).getD 0 0]
  set s1_b6 := runStage6_0_of_co 1 [s1_b2_16_0.getD 0 0, s1_b2_16_1.getD 0 0] [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK1S34.t0_s1_b4_bun_1.getD 2 []).getD 0 0]
  set s1_b7 := runStage7_0_of_co 1 [(Ap2PowK1S34.t0_s1_b3_bun_0.getD 1 []).getD 0 0] [(Ap2PowK1S34.t0_s1_b4_bun_0.getD 3 []).getD 0 0]
  have hb5 : BlockStage0 1 1 5 s1_b5 := stage5_1D_of_co_sound (by decide) hsupp hbd Ap2PowK1B1T0.b1_s1_sound s1_b4_sound hb1_4 hb4_4
  have hb6 : BlockStage0 1 1 6 s1_b6 := stage6_1D_of_co_sound (by decide) hsupp hbd s1_b2_sound s1_b4_sound (hb2_16_pre.trans s1_b2_co16_eq.symm) hb4_16
  have hb7 : BlockStage0 1 1 7 s1_b7 := stage7_1D_of_co_sound (by decide) hsupp hbd s1_b3_sound s1_b4_sound hb3_64 hb4_64
  have hpart1 : ∀ c < c1NumChunks 1,
      (Ap2PowK1S34.t0_s1_p1_part.getD c []).getD 0 0 = (lowSumsChunk44 (KStage 1 1) (Ap2PowK1B1T0.b1_s1.getD (c) 0)).1 ∧
      (Ap2PowK1S34.t0_s1_p1_part.getD c []).getD 1 0 = (lowSumsChunk44 (KStage 1 1) (Ap2PowK1B1T0.b1_s1.getD (c) 0)).2 := by
    intro c hc
    have hc4 : c < 4 := lt_of_lt_of_le hc (by decide)
    rw [Ap2PowK1S34.t0_s1_p1_part_eq, map_range_getD 4 c _ _ hc4]
    exact ⟨rfl, rfl⟩
  have hm1 := stageMom0P1FromPre_sound (by decide) Ap2PowK1B1T0.b1_s1_sound (hlt28_1 1 (by decide)) hpart1
  dsimp only at hm1
  have hm1_e : Ap2PowK1EndT0.s1_m1 = stageMomP1FromPre 1 Ap2PowK1S34.t0_s1_p1_part := s1_m1_eq
  rw [← hm1_e] at hm1
  
  have hpart2 : ∀ c < stageW0 1 2 false / KStage 1 2,
      (Ap2PowK1S34.t0_s1_p2_part.getD c []).getD 0 0 = (lowSumsChunk44 (KStage 1 2) (s1_b2_full.getD (c) 0)).1 ∧
      (Ap2PowK1S34.t0_s1_p2_part.getD c []).getD 1 0 = (lowSumsChunk44 (KStage 1 2) (s1_b2_full.getD (c) 0)).2 := by
    intro c hc
    have hc4 : c < 4 := lt_of_lt_of_le hc (by decide)
    have hpre : s1_b2_full.getD (c) 0 = Ap2PowK1B2T0.b2_pre_s1.getD (c) 0 := by
      simp only [s1_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [Ap2PowK1B2T0.b2_pre_s1_len]; exact hc4)]
    rw [Ap2PowK1S34.t0_s1_p2_part_eq, map_range_getD 4 c _ _ hc4, hpre]
    exact ⟨rfl, rfl⟩
  have hrem2 : stageW0 1 2 false % KStage 1 2 ≠ 0 →
      s1_b2_4.getD 0 0 = (lowSumsRem44 (KStage 1 2) (stageW0 1 2 false) (s1_b2_full.getD (stageW0 1 2 false / KStage 1 2) 0)).1 ∧
      s1_b2_4.getD 1 0 = (lowSumsRem44 (KStage 1 2) (stageW0 1 2 false) (s1_b2_full.getD (stageW0 1 2 false / KStage 1 2) 0)).2 := by
    intro _
    have hdiv : stageW0 1 2 false / KStage 1 2 = 4 := by decide
    rw [hdiv, s1_b2_4_eq]
    have h24 : s1_b2_full.getD (4) 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s1 4) := by
      simp only [s1_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [Ap2PowK1B2T0.b2_pre_s1_len]), Ap2PowK1B2T0.b2_pre_s1_len, Nat.sub_self]
      rfl
    rw [h24]
    generalize truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s1 4) = cv2
    unfold streamChunk2Tail
    rw [streamChunk2TailLit_get0 _ _ _ _ _ (by decide), streamChunk2TailLit_get1 _ _ _ _ _ (by decide)]
    exact ⟨rfl, rfl⟩
  have hwin2 : s1_b2_4.getD 2 0 =
      (if evalStageMom44PairSplitLen 1 2 = 0 then 0
       else
         let K := KStage 1 2
         let start := stageW0 1 2 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 2 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 2) (c0 + i) (s1_b2_full.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 2 ≠ 0 := by decide
    have hc0 : stageW0 1 2 false / KStage 1 2 = 4 := by decide
    have hc1 : (stageW0 1 2 false + evalStageMom44PairSplitLen 1 2 - 1) / KStage 1 2 = 4 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (4 + 1 - 4 : ℕ) = 1 from rfl, sum_map_range_one]
    rw [Nat.add_zero]
    rw [s1_b2_4_eq]
    have h24 : s1_b2_full.getD (4) 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s1 4) := by
      simp only [s1_b2_full, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [Ap2PowK1B2T0.b2_pre_s1_len]), Ap2PowK1B2T0.b2_pre_s1_len, Nat.sub_self]
      rfl
    rw [h24]
    generalize truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4 (chunkSqAtZ 44 (Kchunk 1) Ap2PowK1B1T0.b1_s1 4) = cv2
    rw [streamChunk2Tail, streamChunk2TailLit_get2]
  have hm2 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) s1_b2_sound (hlt28_1 2 (by decide)) hpart2 hrem2 hwin2
  dsimp only at hm2
  have hm2_F : s1_m2.getD 0 0 =
      evalStageMom44SideSplit 1 2 false
        (lowSumsRange44to30FromPre (KStage 1 2) (stageW0 1 2 false) (Ap2PowK1S34.t0_s1_p2_part) (s1_b2_4.getD 0 0) (s1_b2_4.getD 1 0)).1
        (lowSumsRange44to30FromPre (KStage 1 2) (stageW0 1 2 false) (Ap2PowK1S34.t0_s1_p2_part) (s1_b2_4.getD 0 0) (s1_b2_4.getD 1 0)).2
        (s1_b2_4.getD 2 0) := by
    rw [s1_m2_eq]; exact getD_pair_zero _ _ _
  have hm2_T : s1_m2.getD 1 0 =
      evalStageMom44SideSplit 1 2 true
        (lowSumsRange44to30FromPre (KStage 1 2) (stageW0 1 2 false) (Ap2PowK1S34.t0_s1_p2_part) (s1_b2_4.getD 0 0) (s1_b2_4.getD 1 0)).1
        (lowSumsRange44to30FromPre (KStage 1 2) (stageW0 1 2 false) (Ap2PowK1S34.t0_s1_p2_part) (s1_b2_4.getD 0 0) (s1_b2_4.getD 1 0)).2
        (s1_b2_4.getD 2 0) := by
    rw [s1_m2_eq]; exact getD_pair_one _ _ _
  rw [← hm2_F, ← hm2_T] at hm2
  have hpart3 : ∀ c < stageW0 1 3 false / KStage 1 3,
      (([Ap2PowK1S34.t0_s1_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b3_mom_1, Ap2PowK1S34.t0_s1_b3_mom_2] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 1 3) (s1_b3_full.getD (c) 0)).1 ∧
      (([Ap2PowK1S34.t0_s1_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b3_mom_1, Ap2PowK1S34.t0_s1_b3_mom_2] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 1 3) (s1_b3_full.getD (c) 0)).2 := by
    intro c hc
    have hc3 : c < 3 := lt_of_lt_of_le hc (by decide)
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · rw [getD_triple_0, Ap2PowK1S34.t0_s1_b3_bun_0_eq]
      have h30 : s1_b3_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 0) := by unfold s1_b3_full; exact getD_quad_0 _ _ _ _ _
      rw [h30]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 0) = row30; dsimp only; rw [getD_pair_zero]; unfold Ap2PowK1S34.streamChunk3Mom
      rw [Ap2PowK1S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_triple_1, Ap2PowK1S34.t0_s1_b3_mom_1_eq]
      have h31 : s1_b3_full.getD 1 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 1 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 1) := by unfold s1_b3_full; exact getD_quad_1 _ _ _ _ _
      rw [h31]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 3) 1 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 1) = cv31; unfold Ap2PowK1S34.streamChunk3Mom
      rw [Ap2PowK1S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_triple_2, Ap2PowK1S34.t0_s1_b3_mom_2_eq]
      have h32 : s1_b3_full.getD 2 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 2 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 2) := by unfold s1_b3_full; exact getD_quad_2 _ _ _ _ _
      rw [h32]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 3) 2 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 2) = cv32; unfold Ap2PowK1S34.streamChunk3Mom
      rw [Ap2PowK1S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hrem3 : stageW0 1 3 false % KStage 1 3 ≠ 0 →
      Ap2PowK1S34.t0_s1_b3_mom_3.getD 2 0 = (lowSumsRem44 (KStage 1 3) (stageW0 1 3 false) (s1_b3_full.getD (stageW0 1 3 false / KStage 1 3) 0)).1 ∧
      Ap2PowK1S34.t0_s1_b3_mom_3.getD 3 0 = (lowSumsRem44 (KStage 1 3) (stageW0 1 3 false) (s1_b3_full.getD (stageW0 1 3 false / KStage 1 3) 0)).2 := by
    intro _
    have hdiv : stageW0 1 3 false / KStage 1 3 = 3 := by decide
    have h33 : s1_b3_full.getD 3 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 3) := by unfold s1_b3_full; exact getD_quad_3 _ _ _ _ _
    rw [hdiv, Ap2PowK1S34.t0_s1_b3_mom_3_eq, h33]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 3) = cv33; unfold Ap2PowK1S34.streamChunk3Mom
    rw [Ap2PowK1S34.streamChunkMomLit_get2 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get3 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hwin3 : Ap2PowK1S34.t0_s1_b3_mom_3.getD 4 0 =
      (if evalStageMom44PairSplitLen 1 3 = 0 then 0
       else
         let K := KStage 1 3
         let start := stageW0 1 3 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 3 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 3) (c0 + i) (s1_b3_full.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 3 ≠ 0 := by decide
    have hc0 : stageW0 1 3 false / KStage 1 3 = 3 := by decide
    have hc1 : (stageW0 1 3 false + evalStageMom44PairSplitLen 1 3 - 1) / KStage 1 3 = 3 := by decide
    have h33 : s1_b3_full.getD 3 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 3) := by unfold s1_b3_full; exact getD_quad_3 _ _ _ _ _
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (3 + 1 - 3 : ℕ) = 1 from rfl, sum_map_range_one]
    rw [Nat.add_zero]
    rw [Ap2PowK1S34.t0_s1_b3_mom_3_eq, h33]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s1) Ap2PowK1B1T0.b1_s1 3) = cv33; rw [Ap2PowK1S34.streamChunk3Mom, Ap2PowK1S34.streamChunkMomLit_get4]
  have hm3 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) s1_b3_sound (hlt28_1 3 (by decide)) hpart3 hrem3 hwin3
  dsimp only at hm3
  have hm3_F : s1_m3.getD 0 0 =
      evalStageMom44SideSplit 1 3 false
        (lowSumsRange44to30FromPre (KStage 1 3) (stageW0 1 3 false) ([Ap2PowK1S34.t0_s1_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b3_mom_1, Ap2PowK1S34.t0_s1_b3_mom_2]) (Ap2PowK1S34.t0_s1_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s1_b3_mom_3.getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 1 3) (stageW0 1 3 false) ([Ap2PowK1S34.t0_s1_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b3_mom_1, Ap2PowK1S34.t0_s1_b3_mom_2]) (Ap2PowK1S34.t0_s1_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s1_b3_mom_3.getD 3 0)).2
        (Ap2PowK1S34.t0_s1_b3_mom_3.getD 4 0) := by
    rw [s1_m3_eq]; exact getD_pair_zero _ _ _
  have hm3_T : s1_m3.getD 1 0 =
      evalStageMom44SideSplit 1 3 true
        (lowSumsRange44to30FromPre (KStage 1 3) (stageW0 1 3 false) ([Ap2PowK1S34.t0_s1_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b3_mom_1, Ap2PowK1S34.t0_s1_b3_mom_2]) (Ap2PowK1S34.t0_s1_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s1_b3_mom_3.getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 1 3) (stageW0 1 3 false) ([Ap2PowK1S34.t0_s1_b3_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b3_mom_1, Ap2PowK1S34.t0_s1_b3_mom_2]) (Ap2PowK1S34.t0_s1_b3_mom_3.getD 2 0) (Ap2PowK1S34.t0_s1_b3_mom_3.getD 3 0)).2
        (Ap2PowK1S34.t0_s1_b3_mom_3.getD 4 0) := by
    rw [s1_m3_eq]; exact getD_pair_one _ _ _
  rw [← hm3_F, ← hm3_T] at hm3
  have hpart4 : ∀ c < stageW0 1 4 false / KStage 1 4,
      (([Ap2PowK1S34.t0_s1_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b4_bun_1.getD 0 []] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 1 4) (s1_b4_full.getD (c) 0)).1 ∧
      (([Ap2PowK1S34.t0_s1_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b4_bun_1.getD 0 []] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 1 4) (s1_b4_full.getD (c) 0)).2 := by
    intro c hc
    have hc2 : c < 2 := lt_of_lt_of_le hc (by decide)
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_pair_zero, Ap2PowK1S34.t0_s1_b4_bun_0_eq]
      have h40 : s1_b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 0) := by unfold s1_b4_full; exact getD_quad_0 _ _ _ _ _
      rw [h40]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 0) = row40; dsimp only
      rw [getD_quad_0]; unfold Ap2PowK1S34.streamChunk4Mom
      rw [Ap2PowK1S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_pair_one, Ap2PowK1S34.t0_s1_b4_bun_1_eq]
      have h41 : s1_b4_full.getD 1 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 1) := by unfold s1_b4_full; exact getD_quad_1 _ _ _ _ _
      rw [h41]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 1) = row41; dsimp only; rw [getD_triple_0]; unfold Ap2PowK1S34.streamChunk4Mom
      rw [Ap2PowK1S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hrem4 : stageW0 1 4 false % KStage 1 4 ≠ 0 →
      (Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 2 0 = (lowSumsRem44 (KStage 1 4) (stageW0 1 4 false) (s1_b4_full.getD (stageW0 1 4 false / KStage 1 4) 0)).1 ∧
      (Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 3 0 = (lowSumsRem44 (KStage 1 4) (stageW0 1 4 false) (s1_b4_full.getD (stageW0 1 4 false / KStage 1 4) 0)).2 := by
    intro _
    have hdiv : stageW0 1 4 false / KStage 1 4 = 2 := by decide
    have h42 : s1_b4_full.getD 2 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 2) := by unfold s1_b4_full; exact getD_quad_2 _ _ _ _ _
    rw [hdiv, Ap2PowK1S34.t0_s1_b4_bun_2_eq, h42]; generalize truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 2) = row42; dsimp only; rw [getD_pair_zero]; unfold Ap2PowK1S34.streamChunk4Mom
    rw [Ap2PowK1S34.streamChunkMomLit_get2 _ _ _ _ _ (by decide), Ap2PowK1S34.streamChunkMomLit_get3 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hwin4 : (Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 4 0 + Ap2PowK1S34.t0_s1_b4_mom_3.getD 4 0 =
      (if evalStageMom44PairSplitLen 1 4 = 0 then 0
       else
         let K := KStage 1 4
         let start := stageW0 1 4 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 4 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 4) (c0 + i) (s1_b4_full.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 4 ≠ 0 := by decide
    have hc0 : stageW0 1 4 false / KStage 1 4 = 2 := by decide
    have hc1 : (stageW0 1 4 false + evalStageMom44PairSplitLen 1 4 - 1) / KStage 1 4 = 3 := by decide
    have h42 : s1_b4_full.getD 2 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 2) := by unfold s1_b4_full; exact getD_quad_2 _ _ _ _ _
    have h43 : s1_b4_full.getD 3 0 = truncChunkZ 44 (Kchunk 1) (limStage 1 4) 3 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 3) := by unfold s1_b4_full; exact getD_quad_3 _ _ _ _ _
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (3 + 1 - 2 : ℕ) = 2 from rfl, sum_map_range_two]
    rw [Nat.add_zero, show (2 + 1 : ℕ) = 3 from rfl, Ap2PowK1S34.t0_s1_b4_bun_2_eq, Ap2PowK1S34.t0_s1_b4_mom_3_eq, h42, h43]
    generalize truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 2) = row42
    generalize truncChunkZ 44 (Kchunk 1) (limStage 1 4) 3 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s1) 3) = cv43
    dsimp only; rw [getD_pair_zero]
    unfold Ap2PowK1S34.streamChunk4Mom
    rw [Ap2PowK1S34.streamChunkMomLit_get4, Ap2PowK1S34.streamChunkMomLit_get4]
  have hm4 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) s1_b4_sound (hlt28_1 4 (by decide)) hpart4 hrem4 hwin4
  dsimp only at hm4
  have hm4_F : s1_m4.getD 0 0 =
      evalStageMom44SideSplit 1 4 false
        (lowSumsRange44to30FromPre (KStage 1 4) (stageW0 1 4 false) ([Ap2PowK1S34.t0_s1_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b4_bun_1.getD 0 []]) ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 1 4) (stageW0 1 4 false) ([Ap2PowK1S34.t0_s1_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b4_bun_1.getD 0 []]) ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 3 0)).2
        ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 4 0 + Ap2PowK1S34.t0_s1_b4_mom_3.getD 4 0) := by
    rw [s1_m4_eq]; exact getD_pair_zero _ _ _
  have hm4_T : s1_m4.getD 1 0 =
      evalStageMom44SideSplit 1 4 true
        (lowSumsRange44to30FromPre (KStage 1 4) (stageW0 1 4 false) ([Ap2PowK1S34.t0_s1_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b4_bun_1.getD 0 []]) ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 1 4) (stageW0 1 4 false) ([Ap2PowK1S34.t0_s1_b4_bun_0.getD 0 [], Ap2PowK1S34.t0_s1_b4_bun_1.getD 0 []]) ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 2 0) ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 3 0)).2
        ((Ap2PowK1S34.t0_s1_b4_bun_2.getD 0 []).getD 4 0 + Ap2PowK1S34.t0_s1_b4_mom_3.getD 4 0) := by
    rw [s1_m4_eq]; exact getD_pair_one _ _ _
  rw [← hm4_F, ← hm4_T] at hm4
  have hpart5 : ∀ c < stageW0 1 5 false / KStage 1 5,
      (([[(lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).2]] : List (List ℕ)).getD c []).getD 0 0 =
        (lowSumsChunk44 (KStage 1 5) (s1_b5.getD (c) 0)).1 ∧
      (([[(lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).2]] : List (List ℕ)).getD c []).getD 1 0 =
        (lowSumsChunk44 (KStage 1 5) (s1_b5.getD (c) 0)).2 := by
    intro c hc
    have hc0 : c = 0 := by (have : stageW0 1 5 false / KStage 1 5 = 1 := by decide); omega
    subst hc0; rw [getD_singleton_zero, getD_pair_zero, getD_pair_one]; exact ⟨rfl, rfl⟩
  have hrem5 : stageW0 1 5 false % KStage 1 5 ≠ 0 →
      (lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (1) 0)).1 =
        (lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (stageW0 1 5 false / KStage 1 5) 0)).1 ∧
      (lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (1) 0)).2 =
        (lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (stageW0 1 5 false / KStage 1 5) 0)).2 := by
    intro _; have hdiv : stageW0 1 5 false / KStage 1 5 = 1 := by decide
    rw [hdiv]; exact ⟨rfl, rfl⟩
  have hwin5 : extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 1 (s1_b5.getD (1) 0) +
      extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 2 (s1_b5.getD (2) 0) =
      (if evalStageMom44PairSplitLen 1 5 = 0 then 0
       else
         let K := KStage 1 5
         let start := stageW0 1 5 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 5 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 5) (c0 + i) (s1_b5.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 5 ≠ 0 := by decide
    have hc0 : stageW0 1 5 false / KStage 1 5 = 1 := by decide
    have hc1 : (stageW0 1 5 false + evalStageMom44PairSplitLen 1 5 - 1) / KStage 1 5 = 2 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (2 + 1 - 1 : ℕ) = 2 from rfl, sum_map_range_two]
  have hm5 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) hb5 (hlt28_1 5 (by decide)) hpart5 hrem5 hwin5
  dsimp only at hm5
  have hm5_F : s1_m5.getD 0 0 =
      evalStageMom44SideSplit 1 5 false
        (lowSumsRange44to30FromPre (KStage 1 5) (stageW0 1 5 false) ([[(lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (1) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 5) (stageW0 1 5 false) ([[(lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (1) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 1 (s1_b5.getD (1) 0) + extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 2 (s1_b5.getD (2) 0)) := by
    rw [s1_m5_eq]; dsimp only [s1_b5]; exact getD_pair_zero _ _ _
  have hm5_T : s1_m5.getD 1 0 =
      evalStageMom44SideSplit 1 5 true
        (lowSumsRange44to30FromPre (KStage 1 5) (stageW0 1 5 false) ([[(lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (1) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 5) (stageW0 1 5 false) ([[(lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 5) (s1_b5.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 5) (stageW0 1 5 false) (s1_b5.getD (1) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 1 (s1_b5.getD (1) 0) + extractWinSeg44to30 (KStage 1 5) (stageW0 1 5 false) (evalStageMom44PairSplitLen 1 5) 2 (s1_b5.getD (2) 0)) := by
    rw [s1_m5_eq]; dsimp only [s1_b5]; exact getD_pair_one _ _ _
  rw [← hm5_F, ← hm5_T] at hm5
  have hpart6 : ∀ c < stageW0 1 6 false / KStage 1 6,
      (([[(lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).2]] : List (List ℕ)).getD c []).getD 0 0 =
        (lowSumsChunk44 (KStage 1 6) (s1_b6.getD (c) 0)).1 ∧
      (([[(lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).2]] : List (List ℕ)).getD c []).getD 1 0 =
        (lowSumsChunk44 (KStage 1 6) (s1_b6.getD (c) 0)).2 := by
    intro c hc
    have hc0 : c = 0 := by (have : stageW0 1 6 false / KStage 1 6 = 1 := by decide); omega
    subst hc0; rw [getD_singleton_zero, getD_pair_zero, getD_pair_one]; exact ⟨rfl, rfl⟩
  have hrem6 : stageW0 1 6 false % KStage 1 6 ≠ 0 →
      (lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (1) 0)).1 =
        (lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (stageW0 1 6 false / KStage 1 6) 0)).1 ∧
      (lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (1) 0)).2 =
        (lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (stageW0 1 6 false / KStage 1 6) 0)).2 := by
    intro _; have hdiv : stageW0 1 6 false / KStage 1 6 = 1 := by decide
    rw [hdiv]; exact ⟨rfl, rfl⟩
  have hwin6 : extractWinSeg44to30 (KStage 1 6) (stageW0 1 6 false) (evalStageMom44PairSplitLen 1 6) 1 (s1_b6.getD (1) 0) =
      (if evalStageMom44PairSplitLen 1 6 = 0 then 0
       else
         let K := KStage 1 6
         let start := stageW0 1 6 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 6 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 6) (c0 + i) (s1_b6.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 6 ≠ 0 := by decide
    have hc0 : stageW0 1 6 false / KStage 1 6 = 1 := by decide
    have hc1 : (stageW0 1 6 false + evalStageMom44PairSplitLen 1 6 - 1) / KStage 1 6 = 1 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (1 + 1 - 1 : ℕ) = 1 from rfl, sum_map_range_one]
  have hm6 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) hb6 (hlt28_1 6 (by decide)) hpart6 hrem6 hwin6
  dsimp only at hm6
  have hm6_F : s1_m6.getD 0 0 =
      evalStageMom44SideSplit 1 6 false
        (lowSumsRange44to30FromPre (KStage 1 6) (stageW0 1 6 false) ([[(lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (1) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 6) (stageW0 1 6 false) ([[(lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (1) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 6) (stageW0 1 6 false) (evalStageMom44PairSplitLen 1 6) 1 (s1_b6.getD (1) 0)) := by
    rw [s1_m6_eq]; dsimp only [s1_b6]; exact getD_pair_zero _ _ _
  have hm6_T : s1_m6.getD 1 0 =
      evalStageMom44SideSplit 1 6 true
        (lowSumsRange44to30FromPre (KStage 1 6) (stageW0 1 6 false) ([[(lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (1) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 6) (stageW0 1 6 false) ([[(lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).1, (lowSumsChunk44 (KStage 1 6) (s1_b6.getD (0) 0)).2]]) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (1) 0)).1) ((lowSumsRem44 (KStage 1 6) (stageW0 1 6 false) (s1_b6.getD (1) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 6) (stageW0 1 6 false) (evalStageMom44PairSplitLen 1 6) 1 (s1_b6.getD (1) 0)) := by
    rw [s1_m6_eq]; dsimp only [s1_b6]; exact getD_pair_one _ _ _
  rw [← hm6_F, ← hm6_T] at hm6
  have hpart7 : ∀ c < stageW0 1 7 false / KStage 1 7,
      (([] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 1 7) (s1_b7.getD (c) 0)).1 ∧
      (([] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 1 7) (s1_b7.getD (c) 0)).2 := by
    intro c hc; (have hdiv0 : stageW0 1 7 false / KStage 1 7 = 0 := by decide); omega
  have hrem7 : stageW0 1 7 false % KStage 1 7 ≠ 0 →
      (lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (0) 0)).1 =
        (lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (stageW0 1 7 false / KStage 1 7) 0)).1 ∧
      (lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (0) 0)).2 =
        (lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (stageW0 1 7 false / KStage 1 7) 0)).2 := by
    intro _; have hdiv0 : stageW0 1 7 false / KStage 1 7 = 0 := by decide
    rw [hdiv0]; exact ⟨rfl, rfl⟩
  have hwin7 : extractWinSeg44to30 (KStage 1 7) (stageW0 1 7 false) (evalStageMom44PairSplitLen 1 7) 0 (s1_b7.getD (0) 0) =
      (if evalStageMom44PairSplitLen 1 7 = 0 then 0
       else
         let K := KStage 1 7
         let start := stageW0 1 7 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 1 7 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 1 7) (c0 + i) (s1_b7.getD ((c0 + i)) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 1 7 ≠ 0 := by decide
    have hc0 : stageW0 1 7 false / KStage 1 7 = 0 := by decide
    have hc1 : (stageW0 1 7 false + evalStageMom44PairSplitLen 1 7 - 1) / KStage 1 7 = 0 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (0 + 1 - 0 : ℕ) = 1 from rfl, sum_map_range_one]
  have hm7 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) hb7 (hlt28_1 7 (by decide)) hpart7 hrem7 hwin7
  dsimp only at hm7
  have hm7_F : s1_m7.getD 0 0 =
      evalStageMom44SideSplit 1 7 false
        (lowSumsRange44to30FromPre (KStage 1 7) (stageW0 1 7 false) ([]) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (0) 0)).1) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (0) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 7) (stageW0 1 7 false) ([]) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (0) 0)).1) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (0) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 7) (stageW0 1 7 false) (evalStageMom44PairSplitLen 1 7) 0 (s1_b7.getD (0) 0)) := by
    rw [s1_m7_eq]; dsimp only [s1_b7]; exact getD_pair_zero _ _ _
  have hm7_T : s1_m7.getD 1 0 =
      evalStageMom44SideSplit 1 7 true
        (lowSumsRange44to30FromPre (KStage 1 7) (stageW0 1 7 false) ([]) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (0) 0)).1) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (0) 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 1 7) (stageW0 1 7 false) ([]) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (0) 0)).1) ((lowSumsRem44 (KStage 1 7) (stageW0 1 7 false) (s1_b7.getD (0) 0)).2)).2
        (extractWinSeg44to30 (KStage 1 7) (stageW0 1 7 false) (evalStageMom44PairSplitLen 1 7) 0 (s1_b7.getD (0) 0)) := by
    rw [s1_m7_eq]; dsimp only [s1_b7]; exact getD_pair_one _ _ _
  rw [← hm7_F, ← hm7_T] at hm7
  have hp := combineStageMoms0_sound (by decide) hsupp hm1 hm2 hm3 hm4 hm5 hm6 hm7 hlt28_1
  rw [show p10_val = p10_val_raw.1 from rfl, p10_val_raw.2, s1_m7_emp, cond_false_eq, bp1.2]
  exact hp


end Ap2PowK1EndT0
end
