import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA3

noncomputable section
namespace Ap2PowScalarChain
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowSignedOps Ap2PowHistBank Ap2PowLogShort
open Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowResolvedCoarse

set_option maxHeartbeats 800000 in
private theorem checkScalarOut_sound_gen {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {c1 : List (List ℕ)}
    (hc1_len : c1.length = c1NumChunks k)
    (hc1_row : ∀ c < c1NumChunks k, (c1.getD c []).length = 2 * 2 ^ k)
    (hc1_fit : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k,
      Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hc1_get : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k,
      (c1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
          (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
            ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (o : ScalarOut)
    (ho_s1 : o.s1 = s1Chunks k c1)
    (ho_s2Raw : o.s2Raw = chunkSqN 96 (Kchunk k) (nOutStage k 2 + 1) o.s1)
    (ho_s2 : o.s2 = truncChunksN 96 (Kchunk k) (limStage k 2) o.s2Raw)
    (ho_s3Raw : o.s3Raw = chunkMulN 96 (Kchunk k) (nOutStage k 3 + 1)
      (truncChunksN 96 (Kchunk k) (limStage k 3) o.s2) o.s1)
    (ho_s3 : o.s3 = truncChunksN 96 (Kchunk k) (limStage k 3) o.s3Raw)
    (ho_s4Raw : o.s4Raw = chunkSqN 96 (Kchunk k) (nOutStage k 4 + 1)
      (truncChunksN 96 (Kchunk k) (limStage k 4) o.s2))
    (ho_s4 : o.s4 = truncChunksN 96 (Kchunk k) (limStage k 4) o.s4Raw)
    (ho_s5Raw : o.s5Raw = chunkMulN 96 (Kchunk k / 4) (nOutStage k 5 + 1)
      (truncChunksN 96 (Kchunk k / 4) (limStage k 5) (o.s4.map (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))))
      (truncChunksN 96 (Kchunk k / 4) (limStage k 5) (coarsenListN 4 (d1Chunk k) (Kchunk k) o.s1)))
    (ho_s5 : o.s5 = truncChunksN 96 (Kchunk k / 4) (limStage k 5) o.s5Raw)
    (ho_s6Raw : o.s6Raw = chunkMulN 96 (Kchunk k / 16) (nOutStage k 6 + 1)
      (truncChunksN 96 (Kchunk k / 16) (limStage k 6)
        ((o.s4.map (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))).map (coarsen4N 96 (d1Chunk k - 4) (Kchunk k / 16))))
      (truncChunksN 96 (Kchunk k / 16) (limStage k 6) (coarsenListN 16 (d1Chunk k) (Kchunk k) o.s2)))
    (ho_s6 : o.s6 = truncChunksN 96 (Kchunk k / 16) (limStage k 6) o.s6Raw)
    (ho_s7Raw : o.s7Raw = chunkMulN 96 (Kchunk k / 64) (nOutStage k 7 + 1)
      (truncChunksN 96 (Kchunk k / 64) (limStage k 7)
        (((o.s4.map (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))).map
          (coarsen4N 96 (d1Chunk k - 4) (Kchunk k / 16))).map (coarsen4N 96 (d1Chunk k - 6) (Kchunk k / 64))))
      (truncChunksN 96 (Kchunk k / 64) (limStage k 7) (coarsenListN 64 (d1Chunk k) (Kchunk k) o.s3)))
    (ho_s7 : o.s7 = truncChunksN 96 (Kchunk k / 64) (limStage k 7) o.s7Raw)
    (ho_s8_0 : o.s8_0 =
      let s8List := truncChunksN 96 (Kchunk k / 256) (limStage k 8)
        (chunkSqN 96 (Kchunk k / 256) (nOutStage k 8)
          (truncChunksN 96 (Kchunk k / 256) (limStage k 8)
            ((((o.s4.map (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))).map
              (coarsen4N 96 (d1Chunk k - 4) (Kchunk k / 16))).map
                (coarsen4N 96 (d1Chunk k - 6) (Kchunk k / 64))).map
                  (coarsen4N 96 (d1Chunk k - 8) (Kchunk k / 256)))))
      if nOutStage k 8 = 1 then s8List.getD 0 0
      else s8List.getD 0 0 + (s8List.getD 1 0 <<< (96 * (Kchunk k / 256))))
    (hok : checkScalarOut k o = true) :
    ScalarSound k o := by
  have hp1 := scalar_params_ok k hk
  have hp2 := scalar_params_ok2 k hk
  rcases hp1 with ⟨hK1_pos, hK1_le, hK4_le, hK16_le, hK64_le, hK256_le, hjB256, hK256, hws256, hJS, _, hno8, hlim8_pos, hlim8_le, _, _, _, _, _, _, _, _, _⟩
  rcases hp2 with ⟨hl32, hl4, hl54, hl51, hl64, hl62, hl74, hl73, hl84,
    hcap2, hcap3, hcap4, hcap5, hcap6, hcap7, hcap8, hlim8_d8, hK8_le16,
    hK5_d, hK6_d, hK7_d, hK8_d, hno32, hno42, hno54, hno51, hno64, hno62, hno74, hno73, hno84⟩
  have h132_le : 132 * 2 ^ (19 - k) ≤ c1NumChunks k * Kchunk k := by
    unfold Kchunk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hSuppK : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + c1NumChunks k * Kchunk k := fun a =>
    ⟨(hSupp a).1, (hSupp a).2.trans_le (Nat.add_le_add_left h132_le _)⟩
  have hk_tail_eq : ∀ c < c1NumChunks k, ∀ i < Kchunk k,
      c1ChunkTiles k c * 2 ^ (19 - k) ≤ i → 132 * 2 ^ (19 - k) ≤ c * Kchunk k + i := by
    intro c hc i hiK hi
    by_cases hct : c + 1 < c1NumChunks k
    · have hblk : c1ChunkTiles k c = c1ChunkBlks k := by
        unfold c1ChunkTiles; exact if_pos hct
      rw [hblk] at hi
      exact absurd (show Kchunk k ≤ i from hi) (not_le.mpr hiK)
    · have hc_eq : c = c1NumChunks k - 1 := by omega
      subst hc_eq
      have hsum_t : (c1NumChunks k - 1) * c1ChunkBlks k + c1ChunkTiles k (c1NumChunks k - 1) = 132 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      calc 132 * 2 ^ (19 - k)
          = ((c1NumChunks k - 1) * c1ChunkBlks k + c1ChunkTiles k (c1NumChunks k - 1)) * 2 ^ (19 - k) := by rw [hsum_t]
        _ = (c1NumChunks k - 1) * Kchunk k + c1ChunkTiles k (c1NumChunks k - 1) * 2 ^ (19 - k) := by
            unfold Kchunk; ring
        _ ≤ (c1NumChunks k - 1) * Kchunk k + i := Nat.add_le_add_left hi _
  have ho_ok : checkScalarOut k o = true := hok
  simp only [checkScalarOut, Bool.and_eq_true] at ho_ok
  rcases ho_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1_chk, hs2_chk⟩, hs2R_chk⟩, hs3_chk⟩, hs3R_chk⟩,
    hs4_chk⟩, hs4R_chk⟩, hs5_chk⟩, hs5R_chk⟩, hs6_chk⟩, hs6R_chk⟩, hs7_chk⟩, hs7R_chk⟩, hs8_chk⟩
  have hK1_28 : Kchunk k < 2 ^ 28 := hK1_le.trans_lt (by decide)
  have hs1_len : o.s1.length = c1NumChunks k := by rw [ho_s1]; simp [s1Chunks]
  have hs1_get : ∀ c < c1NumChunks k,
      o.s1.getD c 0 = packed 96 (Kchunk k) (fun i => stageFn k 1 (c * Kchunk k + i)) := by
    intro c hc
    rw [ho_s1, s1Chunks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
      Option.map_some, Option.getD_some]
    exact s1Chunk_eq_packed hk hc hSupp (hc1_row c hc) (hc1_get c hc)
  have hs1_fit : ∀ c < c1NumChunks k, Fits 96 (Kchunk k) (fun i => stageFn k 1 (c * Kchunk k + i)) := by
    intro c hc i hiK
    dsimp only
    have hst : stageFn k 1 (c * Kchunk k + i) =
        ∑ u ∈ range (2 * 2 ^ k), count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i) := by
      simp only [stageFn, show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, Nat.one_mul]
      rw [← Nat.add_assoc, ← sum_oddResidues_count hk]
    rw [hst]
    calc (∑ u ∈ range (2 * 2 ^ k), count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
            ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i))
        ≤ ∑ _u ∈ range (2 * 2 ^ k), 2 ^ 8 := by
          refine Finset.sum_le_sum fun u hu => ?_
          by_cases hi : i < c1ChunkTiles k c * 2 ^ (19 - k)
          · exact (hc1_fit c hc u (mem_range.mp hu) i hi).le
          · have hge := hk_tail_eq c hc i hiK (by omega)
            rw [Nat.add_assoc, count_hi_zero (fun a => (hSupp a).2) (by omega)]
            exact Nat.zero_le _
      _ = (2 * 2 ^ k) * 2 ^ 8 := by simp
      _ ≤ 32 * 2 ^ 8 := Nat.mul_le_mul_right _ (by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide)
      _ < 2 ^ 96 := by norm_num
  have hs1_lt : ∀ m < c1NumChunks k * Kchunk k, stageFn k 1 m < 2 ^ 27 :=
    all_checkHighZero_sound (by decide) hK1_pos hK1_28 hs1_len hs1_get hs1_fit hs1_chk
  have hs1_trunc_get : ∀ c < o.s1.length,
      o.s1.getD c 0 = packed 96 (Kchunk k) (fun i => truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) (c * Kchunk k + i)) := by
    intro c hc
    have hc' : c < c1NumChunks k := hs1_len ▸ hc
    rw [hs1_get c hc']
    refine pack_congr 96 (Kchunk k) fun i hi => ?_
    have hcm : (c + 1) * Kchunk k ≤ c1NumChunks k * Kchunk k := Nat.mul_le_mul_right _ hc'
    rw [Nat.succ_mul] at hcm
    unfold truncFn; rw [if_pos (by omega)]
  have hs1_eq_all : ∀ x, truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = stageFn k 1 x := by
    intro x
    unfold truncFn
    split_ifs with hx
    · rfl
    · simp only [stageFn, show (1 : ℕ) ≤ 4 by decide, ↓reduceIte]
      exact (count_hi_zero (fun a => (hSuppK a).2) (by omega)).symm
  have hs1_zero : ∀ x, o.s1.length * Kchunk k ≤ x → truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = 0 := by
    intro x hx; rw [hs1_len] at hx; unfold truncFn; rw [if_neg (by omega)]
  have hs1_bf : ∀ x < o.s1.length * Kchunk k, truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x < 2 ^ 27 := by
    intro x hx; rw [hs1_len] at hx; unfold truncFn; rw [if_pos hx]; exact hs1_lt x hx
  -- Stage 2
  have hK2 : KStage k 2 = Kchunk k := Nat.div_one _
  have hK3 : KStage k 3 = Kchunk k := Nat.div_one _
  have hK4 : KStage k 4 = Kchunk k := Nat.div_one _
  have hK2_pos : 0 < KStage k 2 := hK2.symm ▸ hK1_pos
  have hK2_28 : KStage k 2 < 2 ^ 28 := hK2.symm ▸ hK1_28
  have hK3_pos : 0 < KStage k 3 := hK3.symm ▸ hK1_pos
  have hK3_28 : KStage k 3 < 2 ^ 28 := hK3.symm ▸ hK1_28
  have hK4_pos : 0 < KStage k 4 := hK4.symm ▸ hK1_pos
  have hK4_28 : KStage k 4 < 2 ^ 28 := hK4.symm ▸ hK1_28
  have hs1_trunc_get2 : ∀ c < o.s1.length,
      o.s1.getD c 0 = packed 96 (KStage k 2) (fun i => truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) (c * KStage k 2 + i)) :=
    hK2.symm ▸ hs1_trunc_get
  have hs1_zero2 : ∀ x, o.s1.length * KStage k 2 ≤ x → truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = 0 :=
    hK2.symm ▸ hs1_zero
  have hs1_bf2 : ∀ x < o.s1.length * KStage k 2, truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x < 2 ^ 27 :=
    hK2.symm ▸ hs1_bf
  have hn2_eq : nOutStage k 2 = nChunks (KStage k 2) (limStage k 2) := rfl
  have hs2_raw_eq : o.s2Raw = chunkMulN 96 (KStage k 2) (nChunks (KStage k 2) (limStage k 2) + 1) o.s1 o.s1 := by
    rw [ho_s2Raw, chunkSqN_eq_chunkMulN, hn2_eq, ← hK2]
  have hs2_def : o.s2 = truncChunksN 96 (KStage k 2) (limStage k 2)
      (chunkMulN 96 (KStage k 2) (nChunks (KStage k 2) (limStage k 2) + 1) o.s1 o.s1) := by
    rw [ho_s2, hs2_raw_eq, ← hK2]
  have hs2_chk_out : (truncChunksN 96 (KStage k 2) (limStage k 2)
      (chunkMulN 96 (KStage k 2) (nChunks (KStage k 2) (limStage k 2) + 1) o.s1 o.s1)).all (checkHighZeroFast 96 27 (KStage k 2)) = true := by
    have ht := hs2_chk; rw [← hK2, hs2_def] at ht; exact ht
  have hs2_chk_raw : (chunkMulN 96 (KStage k 2) (nChunks (KStage k 2) (limStage k 2) + 1) o.s1 o.s1).all
      (checkHighZeroFast 96 40 (KStage k 2)) = true := by
    have ht := hs2R_chk; rw [← hK2, hs2_raw_eq] at ht; exact ht
  have hs2m := stageMul_sound (K := KStage k 2) (lim := limStage k 2) (bf := 27) (bg := 27)
    (H := stageFn k 2)
    hK2_pos hK2_28 (by decide) (by decide)
    hs1_trunc_get2 hs1_trunc_get2 hs1_zero2 hs1_zero2 hs1_bf2 hs1_bf2
    (hn2_eq ▸ hcap2)
    (fun m _ => by
      have hfn : truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) = stageFn k 1 := funext hs1_eq_all
      rw [hfn]
      exact stageFn_add_conv (p := 1) (r := 1) hk hSuppK (by decide) (by decide) (by decide) m)
    hs2_chk_out hs2_chk_raw
  rw [← hs2_def] at hs2m
  rcases hs2m with ⟨hs2_len, hs2_get, hs2_lt, hs2_guard⟩
  -- Stage 3 (with pre-truncated s2_3)
  have hn3_eq : nOutStage k 3 = nChunks (KStage k 3) (limStage k 3) := rfl
  let s2_3 := truncChunksN 96 (KStage k 3) (limStage k 3) o.s2
  have hs2_3 := preTrunc_sound (K := KStage k 3) (limPrev := limStage k 2) (lim := limStage k 3) (bf := 27)
    hK3_pos (by have hK32 : KStage k 3 = KStage k 2 := hK3.trans hK2.symm; rw [← hn3_eq, hK32, ← hn2_eq]; exact hno32) hl32
    (by rw [hs2_len]; rfl) (by rw [hK3, ← hK2]; exact hs2_get) hs2_lt (by decide)
  have hs1_trunc_get3 : ∀ c < o.s1.length,
      o.s1.getD c 0 = packed 96 (KStage k 3) (fun i => truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) (c * KStage k 3 + i)) :=
    hK3.symm ▸ hs1_trunc_get
  have hs1_zero3 : ∀ x, o.s1.length * KStage k 3 ≤ x → truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = 0 :=
    hK3.symm ▸ hs1_zero
  have hs1_bf3 : ∀ x < o.s1.length * KStage k 3, truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x < 2 ^ 27 :=
    hK3.symm ▸ hs1_bf
  have hs3_raw_eq : o.s3Raw = chunkMulN 96 (KStage k 3) (nChunks (KStage k 3) (limStage k 3) + 1) s2_3 o.s1 := by
    rw [ho_s3Raw, hn3_eq, ← hK3]
  have hs3_def : o.s3 = truncChunksN 96 (KStage k 3) (limStage k 3)
      (chunkMulN 96 (KStage k 3) (nChunks (KStage k 3) (limStage k 3) + 1) s2_3 o.s1) := by
    rw [ho_s3, hs3_raw_eq, ← hK3]
  have hs3_chk_out : (truncChunksN 96 (KStage k 3) (limStage k 3)
      (chunkMulN 96 (KStage k 3) (nChunks (KStage k 3) (limStage k 3) + 1) s2_3 o.s1)).all (checkHighZeroFast 96 27 (KStage k 3)) = true := by
    have ht := hs3_chk; rw [← hK3, hs3_def] at ht; exact ht
  have hs3_chk_raw : (chunkMulN 96 (KStage k 3) (nChunks (KStage k 3) (limStage k 3) + 1) s2_3 o.s1).all
      (checkHighZeroFast 96 40 (KStage k 3)) = true := by
    have ht := hs3R_chk; rw [← hK3, hs3_raw_eq] at ht; exact ht
  have hs3m := stageMul_sound (K := KStage k 3) (lim := limStage k 3) (bf := 27) (bg := 27)
    (H := stageFn k 3)
    hK3_pos hK3_28 (by decide) (by decide)
    (fun c hc => hs2_3.2.1 c (by rw [hs2_3.1] at hc; exact hc))
    hs1_trunc_get3
    (fun x hx => hs2_3.2.2.1 x (by rw [hs2_3.1] at hx; exact hx))
    hs1_zero3
    (fun x hx => hs2_3.2.2.2 x (by rw [hs2_3.1] at hx; exact hx))
    hs1_bf3
    (hn3_eq ▸ hcap3)
    (fun m hm => by
      rw [stageFn_add_conv (p := 2) (r := 1) hk hSuppK (by decide) (by decide) (by decide)]
      exact (fullConvN_trunc_eq
        (fun x hx => by unfold truncFn; rw [if_pos hx])
        (fun y _ => hs1_eq_all y)
        hm (Nat.lt_succ_self m)).symm)
    hs3_chk_out hs3_chk_raw
  rw [← hs3_def] at hs3m
  rcases hs3m with ⟨hs3_len, hs3_get, hs3_lt, hs3_guard⟩
  -- Stage 4 (with pre-truncated s2_4)
  have hn4_eq : nOutStage k 4 = nChunks (KStage k 4) (limStage k 4) := rfl
  let s2_4 := truncChunksN 96 (KStage k 4) (limStage k 4) o.s2
  have hs2_4 := preTrunc_sound (K := KStage k 4) (limPrev := limStage k 2) (lim := limStage k 4) (bf := 27)
    hK4_pos (by have hK42 : KStage k 4 = KStage k 2 := hK4.trans hK2.symm; rw [← hn4_eq, hK42, ← hn2_eq]; exact hno42) hl4
    (by rw [hs2_len]; rfl) (by rw [hK4, ← hK2]; exact hs2_get) hs2_lt (by decide)
  have hs4_raw_eq : o.s4Raw = chunkMulN 96 (KStage k 4) (nChunks (KStage k 4) (limStage k 4) + 1) s2_4 s2_4 := by
    rw [ho_s4Raw, chunkSqN_eq_chunkMulN, hn4_eq, ← hK4]
  have hs4_def : o.s4 = truncChunksN 96 (KStage k 4) (limStage k 4)
      (chunkMulN 96 (KStage k 4) (nChunks (KStage k 4) (limStage k 4) + 1) s2_4 s2_4) := by
    rw [ho_s4, hs4_raw_eq, ← hK4]
  have hs4_chk_out : (truncChunksN 96 (KStage k 4) (limStage k 4)
      (chunkMulN 96 (KStage k 4) (nChunks (KStage k 4) (limStage k 4) + 1) s2_4 s2_4)).all (checkHighZeroFast 96 27 (KStage k 4)) = true := by
    have ht := hs4_chk; rw [← hK4, hs4_def] at ht; exact ht
  have hs4_chk_raw : (chunkMulN 96 (KStage k 4) (nChunks (KStage k 4) (limStage k 4) + 1) s2_4 s2_4).all
      (checkHighZeroFast 96 40 (KStage k 4)) = true := by
    have ht := hs4R_chk; rw [← hK4, hs4_raw_eq] at ht; exact ht
  have hs4m := stageMul_sound (K := KStage k 4) (lim := limStage k 4) (bf := 27) (bg := 27)
    (H := stageFn k 4)
    hK4_pos hK4_28 (by decide) (by decide)
    (fun c hc => hs2_4.2.1 c (by rw [hs2_4.1] at hc; exact hc))
    (fun c hc => hs2_4.2.1 c (by rw [hs2_4.1] at hc; exact hc))
    (fun x hx => hs2_4.2.2.1 x (by rw [hs2_4.1] at hx; exact hx))
    (fun x hx => hs2_4.2.2.1 x (by rw [hs2_4.1] at hx; exact hx))
    (fun x hx => hs2_4.2.2.2 x (by rw [hs2_4.1] at hx; exact hx))
    (fun x hx => hs2_4.2.2.2 x (by rw [hs2_4.1] at hx; exact hx))
    (hn4_eq ▸ hcap4)
    (fun m hm => by
      rw [stageFn_add_conv (p := 2) (r := 2) hk hSuppK (by decide) (by decide) (by decide)]
      exact (fullConvN_trunc_eq
        (fun x hx => by unfold truncFn; rw [if_pos hx])
        (fun y hy => by unfold truncFn; rw [if_pos hy])
        hm hm).symm)
    hs4_chk_out hs4_chk_raw
  rw [← hs4_def] at hs4m
  rcases hs4m with ⟨hs4_len, hs4_get, hs4_lt, hs4_guard⟩
  have hn_le_mul : ∀ {K : ℕ}, 0 < K → ∀ lim, lim ≤ nChunks K lim * K := by
    intro K hKp lim
    have hdiv := Nat.div_add_mod (lim + K - 1) K
    have hmod := Nat.mod_lt (lim + K - 1) hKp
    rw [Nat.mul_comm] at hdiv
    unfold nChunks; omega
  obtain ⟨t256, ht256⟩ := hK256
  have htpos : 0 < t256 := by rw [ht256] at hK1_pos; omega
  have hK5_eq : KStage k 5 = 64 * t256 := by
    change Kchunk k / 4 = 64 * t256
    rw [ht256, show 256 * t256 = 4 * (64 * t256) by ring, Nat.mul_div_right _ (by decide)]
  have hK6_eq : KStage k 6 = 16 * t256 := by
    change Kchunk k / 16 = 16 * t256
    rw [ht256, show 256 * t256 = 16 * (16 * t256) by ring, Nat.mul_div_right _ (by decide)]
  have hK7_eq : KStage k 7 = 4 * t256 := by
    change Kchunk k / 64 = 4 * t256
    rw [ht256, show 256 * t256 = 64 * (4 * t256) by ring, Nat.mul_div_right _ (by decide)]
  have hK8_eq : KStage k 8 = t256 := by
    change Kchunk k / 256 = t256
    rw [ht256, Nat.mul_div_right _ (by decide)]
  have hK5_pos : 0 < KStage k 5 := by rw [hK5_eq]; omega
  have hK6_pos : 0 < KStage k 6 := by rw [hK6_eq]; omega
  have hK7_pos : 0 < KStage k 7 := by rw [hK7_eq]; omega
  have hK8_pos : 0 < KStage k 8 := by rw [hK8_eq]; omega
  have hK5_28 : KStage k 5 < 2 ^ 28 := (Nat.div_le_self _ _).trans_lt hK1_28
  have hK6_28 : KStage k 6 < 2 ^ 28 := (Nat.div_le_self _ _).trans_lt hK1_28
  have hK7_28 : KStage k 7 < 2 ^ 28 := (Nat.div_le_self _ _).trans_lt hK1_28
  have hK8_28 : KStage k 8 < 2 ^ 28 := (Nat.div_le_self _ _).trans_lt hK1_28
  have h4K5 : 4 * KStage k 5 = Kchunk k := by rw [hK5_eq, ht256]; ring
  have h16K6 : 16 * KStage k 6 = Kchunk k := by rw [hK6_eq, ht256]; ring
  have h64K7 : 64 * KStage k 7 = Kchunk k := by rw [hK7_eq, ht256]; ring
  have h256K8 : 256 * KStage k 8 = Kchunk k := by rw [hK8_eq, ht256]
  have h4K6 : 4 * KStage k 6 = KStage k 5 := by rw [hK6_eq, hK5_eq]; ring
  have h4K7 : 4 * KStage k 7 = KStage k 6 := by rw [hK7_eq, hK6_eq]; ring
  have h4K8 : 4 * KStage k 8 = KStage k 7 := by rw [hK8_eq, hK7_eq]
  -- Cascaded coarsening of s4: s4_4 -> s4_16 -> s4_64 -> s4_256
  let s4_4 := o.s4.map (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))
  let s4_16 := s4_4.map (coarsen4N 96 (d1Chunk k - 4) (Kchunk k / 16))
  let s4_64 := s4_16.map (coarsen4N 96 (d1Chunk k - 6) (Kchunk k / 64))
  let s4_256 := s4_64.map (coarsen4N 96 (d1Chunk k - 8) (Kchunk k / 256))
  have hs4_4_step := coarsenList_step (s := 4) (K := KStage k 5) (len := nOutStage k 4) (bIn := 27) (bOut := 29)
    (by decide) hK5_pos (by norm_num)
    (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))
    (fun {f} hf => coarsen4N_eq (by decide) hK5_d (by omega) (by norm_num) hf)
    hs4_len (fun c hc => by rw [h4K5, ← hK4]; exact hs4_get c hc)
    (fun x hx => by
      have hl : limStage k 4 ≤ x := by
        calc limStage k 4 ≤ nOutStage k 4 * KStage k 4 := hn4_eq ▸ hn_le_mul hK4_pos _
          _ = nOutStage k 4 * (4 * KStage k 5) := by rw [hK4, h4K5]
          _ ≤ x := hx
      unfold truncFn; rw [if_neg (by omega)])
    (fun x _ => by unfold truncFn; split_ifs with hm; exact hs4_lt _ hm; exact Nat.two_pow_pos 27)
  have hs4_4_get : ∀ c < nOutStage k 4,
      s4_4.getD c 0 = packed 96 (KStage k 5) (fun i => coarsenFn 4 (limStage k 4) (stageFn k 4) (c * KStage k 5 + i)) :=
    hs4_4_step.2.1
  have hs4_4_len : s4_4.length = nOutStage k 4 := hs4_4_step.1
  have hs4_4_zero : ∀ x, nOutStage k 4 * KStage k 5 ≤ x → coarsenFn 4 (limStage k 4) (stageFn k 4) x = 0 :=
    hs4_4_step.2.2.1
  have hs4_4_lt : ∀ x < nOutStage k 4 * KStage k 5, coarsenFn 4 (limStage k 4) (stageFn k 4) x < 2 ^ 29 :=
    hs4_4_step.2.2.2
  have hs4_16_step := coarsenList_step (s := 4) (K := KStage k 6) (len := nOutStage k 4) (bIn := 29) (bOut := 31)
    (by decide) hK6_pos (by norm_num)
    (coarsen4N 96 (d1Chunk k - 4) (Kchunk k / 16))
    (fun {f} hf => coarsen4N_eq (by decide) hK6_d (by omega) (by norm_num) hf)
    hs4_4_len (fun c hc => by rw [h4K6]; exact hs4_4_get c hc)
    (by rw [h4K6]; exact hs4_4_zero) (by rw [h4K6]; exact hs4_4_lt)
  have hs4_16_len : s4_16.length = nOutStage k 4 := hs4_16_step.1
  have hs4_16_get : ∀ c < nOutStage k 4,
      s4_16.getD c 0 = packed 96 (KStage k 6) (fun i => coarsenFn 16 (limStage k 4) (stageFn k 4) (c * KStage k 6 + i)) := by
    intro c hc
    rw [hs4_16_step.2.1 c hc]
    refine pack_congr 96 (KStage k 6) fun i _ => ?_
    exact coarsenFn_step 4 4 (limStage k 4) (stageFn k 4) _
  have hs4_16_zero : ∀ x, nOutStage k 4 * KStage k 6 ≤ x → coarsenFn 16 (limStage k 4) (stageFn k 4) x = 0 := fun x hx => by
    have h := hs4_16_step.2.2.1 x hx
    rwa [coarsenFn_step] at h
  have hs4_16_lt : ∀ x < nOutStage k 4 * KStage k 6, coarsenFn 16 (limStage k 4) (stageFn k 4) x < 2 ^ 31 := fun x hx => by
    have h := hs4_16_step.2.2.2 x hx
    rwa [coarsenFn_step] at h
  have hs4_64_step := coarsenList_step (s := 4) (K := KStage k 7) (len := nOutStage k 4) (bIn := 31) (bOut := 33)
    (by decide) hK7_pos (by norm_num)
    (coarsen4N 96 (d1Chunk k - 6) (Kchunk k / 64))
    (fun {f} hf => coarsen4N_eq (by decide) hK7_d (by omega) (by norm_num) hf)
    hs4_16_len (fun c hc => by rw [h4K7]; exact hs4_16_get c hc)
    (by rw [h4K7]; exact hs4_16_zero) (by rw [h4K7]; exact hs4_16_lt)
  have hs4_64_len : s4_64.length = nOutStage k 4 := hs4_64_step.1
  have hs4_64_get : ∀ c < nOutStage k 4,
      s4_64.getD c 0 = packed 96 (KStage k 7) (fun i => coarsenFn 64 (limStage k 4) (stageFn k 4) (c * KStage k 7 + i)) := by
    intro c hc
    rw [hs4_64_step.2.1 c hc]
    refine pack_congr 96 (KStage k 7) fun i _ => ?_
    exact coarsenFn_step 4 16 (limStage k 4) (stageFn k 4) _
  have hs4_64_zero : ∀ x, nOutStage k 4 * KStage k 7 ≤ x → coarsenFn 64 (limStage k 4) (stageFn k 4) x = 0 := fun x hx => by
    have h := hs4_64_step.2.2.1 x hx
    rwa [coarsenFn_step] at h
  have hs4_64_lt : ∀ x < nOutStage k 4 * KStage k 7, coarsenFn 64 (limStage k 4) (stageFn k 4) x < 2 ^ 33 := fun x hx => by
    have h := hs4_64_step.2.2.2 x hx
    rwa [coarsenFn_step] at h
  have hs4_256_step := coarsenList_step (s := 4) (K := KStage k 8) (len := nOutStage k 4) (bIn := 33) (bOut := 35)
    (by decide) hK8_pos (by norm_num)
    (coarsen4N 96 (d1Chunk k - 8) (Kchunk k / 256))
    (fun {f} hf => coarsen4N_eq (by decide) hK8_d (by omega) (by norm_num) hf)
    hs4_64_len (fun c hc => by rw [h4K8]; exact hs4_64_get c hc)
    (by rw [h4K8]; exact hs4_64_zero) (by rw [h4K8]; exact hs4_64_lt)
  have hs4_256_len : s4_256.length = nOutStage k 4 := hs4_256_step.1
  have hs4_256_get : ∀ c < nOutStage k 4,
      s4_256.getD c 0 = packed 96 (KStage k 8) (fun i => coarsenFn 256 (limStage k 4) (stageFn k 4) (c * KStage k 8 + i)) := by
    intro c hc
    rw [hs4_256_step.2.1 c hc]
    refine pack_congr 96 (KStage k 8) fun i _ => ?_
    exact coarsenFn_step 4 64 (limStage k 4) (stageFn k 4) _
  have hs4_256_lt : ∀ x < nOutStage k 4 * KStage k 8, coarsenFn 256 (limStage k 4) (stageFn k 4) x < 2 ^ 35 := fun x hx => by
    have h := hs4_256_step.2.2.2 x hx
    rwa [coarsenFn_step] at h
  -- Coarsen s1_4, s2_16, s3_64 (1-pass coarsen4N/16N/64N)
  have hs1_4 := coarsenList_step (s := 4) (K := KStage k 5) (len := c1NumChunks k) (bIn := 27) (bOut := 29)
    (by decide) hK5_pos (by norm_num)
    (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))
    (fun {f} hf => coarsen4N_eq (by decide) hK5_d (by omega) (by norm_num) hf)
    hs1_len (fun c hc => by rw [h4K5]; exact hs1_trunc_get c (hs1_len.symm ▸ hc))
    (fun x hx => by rw [h4K5] at hx; unfold truncFn; rw [if_neg (by omega)])
    (fun x hx => by unfold truncFn; split_ifs with hm; exact hs1_lt x hm; exact Nat.two_pow_pos 27)
  have hs2_16 := coarsenList_step (s := 16) (K := KStage k 6) (len := nOutStage k 2) (bIn := 27) (bOut := 31)
    (by decide) hK6_pos (by norm_num)
    (coarsen16N 96 (d1Chunk k - 4) (Kchunk k / 16))
    (fun {f} hf => coarsen16N_eq (by decide) hK6_d (by omega) (by norm_num) hf)
    hs2_len (fun c hc => by rw [h16K6, ← hK2]; exact hs2_get c hc)
    (fun x hx => by
      have hl : limStage k 2 ≤ x := by
        calc limStage k 2 ≤ nOutStage k 2 * KStage k 2 := hn2_eq ▸ hn_le_mul hK2_pos _
          _ = nOutStage k 2 * (16 * KStage k 6) := by rw [hK2, h16K6]
          _ ≤ x := hx
      unfold truncFn; rw [if_neg (by omega)])
    (fun x _ => by unfold truncFn; split_ifs with hm; exact hs2_lt x hm; exact Nat.two_pow_pos 27)
  have hs3_64 := coarsenList_step (s := 64) (K := KStage k 7) (len := nOutStage k 3) (bIn := 27) (bOut := 33)
    (by decide) hK7_pos (by norm_num)
    (coarsen64N 96 (d1Chunk k - 6) (Kchunk k / 64))
    (fun {f} hf => coarsen64N_eq (by decide) hK7_d (by omega) (by norm_num) hf)
    hs3_len (fun c hc => by rw [h64K7, ← hK3]; exact hs3_get c hc)
    (fun x hx => by
      have hl : limStage k 3 ≤ x := by
        calc limStage k 3 ≤ nOutStage k 3 * KStage k 3 := hn3_eq ▸ hn_le_mul hK3_pos _
          _ = nOutStage k 3 * (64 * KStage k 7) := by rw [hK3, h64K7]
          _ ≤ x := hx
      unfold truncFn; rw [if_neg (by omega)])
    (fun x _ => by unfold truncFn; split_ifs with hm; exact hs3_lt x hm; exact Nat.two_pow_pos 27)
  -- Stage 5
  have hn5_eq : nOutStage k 5 = nChunks (KStage k 5) (limStage k 5) := rfl
  let s4_4_t := truncChunksN 96 (KStage k 5) (limStage k 5) s4_4
  let s1_4_t := truncChunksN 96 (KStage k 5) (limStage k 5) (o.s1.map (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4)))
  have hs4_4_pt := preTrunc_coarsen_sound (s := 4) (K := KStage k 5) (len := nOutStage k 4)
    (limPrev := limStage k 4) (lim := limStage k 5) (bf := 29) hK5_pos (by rw [← hn5_eq]; exact hno54)
    (by calc limStage k 5 ≤ nOutStage k 5 * KStage k 5 := hn5_eq ▸ hn_le_mul hK5_pos _
          _ ≤ nOutStage k 4 * KStage k 5 := Nat.mul_le_mul_right _ hno54)
    (fun m hm => hs4_4_lt m (by calc m < limStage k 5 := hm
          _ ≤ nOutStage k 5 * KStage k 5 := hn5_eq ▸ hn_le_mul hK5_pos _
          _ ≤ nOutStage k 4 * KStage k 5 := Nat.mul_le_mul_right _ hno54))
    (by decide) hs4_4_len hs4_4_get hs4_4_lt
  have hs1_4_pt := preTrunc_coarsen_sound (s := 4) (K := KStage k 5) (len := c1NumChunks k)
    (limPrev := c1NumChunks k * Kchunk k) (lim := limStage k 5) (bf := 29) hK5_pos (by rw [← hn5_eq]; exact hno51)
    (by calc limStage k 5 ≤ nOutStage k 5 * KStage k 5 := hn5_eq ▸ hn_le_mul hK5_pos _
          _ ≤ c1NumChunks k * KStage k 5 := Nat.mul_le_mul_right _ hno51)
    (fun m hm => hs1_4.2.2.2 m (by calc m < limStage k 5 := hm
          _ ≤ nOutStage k 5 * KStage k 5 := hn5_eq ▸ hn_le_mul hK5_pos _
          _ ≤ c1NumChunks k * KStage k 5 := Nat.mul_le_mul_right _ hno51))
    (by decide) hs1_4.1 hs1_4.2.1 hs1_4.2.2.2
  have ho5 : o.s5Raw = chunkMulN 96 (KStage k 5) (nOutStage k 5 + 1) s4_4_t s1_4_t := ho_s5Raw
  have ho_s5' : o.s5 = truncChunksN 96 (KStage k 5) (limStage k 5) o.s5Raw := ho_s5
  have hs5_chk_out : (truncChunksN 96 (KStage k 5) (limStage k 5)
      (chunkMulN 96 (KStage k 5) (nChunks (KStage k 5) (limStage k 5) + 1) s4_4_t s1_4_t)).all
      (checkHighZeroFast 96 27 (KStage k 5)) = true := by
    have ht := hs5_chk; rw [ho_s5', ho5, hn5_eq] at ht; exact ht
  have hs5_chk_raw : (chunkMulN 96 (KStage k 5) (nChunks (KStage k 5) (limStage k 5) + 1) s4_4_t s1_4_t).all
      (checkHighZeroFast 96 40 (KStage k 5)) = true := by
    have ht := hs5R_chk; rw [ho5, hn5_eq] at ht; exact ht
  have hs5m := stageMul_sound (K := KStage k 5) (lim := limStage k 5) (bf := 29) (bg := 29)
    (as := s4_4_t) (bs := s1_4_t) (H := stageFn k 5)
    hK5_pos hK5_28 (by decide) (by decide)
    (fun c hc => hs4_4_pt.2.1 c (by rw [hs4_4_pt.1] at hc; exact hc))
    (fun c hc => hs1_4_pt.2.1 c (by rw [hs1_4_pt.1] at hc; exact hc))
    (fun x hx => hs4_4_pt.2.2.1 x (by rw [hs4_4_pt.1] at hx; exact hx))
    (fun x hx => hs1_4_pt.2.2.1 x (by rw [hs1_4_pt.1] at hx; exact hx))
    (fun x hx => hs4_4_pt.2.2.2 x (by rw [hs4_4_pt.1] at hx; exact hx))
    (fun x hx => hs1_4_pt.2.2.2 x (by rw [hs1_4_pt.1] at hx; exact hx))
    (hn5_eq ▸ hcap5)
    (fun m hm => by
      rw [pairStage_conv_eq (r := 1) hk hSuppK (by decide) (by decide) (by decide) (dvd_trans (by decide : 4 ∣ 256) hjB256)
        (limStage k 4) (c1NumChunks k * Kchunk k) (limStage k 5) hl54 hl51 rfl m hm]
      exact (fullConvN_trunc_eq
        (fun x hx => by unfold truncFn; rw [if_pos hx])
        (fun y hy => by unfold truncFn; rw [if_pos hy]) hm hm).symm)
    hs5_chk_out hs5_chk_raw
  rw [← hn5_eq, ← ho5, ← ho_s5'] at hs5m
  rcases hs5m with ⟨hs5_len, hs5_get, hs5_lt, hs5_guard⟩
  -- Stage 6
  have hn6_eq : nOutStage k 6 = nChunks (KStage k 6) (limStage k 6) := rfl
  let s4_16_t := truncChunksN 96 (KStage k 6) (limStage k 6) s4_16
  let s2_16_t := truncChunksN 96 (KStage k 6) (limStage k 6) (o.s2.map (coarsen16N 96 (d1Chunk k - 4) (Kchunk k / 16)))
  have hs4_16_pt := preTrunc_coarsen_sound (s := 16) (K := KStage k 6) (len := nOutStage k 4)
    (limPrev := limStage k 4) (lim := limStage k 6) (bf := 31) hK6_pos (by rw [← hn6_eq]; exact hno64)
    (by calc limStage k 6 ≤ nOutStage k 6 * KStage k 6 := hn6_eq ▸ hn_le_mul hK6_pos _
          _ ≤ nOutStage k 4 * KStage k 6 := Nat.mul_le_mul_right _ hno64)
    (fun m hm => hs4_16_lt m (by calc m < limStage k 6 := hm
          _ ≤ nOutStage k 6 * KStage k 6 := hn6_eq ▸ hn_le_mul hK6_pos _
          _ ≤ nOutStage k 4 * KStage k 6 := Nat.mul_le_mul_right _ hno64))
    (by decide) hs4_16_len hs4_16_get hs4_16_lt
  have hs2_16_pt := preTrunc_coarsen_sound (s := 16) (K := KStage k 6) (len := nOutStage k 2)
    (limPrev := limStage k 2) (lim := limStage k 6) (bf := 31) hK6_pos (by rw [← hn6_eq]; exact hno62)
    (by calc limStage k 6 ≤ nOutStage k 6 * KStage k 6 := hn6_eq ▸ hn_le_mul hK6_pos _
          _ ≤ nOutStage k 2 * KStage k 6 := Nat.mul_le_mul_right _ hno62)
    (fun m hm => hs2_16.2.2.2 m (by calc m < limStage k 6 := hm
          _ ≤ nOutStage k 6 * KStage k 6 := hn6_eq ▸ hn_le_mul hK6_pos _
          _ ≤ nOutStage k 2 * KStage k 6 := Nat.mul_le_mul_right _ hno62))
    (by decide) hs2_16.1 hs2_16.2.1 hs2_16.2.2.2
  have ho6 : o.s6Raw = chunkMulN 96 (KStage k 6) (nOutStage k 6 + 1) s4_16_t s2_16_t := ho_s6Raw
  have ho_s6' : o.s6 = truncChunksN 96 (KStage k 6) (limStage k 6) o.s6Raw := ho_s6
  have hs6_chk_out : (truncChunksN 96 (KStage k 6) (limStage k 6)
      (chunkMulN 96 (KStage k 6) (nChunks (KStage k 6) (limStage k 6) + 1) s4_16_t s2_16_t)).all
      (checkHighZeroFast 96 27 (KStage k 6)) = true := by
    have ht := hs6_chk; rw [ho_s6', ho6, hn6_eq] at ht; exact ht
  have hs6_chk_raw : (chunkMulN 96 (KStage k 6) (nChunks (KStage k 6) (limStage k 6) + 1) s4_16_t s2_16_t).all
      (checkHighZeroFast 96 40 (KStage k 6)) = true := by
    have ht := hs6R_chk; rw [ho6, hn6_eq] at ht; exact ht
  have hs6m := stageMul_sound (K := KStage k 6) (lim := limStage k 6) (bf := 31) (bg := 31)
    (as := s4_16_t) (bs := s2_16_t) (H := stageFn k 6)
    hK6_pos hK6_28 (by decide) (by decide)
    (fun c hc => hs4_16_pt.2.1 c (by rw [hs4_16_pt.1] at hc; exact hc))
    (fun c hc => hs2_16_pt.2.1 c (by rw [hs2_16_pt.1] at hc; exact hc))
    (fun x hx => hs4_16_pt.2.2.1 x (by rw [hs4_16_pt.1] at hx; exact hx))
    (fun x hx => hs2_16_pt.2.2.1 x (by rw [hs2_16_pt.1] at hx; exact hx))
    (fun x hx => hs4_16_pt.2.2.2 x (by rw [hs4_16_pt.1] at hx; exact hx))
    (fun x hx => hs2_16_pt.2.2.2 x (by rw [hs2_16_pt.1] at hx; exact hx))
    (hn6_eq ▸ hcap6)
    (fun m hm => by
      rw [pairStage_conv_eq (r := 2) hk hSuppK (by decide) (by decide) (by decide) (dvd_trans (by decide : 16 ∣ 256) hjB256)
        (limStage k 4) (limStage k 2) (limStage k 6) hl64 hl62 rfl m hm]
      exact (fullConvN_trunc_eq
        (fun x hx => by unfold truncFn; rw [if_pos hx])
        (fun y hy => by unfold truncFn; rw [if_pos hy]) hm hm).symm)
    hs6_chk_out hs6_chk_raw
  rw [← hn6_eq, ← ho6, ← ho_s6'] at hs6m
  rcases hs6m with ⟨hs6_len, hs6_get, hs6_lt, hs6_guard⟩
  -- Stage 7
  have hn7_eq : nOutStage k 7 = nChunks (KStage k 7) (limStage k 7) := rfl
  let s4_64_t := truncChunksN 96 (KStage k 7) (limStage k 7) s4_64
  let s3_64_t := truncChunksN 96 (KStage k 7) (limStage k 7) (o.s3.map (coarsen64N 96 (d1Chunk k - 6) (Kchunk k / 64)))
  have hs4_64_pt := preTrunc_coarsen_sound (s := 64) (K := KStage k 7) (len := nOutStage k 4)
    (limPrev := limStage k 4) (lim := limStage k 7) (bf := 33) hK7_pos (by rw [← hn7_eq]; exact hno74)
    (by calc limStage k 7 ≤ nOutStage k 7 * KStage k 7 := hn7_eq ▸ hn_le_mul hK7_pos _
          _ ≤ nOutStage k 4 * KStage k 7 := Nat.mul_le_mul_right _ hno74)
    (fun m hm => hs4_64_lt m (by calc m < limStage k 7 := hm
          _ ≤ nOutStage k 7 * KStage k 7 := hn7_eq ▸ hn_le_mul hK7_pos _
          _ ≤ nOutStage k 4 * KStage k 7 := Nat.mul_le_mul_right _ hno74))
    (by decide) hs4_64_len hs4_64_get hs4_64_lt
  have hs3_64_pt := preTrunc_coarsen_sound (s := 64) (K := KStage k 7) (len := nOutStage k 3)
    (limPrev := limStage k 3) (lim := limStage k 7) (bf := 33) hK7_pos (by rw [← hn7_eq]; exact hno73)
    (by calc limStage k 7 ≤ nOutStage k 7 * KStage k 7 := hn7_eq ▸ hn_le_mul hK7_pos _
          _ ≤ nOutStage k 3 * KStage k 7 := Nat.mul_le_mul_right _ hno73)
    (fun m hm => hs3_64.2.2.2 m (by calc m < limStage k 7 := hm
          _ ≤ nOutStage k 7 * KStage k 7 := hn7_eq ▸ hn_le_mul hK7_pos _
          _ ≤ nOutStage k 3 * KStage k 7 := Nat.mul_le_mul_right _ hno73))
    (by decide) hs3_64.1 hs3_64.2.1 hs3_64.2.2.2
  have ho7 : o.s7Raw = chunkMulN 96 (KStage k 7) (nOutStage k 7 + 1) s4_64_t s3_64_t := ho_s7Raw
  have ho_s7' : o.s7 = truncChunksN 96 (KStage k 7) (limStage k 7) o.s7Raw := ho_s7
  have hs7_chk_out : (truncChunksN 96 (KStage k 7) (limStage k 7)
      (chunkMulN 96 (KStage k 7) (nChunks (KStage k 7) (limStage k 7) + 1) s4_64_t s3_64_t)).all
      (checkHighZeroFast 96 27 (KStage k 7)) = true := by
    have ht := hs7_chk; rw [ho_s7', ho7, hn7_eq] at ht; exact ht
  have hs7_chk_raw : (chunkMulN 96 (KStage k 7) (nChunks (KStage k 7) (limStage k 7) + 1) s4_64_t s3_64_t).all
      (checkHighZeroFast 96 40 (KStage k 7)) = true := by
    have ht := hs7R_chk; rw [ho7, hn7_eq] at ht; exact ht
  have hs7m := stageMul_sound (K := KStage k 7) (lim := limStage k 7) (bf := 33) (bg := 33)
    (as := s4_64_t) (bs := s3_64_t) (H := stageFn k 7)
    hK7_pos hK7_28 (by decide) (by decide)
    (fun c hc => hs4_64_pt.2.1 c (by rw [hs4_64_pt.1] at hc; exact hc))
    (fun c hc => hs3_64_pt.2.1 c (by rw [hs3_64_pt.1] at hc; exact hc))
    (fun x hx => hs4_64_pt.2.2.1 x (by rw [hs4_64_pt.1] at hx; exact hx))
    (fun x hx => hs3_64_pt.2.2.1 x (by rw [hs3_64_pt.1] at hx; exact hx))
    (fun x hx => hs4_64_pt.2.2.2 x (by rw [hs4_64_pt.1] at hx; exact hx))
    (fun x hx => hs3_64_pt.2.2.2 x (by rw [hs3_64_pt.1] at hx; exact hx))
    (hn7_eq ▸ hcap7)
    (fun m hm => by
      rw [pairStage_conv_eq (r := 3) hk hSuppK (by decide) (by decide) (by decide) (dvd_trans (by decide : 64 ∣ 256) hjB256)
        (limStage k 4) (limStage k 3) (limStage k 7) hl74 hl73 rfl m hm]
      exact (fullConvN_trunc_eq
        (fun x hx => by unfold truncFn; rw [if_pos hx])
        (fun y hy => by unfold truncFn; rw [if_pos hy]) hm hm).symm)
    hs7_chk_out hs7_chk_raw
  rw [← hn7_eq, ← ho7, ← ho_s7'] at hs7m
  rcases hs7m with ⟨hs7_len, hs7_get, hs7_lt, hs7_guard⟩
  -- Stage 8
  have hn8_chunks : nChunks (KStage k 8) (limStage k 8) = nOutStage k 8 := rfl
  let s4_256_t := truncChunksN 96 (KStage k 8) (limStage k 8) s4_256
  have hs4_256_pt := preTrunc_coarsen_sound (s := 256) (K := KStage k 8) (len := nOutStage k 4)
    (limPrev := limStage k 4) (lim := limStage k 8) (bf := 35) hK8_pos
    (by rw [hn8_chunks]; exact hno84)
    (hlim8_le.trans (Nat.mul_le_mul_right _ hno84))
    (fun m hm => hs4_256_lt m (hm.trans_le (hlim8_le.trans (Nat.mul_le_mul_right _ hno84))))
    (by decide) hs4_256_len hs4_256_get hs4_256_lt
  have hK8_cap : KStage k 8 * (2 ^ 35 * 2 ^ 35) < 2 ^ 96 := by
    have hge1 : 1 ≤ nOutStage k 8 := by rcases hno8 with h | h <;> omega
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hcap8
    calc KStage k 8 = 1 * KStage k 8 := (Nat.one_mul _).symm
      _ ≤ nOutStage k 8 * KStage k 8 := Nat.mul_le_mul_right _ hge1
      _ ≤ nOutStage k 8 * KStage k 8 + 1 := Nat.le_succ _
  have hs8_raw_get : ∀ c < nOutStage k 8,
      (chunkSqN 96 (KStage k 8) (nOutStage k 8) s4_256_t).getD c 0 =
        packed 96 (KStage k 8) (fun i => fullConvN
          (truncFn (limStage k 8) (coarsenFn 256 (limStage k 4) (stageFn k 4)))
          (truncFn (limStage k 8) (coarsenFn 256 (limStage k 4) (stageFn k 4))) (c * KStage k 8 + i)) := by
    intro c hc
    rw [chunkSqN_eq_chunkMulN]
    exact chunkMulN_eq (bf := 35) (bg := 35) (by decide) hK8_pos
      (fun c' hc' => hs4_256_pt.2.1 c' (by rw [hs4_256_pt.1] at hc'; exact hc'))
      (fun c' hc' => hs4_256_pt.2.1 c' (by rw [hs4_256_pt.1] at hc'; exact hc'))
      (fun x hx => hs4_256_pt.2.2.1 x (by rw [hs4_256_pt.1] at hx; exact hx))
      (fun x hx => hs4_256_pt.2.2.1 x (by rw [hs4_256_pt.1] at hx; exact hx))
      (fun x hx => hs4_256_pt.2.2.2 x (by rw [hs4_256_pt.1] at hx; exact hx))
      (fun x hx => hs4_256_pt.2.2.2 x (by rw [hs4_256_pt.1] at hx; exact hx))
      (by decide) (by decide) hK8_cap c hc
  have hs8_fit_raw : ∀ c < nOutStage k 8, Fits 96 (KStage k 8) (fun i => fullConvN
      (truncFn (limStage k 8) (coarsenFn 256 (limStage k 4) (stageFn k 4)))
      (truncFn (limStage k 8) (coarsenFn 256 (limStage k 4) (stageFn k 4))) (c * KStage k 8 + i)) := by
    intro c hc i hi
    dsimp only
    unfold fullConvN
    calc ∑ x ∈ range (c * KStage k 8 + i + 1), _ ≤ ∑ _x ∈ range (c * KStage k 8 + i + 1), (2 ^ 35 * 2 ^ 35) := by
          refine Finset.sum_le_sum fun x hx => Nat.mul_le_mul ?_ ?_
          · by_cases hxa : x < s4_256_t.length * KStage k 8
            · exact (hs4_256_pt.2.2.2 x (by rw [hs4_256_pt.1] at hxa; exact hxa)).le
            · rw [hs4_256_pt.2.2.1 x (by rw [hs4_256_pt.1] at hxa; exact not_lt.mp hxa)]; exact Nat.zero_le _
          · by_cases hyb : c * KStage k 8 + i - x < s4_256_t.length * KStage k 8
            · exact (hs4_256_pt.2.2.2 (c * KStage k 8 + i - x) (by rw [hs4_256_pt.1] at hyb; exact hyb)).le
            · rw [hs4_256_pt.2.2.1 (c * KStage k 8 + i - x) (by rw [hs4_256_pt.1] at hyb; exact not_lt.mp hyb)]; exact Nat.zero_le _
      _ = (c * KStage k 8 + i + 1) * (2 ^ 35 * 2 ^ 35) := by simp
      _ ≤ (nOutStage k 8 * KStage k 8) * (2 ^ 35 * 2 ^ 35) := by
          refine Nat.mul_le_mul_right _ ?_
          calc c * KStage k 8 + i + 1 ≤ c * KStage k 8 + KStage k 8 := by omega
            _ = (c + 1) * KStage k 8 := by ring
            _ ≤ nOutStage k 8 * KStage k 8 := Nat.mul_le_mul_right _ hc
      _ ≤ (nOutStage k 8 * KStage k 8 + 1) * (2 ^ 35 * 2 ^ 35) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 96 := hcap8
  have hs8_tr := truncList_eq (by decide : 0 < 96) hK8_pos (lim := limStage k 8)
    (xs := chunkSqN 96 (KStage k 8) (nOutStage k 8) s4_256_t)
    (by rw [chunkSqN_len, hn8_chunks])
    (fun c hc => hs8_raw_get c (by rw [chunkSqN_len] at hc; exact hc))
    (fun c hc => hs8_fit_raw c (by rw [chunkSqN_len] at hc; exact hc))
  have hs8_chunk_get : ∀ c < nOutStage k 8,
      (truncChunksN 96 (KStage k 8) (limStage k 8) (chunkSqN 96 (KStage k 8) (nOutStage k 8) s4_256_t)).getD c 0 =
        packed 96 (KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) (c * KStage k 8 + i)) := by
    intro c hc
    rw [hs8_tr.2 c (hn8_chunks ▸ hc)]
    refine pack_congr 96 (KStage k 8) fun i _ => ?_
    unfold truncFn
    split_ifs with hm
    · rw [pairStage_conv_eq (r := 4) hk hSuppK (by decide) (by decide) (by decide) hjB256
        (limStage k 4) (limStage k 4) (limStage k 8) hl84 hl84 rfl (c * KStage k 8 + i) hm]
      exact fullConvN_trunc_eq
        (fun x hx => by simp only [truncFn, hx, ↓reduceIte])
        (fun y hy => by simp only [truncFn, hy, ↓reduceIte]) hm hm
    · rfl
  have hs8_fit_one : ∀ i < nOutStage k 8 * KStage k 8, truncFn (limStage k 8) (stageFn k 8) i < 2 ^ 96 := by
    intro i hi
    by_cases hm : i < limStage k 8
    · rw [truncFn, if_pos hm, pairStage_conv_eq (r := 4) hk hSuppK (by decide) (by decide) (by decide) hjB256
        (limStage k 4) (limStage k 4) (limStage k 8) hl84 hl84 rfl i hm]
      have hdiv : i / KStage k 8 < nOutStage k 8 := (Nat.div_lt_iff_lt_mul hK8_pos).mpr hi
      have hmod : i % KStage k 8 < KStage k 8 := Nat.mod_lt i hK8_pos
      have heq := hs8_fit_raw (i / KStage k 8) hdiv (i % KStage k 8) hmod
      dsimp only at heq
      rw [Nat.div_add_mod' i (KStage k 8)] at heq
      have hfeq := fullConvN_trunc_eq
        (F := coarsenFn 256 (limStage k 4) (stageFn k 4))
        (G := coarsenFn 256 (limStage k 4) (stageFn k 4))
        (F' := truncFn (limStage k 8) (coarsenFn 256 (limStage k 4) (stageFn k 4)))
        (G' := truncFn (limStage k 8) (coarsenFn 256 (limStage k 4) (stageFn k 4)))
        (fun x hx => by simp only [truncFn, hx, ↓reduceIte])
        (fun y hy => by simp only [truncFn, hy, ↓reduceIte]) hm hm
      rwa [← hfeq]
    · rw [truncFn, if_neg hm]; exact Nat.two_pow_pos 96
  have hs8_eq : o.s8_0 = packed 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) i) := by
    rw [ho_s8_0]
    change (if nOutStage k 8 = 1 then
      (truncChunksN 96 (KStage k 8) (limStage k 8)
        (chunkSqN 96 (KStage k 8) (nOutStage k 8) s4_256_t)).getD 0 0
      else
      (truncChunksN 96 (KStage k 8) (limStage k 8)
        (chunkSqN 96 (KStage k 8) (nOutStage k 8) s4_256_t)).getD 0 0 +
      ((truncChunksN 96 (KStage k 8) (limStage k 8)
        (chunkSqN 96 (KStage k 8) (nOutStage k 8) s4_256_t)).getD 1 0 <<< (96 * KStage k 8))) = _
    rcases hno8 with hno8_1 | hno8_2
    · rw [if_pos hno8_1, hs8_chunk_get 0 (by omega), hno8_1, Nat.one_mul]
      simp only [Nat.zero_mul, Nat.zero_add]
    · rw [if_neg (by omega), hs8_chunk_get 0 (by omega), hs8_chunk_get 1 (by omega),
        hno8_2, show (2 : ℕ) * KStage k 8 = KStage k 8 + KStage k 8 by omega,
        Nat.shiftLeft_eq]
      unfold packed
      rw [Ap2PowWords.split (2 ^ 96) (KStage k 8) (KStage k 8), pow_mul,
        Nat.mul_comm _ ((2 ^ 96) ^ KStage k 8)]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  have hs8_lt : ∀ m < limStage k 8, stageFn k 8 m < 2 ^ 27 := by
    intro m hm
    have hno8_28 : nOutStage k 8 * KStage k 8 < 2 ^ 28 :=
      hK8_le16.trans_lt (by decide)
    have hb := of_checkHighZeroFast (by decide : 27 ≤ 96) (by decide) hno8_28 hs8_fit_one
      (hs8_eq ▸ hs8_chk) m (hm.trans_le hlim8_le)
    simpa [truncFn, hm] using hb
  exact ⟨hs1_len, hs1_get, hs1_lt,
    hs2_len, hs2_get, hs2_lt, hs2_guard,
    hs3_len, hs3_get, hs3_lt, hs3_guard,
    hs4_len, hs4_get, hs4_lt, hs4_guard,
    hs5_len, hs5_get, hs5_lt, hs5_guard,
    hs6_len, hs6_get, hs6_lt, hs6_guard,
    hs7_len, hs7_get, hs7_lt, hs7_guard,
    hs8_eq, hs8_lt⟩

private theorem runScalarChain_elim (k : ℕ) (c1 : List (List ℕ)) (P : ScalarOut → Prop)
    (h : ∀ (s1 s2Raw s2 s3Raw s3 s4Raw s4 s5Raw s5 s6Raw s6 s7Raw s7 : List ℕ) (s8_0 : ℕ),
      s1 = s1Chunks k c1 →
      s2Raw = chunkSqN 96 (Kchunk k) (nOutStage k 2 + 1) s1 →
      s2 = truncChunksN 96 (Kchunk k) (limStage k 2) s2Raw →
      s3Raw = chunkMulN 96 (Kchunk k) (nOutStage k 3 + 1)
        (truncChunksN 96 (Kchunk k) (limStage k 3) s2) s1 →
      s3 = truncChunksN 96 (Kchunk k) (limStage k 3) s3Raw →
      s4Raw = chunkSqN 96 (Kchunk k) (nOutStage k 4 + 1)
        (truncChunksN 96 (Kchunk k) (limStage k 4) s2) →
      s4 = truncChunksN 96 (Kchunk k) (limStage k 4) s4Raw →
      s5Raw = chunkMulN 96 (Kchunk k / 4) (nOutStage k 5 + 1)
        (truncChunksN 96 (Kchunk k / 4) (limStage k 5) (s4.map (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))))
        (truncChunksN 96 (Kchunk k / 4) (limStage k 5) (coarsenListN 4 (d1Chunk k) (Kchunk k) s1)) →
      s5 = truncChunksN 96 (Kchunk k / 4) (limStage k 5) s5Raw →
      s6Raw = chunkMulN 96 (Kchunk k / 16) (nOutStage k 6 + 1)
        (truncChunksN 96 (Kchunk k / 16) (limStage k 6)
          ((s4.map (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))).map (coarsen4N 96 (d1Chunk k - 4) (Kchunk k / 16))))
        (truncChunksN 96 (Kchunk k / 16) (limStage k 6) (coarsenListN 16 (d1Chunk k) (Kchunk k) s2)) →
      s6 = truncChunksN 96 (Kchunk k / 16) (limStage k 6) s6Raw →
      s7Raw = chunkMulN 96 (Kchunk k / 64) (nOutStage k 7 + 1)
        (truncChunksN 96 (Kchunk k / 64) (limStage k 7)
          (((s4.map (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))).map
            (coarsen4N 96 (d1Chunk k - 4) (Kchunk k / 16))).map (coarsen4N 96 (d1Chunk k - 6) (Kchunk k / 64))))
        (truncChunksN 96 (Kchunk k / 64) (limStage k 7) (coarsenListN 64 (d1Chunk k) (Kchunk k) s3)) →
      s7 = truncChunksN 96 (Kchunk k / 64) (limStage k 7) s7Raw →
      s8_0 =
        (let s8List := truncChunksN 96 (Kchunk k / 256) (limStage k 8)
          (chunkSqN 96 (Kchunk k / 256) (nOutStage k 8)
            (truncChunksN 96 (Kchunk k / 256) (limStage k 8)
              ((((s4.map (coarsen4N 96 (d1Chunk k - 2) (Kchunk k / 4))).map
                (coarsen4N 96 (d1Chunk k - 4) (Kchunk k / 16))).map
                  (coarsen4N 96 (d1Chunk k - 6) (Kchunk k / 64))).map
                    (coarsen4N 96 (d1Chunk k - 8) (Kchunk k / 256)))))
         if nOutStage k 8 = 1 then s8List.getD 0 0
         else s8List.getD 0 0 + (s8List.getD 1 0 <<< (96 * (Kchunk k / 256)))) →
      P ⟨s1, s2Raw, s3Raw, s4Raw, s5Raw, s6Raw, s7Raw, s8_0, s2, s3, s4, s5, s6, s7⟩) :
    P (runScalarChain k c1) := by
  dsimp only [runScalarChain]
  refine bindL_apply _ _ P fun s1 hs1 => ?_
  refine bindL_apply _ _ P fun s2Raw hs2R => ?_
  refine bindL_apply _ _ P fun s2 hs2 => ?_
  refine bindL_apply _ _ P fun s2_3 hs2_3 => ?_
  refine bindL_apply _ _ P fun s3Raw hs3R => ?_
  refine bindL_apply _ _ P fun s3 hs3 => ?_
  refine bindL_apply _ _ P fun s2_4 hs2_4 => ?_
  refine bindL_apply _ _ P fun s4Raw hs4R => ?_
  refine bindL_apply _ _ P fun s4 hs4 => ?_
  refine bindL_apply _ _ P fun s4_4 hs4_4 => ?_
  refine bindL_apply _ _ P fun s4_16 hs4_16 => ?_
  refine bindL_apply _ _ P fun s4_64 hs4_64 => ?_
  refine bindL_apply _ _ P fun s4_256 hs4_256 => ?_
  refine bindL_apply _ _ P fun s5Raw hs5R => ?_
  refine bindL_apply _ _ P fun s5 hs5 => ?_
  refine bindL_apply _ _ P fun s6Raw hs6R => ?_
  refine bindL_apply _ _ P fun s6 hs6 => ?_
  refine bindL_apply _ _ P fun s7Raw hs7R => ?_
  refine bindL_apply _ _ P fun s7 hs7 => ?_
  refine bindL_apply _ _ P fun s8_0 hs8 => ?_
  subst hs2_3 hs2_4 hs4_4 hs4_16 hs4_64 hs4_256
  exact h s1 s2Raw s2 s3Raw s3 s4Raw s4 s5Raw s5 s6Raw s6 s7Raw s7 s8_0
    hs1 hs2R hs2 hs3R hs3 hs4R hs4 hs5R hs5 hs6R hs6 hs7R hs7 hs8

theorem scalarCheckOk_sound {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {c1 : List (List ℕ)}
    (hc1_len : c1.length = c1NumChunks k)
    (hc1_row : ∀ c < c1NumChunks k, (c1.getD c []).length = 2 * 2 ^ k)
    (hc1_fit : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k,
      Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hc1_get : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k,
      (c1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
          (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
            ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hok : scalarCheckOk k c1 = true) :
    ScalarSound k (runScalarChain k c1) := by
  have h1 : (fun o => checkScalarOut k o = true → ScalarSound k o) (runScalarChain k c1) := by
    refine runScalarChain_elim k c1 (fun o => checkScalarOut k o = true → ScalarSound k o)
      fun s1 s2Raw s2 s3Raw s3 s4Raw s4 s5Raw s5 s6Raw s6 s7Raw s7 s8_0
        hs1 hs2R hs2 hs3R hs3 hs4R hs4 hs5R hs5 hs6R hs6 hs7R hs7 hs8 hchk => ?_
    exact checkScalarOut_sound_gen hk hSupp hc1_len hc1_row hc1_fit hc1_get
      ⟨s1, s2Raw, s3Raw, s4Raw, s5Raw, s6Raw, s7Raw, s8_0, s2, s3, s4, s5, s6, s7⟩
      hs1 hs2R hs2 hs3R hs3 hs4R hs4 hs5R hs5 hs6R hs6 hs7R hs7 hs8 hchk
  exact h1 hok

theorem s8Mom_eq {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {o : ScalarOut} (ho : ScalarSound k o) :
    s8Mom k o.s8_0 =
      packed 240 (NGrid k) (fun i =>
        scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i)) := by
  have hp1 := scalar_params_ok k hk
  have hp2 := scalar_params_ok2 k hk
  rcases hp1 with ⟨hK1_pos, _, _, _, _, hK256_le, hjB256, hK256, hws256, hJS, hJS8, _, hlim8_pos, hlim8_le, _, _, _, _, _, _, _, _, _⟩
  rcases hp2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlim8_d8, hK8_le16, _⟩
  set m := limStage k 8
  set d := d8 k
  set r := if k ≤ 2 then 4 else 5
  set i_on := (8 * jBase k - JStart k) / ws k
  set off := (8 * jBase k) / 256
  have hfit8 : Fits 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn m (stageFn k 8) i) := fun i _ => by
    dsimp only [truncFn]; split_ifs with hm
    · exact lt_of_lt_of_le (ho.s8_lt i hm) (by norm_num)
    · exact Nat.two_pow_pos 96
  have hsp : expandPow2 16 96 240 o.s8_0 = packed 240 (nOutStage k 8 * KStage k 8) (fun i => truncFn m (stageFn k 8) i) := by
    rw [ho.s8_eq]
    exact expandPow2_n (by decide) (by decide) hK8_le16 _ hfit8
  have hfit240 : Fits 240 (nOutStage k 8 * KStage k 8) (fun i => truncFn m (stageFn k 8) i) := fun i hi =>
    lt_of_lt_of_le (hfit8 i hi) (by norm_num)
  have hs240 : (expandPow2 16 96 240 o.s8_0) % (1 <<< (240 * m)) = packed 240 m (fun i => stageFn k 8 i) := by
    rw [hsp, low_lanes 240 m _ (by decide)]
    refine pack_congr 240 m fun t ht => ?_
    rw [lane_packed 240 (nOutStage k 8 * KStage k 8) _ hfit240 t, if_pos (ht.trans_le hlim8_le), truncFn, if_pos ht]
  have hfit_m : Fits 240 m (fun i => stageFn k 8 i) := fun i hi =>
    lt_of_lt_of_le (ho.s8_lt i hi) (by norm_num)
  have htot0 : total (fun i => stageFn k 8 i) m < 2 ^ 240 - 1 := by
    have h1 := total_cap (f := fun i => stageFn k 8 i) (n := m) (L := 2 ^ 27) fun i hi => (ho.s8_lt i hi).le
    have hm_le : m ≤ 2 ^ 16 := hlim8_le.trans hK8_le16
    have : m * 2 ^ 27 < 2 ^ 240 - 1 := by
      calc m * 2 ^ 27 ≤ 2 ^ 16 * 2 ^ 27 := Nat.mul_le_mul_right _ hm_le
        _ < 2 ^ 240 - 1 := by norm_num
    exact h1.trans_lt this
  have htot1 : total (fun i => i * stageFn k 8 i) m < 2 ^ 240 - 1 := by
    have h1 := total_cap (f := fun i => i * stageFn k 8 i) (n := m) (L := m * 2 ^ 27) fun i hi =>
      Nat.mul_le_mul hi.le (ho.s8_lt i hi).le
    have hm_le : m ≤ 2 ^ 16 := hlim8_le.trans hK8_le16
    have : m * (m * 2 ^ 27) < 2 ^ 240 - 1 := by
      calc m * (m * 2 ^ 27) ≤ 2 ^ 16 * (2 ^ 16 * 2 ^ 27) := Nat.mul_le_mul hm_le (Nat.mul_le_mul_right _ hm_le)
        _ < 2 ^ 240 - 1 := by norm_num
    exact h1.trans_lt this
  have hsum0 : prefixW 240 m ((expandPow2 16 96 240 o.s8_0) % (1 <<< (240 * m))) =
      packed 240 m (cumulative (fun i => stageFn k 8 i)) := by
    rw [hs240]
    exact prefix_eq (by decide) _ m htot0
  have hfast : fast d 240 ((expandPow2 16 96 240 o.s8_0) % (1 <<< (240 * m))) =
      packed 240 m (fun i => i * stageFn k 8 i) := by
    rw [hs240]
    exact fast_ok (by decide) hlim8_d8 _ hfit_m
  have hfit_fast : Fits 240 m (fun i => i * stageFn k 8 i) := fun i hi => by
    have : i * stageFn k 8 i ≤ 2 ^ 16 * 2 ^ 27 := Nat.mul_le_mul (hi.le.trans (hlim8_le.trans hK8_le16)) (ho.s8_lt i hi).le
    exact lt_of_le_of_lt this (by norm_num)
  have hsum1 : prefixW 240 m (fast d 240 ((expandPow2 16 96 240 o.s8_0) % (1 <<< (240 * m)))) =
      packed 240 m (cumulative (fun i => i * stageFn k 8 i)) := by
    rw [hfast]
    exact prefix_eq (by decide) _ m htot1
  have hoff8 : 256 * off = 8 * jBase k := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hjB256 8)
  have hpair_zero : ∀ b < off, pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 4 0 b = 0 := by
    intro b hb
    rw [pairConvCount_one_conv 256 capB 4 4 b (by decide)]
    unfold fullConvN
    apply Finset.sum_eq_zero; intro x _
    have hlo : ∀ y < (4 * jBase k) / 256, coarsenCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 0 y = 0 := by
      intro y hy
      unfold coarsenCount; apply Finset.sum_eq_zero; intro z hz
      have hzt := (mem_Ico.mp hz).2
      have hm4 : 256 * ((4 * jBase k) / 256) = 4 * jBase k := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hjB256 4)
      have h2 : 256 * y + 256 ≤ 4 * jBase k := by
        have : y + 1 ≤ (4 * jBase k) / 256 := hy
        calc 256 * y + 256 = 256 * (y + 1) := by ring
          _ ≤ 256 * ((4 * jBase k) / 256) := Nat.mul_le_mul_left _ this
          _ = 4 * jBase k := hm4
      exact count_lo_zero (fun a => (hSupp a).1) (by omega)
    have hoff2 : off = (4 * jBase k) / 256 + (4 * jBase k) / 256 := by
      dsimp [off]
      have hd : 256 ∣ 4 * jBase k := dvd_mul_of_dvd_right hjB256 4
      rw [show 8 * jBase k = 4 * jBase k + 4 * jBase k by ring, Nat.add_div_of_dvd_right hd]
    by_cases hx4 : x < (4 * jBase k) / 256
    · rw [hlo x hx4, zero_mul]
    · rw [hlo (b - x) (by omega), mul_zero]
  have hFmom_eq : ∀ q < m,
      (256 * off + 518) * cumulative (fun i => stageFn k 8 i) q + 256 * cumulative (fun i => i * stageFn k 8 i) q =
        scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (8 * jBase k + 256 * q) := by
    intro q hq
    unfold scalarUpperR cumulative total
    have hdiv : (8 * jBase k + 256 * q) / 256 = off + q := by
      rw [← hoff8, ← Nat.mul_add, Nat.mul_div_right _ (by decide : 0 < 256)]
    conv_rhs => rw [hdiv, Nat.add_assoc, Finset.sum_range_add]
    have hz : (∑ i ∈ range off, (256 * i + 518) * pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 4 0 i) = 0 :=
      Finset.sum_eq_zero fun b hb => by rw [hpair_zero b (mem_range.mp hb), mul_zero]
    rw [hz, zero_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have heq_fn : pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 4 0 (off + t) = stageFn k 8 t := by
      unfold stageFn; rw [if_neg (by decide)]; rfl
    rw [heq_fn]
    ring
  have hmom_pack : (256 * off + 518) * prefixW 240 m ((expandPow2 16 96 240 o.s8_0) % (1 <<< (240 * m))) +
      256 * prefixW 240 m (fast d 240 ((expandPow2 16 96 240 o.s8_0) % (1 <<< (240 * m)))) =
      packed 240 (2 ^ d) (fun q => if q < m then scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (8 * jBase k + 256 * q) else 0) := by
    rw [hsum0, hsum1, scale_pack, scale_pack, pack_add, ← padded 240 m (2 ^ d) _ hlim8_d8]
    exact pack_congr 240 (2 ^ d) fun q _ => by
      split_ifs with hq
      · exact hFmom_eq q hq
      · rfl
  have hmom_fit : Fits 240 (2 ^ d) (fun q => if q < m then scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (8 * jBase k + 256 * q) else 0) := by
    intro q _
    dsimp only
    split_ifs with hq
    · rw [← hFmom_eq q hq]
      have hs0 : cumulative (fun i => stageFn k 8 i) q ≤ m * 2 ^ 27 :=
        (total_cap (f := fun i => stageFn k 8 i) (n := q + 1) fun i hi => (ho.s8_lt i (by omega)).le).trans
          (Nat.mul_le_mul_right _ (by omega))
      have hs1 : cumulative (fun i => i * stageFn k 8 i) q ≤ m * (m * 2 ^ 27) :=
        (total_cap (f := fun i => i * stageFn k 8 i) (n := q + 1) (L := m * 2 ^ 27) fun i hi =>
          Nat.mul_le_mul (by omega) (ho.s8_lt i (by omega)).le).trans
          (Nat.mul_le_mul (by omega) le_rfl)
      have hoff_le : off ≤ 2 ^ 20 := by
        dsimp [off, jBase]
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      have hm_le : m ≤ 2 ^ 16 := hlim8_le.trans hK8_le16
      have hbd : (256 * off + 518) * (m * 2 ^ 27) + 256 * (m * (m * 2 ^ 27)) < 2 ^ 240 := by
        calc (256 * off + 518) * (m * 2 ^ 27) + 256 * (m * (m * 2 ^ 27))
            ≤ (256 * 2 ^ 20 + 518) * (2 ^ 16 * 2 ^ 27) + 256 * (2 ^ 16 * (2 ^ 16 * 2 ^ 27)) := by gcongr
          _ < 2 ^ 240 := by norm_num
      calc (256 * off + 518) * cumulative (fun i => stageFn k 8 i) q +
            256 * cumulative (fun i => i * stageFn k 8 i) q
          ≤ (256 * off + 518) * (m * 2 ^ 27) + 256 * (m * (m * 2 ^ 27)) := by gcongr
        _ < 2 ^ 240 := hbd
    · exact Nat.two_pow_pos 240
  have hdup := dupPow2_eq r d 240 (by decide) _ hmom_fit
  have hr_ws : 2 ^ r * ws k = 256 := by
    dsimp [r, ws]; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hi_on_eq : ws k * i_on = 8 * jBase k - JStart k := by
    dsimp [i_on]
    exact Nat.mul_div_cancel' (Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_trans hws256 hjB256) 8) hJS)
  have hfit_dup : Fits 240 (2 ^ (d + r))
      (fun i => if i / 2 ^ r < m then scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (8 * jBase k + 256 * (i / 2 ^ r)) else 0) :=
    fun i hi => hmom_fit (i / 2 ^ r) (by
      rw [pow_add] at hi
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr hi)
  unfold s8Mom
  dsimp only
  rw [hmom_pack, hdup, low_lanes 240 (NGrid k) _ (by decide)]
  refine pack_congr 240 (NGrid k) fun i hi => ?_
  rw [lane_shl 240 ((8 * jBase k - JStart k) / ws k) i _ (by decide)]
  have hws_pos : 0 < ws k := by dsimp [ws]; split_ifs <;> decide
  by_cases hion : i_on ≤ i
  · rw [if_pos hion, lane_packed 240 (2 ^ (d + r)) _ hfit_dup (i - i_on)]
    have hdiv_r : (i - i_on) / 2 ^ r = (ws k * (i - i_on)) / 256 := by
      rw [← hr_ws, Nat.mul_comm (2 ^ r) (ws k), Nat.mul_div_mul_left _ _ hws_pos]
    have hdiv_lt : (i - i_on) / 2 ^ r < m := by
      have hi_le : i ≤ NGrid k - 1 := Nat.le_pred_of_lt hi
      have h1 : ws k * (i - i_on) ≤ JEnd k - 8 * jBase k := by
        have hsub : ws k * (i - i_on) + ws k * i_on = ws k * i := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hion]
        have hm2 : ws k * i ≤ ws k * (NGrid k - 1) := Nat.mul_le_mul_left _ hi_le
        dsimp [JEnd]; omega
      rw [hdiv_r]
      have hje : 8 * jBase k ≤ JEnd k := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      have hdiv_sub : (JEnd k - 8 * jBase k) / 256 = JEnd k / 256 - off := by
        omega
      have hm_sub : m = JEnd k / 256 + 1 - off := by dsimp [m, limStage, stageStride, off]; rfl
      have hoff_je : off ≤ JEnd k / 256 := by
        have h1 := Nat.div_le_div_right (c := 256) hje
        rw [← hoff8, Nat.mul_div_right _ (by decide : 0 < 256)] at h1
        exact h1
      calc (ws k * (i - i_on)) / 256 ≤ (JEnd k - 8 * jBase k) / 256 := Nat.div_le_div_right h1
        _ = JEnd k / 256 - off := hdiv_sub
        _ < m := by omega
    rw [if_pos (by rw [pow_add]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mp (hdiv_lt.trans_le hlim8_d8)),
      if_pos hdiv_lt]
    have hdiv_eq : (8 * jBase k + 256 * ((i - i_on) / 2 ^ r)) / 256 = (JStart k + ws k * i) / 256 := by
      have hj1 : JStart k + ws k * i = 8 * jBase k + ws k * (i - i_on) := by
        have hsub : ws k * (i - i_on) + ws k * i_on = ws k * i := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hion]
        omega
      rw [hj1, ← hoff8, ← Nat.mul_add, Nat.mul_div_right _ (by decide : 0 < 256),
        Nat.add_div_of_dvd_right (dvd_mul_right 256 off), Nat.mul_div_right _ (by decide : 0 < 256), hdiv_r]
    unfold scalarUpperR
    rw [hdiv_eq]
  · rw [if_neg hion]
    have hj_lt : JStart k + ws k * i < 8 * jBase k := by
      have hlt : ws k * i < ws k * i_on := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hion) hws_pos
      omega
    have hdiv_lt : (JStart k + ws k * i) / 256 < off := by
      refine (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr ?_
      rw [Nat.mul_comm off 256, hoff8]
      exact hj_lt
    symm
    unfold scalarUpperR
    exact Finset.sum_eq_zero fun b hb => by
      rw [hpair_zero b ((Nat.lt_succ_iff.mp (mem_range.mp hb)).trans_lt hdiv_lt), mul_zero]

/-! ## Per-Chunk Unsigned Convolution & 30-bit Checkpointing Helpers -/

def repackN96to30 (d _K x : ℕ) : ℕ :=
  compactFast d 96 30 x

def expandN30to96 (d x : ℕ) : ℕ :=
  expandPow2 d 30 96 x

theorem expandN30to96_repackN96to30 {d K : ℕ} (hK : K ≤ 2 ^ d) {f : ℕ → ℕ}
    (hf : ∀ i < K, f i < 2 ^ 30) :
    expandN30to96 d (repackN96to30 d K (packed 96 K f)) = packed 96 K f := by
  have hf30 : Fits 30 K f := hf
  have hcomp : compactFast d 96 30 (packed 96 K f) = packed 30 K f := by
    rw [compactFast_eq _ _ _ _ (by decide)]
    exact compact_n (by decide) (by decide) hK f hf30
  unfold expandN30to96 repackN96to30
  rw [hcomp]
  exact expandPow2_n (by decide) (by decide) hK f hf30

theorem s1Chunk_sound {k c : ℕ} (hk : k ≤ 4) (hc : c < c1NumChunks k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {row : List ℕ} (hrow_len : row.length = 2 * 2 ^ k)
    (hrow_fit : ∀ u < 2 * 2 ^ k, Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
      (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
        ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hrow_get : ∀ u < 2 * 2 ^ k, row.getD u 0 =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hok : checkHighZeroFast 96 27 (Kchunk k) (s1Chunk k c row) = true) :
    s1Chunk k c row = packed 96 (Kchunk k) (fun i => stageFn k 1 (c * Kchunk k + i)) ∧
    (∀ i < Kchunk k, stageFn k 1 (c * Kchunk k + i) < 2 ^ 27) := by
  have hp1 := scalar_params_ok k hk
  have hK1_28 : Kchunk k < 2 ^ 28 := hp1.2.1.trans_lt (by decide)
  have hk_tail_eq : ∀ i < Kchunk k,
      c1ChunkTiles k c * 2 ^ (19 - k) ≤ i → 132 * 2 ^ (19 - k) ≤ c * Kchunk k + i := by
    intro i hiK hi
    by_cases hct : c + 1 < c1NumChunks k
    · have hblk : c1ChunkTiles k c = c1ChunkBlks k := by unfold c1ChunkTiles; exact if_pos hct
      rw [hblk] at hi; exact absurd (show Kchunk k ≤ i from hi) (not_le.mpr hiK)
    · have hc_eq : c = c1NumChunks k - 1 := by omega
      subst hc_eq
      have hsum_t : (c1NumChunks k - 1) * c1ChunkBlks k + c1ChunkTiles k (c1NumChunks k - 1) = 132 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      calc 132 * 2 ^ (19 - k)
          = ((c1NumChunks k - 1) * c1ChunkBlks k + c1ChunkTiles k (c1NumChunks k - 1)) * 2 ^ (19 - k) := by rw [hsum_t]
        _ = (c1NumChunks k - 1) * Kchunk k + c1ChunkTiles k (c1NumChunks k - 1) * 2 ^ (19 - k) := by unfold Kchunk; ring
        _ ≤ (c1NumChunks k - 1) * Kchunk k + i := Nat.add_le_add_left hi _
  have heq : s1Chunk k c row = packed 96 (Kchunk k) (fun i => stageFn k 1 (c * Kchunk k + i)) :=
    s1Chunk_eq_packed hk hc hSupp hrow_len hrow_get
  have hfit96 : Fits 96 (Kchunk k) (fun i => stageFn k 1 (c * Kchunk k + i)) := by
    intro i hiK
    dsimp only
    have hst : stageFn k 1 (c * Kchunk k + i) =
        ∑ u ∈ range (2 * 2 ^ k), count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i) := by
      simp only [stageFn, show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, Nat.one_mul]
      rw [← Nat.add_assoc, ← sum_oddResidues_count hk]
    rw [hst]
    calc (∑ u ∈ range (2 * 2 ^ k), count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
            ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i))
        ≤ ∑ _u ∈ range (2 * 2 ^ k), 2 ^ 8 := by
          refine Finset.sum_le_sum fun u hu => ?_
          by_cases hi : i < c1ChunkTiles k c * 2 ^ (19 - k)
          · exact (hrow_fit u (mem_range.mp hu) i hi).le
          · have hge := hk_tail_eq i hiK (by omega)
            rw [Nat.add_assoc, count_hi_zero (fun a => (hSupp a).2) (by omega)]; exact Nat.zero_le _
      _ = (2 * 2 ^ k) * 2 ^ 8 := by simp
      _ ≤ 32 * 2 ^ 8 := Nat.mul_le_mul_right _ (by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide)
      _ < 2 ^ 96 := by norm_num
  refine ⟨heq, fun i hi => ?_⟩
  exact of_checkHighZeroFast (by decide : 27 ≤ 96) (by decide) hK1_28 hfit96 (heq ▸ hok) i hi

def chunkMulRangeN (W K : ℕ) (as bs : List ℕ) (c iLo iHi : ℕ) : ℕ :=
  (List.range (iHi - iLo)).foldl (fun acc off =>
    let i := iLo + off
    let acc1 := if i < as.length ∧ i ≤ c ∧ c - i < bs.length then
      acc + (mulSplitN W K (as.getD i 0) (bs.getD (c - i) 0)).1
    else acc
    if i < as.length ∧ i + 1 ≤ c ∧ c - 1 - i < bs.length then
      acc1 + (mulSplitN W K (as.getD i 0) (bs.getD (c - 1 - i) 0)).2
    else acc1) 0

private theorem chunkMulRangeN_fold_eq (W K : ℕ) (as bs : List ℕ) (c iLo len : ℕ) :
    (List.range len).foldl (fun acc off =>
      let i := iLo + off
      let acc1 := if i < as.length ∧ i ≤ c ∧ c - i < bs.length then
        acc + (mulSplitN W K (as.getD i 0) (bs.getD (c - i) 0)).1
      else acc
      if i < as.length ∧ i + 1 ≤ c ∧ c - 1 - i < bs.length then
        acc1 + (mulSplitN W K (as.getD i 0) (bs.getD (c - 1 - i) 0)).2
      else acc1) 0 =
      ∑ off ∈ range len,
        ((if iLo + off < as.length ∧ iLo + off ≤ c ∧ c - (iLo + off) < bs.length then
            (mulSplitN W K (as.getD (iLo + off) 0) (bs.getD (c - (iLo + off)) 0)).1 else 0) +
         (if iLo + off < as.length ∧ iLo + off + 1 ≤ c ∧ c - 1 - (iLo + off) < bs.length then
            (mulSplitN W K (as.getD (iLo + off) 0) (bs.getD (c - 1 - (iLo + off)) 0)).2 else 0)) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, ← ih]
    dsimp only
    have hstep (acc a1 b1 : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] :
        (let acc1 := if P then acc + a1 else acc; if Q then acc1 + b1 else acc1) =
        acc + ((if P then a1 else 0) + (if Q then b1 else 0)) := by
      by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, Nat.add_assoc]
    rw [hstep, Nat.add_assoc]

theorem chunkMulRangeN_split (W K : ℕ) (as bs : List ℕ) (c iLo mid iHi : ℕ)
    (h1 : iLo ≤ mid) (h2 : mid ≤ iHi) :
    chunkMulRangeN W K as bs c iLo mid + chunkMulRangeN W K as bs c mid iHi =
      chunkMulRangeN W K as bs c iLo iHi := by
  unfold chunkMulRangeN
  rw [chunkMulRangeN_fold_eq, chunkMulRangeN_fold_eq, chunkMulRangeN_fold_eq]
  rw [show iHi - iLo = (mid - iLo) + (iHi - mid) by omega, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun off _ => ?_
  rw [show iLo + (mid - iLo + off) = mid + off by omega]

theorem chunkMulRangeN_eq {W K nOut bf bg : ℕ} (hW : 0 < W) (hK : 0 < K)
    {as bs : List ℕ} {F G : ℕ → ℕ}
    (has : ∀ i < as.length, as.getD i 0 = packed W K (fun r => F (i * K + r)))
    (hbs : ∀ j < bs.length, bs.getD j 0 = packed W K (fun s => G (j * K + s)))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → G y = 0)
    (hF : ∀ x < as.length * K, F x < 2 ^ bf)
    (hG : ∀ y < bs.length * K, G y < 2 ^ bg)
    (hbf : bf ≤ W) (hbg : bg ≤ W)
    (hKcap : K * (2 ^ bf * 2 ^ bg) < 2 ^ W)
    {c : ℕ} (hc : c < nOut) :
    chunkMulRangeN W K as bs c 0 as.length =
      packed W K (fun m => fullConvN F G (c * K + m)) := by
  have hmul_eq : (chunkMulN W K nOut as bs).getD c 0 = packed W K (fun m => fullConvN F G (c * K + m)) :=
    chunkMulN_eq hW hK has hbs hF0 hG0 hF hG hbf hbg hKcap c hc
  rw [← hmul_eq]
  unfold chunkMulN
  have hrep : (List.replicate nOut 0).length = nOut := List.length_replicate ..
  rw [chunkMulOuter_getD W K nOut 0 as bs (List.replicate nOut 0) hrep hc]
  have hacc0 : (List.replicate nOut 0).getD c 0 = 0 := by simp [List.getD_eq_getElem?_getD, hc]
  rw [hacc0, Nat.zero_add]
  unfold chunkMulRangeN
  rw [Nat.sub_zero, chunkMulRangeN_fold_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiL : i < as.length := mem_range.mp hi
  simp only [Nat.zero_add]
  have hsplit : (∑ j ∈ range bs.length,
      ((if i + j = c then (mulSplitN W K (as.getD i 0) (bs.getD j 0)).1 else 0) +
       (if i + j + 1 = c then (mulSplitN W K (as.getD i 0) (bs.getD j 0)).2 else 0))) =
      (∑ j ∈ range bs.length, if i + j = c then (mulSplitN W K (as.getD i 0) (bs.getD j 0)).1 else 0) +
      (∑ j ∈ range bs.length, if i + j + 1 = c then (mulSplitN W K (as.getD i 0) (bs.getD j 0)).2 else 0) :=
    Finset.sum_add_distrib
  rw [hsplit]
  congr 1
  · by_cases h1 : i ≤ c ∧ c - i < bs.length
    · rw [if_pos ⟨hiL, h1⟩, Finset.sum_eq_single (c - i)]
      · rw [if_pos (by omega)]
      · intro j _ hne; rw [if_neg (by omega)]
      · intro hn; exact absurd (mem_range.mpr h1.2) hn
    · rw [if_neg (fun h => h1 h.2)]
      symm; apply Finset.sum_eq_zero; intro j hj
      have hjL := mem_range.mp hj
      rw [if_neg (by omega)]
  · by_cases h2 : i + 1 ≤ c ∧ c - 1 - i < bs.length
    · rw [if_pos ⟨hiL, h2⟩, Finset.sum_eq_single (c - 1 - i)]
      · rw [if_pos (by omega)]
      · intro j _ hne; rw [if_neg (by omega)]
      · intro hn; exact absurd (mem_range.mpr h2.2) hn
    · rw [if_neg (fun h => h2 h.2)]
      symm; apply Finset.sum_eq_zero; intro j hj
      have hjL := mem_range.mp hj
      rw [if_neg (by omega)]

def chunkSqAtN (W K : ℕ) (as : List ℕ) (c : ℕ) : ℕ :=
  (List.range as.length).foldl (fun acc i =>
    let acc1 :=
      if i ≤ c ∧ c - i < as.length then
        let j := c - i
        if i ≤ j then
          let lo := (mulSplitN W K (as.getD i 0) (as.getD j 0)).1
          acc + (if i = j then lo else 2 * lo)
        else acc
      else acc
    if i + 1 ≤ c ∧ c - 1 - i < as.length then
      let j := c - 1 - i
      if i ≤ j then
        let hi := (mulSplitN W K (as.getD i 0) (as.getD j 0)).2
        acc1 + (if i = j then hi else 2 * hi)
      else acc1
    else acc1) 0

private theorem chunkSqAtN_fold_eq (W K : ℕ) (as : List ℕ) (c len : ℕ) :
    (List.range len).foldl (fun acc i =>
      let acc1 :=
        if i ≤ c ∧ c - i < as.length then
          let j := c - i
          if i ≤ j then
            let lo := (mulSplitN W K (as.getD i 0) (as.getD j 0)).1
            acc + (if i = j then lo else 2 * lo)
          else acc
        else acc
      if i + 1 ≤ c ∧ c - 1 - i < as.length then
        let j := c - 1 - i
        if i ≤ j then
          let hi := (mulSplitN W K (as.getD i 0) (as.getD j 0)).2
          acc1 + (if i = j then hi else 2 * hi)
        else acc1
      else acc1) 0 =
      ∑ i ∈ range len,
        ((if i ≤ c ∧ c - i < as.length ∧ i ≤ c - i then
            (if i = c - i then (mulSplitN W K (as.getD i 0) (as.getD (c - i) 0)).1
             else 2 * (mulSplitN W K (as.getD i 0) (as.getD (c - i) 0)).1) else 0) +
         (if i + 1 ≤ c ∧ c - 1 - i < as.length ∧ i ≤ c - 1 - i then
            (if i = c - 1 - i then (mulSplitN W K (as.getD i 0) (as.getD (c - 1 - i) 0)).2
             else 2 * (mulSplitN W K (as.getD i 0) (as.getD (c - 1 - i) 0)).2) else 0)) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, ← ih]
    dsimp only
    have hstep (acc a1 b1 : ℕ) (A B C D E F : Prop)
        [Decidable A] [Decidable B] [Decidable C] [Decidable D] [Decidable E] [Decidable F] :
        (let acc1 := if A ∧ B then (if C then acc + a1 else acc) else acc
         if D ∧ E then (if F then acc1 + b1 else acc1) else acc1) =
        acc + ((if A ∧ B ∧ C then a1 else 0) + (if D ∧ E ∧ F then b1 else 0)) := by
      by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;>
        by_cases hD : D <;> by_cases hE : E <;> by_cases hF : F <;>
        simp [hA, hB, hC, hD, hE, hF, Nat.add_assoc]
    rw [hstep]

private theorem sum_sym_diag_fold (n c : ℕ) (T : ℕ → ℕ → ℕ) (hsym : ∀ i j, T i j = T j i) :
    (∑ i ∈ range n,
      if i ≤ c ∧ c - i < n ∧ i ≤ c - i then
        if i = c - i then T i (c - i) else 2 * T i (c - i)
      else 0) =
    ∑ i ∈ range n,
      if i < n ∧ i ≤ c ∧ c - i < n then T i (c - i) else 0 := by
  have hL : ∀ i ∈ range n,
      (if i ≤ c ∧ c - i < n ∧ i ≤ c - i then
        (if i = c - i then T i (c - i) else 2 * T i (c - i)) else 0) =
      (if i ≤ c ∧ c - i < n ∧ i ≤ c - i then T i (c - i) else 0) +
      (if i ≤ c ∧ c - i < n ∧ i < c - i then T i (c - i) else 0) := by
    intro i _; split_ifs <;> omega
  have hR : ∀ j ∈ range n,
      (if j < n ∧ j ≤ c ∧ c - j < n then T j (c - j) else 0) =
      (if j ≤ c ∧ c - j < n ∧ j ≤ c - j then T j (c - j) else 0) +
      (if j ≤ c ∧ c - j < n ∧ c - j < j then T j (c - j) else 0) := by
    intro j hj; have hjL := mem_range.mp hj; split_ifs <;> omega
  rw [Finset.sum_congr rfl hL, Finset.sum_add_distrib, Finset.sum_congr rfl hR, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => c - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, mem_range] at hi ⊢
    omega
  · intro i1 hi1 i2 hi2 heq
    simp only [Finset.mem_filter, mem_range] at hi1 hi2
    omega
  · intro j hj
    simp only [Finset.mem_filter, mem_range] at hj
    refine ⟨c - j, ?_, by omega⟩
    simp only [Finset.mem_filter, mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_filter, mem_range] at hi
    rw [show c - (c - i) = i by omega, hsym]

theorem chunkSqAtN_eq_chunkMulRangeN (W K : ℕ) (as : List ℕ) (c : ℕ) :
    chunkSqAtN W K as c = chunkMulRangeN W K as as c 0 as.length := by
  unfold chunkSqAtN chunkMulRangeN
  rw [Nat.sub_zero, chunkSqAtN_fold_eq, chunkMulRangeN_fold_eq]
  simp only [Nat.zero_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_sym_diag_fold as.length c
      (fun i j => (mulSplitN W K (as.getD i 0) (as.getD j 0)).1)
      (fun i j => congrArg Prod.fst (mulSplitN_comm W K _ _))
  · rcases c with _ | c'
    · simp
    · simpa [Nat.succ_sub_succ_eq_sub] using sum_sym_diag_fold as.length c'
        (fun i j => (mulSplitN W K (as.getD i 0) (as.getD j 0)).2)
        (fun i j => congrArg Prod.snd (mulSplitN_comm W K _ _))

theorem chunkSqAtN_eq {W K nOut bf : ℕ} (hW : 0 < W) (hK : 0 < K)
    {as : List ℕ} {F : ℕ → ℕ}
    (has : ∀ i < as.length, as.getD i 0 = packed W K (fun r => F (i * K + r)))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hF : ∀ x < as.length * K, F x < 2 ^ bf)
    (hbf : bf ≤ W)
    (hKcap : K * (2 ^ bf * 2 ^ bf) < 2 ^ W)
    {c : ℕ} (hc : c < nOut) :
    chunkSqAtN W K as c =
      packed W K (fun m => fullConvN F F (c * K + m)) := by
  rw [chunkSqAtN_eq_chunkMulRangeN]
  exact chunkMulRangeN_eq hW hK has has hF0 hF0 hF hF hbf hbf hKcap hc

theorem stageMul_chunks_sound {K lim bf bg : ℕ} (hK : 0 < K) (hK28 : K < 2 ^ 28)
    (hbf : bf ≤ 96) (hbg : bg ≤ 96)
    {as bs : List ℕ} {F G H : ℕ → ℕ}
    (has : ∀ c < as.length, as.getD c 0 = packed 96 K (fun i => F (c * K + i)))
    (hbs : ∀ c < bs.length, bs.getD c 0 = packed 96 K (fun i => G (c * K + i)))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → G y = 0)
    (hF_lt : ∀ x < as.length * K, F x < 2 ^ bf)
    (hG_lt : ∀ y < bs.length * K, G y < 2 ^ bg)
    (hcap : (nChunks K lim + 1) * K * (2 ^ bf * 2 ^ bg) < 2 ^ 96)
    (hH_eq : ∀ m < lim, H m = fullConvN F G m)
    {rawAt : ℕ → ℕ} {outList : List ℕ}
    (hraw_get : ∀ c < nChunks K lim + 1, rawAt c = packed 96 K (fun i => fullConvN F G (c * K + i)))
    (hraw_chk : ∀ c < nChunks K lim + 1, checkHighZeroFast 96 40 K (rawAt c) = true)
    (hout_len : outList.length = nChunks K lim)
    (hout_eq : ∀ c < nChunks K lim, outList.getD c 0 = truncChunkN 96 K lim c (rawAt c))
    (hout_chk : ∀ c < nChunks K lim, checkHighZeroFast 96 27 K (outList.getD c 0) = true) :
    (∀ c < nChunks K lim, outList.getD c 0 = packed 96 K (fun i => truncFn lim H (c * K + i))) ∧
    (∀ m < lim, H m < 2 ^ 27) ∧
    (∀ m < (nChunks K lim + 1) * K, fullConvN F G m < 2 ^ 40) := by
  have hfit : ∀ c < nChunks K lim + 1, Fits 96 K (fun i => fullConvN F G (c * K + i)) := by
    intro c hc i hi
    unfold fullConvN
    have hbd : ∀ x ∈ range (c * K + i + 1), F x * G (c * K + i - x) ≤ 2 ^ bf * 2 ^ bg := by
      intro x hx
      have hx_le := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have hFx : F x ≤ 2 ^ bf := by
        by_cases hxa : x < as.length * K
        · exact (hF_lt x hxa).le
        · rw [hF0 x (by omega)]; exact Nat.zero_le _
      have hGy : G (c * K + i - x) ≤ 2 ^ bg := by
        by_cases hyb : c * K + i - x < bs.length * K
        · exact (hG_lt _ hyb).le
        · rw [hG0 _ (by omega)]; exact Nat.zero_le _
      exact Nat.mul_le_mul hFx hGy
    calc ∑ x ∈ range (c * K + i + 1), F x * G (c * K + i - x)
        ≤ ∑ _x ∈ range (c * K + i + 1), 2 ^ bf * 2 ^ bg := Finset.sum_le_sum hbd
      _ = (c * K + i + 1) * (2 ^ bf * 2 ^ bg) := by simp
      _ ≤ (nChunks K lim + 1) * K * (2 ^ bf * 2 ^ bg) := by
        refine Nat.mul_le_mul_right _ ?_
        calc c * K + i + 1 ≤ c * K + K := by omega
          _ = (c + 1) * K := by ring
          _ ≤ (nChunks K lim + 1) * K := Nat.mul_le_mul_right K hc
      _ < 2 ^ 96 := hcap
  have hlt40 : ∀ m < (nChunks K lim + 1) * K, fullConvN F G m < 2 ^ 40 := by
    intro m hm
    let c := m / K; let i := m % K
    have hi : i < K := Nat.mod_lt m hK
    have hc : c < nChunks K lim + 1 := (Nat.div_lt_iff_lt_mul hK).mpr hm
    have hci : c * K + i = m := by dsimp [c, i]; rw [Nat.mul_comm c K]; exact Nat.div_add_mod m K
    have hchk := hraw_chk c hc
    rw [hraw_get c hc] at hchk
    simpa [hci] using of_checkHighZeroFast (by decide : 40 ≤ 96) (by decide) hK28 (hfit c hc) hchk i hi
  have hlim_le : lim ≤ nChunks K lim * K := by
    have hdiv := Nat.div_add_mod (lim + K - 1) K
    have hmod := Nat.mod_lt (lim + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hout_get : ∀ c < nChunks K lim, outList.getD c 0 = packed 96 K (fun i => truncFn lim H (c * K + i)) := by
    intro c hc
    rw [hout_eq c hc, hraw_get c (Nat.lt_succ_of_lt hc), truncChunkN_eq (by decide) (hfit c (Nat.lt_succ_of_lt hc))]
    refine pack_congr 96 K fun i _ => ?_
    unfold truncFn; split_ifs with hm
    · exact (hH_eq _ hm).symm
    · rfl
  have hout_fit : ∀ c < nChunks K lim, Fits 96 K (fun i => truncFn lim H (c * K + i)) := by
    intro c hc i hi
    by_cases hm : c * K + i < lim
    · dsimp only [truncFn]; rw [if_pos hm, hH_eq _ hm]; exact hfit c (Nat.lt_succ_of_lt hc) i hi
    · dsimp only [truncFn]; rw [if_neg hm]; exact Nat.two_pow_pos 96
  have hlt27 : ∀ m < lim, H m < 2 ^ 27 := by
    intro m hm
    have hm' : m < nChunks K lim * K := hm.trans_le hlim_le
    let c := m / K; let i := m % K
    have hi : i < K := Nat.mod_lt m hK
    have hc : c < nChunks K lim := (Nat.div_lt_iff_lt_mul hK).mpr hm'
    have hci : c * K + i = m := by dsimp [c, i]; rw [Nat.mul_comm c K]; exact Nat.div_add_mod m K
    have hchk := hout_chk c hc
    rw [hout_get c hc] at hchk
    have hb := of_checkHighZeroFast (by decide : 27 ≤ 96) (by decide) hK28 (hout_fit c hc) hchk i hi
    simpa [hci, truncFn, hm] using hb
  exact ⟨hout_get, hlt27, hlt40⟩

private theorem stageMul_chunks_core {K lim bf bg bOut : ℕ} (hK : 0 < K) (hK28 : K < 2 ^ 28)
    (hbf : bf ≤ 96) (hbg : bg ≤ 96) (hbOut : bOut ≤ 96)
    {as bs : List ℕ} {F G H : ℕ → ℕ}
    (has : ∀ c < as.length, as.getD c 0 = packed 96 K (fun i => F (c * K + i)))
    (hbs : ∀ c < bs.length, bs.getD c 0 = packed 96 K (fun i => G (c * K + i)))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → G y = 0)
    (hF_lt : ∀ x < as.length * K, F x < 2 ^ bf)
    (hG_lt : ∀ y < bs.length * K, G y < 2 ^ bg)
    (hcap : (nChunks K lim + 1) * K * (2 ^ bf * 2 ^ bg) < 2 ^ 96)
    (hH_eq : ∀ m < lim, H m = fullConvN F G m)
    {raw : List ℕ} (hraw_len : raw.length = nChunks K lim + 1)
    (hraw_get : ∀ c < nChunks K lim + 1, raw.getD c 0 = packed 96 K (fun i => fullConvN F G (c * K + i)))
    (hout_chk : (truncChunksN 96 K lim raw).all (checkHighZeroFast 96 bOut K) = true) :
    (∀ c < nChunks K lim, (truncChunksN 96 K lim raw).getD c 0 = packed 96 K (fun i => truncFn lim H (c * K + i))) ∧
    (∀ m < lim, H m < 2 ^ bOut) ∧
    (∀ c < nChunks K lim + 1, Fits 96 K (fun i => fullConvN F G (c * K + i))) := by
  have hfit : ∀ c < nChunks K lim + 1, Fits 96 K (fun i => fullConvN F G (c * K + i)) := by
    intro c hc i hi
    unfold fullConvN
    have hbd : ∀ x ∈ range (c * K + i + 1), F x * G (c * K + i - x) ≤ 2 ^ bf * 2 ^ bg := by
      intro x hx
      have hx_le := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have hFx : F x ≤ 2 ^ bf := by
        by_cases hxa : x < as.length * K
        · exact (hF_lt x hxa).le
        · rw [hF0 x (by omega)]; exact Nat.zero_le _
      have hGy : G (c * K + i - x) ≤ 2 ^ bg := by
        by_cases hyb : c * K + i - x < bs.length * K
        · exact (hG_lt _ hyb).le
        · rw [hG0 _ (by omega)]; exact Nat.zero_le _
      exact Nat.mul_le_mul hFx hGy
    calc ∑ x ∈ range (c * K + i + 1), F x * G (c * K + i - x)
        ≤ ∑ _x ∈ range (c * K + i + 1), 2 ^ bf * 2 ^ bg := Finset.sum_le_sum hbd
      _ = (c * K + i + 1) * (2 ^ bf * 2 ^ bg) := by simp
      _ ≤ (nChunks K lim + 1) * K * (2 ^ bf * 2 ^ bg) := by
        refine Nat.mul_le_mul_right _ ?_
        calc c * K + i + 1 ≤ c * K + K := by omega
          _ = (c + 1) * K := by ring
          _ ≤ (nChunks K lim + 1) * K := Nat.mul_le_mul_right K hc
      _ < 2 ^ 96 := hcap
  have hlim_le : lim ≤ nChunks K lim * K := by
    have hdiv := Nat.div_add_mod (lim + K - 1) K
    have hmod := Nat.mod_lt (lim + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have htr := truncList_eq (by decide : 0 < 96) hK (lim := lim) (xs := raw)
    (by rw [hraw_len]; omega)
    (fun c hc => hraw_get c (hraw_len ▸ hc))
    (fun c hc => hfit c (hraw_len ▸ hc))
  have hout_get : ∀ c < nChunks K lim,
      (truncChunksN 96 K lim raw).getD c 0 = packed 96 K (fun i => truncFn lim H (c * K + i)) := by
    intro c hc
    rw [htr.2 c hc]
    refine pack_congr 96 K fun i _ => ?_
    unfold truncFn; split_ifs with hm
    · exact (hH_eq _ hm).symm
    · rfl
  have hout_fit : ∀ c < nChunks K lim, Fits 96 K (fun i => truncFn lim H (c * K + i)) := by
    intro c hc i hi
    by_cases hm : c * K + i < lim
    · dsimp only [truncFn]; rw [if_pos hm, hH_eq _ hm]; exact hfit c (Nat.lt_succ_of_lt hc) i hi
    · dsimp only [truncFn]; rw [if_neg hm]; exact Nat.two_pow_pos 96
  have hltOut : ∀ m < lim, H m < 2 ^ bOut := by
    intro m hm
    have hm' : m < nChunks K lim * K := hm.trans_le hlim_le
    have hb := all_checkHighZero_sound hbOut hK hK28 htr.1 hout_get hout_fit hout_chk m hm'
    simpa [truncFn, hm] using hb
  exact ⟨hout_get, hltOut, hfit⟩

theorem stageMul_chunks_sound_full {K lim bf bg bOut bRaw : ℕ} (hK : 0 < K) (hK28 : K < 2 ^ 28)
    (hbf : bf ≤ 96) (hbg : bg ≤ 96) (hbOut : bOut ≤ 96) (hbRaw : bRaw ≤ 96)
    {as bs : List ℕ} {F G H : ℕ → ℕ}
    (has : ∀ c < as.length, as.getD c 0 = packed 96 K (fun i => F (c * K + i)))
    (hbs : ∀ c < bs.length, bs.getD c 0 = packed 96 K (fun i => G (c * K + i)))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → G y = 0)
    (hF_lt : ∀ x < as.length * K, F x < 2 ^ bf)
    (hG_lt : ∀ y < bs.length * K, G y < 2 ^ bg)
    (hcap : (nChunks K lim + 1) * K * (2 ^ bf * 2 ^ bg) < 2 ^ 96)
    (hH_eq : ∀ m < lim, H m = fullConvN F G m)
    {raw : List ℕ} (hraw_len : raw.length = nChunks K lim + 1)
    (hraw_get : ∀ c < nChunks K lim + 1, raw.getD c 0 = packed 96 K (fun i => fullConvN F G (c * K + i)))
    (hraw_chk : raw.all (checkHighZeroFast 96 bRaw K) = true)
    (hout_chk : (truncChunksN 96 K lim raw).all (checkHighZeroFast 96 bOut K) = true) :
    (∀ c < nChunks K lim, (truncChunksN 96 K lim raw).getD c 0 = packed 96 K (fun i => truncFn lim H (c * K + i))) ∧
    (∀ m < lim, H m < 2 ^ bOut) ∧
    (∀ m < (nChunks K lim + 1) * K, fullConvN F G m < 2 ^ bRaw) := by
  obtain ⟨hout_get, hltOut, hfit⟩ := stageMul_chunks_core hK hK28 hbf hbg hbOut has hbs hF0 hG0 hF_lt hG_lt hcap hH_eq hraw_len hraw_get hout_chk
  have hltRaw := all_checkHighZero_sound hbRaw hK hK28 hraw_len hraw_get hfit hraw_chk
  exact ⟨hout_get, hltOut, hltRaw⟩

theorem stageMul_chunks_sound_trunc {K lim bf bg bOut bRaw : ℕ} (hK : 0 < K) (hK28 : K < 2 ^ 28)
    (hbf : bf ≤ 96) (hbg : bg ≤ 96) (hbOut : bOut ≤ 96) (hbRaw : bRaw ≤ 96)
    {as bs : List ℕ} {F G H : ℕ → ℕ}
    (has : ∀ c < as.length, as.getD c 0 = packed 96 K (fun i => F (c * K + i)))
    (hbs : ∀ c < bs.length, bs.getD c 0 = packed 96 K (fun i => G (c * K + i)))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → G y = 0)
    (hF_lt : ∀ x < as.length * K, F x < 2 ^ bf)
    (hG_lt : ∀ y < bs.length * K, G y < 2 ^ bg)
    (hcap : (nChunks K lim + 1) * K * (2 ^ bf * 2 ^ bg) < 2 ^ 96)
    (hH_eq : ∀ m < lim, H m = fullConvN F G m)
    {limRaw : ℕ} (hlimRaw : limRaw ≤ (nChunks K lim + 1) * K)
    {raw : List ℕ} (hraw_len : raw.length = nChunks K lim + 1)
    (hraw_get : ∀ c < nChunks K lim + 1, raw.getD c 0 = packed 96 K (fun i => fullConvN F G (c * K + i)))
    (hraw_chk : (truncChunksN 96 K limRaw raw).all (checkHighZeroFast 96 bRaw K) = true)
    (hout_chk : (truncChunksN 96 K lim raw).all (checkHighZeroFast 96 bOut K) = true) :
    (∀ c < nChunks K lim, (truncChunksN 96 K lim raw).getD c 0 = packed 96 K (fun i => truncFn lim H (c * K + i))) ∧
    (∀ m < lim, H m < 2 ^ bOut) ∧
    (∀ m < limRaw, fullConvN F G m < 2 ^ bRaw) := by
  obtain ⟨hout_get, hltOut, hfit⟩ := stageMul_chunks_core hK hK28 hbf hbg hbOut has hbs hF0 hG0 hF_lt hG_lt hcap hH_eq hraw_len hraw_get hout_chk
  have hlen_tr : nChunks K limRaw ≤ nChunks K lim + 1 := by
    by_cases hl0 : limRaw = 0
    · subst hl0; unfold nChunks; rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
    · have hlt : limRaw + K - 1 < (nChunks K lim + 2) * K := by
        calc limRaw + K - 1 < limRaw + K := Nat.sub_lt (by omega) (by omega)
          _ ≤ (nChunks K lim + 1) * K + K := Nat.add_le_add_right hlimRaw K
          _ = (nChunks K lim + 2) * K := by ring
      have hdiv_lt : (limRaw + K - 1) / K < nChunks K lim + 2 := (Nat.div_lt_iff_lt_mul hK).mpr hlt
      exact Nat.lt_succ_iff.mp hdiv_lt
  have htr := truncList_eq (by decide : 0 < 96) hK (lim := limRaw) (xs := raw)
    (by rw [hraw_len]; exact hlen_tr)
    (fun c hc => hraw_get c (hraw_len ▸ hc))
    (fun c hc => hfit c (hraw_len ▸ hc))
  have htr_fit : ∀ c < nChunks K limRaw, Fits 96 K (fun i => truncFn limRaw (fullConvN F G) (c * K + i)) := by
    intro c hc i hi
    by_cases hm : c * K + i < limRaw
    · dsimp only [truncFn]; rw [if_pos hm]
      have hdiv : (c * K + i) / K < nChunks K lim + 1 := (Nat.div_lt_iff_lt_mul hK).mpr (hm.trans_le hlimRaw)
      have heq := hfit ((c * K + i) / K) hdiv ((c * K + i) % K) (Nat.mod_lt _ hK)
      dsimp only at heq; rwa [Nat.div_add_mod'] at heq
    · dsimp only [truncFn]; rw [if_neg hm]; exact Nat.two_pow_pos 96
  have hlimRaw_le : limRaw ≤ nChunks K limRaw * K := by
    have hdiv := Nat.div_add_mod (limRaw + K - 1) K
    have hmod := Nat.mod_lt (limRaw + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hltRaw : ∀ m < limRaw, fullConvN F G m < 2 ^ bRaw := by
    intro m hm
    have hb := all_checkHighZero_sound hbRaw hK hK28 htr.1 htr.2 htr_fit hraw_chk m (hm.trans_le hlimRaw_le)
    rwa [truncFn, if_pos hm] at hb
  exact ⟨hout_get, hltOut, hltRaw⟩

/-! ## Global Single-Pass `k = 4` Top4 Bootstrap & Tuple-Projection Bounds -/

def JTop4 : ℕ := 7928000

def limTop4 (p : ℕ) : ℕ :=
  JTop4 / stageStride p + 1 - (p * jBase 4) / stageStride p

def nOutTop4 (p : ℕ) : ℕ :=
  if p = 1 then c1NumChunks 4 else (limTop4 p + KStage 4 p - 1) / KStage 4 p

def limTop4Raw (p : ℕ) : ℕ :=
  match p with
  | 2 => (nOutTop4 2 + 1) * KStage 4 2
  | 3 => 6553600
  | 4 => 6553600
  | 5 => KStage 4 5
  | 6 => (nOutTop4 6 + 1) * KStage 4 6
  | _ => (nOutTop4 7 + 1) * KStage 4 7

def limS (k p : ℕ) : ℕ :=
  if p = 1 then c1NumChunks k * Kchunk k else limStage k p

def rawGuardLim (k p : ℕ) : ℕ :=
  if k ≤ 1 ∨ p = 2 ∨ p = 6 ∨ p = 7 then (nOutStage k p + 1) * KStage k p
  else nOutStage k p * KStage k p

def stageRawFn (k p m : ℕ) : ℕ :=
  match p with
  | 2 => fullConvN (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1))
           (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)) m
  | 3 => fullConvN (truncFn (limStage k 3) (stageFn k 2))
           (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)) m
  | 4 => fullConvN (truncFn (limStage k 4) (stageFn k 2))
           (truncFn (limStage k 4) (stageFn k 2)) m
  | 5 => fullConvN (truncFn (limStage k 5) (coarsenFn 4 (limStage k 4) (stageFn k 4)))
           (truncFn (limStage k 5) (coarsenFn 4 (c1NumChunks k * Kchunk k) (stageFn k 1))) m
  | 6 => fullConvN (truncFn (limStage k 6) (coarsenFn 16 (limStage k 4) (stageFn k 4)))
           (truncFn (limStage k 6) (coarsenFn 16 (limStage k 2) (stageFn k 2))) m
  | _ => fullConvN (truncFn (limStage k 7) (coarsenFn 64 (limStage k 4) (stageFn k 4)))
           (truncFn (limStage k 7) (coarsenFn 64 (limStage k 3) (stageFn k 3))) m

def top4RawFn (p m : ℕ) : ℕ :=
  match p with
  | 2 => fullConvN (truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1))
           (truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1)) m
  | 3 => fullConvN (truncFn (limTop4 3) (stageFn 4 2))
           (truncFn (c1NumChunks 4 * Kchunk 4) (stageFn 4 1)) m
  | 4 => fullConvN (truncFn (limTop4 4) (stageFn 4 2))
           (truncFn (limTop4 4) (stageFn 4 2)) m
  | 5 => fullConvN (truncFn (limTop4 5) (coarsenFn 4 (limTop4 4) (stageFn 4 4)))
           (truncFn (limTop4 5) (coarsenFn 4 (c1NumChunks 4 * Kchunk 4) (stageFn 4 1))) m
  | 6 => fullConvN (truncFn (limTop4 6) (coarsenFn 16 (limTop4 4) (stageFn 4 4)))
           (truncFn (limTop4 6) (coarsenFn 16 (limTop4 2) (stageFn 4 2))) m
  | _ => fullConvN (truncFn (limTop4 7) (coarsenFn 64 (limTop4 4) (stageFn 4 4)))
           (truncFn (limTop4 7) (coarsenFn 64 (limTop4 3) (stageFn 4 3))) m

structure ScalarBounds (k : ℕ) : Prop where
  stage_lt : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28
  raw_guard_lt : ∀ p ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < rawGuardLim k p, stageRawFn k p m < 2 ^ 41

def runScalarChainTop4 (c1 : List (List ℕ)) : ScalarOut :=
  let K1 := Kchunk 4
  let d1 := d1Chunk 4
  bindL (s1Chunks 4 c1) fun s1 =>
  bindL (chunkSqN 96 K1 (nOutTop4 2 + 1) s1) fun s2Raw =>
  bindL (truncChunksN 96 K1 (limTop4 2) s2Raw) fun s2 =>
  bindL (truncChunksN 96 K1 (limTop4 3) s2) fun s2_3 =>
  bindL (chunkMulN 96 K1 (nOutTop4 3 + 1) s2_3 s1) fun s3Raw =>
  bindL (truncChunksN 96 K1 (limTop4 3) s3Raw) fun s3 =>
  bindL (truncChunksN 96 K1 (limTop4 4) s2) fun s2_4 =>
  bindL (chunkSqN 96 K1 (nOutTop4 4 + 1) s2_4) fun s4Raw =>
  bindL (truncChunksN 96 K1 (limTop4 4) s4Raw) fun s4 =>
  bindL (s4.map (coarsen4N 96 (d1 - 2) (K1 / 4))) fun s4_4 =>
  bindL (s4_4.map (coarsen4N 96 (d1 - 4) (K1 / 16))) fun s4_16 =>
  bindL (s4_16.map (coarsen4N 96 (d1 - 6) (K1 / 64))) fun s4_64 =>
  bindL (s4_64.map (coarsen4N 96 (d1 - 8) (K1 / 256))) fun s4_256 =>
  bindL (chunkMulN 96 (K1 / 4) (nOutTop4 5 + 1)
    (truncChunksN 96 (K1 / 4) (limTop4 5) s4_4)
    (truncChunksN 96 (K1 / 4) (limTop4 5) (coarsenListN 4 d1 K1 s1))) fun s5Raw =>
  bindL (truncChunksN 96 (K1 / 4) (limTop4 5) s5Raw) fun s5 =>
  bindL (chunkMulN 96 (K1 / 16) (nOutTop4 6 + 1)
    (truncChunksN 96 (K1 / 16) (limTop4 6) s4_16)
    (truncChunksN 96 (K1 / 16) (limTop4 6) (coarsenListN 16 d1 K1 (s2.take 1)))) fun s6Raw =>
  bindL (truncChunksN 96 (K1 / 16) (limTop4 6) s6Raw) fun s6 =>
  bindL (chunkMulN 96 (K1 / 64) (nOutTop4 7 + 1)
    (truncChunksN 96 (K1 / 64) (limTop4 7) s4_64)
    (truncChunksN 96 (K1 / 64) (limTop4 7) (coarsenListN 64 d1 K1 s3))) fun s7Raw =>
  bindL (truncChunksN 96 (K1 / 64) (limTop4 7) s7Raw) fun s7 =>
  let s8List := truncChunksN 96 (K1 / 256) (limTop4 8)
    (chunkSqN 96 (K1 / 256) (nOutTop4 8)
      (truncChunksN 96 (K1 / 256) (limTop4 8) s4_256))
  bindL (if nOutTop4 8 = 1 then s8List.getD 0 0
         else s8List.getD 0 0 + (s8List.getD 1 0 <<< (96 * (K1 / 256)))) fun s8_0 =>
  ⟨s1, s2Raw, s3Raw, s4Raw, s5Raw, s6Raw, s7Raw, s8_0, s2, s3, s4, s5, s6, s7⟩

def checkScalarTop4 (o : ScalarOut) : Bool :=
  let K1 := Kchunk 4
  o.s1.all (checkHighZeroFast 96 10 K1) &&
  o.s2.all (checkHighZeroFast 96 24 K1) &&
  o.s2Raw.all (checkHighZeroFast 96 34 K1) &&
  o.s3.all (checkHighZeroFast 96 26 K1) &&
  (truncChunksN 96 K1 (limTop4Raw 3) o.s3Raw).all (checkHighZeroFast 96 34 K1) &&
  o.s4.all (checkHighZeroFast 96 25 K1) &&
  (truncChunksN 96 K1 (limTop4Raw 4) o.s4Raw).all (checkHighZeroFast 96 39 K1) &&
  o.s5.all (checkHighZeroFast 96 26 (K1 / 4)) &&
  (truncChunksN 96 (K1 / 4) (limTop4Raw 5) o.s5Raw).all (checkHighZeroFast 96 37 (K1 / 4)) &&
  o.s6.all (checkHighZeroFast 96 25 (K1 / 16)) &&
  o.s6Raw.all (checkHighZeroFast 96 37 (K1 / 16)) &&
  o.s7.all (checkHighZeroFast 96 22 (K1 / 64)) &&
  o.s7Raw.all (checkHighZeroFast 96 30 (K1 / 64)) &&
  checkHighZeroFast 96 15 (nOutTop4 8 * (K1 / 256)) o.s8_0

def truncScalarTop4To4 (o : ScalarOut) : ScalarOut :=
  let K1 := Kchunk 4
  ⟨o.s1, o.s2Raw, o.s3Raw, o.s4Raw, o.s5Raw, o.s6Raw, o.s7Raw,
   truncChunkN 96 (K1 / 256) (limStage 4 8) 0 o.s8_0,
   truncChunksN 96 K1 (limStage 4 2) o.s2,
   truncChunksN 96 K1 (limStage 4 3) o.s3,
   truncChunksN 96 K1 (limStage 4 4) o.s4,
   truncChunksN 96 (K1 / 4) (limStage 4 5) o.s5,
   truncChunksN 96 (K1 / 16) (limStage 4 6) o.s6,
   truncChunksN 96 (K1 / 64) (limStage 4 7) o.s7⟩

theorem top4_params_ok :
    limTop4 3 ≤ limTop4 2 ∧
    limTop4 4 ≤ limTop4 2 ∧
    limTop4 5 * 4 ≤ limTop4 4 ∧
    limTop4 5 * 4 ≤ c1NumChunks 4 * Kchunk 4 ∧
    limTop4 6 * 16 ≤ limTop4 4 ∧
    limTop4 6 * 16 ≤ limTop4 2 ∧
    limTop4 7 * 64 ≤ limTop4 4 ∧
    limTop4 7 * 64 ≤ limTop4 3 ∧
    limTop4 8 * 256 ≤ limTop4 4 ∧
    (nOutTop4 2 + 1) * KStage 4 2 * (2 ^ 10 * 2 ^ 10) < 2 ^ 96 ∧
    (nOutTop4 3 + 1) * KStage 4 3 * (2 ^ 24 * 2 ^ 10) < 2 ^ 96 ∧
    (nOutTop4 4 + 1) * KStage 4 4 * (2 ^ 24 * 2 ^ 24) < 2 ^ 96 ∧
    (nOutTop4 5 + 1) * KStage 4 5 * (2 ^ 27 * 2 ^ 12) < 2 ^ 96 ∧
    (nOutTop4 6 + 1) * KStage 4 6 * (2 ^ 29 * 2 ^ 28) < 2 ^ 96 ∧
    (nOutTop4 7 + 1) * KStage 4 7 * (2 ^ 31 * 2 ^ 32) < 2 ^ 96 ∧
    (nOutTop4 8 * KStage 4 8 + 1) * (2 ^ 33 * 2 ^ 33) < 2 ^ 96 ∧
    nOutTop4 8 = 1 ∧
    0 < limTop4 8 ∧
    limTop4 8 ≤ nOutTop4 8 * KStage 4 8 ∧
    nOutTop4 3 ≤ nOutTop4 2 ∧
    nOutTop4 4 ≤ nOutTop4 2 ∧
    nOutTop4 5 ≤ nOutTop4 4 ∧
    nOutTop4 5 ≤ c1NumChunks 4 ∧
    nOutTop4 6 ≤ nOutTop4 4 ∧
    nOutTop4 6 ≤ nOutTop4 2 ∧
    nOutTop4 7 ≤ nOutTop4 4 ∧
    nOutTop4 7 ≤ nOutTop4 3 ∧
    nOutTop4 8 ≤ nOutTop4 4 ∧
    limTop4Raw 2 ≤ (nOutTop4 2 + 1) * KStage 4 2 ∧
    limTop4Raw 3 ≤ (nOutTop4 3 + 1) * KStage 4 3 ∧
    limTop4Raw 4 ≤ (nOutTop4 4 + 1) * KStage 4 4 ∧
    limTop4Raw 5 ≤ (nOutTop4 5 + 1) * KStage 4 5 ∧
    limTop4Raw 6 ≤ (nOutTop4 6 + 1) * KStage 4 6 ∧
    limTop4Raw 7 ≤ (nOutTop4 7 + 1) * KStage 4 7 ∧
    (∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
      0 < limS k p ∧ (limS k p - 1) / 2 ^ (4 - k) < if p = 1 then c1NumChunks 4 * Kchunk 4 else limTop4 p) ∧
    (∀ k ≤ 4, ∀ p ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ),
      0 < rawGuardLim k p ∧ (rawGuardLim k p - 1) / 2 ^ (4 - k) < limTop4Raw p) ∧
    (∀ k ≤ 4, nOutStage k 8 = 1) := by
  decide

theorem logBin_top4 {k : ℕ} (hk : k ≤ 4) (n : ℕ) :
    logBin (4194304 / 2 ^ 4) n = logBin (4194304 / 2 ^ k) n / 2 ^ (4 - k) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [logBin_div (by decide) (by decide), logBin_div (by decide) (by decide), Nat.div_div_eq_div_mul]; rfl
  · rw [logBin_div (by decide) (by decide), logBin_div (by decide) (by decide), Nat.div_div_eq_div_mul]; rfl
  · rw [logBin_div (by decide) (by decide), logBin_div (by decide) (by decide), Nat.div_div_eq_div_mul]; rfl
  · rw [logBin_div (by decide) (by decide), logBin_div (by decide) (by decide), Nat.div_div_eq_div_mul]; rfl
  · simp [Nat.sub_self, pow_zero, Nat.div_one]

theorem jBase_eq_top4 {k : ℕ} (hk : k ≤ 4) :
    jBase k = 2 ^ (4 - k) * jBase 4 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem div_mul_jBase_top4 {k s : ℕ} (hk : k ≤ 4) (hs : s ∣ 256) (q : ℕ) :
    (q * jBase k) / s = 2 ^ (4 - k) * ((q * jBase 4) / s) := by
  have hj4 : 256 ∣ jBase 4 := by decide
  have hs4 : s ∣ q * jBase 4 := dvd_mul_of_dvd_right (hs.trans hj4) q
  rw [jBase_eq_top4 hk, mul_left_comm, Nat.mul_div_assoc _ hs4]

theorem tuple_proj_sum {k p : ℕ} (hk : k ≤ 4) (hp : 1 ≤ p)
    (P Q : Tuple capB p → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ t, P t → Q t)
    (hSupp4 : ∀ a : Atom capB, jBase 4 ≤ logBin (4194304 / 2 ^ 4) (value a))
    (m : ℕ) :
    (∑ t : Tuple capB p, if index (logBin (4194304 / 2 ^ k)) t = p * jBase k + m ∧ P t then 1 else 0) ≤
      ∑ r ∈ range p, if r ≤ m / 2 ^ (4 - k) then
        (∑ t : Tuple capB p, if index (logBin (4194304 / 2 ^ 4)) t = p * jBase 4 + (m / 2 ^ (4 - k) - r) ∧ Q t then 1 else 0)
      else 0 := by
  let D := 2 ^ (4 - k)
  let bk := logBin (4194304 / 2 ^ k)
  let b4 := logBin (4194304 / 2 ^ 4)
  have hD : 0 < D := Nat.two_pow_pos _
  have hswap : (∑ r ∈ range p, if r ≤ m / D then
        ∑ t : Tuple capB p, if index b4 t = p * jBase 4 + (m / D - r) ∧ Q t then 1 else 0 else 0) =
      ∑ t : Tuple capB p, ∑ r ∈ range p,
        if r ≤ m / D ∧ index b4 t = p * jBase 4 + (m / D - r) ∧ Q t then 1 else 0 := by
    trans (∑ r ∈ range p, ∑ t : Tuple capB p,
        if r ≤ m / D ∧ index b4 t = p * jBase 4 + (m / D - r) ∧ Q t then 1 else 0)
    · refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hr
      · refine Finset.sum_congr rfl fun t _ => ?_; simp [hr]
      · simp [hr]
    · exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases ht : index bk t = p * jBase k + m ∧ P t
  · rw [if_pos ht]
    have hidx_lo : D * index b4 t ≤ index bk t := by
      unfold index; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hdv : b4 (value (t j)) = bk (value (t j)) / D := logBin_top4 hk _
      rw [hdv]; exact Nat.mul_div_le _ _
    have hidx_hi : index bk t ≤ D * index b4 t + p * (D - 1) := by
      unfold index
      calc ∑ j : Fin p, bk (value (t j))
          ≤ ∑ j : Fin p, (D * b4 (value (t j)) + (D - 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hdv : b4 (value (t j)) = bk (value (t j)) / D := logBin_top4 hk _
            have hm := Nat.mod_lt (bk (value (t j))) hD
            have hd := Nat.div_add_mod (bk (value (t j))) D
            rw [← hdv] at hd; omega
        _ = (∑ j : Fin p, D * b4 (value (t j))) + ∑ _j : Fin p, (D - 1) := Finset.sum_add_distrib
        _ = D * (∑ j : Fin p, b4 (value (t j))) + p * (D - 1) := by simp [Finset.mul_sum]
    have hlo4 : p * jBase 4 ≤ index b4 t := by
      unfold index
      calc p * jBase 4 = ∑ _j : Fin p, jBase 4 := by simp
        _ ≤ ∑ j : Fin p, b4 (value (t j)) := Finset.sum_le_sum fun j _ => hSupp4 (t j)
    let q := index b4 t - p * jBase 4
    have hq_eq : index b4 t = p * jBase 4 + q := (Nat.add_sub_of_le hlo4).symm
    have hDjb : p * jBase k = D * (p * jBase 4) := by rw [jBase_eq_top4 hk]; ring
    have hqm1 : D * q ≤ m := by
      have : D * (p * jBase 4 + q) ≤ D * (p * jBase 4) + m := by
        rw [← hq_eq, ← hDjb, ← ht.1]; exact hidx_lo
      rw [Nat.mul_add] at this; omega
    have hqm2 : m ≤ D * q + p * (D - 1) := by
      have : D * (p * jBase 4) + m ≤ D * (p * jBase 4 + q) + p * (D - 1) := by
        rw [← hDjb, ← ht.1, ← hq_eq]; exact hidx_hi
      rw [Nat.mul_add] at this; omega
    have hq_le_div : q ≤ m / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact hqm1)
    have hdiv_lt : m / D < q + p := (Nat.div_lt_iff_lt_mul hD).mpr (by
      have hmul_lt : p * (D - 1) < p * D := Nat.mul_lt_mul_of_pos_left (by omega) hp
      calc m ≤ D * q + p * (D - 1) := hqm2
        _ < D * q + p * D := by omega
        _ = (q + p) * D := by ring)
    let r := m / D - q
    have hr_lt : r < p := by omega
    have hr_le : r ≤ m / D := Nat.sub_le _ _
    have hidx_r : index b4 t = p * jBase 4 + (m / D - r) := by rw [hq_eq]; congr 1; omega
    have hterm : (if r ≤ m / D ∧ index b4 t = p * jBase 4 + (m / D - r) ∧ Q t then 1 else 0) = 1 :=
      if_pos ⟨hr_le, hidx_r, hPQ t ht.2⟩
    have hsum_ge := Finset.single_le_sum
      (f := fun r' => if r' ≤ m / D ∧ index b4 t = p * jBase 4 + (m / D - r') ∧ Q t then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr_lt)
    exact hterm.symm.trans_le hsum_ge
  · rw [if_neg ht]; exact Nat.zero_le _

theorem pair_shift_lt3 : ∀ k ≤ 4, ∀ p ∈ ({5, 6, 7, 8} : Finset ℕ),
    let D := 2 ^ (4 - k)
    let s := stageStride p
    let r := p - 4
    (D * (s - 1) + 4 * (D - 1)) / s + (D * (s - 1) + r * (D - 1)) / s < 3 * D := by
  decide


end Ap2PowScalarChain
end
