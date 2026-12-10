import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistBank
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Dilate
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1B
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4A
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4B

noncomputable section
namespace Ap2PowScalar4
open Finset Ap2PowWords Ap2PowDilate Ap2PowMomentLaw Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowSignedOps Ap2PowScalar4A Ap2PowScalar4B

private theorem packed_eq_zero_of_packed_zero {w0 w1 n : ℕ} {f : ℕ → ℕ}
    (h : packed w0 n f = 0) : packed w1 n f = 0 := by
  simp only [packed, word] at h ⊢
  rw [Finset.sum_eq_zero_iff] at h ⊢
  intro i hi
  have h0 := Nat.mul_eq_zero.mp (h i hi)
  have hpow : (2 ^ w0) ^ i ≠ 0 := (pow_pos (Nat.two_pow_pos w0) i).ne'
  rcases h0 with hfi | hzero
  · simp [hfi]
  · exact absurd hzero hpow

private theorem compactTreeZ_eq (steps : List (ℕ × ℕ)) (dL w h : ℕ)
    (hw : 0 < w) (hh : h ≤ w)
    (hsteps : steps = buildCompSteps w h (buildReps dL (w <<< dL) 1 [])) :
    ∀ (k : ℕ) (f : ℕ → ℕ), Fits h (2 ^ (k + dL)) f →
      compactTreeZ steps (w <<< dL) (h <<< dL) k (packed w (2 ^ (k + dL)) f) = packed h (2 ^ (k + dL)) f := by
  intro k
  induction k with
  | zero =>
    intro f fit
    simp only [Nat.zero_add] at fit ⊢
    by_cases hx : packed w (2 ^ dL) f = 0
    · simp only [compactTreeZ, hx, beq_self_eq_true, ↓reduceIte]
      exact (packed_eq_zero_of_packed_zero hx).symm
    · simp only [compactTreeZ, beq_iff_eq, hx, ↓reduceIte, hsteps, applyCompSteps_buildCompSteps]
      exact compactV2Direct_eq dL w h hw hh f fit
  | succ k ih =>
    intro f fit
    by_cases hx : packed w (2 ^ (k + 1 + dL)) f = 0
    · simp only [compactTreeZ, hx, beq_self_eq_true, ↓reduceIte]
      exact (packed_eq_zero_of_packed_zero hx).symm
    · have hpow : 2 ^ (k + 1 + dL) = 2 ^ (k + dL) + 2 ^ (k + dL) := by
        rw [show k + 1 + dL = (k + dL) + 1 by omega, pow_succ]; ring
      have f1 : Fits h (2 ^ (k + dL)) f := fun i hi => fit i (hpow ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
      have f2 : Fits h (2 ^ (k + dL)) (fun j => f (2 ^ (k + dL) + j)) := fun j hj =>
        fit (2 ^ (k + dL) + j) (hpow ▸ Nat.add_lt_add_left hj _)
      have hw_le : 2 ^ h ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hh
      have f1_w : Fits w (2 ^ (k + dL)) f := fun i hi => lt_of_lt_of_le (f1 i hi) hw_le
      have hsp1 := Ap2PowWords.split (2 ^ w) (2 ^ (k + dL)) (2 ^ (k + dL)) f
      have hlow : word (2 ^ w) (2 ^ (k + dL)) f < 2 ^ (w * 2 ^ (k + dL)) := packed_lt w (2 ^ (k + dL)) f f1_w
      have hinHalf : (w <<< dL) <<< k = w * 2 ^ (k + dL) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add]; ring
      have houtHalf : (h <<< dL) <<< k = h * 2 ^ (k + dL) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add]; ring
      have hhi : (packed w (2 ^ (k + 1 + dL)) f) >>> ((w <<< dL) <<< k) =
          packed w (2 ^ (k + dL)) (fun j => f (2 ^ (k + dL) + j)) := by
        rw [hinHalf, Nat.shiftRight_eq_div_pow, hpow]
        change word (2 ^ w) (2 ^ (k + dL) + 2 ^ (k + dL)) f / 2 ^ (w * 2 ^ (k + dL)) = _
        rw [hsp1, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
          Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlow), Nat.zero_add]
      have hlo : packed w (2 ^ (k + 1 + dL)) f -
          ((packed w (2 ^ (k + 1 + dL)) f >>> ((w <<< dL) <<< k)) <<< ((w <<< dL) <<< k)) =
          packed w (2 ^ (k + dL)) f := by
        rw [hhi, hinHalf, Nat.shiftLeft_eq, hpow]
        change word (2 ^ w) (2 ^ (k + dL) + 2 ^ (k + dL)) f - _ * 2 ^ (w * 2 ^ (k + dL)) = _
        rw [hsp1, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ 2 ^ (k + dL)), Nat.add_sub_cancel]
      unfold compactTreeZ
      simp only [beq_iff_eq, hx, ↓reduceIte]
      rw [hlo, hhi, ih f f1, ih _ f2, houtHalf, Nat.shiftLeft_eq, hpow]
      change packed h (2 ^ (k + dL)) f + packed h (2 ^ (k + dL)) _ * (2 ^ (h * 2 ^ (k + dL))) =
        packed h (2 ^ (k + dL) + 2 ^ (k + dL)) f
      rw [pow_mul, Nat.mul_comm _ ((2 ^ h) ^ 2 ^ (k + dL))]
      exact (Ap2PowWords.split (2 ^ h) (2 ^ (k + dL)) (2 ^ (k + dL)) f).symm

private theorem coarsenPow2N_fast_eq {r d dL M b : ℕ} {steps : List (ℕ × ℕ)}
    (_hr : 1 ≤ r) (hdL : dL ≤ d) (hM : M ≤ 2 ^ d) (hM28 : 2 ^ (r - 1) * M < 2 ^ 28)
    (h2rM28 : 2 ^ r * M < 2 ^ 28) (hb : b ≤ 96) (hSB : 2 ^ r * 2 ^ b < 2 ^ 96)
    (hsteps : steps = buildCompSteps (2 ^ r * 96) 96 (buildReps dL ((2 ^ r * 96) <<< dL) 1 []))
    {x : ℕ} (hx_hi : (x >>> (96 * (2 ^ r * M)) == 0) = true)
    (hx_ok : checkHighZeroFast 96 b (2 ^ r * M) x = true) :
    compactTreeZ steps ((2 ^ r * 96) <<< dL) (96 <<< dL) (d - dL) (foldSumN r 96 (2 ^ r * M) x) =
      coarsenPow2N r 96 d M x := by
  have hx_div0 : x / 2 ^ (96 * (2 ^ r * M)) = 0 := by
    simpa [Nat.shiftRight_eq_div_pow] using hx_hi
  have hx_lt : x < (2 ^ 96) ^ (2 ^ r * M) := by
    rw [← pow_mul]
    exact (Nat.div_eq_zero_iff.mp hx_div0).resolve_left (Nat.two_pow_pos _).ne'
  let f : ℕ → ℕ := fun j => lane 96 j x
  have hfit : Fits 96 (2 ^ r * M) f := fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  have hx_eq : x = packed 96 (2 ^ r * M) f := extWord (by decide) hx_lt hfit fun _ _ => rfl
  have hf_lt : ∀ j < 2 ^ r * M, f j < 2 ^ b :=
    of_checkHighZeroFast hb (by decide) h2rM28 hfit (hx_eq ▸ hx_ok)
  have hfold : foldSumN r 96 (2 ^ r * M) x =
      packed (2 ^ r * 96) M (fun i => ∑ t ∈ range (2 ^ r), f (2 ^ r * i + t)) := by
    conv_lhs => rw [hx_eq]
    exact foldSumN_eq (by decide) hM28 f hfit
  let g : ℕ → ℕ := fun i => ∑ t ∈ range (2 ^ r), f (2 ^ r * i + t)
  have hg : Fits 96 M g := fun i hi => by
    have hsum : g i ≤ 2 ^ r * 2 ^ b := by
      calc ∑ t ∈ range (2 ^ r), f (2 ^ r * i + t)
          ≤ ∑ _t ∈ range (2 ^ r), 2 ^ b := Finset.sum_le_sum fun t ht =>
              (hf_lt _ (by have := mem_range.mp ht; nlinarith)).le
        _ = 2 ^ r * 2 ^ b := by simp
    exact hsum.trans_lt hSB
  have hpad_w : packed (2 ^ r * 96) M g = packed (2 ^ r * 96) (2 ^ d) (fun i => if i < M then g i else 0) :=
    (padded (2 ^ r * 96) M (2 ^ d) g hM).symm
  have hpad_h : packed 96 M g = packed 96 (2 ^ d) (fun i => if i < M then g i else 0) :=
    (padded 96 M (2 ^ d) g hM).symm
  have hdk : d - dL + dL = d := by omega
  have hw_pos : 0 < 2 ^ r * 96 := Nat.mul_pos (Nat.two_pow_pos r) (by decide)
  have hh_le : 96 ≤ 2 ^ r * 96 := Nat.le_mul_of_pos_left 96 (Nat.two_pow_pos r)
  have htr := compactTreeZ_eq steps dL (2 ^ r * 96) 96 hw_pos hh_le hsteps (d - dL)
    (fun i => if i < M then g i else 0) (hdk.symm ▸ fits_pad hg)
  rw [hdk] at htr
  rw [hfold, hpad_w, htr, ← hpad_h]
  unfold coarsenPow2N
  dsimp only
  rw [Nat.one_shiftLeft, hfold]
  exact (compactV2_n hw_pos hh_le hM g hg).symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def cs_384_96_10 : {s : List (ℕ × ℕ) // s = buildCompSteps 384 96 (buildReps 10 (384 <<< 10) 1 [])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def cs_1536_96_8 : {s : List (ℕ × ℕ) // s = buildCompSteps 1536 96 (buildReps 8 (1536 <<< 8) 1 [])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def cs_6144_96_6 : {s : List (ℕ × ℕ) // s = buildCompSteps 6144 96 (buildReps 6 (6144 <<< 6) 1 [])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def sc1_4_fast :
    {xs : List ℕ // xs = sc1.1.map fun x => compactTreeZ cs_384_96_10.1 (384 <<< 10) (96 <<< 10) 11 (foldSumN 2 96 (Kchunk 4) x)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem sc1_4_fast_emp : sc1_4_fast.1.isEmpty = false := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def sc2_16_fast :
    {xs : List ℕ //
      xs = cond sc1_4_fast.1.isEmpty []
        (((truncChunksN 96 (Kchunk 4) (limTop4 2) sc2Raw.1).take 1).map fun x =>
          compactTreeZ cs_1536_96_8.1 (1536 <<< 8) (96 <<< 8) 11 (foldSumN 4 96 (Kchunk 4) x))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem sc2_16_fast_emp : sc2_16_fast.1.isEmpty = false := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def sc3_64_fast :
    {xs : List ℕ //
      xs = cond sc2_16_fast.1.isEmpty []
        ((truncChunksN 96 (Kchunk 4) (limTop4 3) sc3Raw.1).map fun x =>
          compactTreeZ cs_6144_96_6.1 (6144 <<< 6) (96 <<< 6) 11 (foldSumN 6 96 (Kchunk 4) x))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem sc3_64_fast_emp : sc3_64_fast.1.isEmpty = false := by decide

private theorem sc1_hi : sc1.1.all (fun x => x >>> (96 * Kchunk 4) == 0) = true := by decide
private theorem sc2_hi : ((truncChunksN 96 (Kchunk 4) (limTop4 2) sc2Raw.1).take 1).all (fun x => x >>> (96 * Kchunk 4) == 0) = true := by decide
private theorem sc3_hi : (truncChunksN 96 (Kchunk 4) (limTop4 3) sc3Raw.1).all (fun x => x >>> (96 * Kchunk 4) == 0) = true := by decide

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

private theorem sc1_4_fast_eq :
    sc1_4_fast.1 = coarsenListN 4 (d1Chunk 4) (Kchunk 4) sc1.1 := by
  unfold coarsenListN coarsen4N
  rw [sc1_4_fast.2]
  refine List.map_congr_left fun x hx => ?_
  have hx_hi := List.all_eq_true.mp sc1_hi x hx
  have hx_ok := List.all_eq_true.mp sc1_ok x hx
  have hK : 2 ^ 2 * (Kchunk 4 / 4) = Kchunk 4 := by decide
  have hsteps : cs_384_96_10.1 = buildCompSteps (2 ^ 2 * 96) 96 (buildReps 10 ((2 ^ 2 * 96) <<< 10) 1 []) := cs_384_96_10.2
  have hres := coarsenPow2N_fast_eq (r := 2) (d := d1Chunk 4 - 2) (dL := 10) (M := Kchunk 4 / 4) (b := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsteps (by rwa [hK]) (by rwa [hK])
  rw [show (2 ^ 2 * 96 : ℕ) = 384 by decide, show (d1Chunk 4 - 2) - 10 = 11 by decide, hK] at hres
  exact hres

private theorem sc2_16_fast_eq :
    sc2_16_fast.1 = coarsenListN 16 (d1Chunk 4) (Kchunk 4) ((truncChunksN 96 (Kchunk 4) (limTop4 2) sc2Raw.1).take 1) := by
  unfold coarsenListN coarsen16N
  rw [sc2_16_fast.2, sc1_4_fast_emp, cond_false_eq]
  refine List.map_congr_left fun x hx => ?_
  have hx_hi := List.all_eq_true.mp sc2_hi x hx
  have hx_ok := List.all_eq_true.mp sc2_ok x (List.mem_of_mem_take hx)
  have hK : 2 ^ 4 * (Kchunk 4 / 16) = Kchunk 4 := by decide
  have hsteps : cs_1536_96_8.1 = buildCompSteps (2 ^ 4 * 96) 96 (buildReps 8 ((2 ^ 4 * 96) <<< 8) 1 []) := cs_1536_96_8.2
  have hres := coarsenPow2N_fast_eq (r := 4) (d := d1Chunk 4 - 4) (dL := 8) (M := Kchunk 4 / 16) (b := 24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsteps (by rwa [hK]) (by rwa [hK])
  rw [show (2 ^ 4 * 96 : ℕ) = 1536 by decide, show (d1Chunk 4 - 4) - 8 = 11 by decide, hK] at hres
  exact hres

private theorem sc3_64_fast_eq :
    sc3_64_fast.1 = coarsenListN 64 (d1Chunk 4) (Kchunk 4) (truncChunksN 96 (Kchunk 4) (limTop4 3) sc3Raw.1) := by
  unfold coarsenListN coarsen64N
  rw [sc3_64_fast.2, sc2_16_fast_emp, cond_false_eq]
  refine List.map_congr_left fun x hx => ?_
  have hx_hi := List.all_eq_true.mp sc3_hi x hx
  have hx_ok := List.all_eq_true.mp sc3_ok x hx
  have hK : 2 ^ 6 * (Kchunk 4 / 64) = Kchunk 4 := by decide
  have hsteps : cs_6144_96_6.1 = buildCompSteps (2 ^ 6 * 96) 96 (buildReps 6 ((2 ^ 6 * 96) <<< 6) 1 []) := cs_6144_96_6.2
  have hres := coarsenPow2N_fast_eq (r := 6) (d := d1Chunk 4 - 6) (dL := 6) (M := Kchunk 4 / 64) (b := 26)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsteps (by rwa [hK]) (by rwa [hK])
  rw [show (2 ^ 6 * 96 : ℕ) = 6144 by decide, show (d1Chunk 4 - 6) - 6 = 11 by decide, hK] at hres
  exact hres

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def sc5Raw :
    {xs : List ℕ //
      xs = cond sc3_64_fast.1.isEmpty []
        (chunkMulN 96 (Kchunk 4 / 4) (nOutTop4 5 + 1)
          (truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) sc4_4.1)
          (truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) sc1_4_fast.1))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem sc5Raw_eq :
    sc5Raw.1 = chunkMulN 96 (Kchunk 4 / 4) (nOutTop4 5 + 1)
      (truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) sc4_4.1)
      (truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) sc1_4_fast.1) := by
  rw [sc5Raw.2, sc3_64_fast_emp]; rfl

private theorem sc5Raw_ok :
    (truncChunksN 96 (Kchunk 4 / 4) (limTop4Raw 5) sc5Raw.1).all (checkHighZeroFast 96 37 (Kchunk 4 / 4)) = true := by decide
private theorem sc5_ok :
    (truncChunksN 96 (Kchunk 4 / 4) (limTop4 5) sc5Raw.1).all (checkHighZeroFast 96 26 (Kchunk 4 / 4)) = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def sc4_16 :
    {xs : List ℕ //
      xs = if sc5Raw.1.length = 0 then []
           else sc4_4.1.map (coarsen4N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem sc5Raw_len_ne : sc5Raw.1.length ≠ 0 := by
  rw [sc5Raw_eq, chunkMulN_len]; decide

private theorem sc4_16_eq :
    sc4_16.1 = sc4_4.1.map (coarsen4N 96 (d1Chunk 4 - 4) (Kchunk 4 / 16)) := by
  rw [sc4_16.2, if_neg sc5Raw_len_ne]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def sc6Raw :
    {xs : List ℕ //
      xs = chunkMulN 96 (Kchunk 4 / 16) (nOutTop4 6 + 1)
        (truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) sc4_16.1)
        (truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) sc2_16_fast.1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem sc6Raw_ok :
    sc6Raw.1.all (checkHighZeroFast 96 37 (Kchunk 4 / 16)) = true := by decide
private theorem sc6_ok :
    (truncChunksN 96 (Kchunk 4 / 16) (limTop4 6) sc6Raw.1).all (checkHighZeroFast 96 25 (Kchunk 4 / 16)) = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def sc4_64 :
    {xs : List ℕ //
      xs = if sc6Raw.1.length = 0 then []
           else sc4_16.1.map (coarsen4N 96 (d1Chunk 4 - 6) (Kchunk 4 / 64))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem sc6Raw_len_ne : sc6Raw.1.length ≠ 0 := by
  rw [sc6Raw.2, chunkMulN_len]; decide

private theorem sc4_64_eq :
    sc4_64.1 = sc4_16.1.map (coarsen4N 96 (d1Chunk 4 - 6) (Kchunk 4 / 64)) := by
  rw [sc4_64.2, if_neg sc6Raw_len_ne]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def sc7Raw :
    {xs : List ℕ //
      xs = chunkMulN 96 (Kchunk 4 / 64) (nOutTop4 7 + 1)
        (truncChunksN 96 (Kchunk 4 / 64) (limTop4 7) sc4_64.1)
        (truncChunksN 96 (Kchunk 4 / 64) (limTop4 7) sc3_64_fast.1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem sc7Raw_ok :
    sc7Raw.1.all (checkHighZeroFast 96 30 (Kchunk 4 / 64)) = true := by decide
private theorem sc7_ok :
    (truncChunksN 96 (Kchunk 4 / 64) (limTop4 7) sc7Raw.1).all (checkHighZeroFast 96 22 (Kchunk 4 / 64)) = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def sc8 :
    {x : ℕ //
      let s4_256 := sc4_64.1.map (coarsen4N 96 (d1Chunk 4 - 8) (Kchunk 4 / 256))
      let s8List := truncChunksN 96 (Kchunk 4 / 256) (limTop4 8)
        (chunkSqN 96 (Kchunk 4 / 256) (nOutTop4 8)
          (truncChunksN 96 (Kchunk 4 / 256) (limTop4 8) s4_256))
      x = if sc7Raw.1.length = 0 then 0
          else if nOutTop4 8 = 1 then s8List.getD 0 0
          else s8List.getD 0 0 + (s8List.getD 1 0 <<< (96 * (Kchunk 4 / 256)))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem sc7Raw_len_ne : sc7Raw.1.length ≠ 0 := by
  rw [sc7Raw.2, chunkMulN_len]; decide

private theorem sc8_eq :
    let s4_256 := sc4_64.1.map (coarsen4N 96 (d1Chunk 4 - 8) (Kchunk 4 / 256))
    let s8List := truncChunksN 96 (Kchunk 4 / 256) (limTop4 8)
      (chunkSqN 96 (Kchunk 4 / 256) (nOutTop4 8)
        (truncChunksN 96 (Kchunk 4 / 256) (limTop4 8) s4_256))
    sc8.1 = if nOutTop4 8 = 1 then s8List.getD 0 0
            else s8List.getD 0 0 + (s8List.getD 1 0 <<< (96 * (Kchunk 4 / 256))) := by
  have h := sc8.2
  dsimp only at h
  rw [h, if_neg sc7Raw_len_ne]

private theorem sc8_ok :
    checkHighZeroFast 96 15 (nOutTop4 8 * (Kchunk 4 / 256)) sc8.1 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def sc8_trunc :
    {x : ℕ // x = truncChunkN 96 (Kchunk 4 / 256) (limStage 4 8) 0 sc8.1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

def s8_0_4 : ℕ := sc8_trunc.1

private def top4FromAll (s1 s2Raw s3Raw s4Raw s5Raw s6Raw s7Raw : List ℕ) (s8_0 : ℕ) : ScalarOut :=
  let K1 := Kchunk 4
  ⟨s1, s2Raw, s3Raw, s4Raw, s5Raw, s6Raw, s7Raw, s8_0,
   truncChunksN 96 K1 (limTop4 2) s2Raw,
   truncChunksN 96 K1 (limTop4 3) s3Raw,
   truncChunksN 96 K1 (limTop4 4) s4Raw,
   truncChunksN 96 (K1 / 4) (limTop4 5) s5Raw,
   truncChunksN 96 (K1 / 16) (limTop4 6) s6Raw,
   truncChunksN 96 (K1 / 64) (limTop4 7) s7Raw⟩

private theorem runScalarChainTop4_eq_fromAll (c1 : List (List ℕ)) :
    let K1 := Kchunk 4
    let d1 := d1Chunk 4
    let s1 := s1Chunks 4 c1
    let s2Raw := chunkSqN 96 K1 (nOutTop4 2 + 1) s1
    let s2 := truncChunksN 96 K1 (limTop4 2) s2Raw
    let s3Raw := chunkMulN 96 K1 (nOutTop4 3 + 1) (truncChunksN 96 K1 (limTop4 3) s2) s1
    let s3 := truncChunksN 96 K1 (limTop4 3) s3Raw
    let s4Raw := chunkSqN 96 K1 (nOutTop4 4 + 1) (truncChunksN 96 K1 (limTop4 4) s2)
    let s4 := truncChunksN 96 K1 (limTop4 4) s4Raw
    let s4_4 := s4.map (coarsen4N 96 (d1 - 2) (K1 / 4))
    let s4_16 := s4_4.map (coarsen4N 96 (d1 - 4) (K1 / 16))
    let s4_64 := s4_16.map (coarsen4N 96 (d1 - 6) (K1 / 64))
    let s4_256 := s4_64.map (coarsen4N 96 (d1 - 8) (K1 / 256))
    let s5Raw := chunkMulN 96 (K1 / 4) (nOutTop4 5 + 1)
      (truncChunksN 96 (K1 / 4) (limTop4 5) s4_4)
      (truncChunksN 96 (K1 / 4) (limTop4 5) (coarsenListN 4 d1 K1 s1))
    let s6Raw := chunkMulN 96 (K1 / 16) (nOutTop4 6 + 1)
      (truncChunksN 96 (K1 / 16) (limTop4 6) s4_16)
      (truncChunksN 96 (K1 / 16) (limTop4 6) (coarsenListN 16 d1 K1 (s2.take 1)))
    let s7Raw := chunkMulN 96 (K1 / 64) (nOutTop4 7 + 1)
      (truncChunksN 96 (K1 / 64) (limTop4 7) s4_64)
      (truncChunksN 96 (K1 / 64) (limTop4 7) (coarsenListN 64 d1 K1 s3))
    let s8List := truncChunksN 96 (K1 / 256) (limTop4 8)
      (chunkSqN 96 (K1 / 256) (nOutTop4 8)
        (truncChunksN 96 (K1 / 256) (limTop4 8) s4_256))
    let s8_0 := if nOutTop4 8 = 1 then s8List.getD 0 0
                else s8List.getD 0 0 + (s8List.getD 1 0 <<< (96 * (K1 / 256)))
    runScalarChainTop4 c1 = top4FromAll s1 s2Raw s3Raw s4Raw s5Raw s6Raw s7Raw s8_0 := rfl

private theorem so_eq :
    runScalarChainTop4 c1_4.1 = top4FromAll sc1.1 sc2Raw.1 sc3Raw.1 sc4Raw.1 sc5Raw.1 sc6Raw.1 sc7Raw.1 sc8.1 := by
  have h := runScalarChainTop4_eq_fromAll c1_4.1
  dsimp only at h
  rw [← sc1.2, ← sc2Raw.2, ← sc3Raw.2, ← sc4Raw.2, ← sc4_4.2,
      ← sc1_4_fast_eq, ← sc5Raw_eq, ← sc4_16_eq, ← sc2_16_fast_eq,
      ← sc6Raw.2, ← sc4_64_eq, ← sc3_64_fast_eq, ← sc7Raw.2, ← sc8_eq] at h
  exact h

private theorem checkScalarTop4_ok :
    checkScalarTop4 (runScalarChainTop4 c1_4.1) = true := by
  rw [so_eq]
  unfold checkScalarTop4 top4FromAll
  dsimp only
  rw [sc1_ok, sc2_ok, sc2Raw_ok, sc3_ok, sc3Raw_ok, sc4_ok, sc4Raw_ok,
      sc5_ok, sc5Raw_ok, sc6_ok, sc6Raw_ok, sc7_ok, sc7Raw_ok, sc8_ok]
  rfl

theorem scalar_bounds_all : ∀ k ≤ 4, ScalarBounds k := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  exact scalarBounds_of_top4 atom_logBin_supp hrow hfit hget checkScalarTop4_ok

theorem s8_0_4_eq :
    s8_0_4 = packed 96 (nOutStage 4 8 * KStage 4 8) (fun i => truncFn (limStage 4 8) (stageFn 4 8) i) := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  have ht := (checkScalarTop4_sound (atom_logBin_supp 4 (by decide)) hrow hfit hget checkScalarTop4_ok).2.2
  have h2 : s8_0_4 = (truncScalarTop4To4 (runScalarChainTop4 c1_4.1)).s8_0 := by
    rw [so_eq]
    unfold truncScalarTop4To4 top4FromAll s8_0_4
    exact sc8_trunc.2
  exact h2.trans ht

end Ap2PowScalar4
end
