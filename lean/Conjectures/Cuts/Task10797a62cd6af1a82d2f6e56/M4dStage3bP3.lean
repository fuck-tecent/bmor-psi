import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bP2

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv


def loopS3B27 (ctx : S3BCtx) (salt : ℕ) :
    List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | [], [], [], [], [], [], [] => true
  | t1 :: r1, t2 :: r2, t3 :: r3, t4 :: r4, t5 :: r5, t6 :: r6, t7 :: r7 =>
    checkOneRes27 ctx salt t1 t2 t3 t4 t5 t6 t7 &&
      Bmor10797aEngine.forceN (Nat.add salt 1) fun salt' =>
      loopS3B27 ctx salt' r1 r2 r3 r4 r5 r6 r7
  | _, _, _, _, _, _, _ => false


theorem loopS3B27_get (ctx : S3BCtx) :
    ∀ salt T1 T2 T3 T4 T5 T6 T7,
      loopS3B27 ctx salt T1 T2 T3 T4 T5 T6 T7 = true →
      T2.length = T1.length ∧ T3.length = T1.length ∧ T4.length = T1.length ∧
      T5.length = T1.length ∧ T6.length = T1.length ∧ T7.length = T1.length ∧
      ∀ i < T1.length,
        checkOneRes27 ctx (salt + i) (T1.getD i 0) (T2.getD i 0) (T3.getD i 0)
          (T4.getD i 0) (T5.getD i 0) (T6.getD i 0) (T7.getD i 0) = true
  | _, [], [], [], [], [], [], [], _ => by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => by simp at hi⟩
  | salt, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, h => by
    unfold loopS3B27 at h
    rw [Bmor10797aEngine.forceN_eq, Bool.and_eq_true] at h
    have hrec := loopS3B27_get ctx (Nat.add salt 1) _ _ _ _ _ _ _ h.2
    refine ⟨by simp [hrec.1], by simp [hrec.2.1], by simp [hrec.2.2.1], by simp [hrec.2.2.2.1],
      by simp [hrec.2.2.2.2.1], by simp [hrec.2.2.2.2.2.1], fun i hi => ?_⟩
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      have hs_eq : salt + (i + 1) = Nat.add salt 1 + i := by
        change salt + (i + 1) = (salt + 1) + i; omega
      rw [hs_eq]
      exact hrec.2.2.2.2.2.2 i (Nat.lt_of_succ_lt_succ (by simpa using hi))
  | _, [], _ :: _, _, _, _, _, _, h => by simp [loopS3B27] at h
  | _, _ :: _, [], _, _, _, _, _, h => by simp [loopS3B27] at h
  | _, _ :: _, _ :: _, [], _, _, _, _, h => by simp [loopS3B27] at h
  | _, _ :: _, _ :: _, _ :: _, [], _, _, _, h => by simp [loopS3B27] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [loopS3B27] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => by simp [loopS3B27] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], h => by simp [loopS3B27] at h


theorem contains_log_of_fastEdge {M j : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    {seed : ℕ → ℕ × ℕ} (hs : ∀ b, Covers M (tileSize * b) (seed b))
    (hp : tilePasses loWord hiWord seed (j / tileSize) = true)
    (hm1 : M + 1 ≤ fastEdge unit seed j) :
    Contains ⟨j, (j : ℤ) + 1⟩ ((M : ℝ) * Real.log (fastEdge unit seed j : ℝ)) := by
  have h1 := fastEdge_ge_exp hM hu hm hs hp
  have h2 := fastEdge_lt_exp_succ hM hu hs hm1
  have hpos : (0 : ℝ) < fastEdge unit seed j := by
    have : 0 < fastEdge unit seed j := by omega
    exact_mod_cast this
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · have hl := (Real.le_log_iff_exp_le hpos).mpr h1
    exact (div_le_iff₀ hMr).mp hl |>.trans_eq (by ring)
  · have hr := (Real.log_lt_iff_lt_exp hpos).mpr (by exact_mod_cast h2)
    have hlt := (lt_div_iff₀ hMr).mp hr
    rw [mul_comm] at hlt
    exact hlt.le


theorem contains_B0_of_fastEdge {M bb : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    {seed : ℕ → ℕ × ℕ} (hs : ∀ b, Covers M (tileSize * b) (seed b))
    (hp0 : tilePasses loWord hiWord seed (bb / tileSize) = true)
    (hp1 : tilePasses loWord hiWord seed ((bb + 1) / tileSize) = true)
    (hle : fastEdge unit seed bb ≤ B0) (hgt : B0 < fastEdge unit seed (bb + 1)) (hM_B0 : M ≤ B0) :
    Contains ⟨bb, (bb : ℤ) + 1⟩ ((M : ℝ) * Real.log (B0 : ℝ)) := by
  have h1 : Real.exp ((bb : ℝ) / M) ≤ B0 :=
    (fastEdge_ge_exp hM hu hm hs hp0).trans (by exact_mod_cast hle)
  have hlb : logBin M B0 ≤ bb := by
    by_contra hnot
    have hge : bb + 1 ≤ logBin M B0 := by omega
    have := (fastEdge_le_index hM hu hm hs hp1 B0_pos).mpr hge
    omega
  have hbl : Real.log (B0 : ℝ) < ((logBin M B0 : ℝ) + 1) / M := (bin_le_log M hM B0_pos).2
  have hB0r : (0 : ℝ) < B0 := by exact_mod_cast B0_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · have hl := (Real.le_log_iff_exp_le hB0r).mpr h1
    exact (div_le_iff₀ hMr).mp hl |>.trans_eq (by ring)
  · have hlt := (lt_div_iff₀ hMr).mp hbl
    have hle_bb : (logBin M B0 : ℝ) + 1 ≤ (bb : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hlb
    dsimp only
    push_cast
    rw [mul_comm]
    exact (hlt.trans_le hle_bb).le


def shl162 (x : ℕ) : ℕ := Nat.mul x (Nat.pow 2 162)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000 in
theorem between_of_s3_sound {M0v off bb lenB winBase mBlk kBits nCol81 len2 len3 len4 len5 len6 len7 len7s stride3 nSteps : ℕ}
    {wd D q phiQ dDen fWd c420phi c420FphiB W resv jMin jMax hiBound dMaxBatch b0 nMax : ℕ}
    (hM : 0 < M0v) (hM_lt : M0v < 100000) (hbM : M0v ≤ bb)
    {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off) (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_rng : b0 ≤ bb / 256 ∧ bb / 256 < b0 + nMax ∧ b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hbb_le : fastEdge unit (atIndex (atIndex unit 256)) bb ≤ B0)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hbb_eq : off + lenB = bb + 1) (hwb_ge : bb + 1 ≤ winBase) (hwb_lt : winBase < 2 ^ 22)
    (hmBlk_pos : 0 < mBlk) (hwinLen : 3 * mBlk < 2 ^ 19) (hmBlk_kB : mBlk ≤ 2 ^ kBits)
    (hnCol : nCol81 ≤ 520000) (hlenB_col : lenB ≤ 3 * nCol81)
    (hwd : 0 < wd) (hW : wheel ∣ W) (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (hw1 : 1 < W) (hq : 1 < q) (hdiv : q ∣ W ^ 6) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hdMax_lt : dMaxBatch < 9409)
    {E E0 : ℝ} (hden : ErrorBound q W ((phiWheel : ℝ) / wd) E) (ep : Bmor10797aCore.SharpLong.AtEndpoint q W ((phiWheel : ℝ) / wd) B0 E0)
    (hE : 0 ≤ E) (he : 0 ≤ E0) (hD : 4 * E + 3 * E0 ≤ 3 * D)
    (hM_wb : M0v ≤ winBase) (hS : 0 < stride3) (hS_le : 3 * stride3 ≤ jMin) (hjMin : jMin = winBase + 8)
    (hjMax : jMax = jMin + nSteps * (3 * stride3)) (hjMax_ub : jMax + 1 ≤ winBase + 3 * mBlk) (hjLt : jMin < jMax)
    (hj_tile : ∀ j, jMin ≤ j → j ≤ jMax → b0 ≤ j / 256 ∧ j / 256 < b0 + nMax)
    (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (genVals : List ℕ) (hh : 0 < h)
    (hchkU : checkUnitTable q dims h genVals = true)
    (ctx : S3BCtx)
    (hctx_off : ctx.off = off) (hctx_wb : ctx.winBase = winBase) (hctx_mBlk : ctx.mBlk = mBlk)
    (hpref2 : ctx.pref2 = winBase - 2 * off) (hpref3 : ctx.pref3 = winBase - 3 * off)
    (hpref4 : ctx.pref4 = winBase - 4 * off) (hpref5 : ctx.pref5 = winBase - 5 * off)
    (hpref6 : ctx.pref6 = winBase - 6 * off) (hsh7 : ctx.sh7 = 7 * off - winBase)
    (hwb2 : 2 * off + 2 ≤ winBase) (hwb3 : 3 * off + 3 ≤ winBase)
    (hwb4 : 4 * off + 4 ≤ winBase) (hwb5 : 5 * off + 5 ≤ winBase)
    (hwb6 : 6 * off + 6 ≤ winBase) (hwb7 : winBase ≤ 7 * off)
    (hl2 : ctx.pref2 + 3 * mBlk = len2) (hl3 : ctx.pref3 + 3 * mBlk = len3)
    (hl4 : ctx.pref4 + 3 * mBlk = len4) (hl5 : ctx.pref5 + 3 * mBlk = len5)
    (hl6 : ctx.pref6 + 3 * mBlk = len6) (hl7 : ctx.sh7 + len7 = 3 * mBlk) (hl7s : len7s + 7 = len7)
    (hp2_col : ctx.pref2 ≤ 3 * nCol81) (hp3_col : ctx.pref3 ≤ 3 * nCol81)
    (hp4_col : ctx.pref4 ≤ 3 * nCol81) (hp5_col : ctx.pref5 ≤ 3 * nCol81) (hp6_col : ctx.pref6 ≤ 3 * nCol81)
    (hoW1 : ctx.oW1 = fastOnes 81 (mBlk + 1)) (hoWhi1 : ctx.oWhi1 = ctx.oW1 <<< 80)
    (hmW1 : ctx.mW_w1 = ctx.oW1 * (2 ^ 27 - 1))
    (hb29_1 : ctx.b29_1 = ctx.oW1 * (1 <<< 29)) (hb32_1 : ctx.b32_1 = ctx.oW1 * (1 <<< 32))
    (hmWin : ctx.mWin = (1 <<< (27 * (3 * mBlk))) - 1) (hmT7s : ctx.mT7s = (1 <<< (27 * len7s)) - 1)
    (hmP2 : ctx.mPref2 = (1 <<< (27 * ctx.pref2)) - 1) (hmP3 : ctx.mPref3 = (1 <<< (27 * ctx.pref3)) - 1)
    (hmP4 : ctx.mPref4 = (1 <<< (27 * ctx.pref4)) - 1) (hmP5 : ctx.mPref5 = (1 <<< (27 * ctx.pref5)) - 1)
    (hmP6 : ctx.mPref6 = (1 <<< (27 * ctx.pref6)) - 1)
    (hmCol : ctx.mCol81 = fastOnes 81 nCol81 * (2 ^ 27 - 1))
    (hB81 : ctx.B81m1 = 2 ^ 81 - 1) (hB81Sq : ctx.B81m1Sq = ctx.B81m1 * ctx.B81m1)
    (hbms1 : ctx.bmsK1 = (mkBitSelMasksK 81 kBits mBlk).map fun p => (p.1, Nat.shiftLeft p.2 81))
    (hphi_ub : 2 * dims.prod * h ≤ 256)
    (esMod dLogList : List ℕ)
    (hesLen : esMod.length = nSteps + 3)
    (hesGet : ∀ i < nSteps + 3, esMod.getD i 0 = fastEdge unit (atIndex (atIndex unit 256)) (jMin - 3 * stride3 + i * (3 * stride3)))
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d)
    (fuel dCur : ℕ) (hnSteps_fuel : nSteps + 1 ≤ 2 ^ fuel)
    (rCur : RegNat) (hinv : rCur.Inv c420FphiB (bb - M0v)) (hcor : Reg.Correct M0v W dCur rCur.toReg)
    (hdCur : dCur ≤ dMaxBatch)
    (st : RefTreeStateStride)
    (hst_def : st = buildRefTreeStride stride3 M0v (bb - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel 0 (nSteps + 1) esMod dCur (dLogList.drop (dCur + 1)) rCur)
    (hst_ok : st.ok = true)
    (hctx_lo2 : ctx.refLo2Sh = Nat.shiftLeft (shl162 st.loW) 81)
    (hctx_hi2 : ctx.refHi2Sh = Nat.add (Nat.sub (Nat.shiftLeft 1 75) 1)
      (Nat.shiftLeft (Nat.sub (Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73)) (shl162 st.hiDiffW)) 81))
    (T1 T2 T3 T4 T5 T6 T7 : List ℕ)
    (hT1_len : T1.length = 2 * dims.prod * h)
    (hT1_eq : ∀ i < 2 * dims.prod * h, T1.getD i 0 = word (2 ^ 27) lenB (fun r => count q wheel B0 (logBin M0v) 1 (unitElem q dims h genVals i % q) (off + r)))
    (hT2_eq : ∀ i < 2 * dims.prod * h, T2.getD i 0 = word (2 ^ 27) len2 (fun r => count q wheel B0 (logBin M0v) 2 (unitElem q dims h genVals i % q) (2 * off + r)))
    (hT3_eq : ∀ i < 2 * dims.prod * h, T3.getD i 0 = word (2 ^ 27) len3 (fun r => count q wheel B0 (logBin M0v) 3 (unitElem q dims h genVals i % q) (3 * off + r)))
    (hT4_eq : ∀ i < 2 * dims.prod * h, T4.getD i 0 = word (2 ^ 27) len4 (fun r => count q wheel B0 (logBin M0v) 4 (unitElem q dims h genVals i % q) (4 * off + r)))
    (hT5_eq : ∀ i < 2 * dims.prod * h, T5.getD i 0 = word (2 ^ 27) len5 (fun r => count q wheel B0 (logBin M0v) 5 (unitElem q dims h genVals i % q) (5 * off + r)))
    (hT6_eq : ∀ i < 2 * dims.prod * h, T6.getD i 0 = word (2 ^ 27) len6 (fun r => count q wheel B0 (logBin M0v) 6 (unitElem q dims h genVals i % q) (6 * off + r)))
    (hT7_eq : ∀ i < 2 * dims.prod * h, T7.getD i 0 = word (2 ^ 27) len7 (fun r => count q wheel B0 (logBin M0v) 7 (unitElem q dims h genVals i % q) (7 * off + r)))
    (hT1_lt : ∀ i < 2 * dims.prod * h, ∀ r < lenB, count q wheel B0 (logBin M0v) 1 (unitElem q dims h genVals i % q) (off + r) < 2 ^ 20)
    (hT2_lt : ∀ i < 2 * dims.prod * h, ∀ r < len2, count q wheel B0 (logBin M0v) 2 (unitElem q dims h genVals i % q) (2 * off + r) < 2 ^ 20)
    (hT3_lt : ∀ i < 2 * dims.prod * h, ∀ r < len3, count q wheel B0 (logBin M0v) 3 (unitElem q dims h genVals i % q) (3 * off + r) < 2 ^ 21)
    (hT4_lt : ∀ i < 2 * dims.prod * h, ∀ r < len4, count q wheel B0 (logBin M0v) 4 (unitElem q dims h genVals i % q) (4 * off + r) < 2 ^ 20)
    (hT5_lt : ∀ i < 2 * dims.prod * h, ∀ r < len5, count q wheel B0 (logBin M0v) 5 (unitElem q dims h genVals i % q) (5 * off + r) < 2 ^ 20)
    (hT6_lt : ∀ i < 2 * dims.prod * h, ∀ r < len6, count q wheel B0 (logBin M0v) 6 (unitElem q dims h genVals i % q) (6 * off + r) < 2 ^ 20)
    (hT7_lt : ∀ i < 2 * dims.prod * h, ∀ r < len7, count q wheel B0 (logBin M0v) 7 (unitElem q dims h genVals i % q) (7 * off + r) < 2 ^ 20)
    (hloop : loopS3B27 ctx 1 T1 T2 T3 T4 T5 T6 T7 = true) :
    ∀ a < q, a.Coprime q → ∀ n : ℕ, 10000000000 < n → n < hiBound →
      |psi q a n - (n : ℝ) / q.totient| + (resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  have hmBlk_lt : mBlk < 2 ^ 18 := by omega
  have hS_mul : 0 < 3 * stride3 := by omega
  have hnSteps_pos : 0 < nSteps := by
    by_contra h0
    have h0' : nSteps = 0 := by omega
    rw [h0', Nat.zero_mul, Nat.add_zero] at hjMax
    omega
  have hmul3 : nSteps * (3 * stride3) = 3 * (nSteps * stride3) := by ring
  have hfit : 2 + nSteps * stride3 < mBlk := by omega
  have hwinLen_ub : 8 + nSteps * (3 * stride3) < 2 ^ 19 := by omega
  have hst_ok' : (buildRefTreeStride stride3 M0v (bb - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel 0 (nSteps + 1) esMod dCur (dLogList.drop (dCur + 1)) rCur).ok = true := by
    rw [← hst_def]; exact hst_ok
  have htree := buildRefTreeStride_sound hM hbM hwd hW (by omega) hphi hdDen hfWd hc1 hc2 hdMax_lt hwb_lt
    hwinLen_ub hM_wb hS hS_le hjMin hjMax hjLt unit hu (atIndex (atIndex unit 256)) esMod dLogList hesLen hesGet
    hdLen hdGet fuel 0 (nSteps + 1) esMod dCur (dLogList.drop (dCur + 1)) rCur
    hnSteps_fuel (by omega) (by simp) rfl hinv hcor hdCur hst_ok'
  rcases htree with ⟨loFn, hiDiffFn, hbounds, hst_lo, hst_hi, _, _, _, _, _, hnodes_tree⟩
  rw [← hst_def] at hst_lo hst_hi
  let hvFn : ℕ → ℕ := fun t => 2 ^ 73 - hiDiffFn t
  let loFn2 := embedLo stride3 (nSteps + 1) loFn
  let hiFn2 := embedHi stride3 (nSteps + 1) hvFn
  have hlo2_w : ctx.refLo2Sh = word (2 ^ 81) mBlk loFn2 <<< 81 := by
    have hsub : st.loW <<< 162 = word (2 ^ 81) mBlk loFn2 := by
      rw [hst_lo]
      exact word_stride_embed stride3 (nSteps + 1) mBlk hS (Nat.succ_pos nSteps) (by simpa using hfit) loFn
        (fun t ht => (hbounds t ht).2.2.2.1)
    rw [hctx_lo2]
    change Nat.shiftLeft (shl162 st.loW) 81 = Nat.shiftLeft (word (2 ^ 81) mBlk loFn2) 81
    unfold shl162
    rw [show Nat.mul st.loW (Nat.pow 2 162) = st.loW <<< 162 from (Nat.shiftLeft_eq st.loW 162).symm, hsub]
  have hhi2_w : ctx.refHi2Sh = (2 ^ 75 - 1) + (word (2 ^ 81) mBlk hiFn2 <<< 81) := by
    have hhiDiff_eq : word (2 ^ (81 * stride3)) (nSteps + 1) (fun t => 2 ^ 73 - hvFn t) =
        word (2 ^ (81 * stride3)) (nSteps + 1) hiDiffFn := by
      apply word_congr; intro t ht
      have h1 := (hbounds t ht).2.2.1
      dsimp [hvFn]; omega
    have hsub : Nat.sub (Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73)) (shl162 st.hiDiffW) =
        word (2 ^ 81) mBlk hiFn2 := by
      change fastOnes 81 mBlk * (1 <<< 73) - shl162 st.hiDiffW = _
      unfold shl162
      rw [show Nat.mul st.hiDiffW (Nat.pow 2 162) = st.hiDiffW <<< 162 from (Nat.shiftLeft_eq st.hiDiffW 162).symm,
        hst_hi, ← hhiDiff_eq, show (1 <<< 73 : ℕ) = 2 ^ 73 by decide]
      exact word_stride_hi_embed stride3 (nSteps + 1) mBlk hS (Nat.succ_pos nSteps) (by simpa using hfit) hvFn
        (fun t _ => Nat.sub_le _ _)
    rw [hctx_hi2, hsub, show Nat.sub (Nat.shiftLeft 1 75) 1 = 2 ^ 75 - 1 by decide]
    rfl
  have hlt_ref : ∀ m < mBlk, loFn2 m < 2 ^ 74 ∧ hiFn2 m < 2 ^ 74 := fun m _ => by
    dsimp [loFn2, hiFn2, embedLo, embedHi, hvFn]
    constructor
    · split_ifs with hcond
      · exact (hbounds _ hcond.2.2).1.trans (by decide)
      · decide
    · split_ifs with hcond
      · exact (hbounds _ hcond.2.2).2.1.trans (by decide)
      · decide
  have hloop_get := (loopS3B27_get ctx 1 T1 T2 T3 T4 T5 T6 T7 hloop).2.2.2.2.2.2
  have hbij := unitElem_bij q dims hv h hh genVals hchkU
  have hM_B0 : M0v ≤ B0 := hM_lt.le.trans (by decide)
  have hB0_log : Contains ⟨bb, (bb : ℤ) + 1⟩ ((M0v : ℝ) * Real.log (B0 : ℝ)) :=
    contains_B0_of_fastEdge hM hu hm (seedPow_covers hu)
      (hp _ hbb_rng.1 hbb_rng.2.1) (hp _ hbb_rng.2.2.1 hbb_rng.2.2.2) hbb_le hbb_gt hM_B0
  intro a ha hc
  have ham : a ∈ unitsFinset q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hc⟩
  obtain ⟨i, hi_lt, hi_eq⟩ := hbij.2.2 a ham
  have ha_mod : unitElem q dims h genVals i % q = a := by rw [hi_eq, Nat.mod_eq_of_lt ha]
  have hi_T1 : i < T1.length := by rw [hT1_len]; exact hi_lt
  have hsalt_lt : 1 + i < 512 := by omega
  have hs3 := checkOneRes27_sound hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37
    ⟨hbb_rng.2.2.1, hbb_rng.2.2.2⟩ hbb_gt hbb_eq hwb_ge hwb_lt
    hmBlk_pos hmBlk_lt hmBlk_kB hnCol hlenB_col hsalt_lt q a ctx
    hctx_off hctx_wb hctx_mBlk hpref2 hpref3 hpref4 hpref5 hpref6 hsh7
    hwb2 hwb3 hwb4 hwb5 hwb6 hwb7 hl2 hl3 hl4 hl5 hl6 hl7 hl7s
    hp2_col hp3_col hp4_col hp5_col hp6_col
    loFn2 hiFn2
    hoW1 hoWhi1 hmW1 hb29_1 hb32_1 hmWin hmT7s hmP2 hmP3 hmP4 hmP5 hmP6 hmCol hB81 hB81Sq hbms1
    hlo2_w hhi2_w hlt_ref
    (T1.getD i 0) (T2.getD i 0) (T3.getD i 0) (T4.getD i 0) (T5.getD i 0) (T6.getD i 0) (T7.getD i 0)
    (by simpa [ha_mod] using hT1_eq i hi_lt) (by simpa [ha_mod] using hT2_eq i hi_lt)
    (by simpa [ha_mod] using hT3_eq i hi_lt) (by simpa [ha_mod] using hT4_eq i hi_lt)
    (by simpa [ha_mod] using hT5_eq i hi_lt) (by simpa [ha_mod] using hT6_eq i hi_lt)
    (by simpa [ha_mod] using hT7_eq i hi_lt)
    (by simpa [ha_mod] using hT1_lt i hi_lt) (by simpa [ha_mod] using hT2_lt i hi_lt)
    (by simpa [ha_mod] using hT3_lt i hi_lt) (by simpa [ha_mod] using hT4_lt i hi_lt)
    (by simpa [ha_mod] using hT5_lt i hi_lt) (by simpa [ha_mod] using hT6_lt i hi_lt)
    (by simpa [ha_mod] using hT7_lt i hi_lt)
    (hloop_get i hi_T1)
  let S := 3 * stride3
  let edge := fun j => fastEdge unit (atIndex (atIndex unit 256)) j
  have hlow_edge : edge jMin ≤ 10000000000 := by
    have hnd := hnodes_tree 0 (Nat.succ_pos nSteps)
    dsimp only at hnd
    simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero] at hnd
    exact hnd.2.2.2.2.2.1 trivial
  have hhigh_edge : hiBound ≤ edge (jMin + nSteps * S) := by
    have hnd := hnodes_tree nSteps (lt_add_one nSteps)
    dsimp only at hnd
    simp only [Nat.zero_add] at hnd
    exact hnd.2.2.2.2.2.2.1 hjMax.symm
  have hx2 : ∀ t ≤ nSteps, 2 ≤ edge (jMin + t * S) := fun t ht => by
    have hnd := hnodes_tree t (by omega)
    dsimp only at hnd
    simp only [Nat.zero_add] at hnd
    exact hnd.1.trans' (by decide)
  have hmono : ∀ t < nSteps, edge (jMin + t * S) ≤ edge (jMin + (t + 1) * S) := fun t ht => by
    have hnd := hnodes_tree t (by omega)
    dsimp only at hnd
    simp only [Nat.zero_add] at hnd
    have heq : jMin + t * S + S = jMin + (t + 1) * S := by ring
    rw [← heq]
    exact hnd.2.2.2.2.1
  have hlog : ∀ t < nSteps, Real.log (edge (jMin + (t + 1) * S) : ℝ) < (((jMin + (t + 1) * S : ℕ) : ℝ) + 1) / M0v := fun t ht => by
    have hnd := hnodes_tree t (by omega)
    dsimp only at hnd
    simp only [Nat.zero_add] at hnd
    have heq : jMin + t * S + S = jMin + (t + 1) * S := by ring
    rw [heq] at hnd
    have hx_100k : 100000 ≤ edge (jMin + (t + 1) * S) := hnd.2.2.1
    have hlt := fastEdge_lt_exp_succ hM hu (seedPow_covers hu) (j := jMin + (t + 1) * S) (by omega)
    have hpos : (0 : ℝ) < edge (jMin + (t + 1) * S) := by exact_mod_cast (by omega : 0 < edge (jMin + (t + 1) * S))
    have hlg := (Real.log_lt_iff_lt_exp hpos).mpr hlt
    simpa [Nat.cast_add] using hlg
  have hnodes : ∀ t ≤ nSteps,
      (t < nSteps → -((M0v : ℝ) * edge (jMin + t * S) / (840 * (((jMin + (t + 1) * S : ℕ) : ℝ) + 1))) + (resv : ℝ) ≤
        (psi q a (edge (jMin + t * S)) - edge (jMin + t * S) / q.totient) -
        ((edge (jMin + (t + 1) * S) : ℝ) - edge (jMin + t * S)) / q.totient) ∧
      (0 < t → (psi q a (edge (jMin + t * S)) - edge (jMin + t * S) / q.totient) +
        ((edge (jMin + t * S) : ℝ) - edge (jMin + (t - 1) * S)) / q.totient + (resv : ℝ) ≤
        (M0v : ℝ) * edge (jMin + (t - 1) * S) / (840 * (((jMin + t * S : ℕ) : ℝ) + 1))) := fun t ht => by
    have hnd := hnodes_tree t (by omega)
    let m := 2 + t * stride3
    have hm_lt : m < mBlk := by
      have : t * stride3 ≤ nSteps * stride3 := Nat.mul_le_mul_right _ ht
      dsimp [m]; omega
    have hshort := hs3 m hm_lt
    dsimp only at hnd hshort
    simp only [Nat.zero_add] at hnd
    let u := 8 + t * S
    have hu_eq : 3 * m + 2 = u := by dsimp [m, u, S]; ring
    have hj_eq : winBase + (3 * m + 2) = jMin + t * S := by rw [hu_eq, hjMin]; dsimp [u]; ring
    have hlo_val : loFn2 m = loFn t := by
      dsimp [loFn2, embedLo, m]
      rw [if_pos ⟨by omega, by simp, by simpa [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hS] using (by omega : t < nSteps + 1)⟩,
        Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hS]
    have hhi_val : hiFn2 m = 2 ^ 73 - hiDiffFn t := by
      dsimp [hiFn2, embedHi, hvFn, m]
      rw [if_pos ⟨by omega, by simp, by simpa [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hS] using (by omega : t < nSteps + 1)⟩,
        Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hS]
    rw [hj_eq, hu_eq, hlo_val, hhi_val] at hshort
    have hx_100k : 100000 ≤ edge (jMin + t * S) := hnd.1
    have hx_le : edge (jMin + t * S) ≤ 1200000000000 := hnd.2.1
    obtain ⟨rNode, hr_cor, hr_chk⟩ := hnd.2.2.2.2.2.2.2
    have hjt_lo : jMin ≤ jMin + t * S := Nat.le_add_right _ _
    have hjt_hi : jMin + t * S ≤ jMax := by
      rw [hjMax]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
    have htile_j := hj_tile (jMin + t * S) hjt_lo hjt_hi
    have hcont_j := contains_log_of_fastEdge hM hu hm (seedPow_covers hu)
      (hp _ htile_j.1 htile_j.2) (by omega : M0v + 1 ≤ edge (jMin + t * S))
    have hsb := short_bounds (W := W) hM B0_pos hWeq hc (by omega : 7 ≤ jMin + t * S)
      (fastEdge_ge_exp hM hu hm (seedPow_covers hu) (hp _ htile_j.1 htile_j.2))
      (by
        have hlt := fastEdge_lt_exp_succ hM hu (seedPow_covers hu) (by omega : M0v + 1 ≤ edge (jMin + t * S))
        exact (Real.log_lt_iff_lt_exp (by exact_mod_cast (by omega : 0 < edge (jMin + t * S)))).mpr hlt)
    dsimp only at hsb
    have hM0_pos_r : (0 : ℝ) < 420 * M0v := by positivity
    let biasLo := B_ref + B_winLo winBase u
    let biasHi := B_ref + B_winHi winBase u
    have hts_le : t * S ≤ nSteps * S := Nat.mul_le_mul_right _ ht
    have hbiasLo_lt : biasLo < bias := B_winLo_lt_bias hwb_lt (by dsimp [u, S] at hts_le ⊢; omega)
    have hbiasHi_lt : biasHi < bias := B_winHi_lt_bias hwb_lt (by dsimp [u, S] at hts_le ⊢; omega)
    have hlo_nonneg : 0 ≤ ((loFn t : ℕ) : ℤ) - biasLo + bias := by
      have : (biasLo : ℤ) < bias := by exact_mod_cast hbiasLo_lt
      omega
    have hhi_nonneg : 0 ≤ (((2 ^ 73 - hiDiffFn t : ℕ) : ℤ) - biasHi + bias) := by
      have : (biasHi : ℤ) < bias := by exact_mod_cast hbiasHi_lt
      omega
    have hshortLo_Z : (((((loFn t : ℕ) : ℤ) - biasLo + bias).toNat : ℤ) - bias : ℤ) ≤
        420 * (lowTerm q wheel B0 (logBin M0v) 1 a (jMin + t * S) : ℤ) -
          210 * highTerm q wheel B0 (logBin M0v) 2 a (jMin + t * S) +
          140 * lowTerm q wheel B0 (logBin M0v) 3 a (jMin + t * S) -
          105 * highTerm q wheel B0 (logBin M0v) 4 a (jMin + t * S) +
          84 * lowTerm q wheel B0 (logBin M0v) 5 a (jMin + t * S) -
          70 * highTerm q wheel B0 (logBin M0v) 6 a (jMin + t * S) +
          60 * lowTerm q wheel B0 (logBin M0v) 7 a (jMin + t * S) := by
      rw [Int.toNat_of_nonneg hlo_nonneg, add_sub_cancel_right]; exact hshort.1
    have hshortHi_Z : (420 * (highTerm q wheel B0 (logBin M0v) 1 a (jMin + t * S) : ℤ) -
          210 * lowTerm q wheel B0 (logBin M0v) 2 a (jMin + t * S) +
          140 * highTerm q wheel B0 (logBin M0v) 3 a (jMin + t * S) -
          105 * lowTerm q wheel B0 (logBin M0v) 4 a (jMin + t * S) +
          84 * highTerm q wheel B0 (logBin M0v) 5 a (jMin + t * S) -
          70 * lowTerm q wheel B0 (logBin M0v) 6 a (jMin + t * S) +
          60 * highTerm q wheel B0 (logBin M0v) 7 a (jMin + t * S) : ℤ) ≤
        (((((2 ^ 73 - hiDiffFn t : ℕ) : ℤ) - biasHi + bias).toNat : ℤ) - bias : ℤ) := by
      rw [Int.toNat_of_nonneg hhi_nonneg, add_sub_cancel_right]; exact hshort.2
    have hshortLo : ((((((loFn t : ℕ) : ℤ) - biasLo + bias).toNat : ℤ) - bias : ℤ) : ℝ) / (420 * M0v) ≤
        ∑ k ∈ (Finset.range (edge (jMin + t * S) + 1)).filter (fun n => n % q = a % q),
          Bmor10797aCore.WheelCert.short W B0 k := by
      rw [div_le_iff₀ hM0_pos_r, mul_comm _ (420 * (M0v : ℝ))]
      exact (Int.cast_le.mpr hshortLo_Z).trans hsb.1
    have hshortHi : (∑ k ∈ (Finset.range (edge (jMin + t * S) + 1)).filter (fun n => n % q = a % q),
          Bmor10797aCore.WheelCert.short W B0 k) ≤
        ((((((2 ^ 73 - hiDiffFn t : ℕ) : ℤ) - biasHi + bias).toNat : ℤ) - bias : ℤ) : ℝ) / (420 * M0v) := by
      rw [le_div_iff₀ hM0_pos_r, mul_comm _ (420 * (M0v : ℝ))]
      exact hsb.2.trans (Int.cast_le.mpr hshortHi_Z)
    have hnd_r := nodeCheckRStride_sound hM B0_pos hW hWeq hw1 hwd (by omega) hdiv ha hc
      (by omega : 3 ≤ edge (jMin + t * S))
      (lt_of_le_of_lt hx_le (by decide : 1200000000000 < (B0 + 1) * (B0 + 1)))
      (lt_of_le_of_lt hx_le (by decide : 1200000000000 < 37 ^ 8))
      ((Nat.pow_le_pow_left hx_le 2).trans (by decide : 1200000000000 ^ 2 ≤ B0 ^ 3))
      hden ep hE he hD hr_cor hcont_j hB0_log hshortLo hshortHi hr_chk
    have hpsi_eq : psi q a (edge (jMin + t * S)) =
        ∑ k ∈ (Finset.range (edge (jMin + t * S) + 1)).filter (fun n : ℕ => n % q = a % q),
          ArithmeticFunction.vonMangoldt k := by
      rw [psi, Nat.mod_eq_of_lt ha]
    rw [← hpsi_eq] at hnd_r
    have h1_idx : jMin + t * (3 * stride3) + 3 * stride3 = jMin + (t + 1) * (3 * stride3) := by ring
    have h1_den : (((jMin + t * (3 * stride3) : ℕ) : ℝ) + ((3 * stride3 : ℕ) : ℝ) + 1) =
        (((jMin + (t + 1) * (3 * stride3) : ℕ) : ℝ) + 1) := by rw [← Nat.cast_add, h1_idx]
    constructor
    · intro _
      have h1 := hnd_r.1
      dsimp only [S, edge] at h1 ⊢
      rw [h1_idx, h1_den] at h1
      exact h1
    · intro ht_pos
      have ht_pred : t * (3 * stride3) = (t - 1) * (3 * stride3) + 3 * stride3 := by
        calc t * (3 * stride3) = ((t - 1) + 1) * (3 * stride3) := by rw [Nat.sub_add_cancel ht_pos]
        _ = (t - 1) * (3 * stride3) + 3 * stride3 := by ring
      have h2_idx : jMin + t * (3 * stride3) - 3 * stride3 = jMin + (t - 1) * (3 * stride3) := by
        rw [ht_pred]; omega
      have h2 := hnd_r.2
      dsimp only [S, edge] at h2 ⊢
      rw [h2_idx] at h2
      exact h2
  exact between_mid_resv_stride (by omega) hM hS_mul hnSteps_pos hlow_edge hhigh_edge hx2 hmono hlog hnodes


-- ============================================================
-- Endpoint and Density Config Verifiers
-- ============================================================

theorem rankCorrect_of_dvd_mul {q w1 w2 k : ℕ} {f : ℕ → ℕ → ℕ}
    (hk : k ∣ q) (hw : w1 * k = w2) (h : RankCorrect q (q * w1) f) : RankCorrect q w2 f := by
  intro a ha hc n
  have hpts : points q w2 a (n : ℝ) = points q (q * w1) a (n : ℝ) := by
    unfold points; ext m
    simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
    have hmq : m % q = a → m.Coprime q := fun hr => by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hr]; exact hc
    rw [← hw, Nat.coprime_mul_iff_right]
    refine ⟨fun ⟨hm1, ⟨hw1, _⟩, hr⟩ => ⟨hm1, ⟨hmq hr, hw1⟩, hr⟩,
            fun ⟨hm1, ⟨_, hw1⟩, hr⟩ => ⟨hm1, ⟨hw1, (hmq hr).coprime_dvd_right hk⟩, hr⟩⟩
  simpa only [Bmor10797aCore.Density.count, hpts] using h a ha hc n


def checkEpPairs (q : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (p, z) :: rest, w =>
    decide (Nat.Prime p) && decide (p.Coprime q) && decide (p.Coprime w) &&
    decide (UnitInv q p z) && checkEpPairs q rest (Nat.mul w p)


def buildRankFn (q : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], a, n => rank0 q a n
  | (p, z) :: rest, a, n => step q p z (buildRankFn q rest) a n


theorem checkEpPairs_sound (q : ℕ) (hq : 1 < q) :
    ∀ (ps : List (ℕ × ℕ)) (w : ℕ) (f : ℕ → ℕ → ℕ),
      RankCorrect q w f →
      checkEpPairs q ps w = true →
      RankCorrect q (w * (ps.map Prod.fst).prod) (ps.foldl (fun fn pz => step q pz.1 pz.2 fn) f)
  | [], w, f, hf, _ => by simpa using hf
  | (p, z) :: rest, w, f, hf, hok => by
    unfold checkEpPairs at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hp, hq_c⟩, hw_c⟩, hz⟩, hrest⟩ := hok
    have hf' : RankCorrect q (w * p) (step q p z f) := extend (by omega) hp hw_c hq_c hz hf
    have hrec := checkEpPairs_sound q hq rest (w * p) (step q p z f) hf' hrest
    simpa [List.map_cons, List.prod_cons, List.foldl_cons, mul_assoc] using hrec


def checkEndpointCfg (q wd W : ℕ) (pDiv : List ℕ) (epPairs : List (ℕ × ℕ)) (D : ℕ) : Bool :=
  let kMul := if W == wheel then pDiv.prod else q
  Nat.blt 1 q && Nat.blt 0 wd && Nat.ble 1 W &&
  Nat.beq (Nat.mod q kMul) 0 &&
  Nat.beq (Nat.mul (epPairs.map Prod.fst).prod kMul) W &&
  checkEpPairs q epPairs q &&
  endpointOK phiWheel wd q B0 D (epPairs.foldl (fun fn pz => step q pz.1 pz.2 fn) (rank0 q))


theorem checkEndpointCfg_sound {q wd W : ℕ} {pDiv : List ℕ} {epPairs : List (ℕ × ℕ)} {D : ℕ}
    (hok : checkEndpointCfg q wd W pDiv epPairs D = true) :
    1 < q ∧ 0 < wd ∧ 1 ≤ W ∧ Bmor10797aCore.SharpLong.AtEndpoint q W ((phiWheel : ℝ) / wd) B0 (D : ℝ) := by
  unfold checkEndpointCfg at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_mod_eq, nat_mul_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hq1, hwd⟩, hW⟩, hdvd⟩, hmul⟩, hep⟩, heok⟩ := hok
  have hk_dvd : (if W == wheel then pDiv.prod else q) ∣ q := Nat.dvd_of_mod_eq_zero hdvd
  have hrc0 : RankCorrect q q (rank0 q) := initial hq1
  have hrc1 := checkEpPairs_sound q hq1 epPairs q (rank0 q) hrc0 hep
  have hrcW : RankCorrect q W (epPairs.foldl (fun fn pz => step q pz.1 pz.2 fn) (rank0 q)) :=
    rankCorrect_of_dvd_mul hk_dvd hmul hrc1
  refine ⟨hq1, hwd, hW, fun a ha hc => ?_⟩
  simpa using cutoff hwd hrcW heok ha hc


def checkPrimeListCop (q base : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    decide (Nat.Prime p) && decide (p.Coprime q) && decide (p.Coprime base) &&
    decide (p ∉ rest) && checkPrimeListCop q base rest


theorem checkPrimeListCop_sound (q base : ℕ) :
    ∀ ps : List ℕ, checkPrimeListCop q base ps = true →
      (∀ p ∈ ps, p.Prime ∧ p.Coprime q) ∧
      (∀ p ∈ ps, p.Coprime base) ∧
      ps.Pairwise Nat.Coprime
  | [], _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h, List.Pairwise.nil⟩
  | p :: rest, h => by
    unfold checkPrimeListCop at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hp, hq⟩, hb⟩, hnotin⟩, hrest⟩ := h
    obtain ⟨hr1, hr2, hr3⟩ := checkPrimeListCop_sound q base rest hrest
    refine ⟨?_, ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.mp hr with rfl | h'
      · exact ⟨hp, hq⟩
      · exact hr1 r h'
    · intro r hr; rcases List.mem_cons.mp hr with rfl | h'
      · exact hb
      · exact hr2 r h'
    · refine List.pairwise_cons.mpr ⟨fun r hr => ?_, hr3⟩
      exact (Nat.coprime_primes hp (hr1 r hr).1).mpr fun he => hnotin (he ▸ hr)


def checkDensityCfg (q base phiBase dLo dHi inv wd W : ℕ) (pDiv pExtra : List ℕ) (errNum E0 D : ℕ) : Bool :=
  let kMul := if W == wheel then pDiv.prod else q
  let wCop := Nat.mul base pExtra.prod
  Nat.blt 1 q && Nat.blt 0 base && Nat.blt 0 wd && Nat.blt 1 W &&
  Nat.beq (Nat.mod (Nat.mul q inv) base) 1 &&
  (Nat.beq W wheel || Nat.beq W (Nat.mul wheel q)) &&
  Nat.beq (Nat.mod (W ^ 6) q) 0 &&
  Nat.beq (Nat.mod q kMul) 0 &&
  Nat.beq (Nat.mul wCop kMul) W &&
  checkPrimeListCop q base pExtra &&
  Nat.beq errNum (Nat.mul q (Nat.add (Nat.add dLo dHi) phiBase)) &&
  Nat.beq (Nat.mul (Nat.mul phiBase (pExtra.map (fun p => Nat.sub p 1)).prod) wd)
    (Nat.mul (Nat.mul phiWheel q) wCop) &&
  Nat.ble (Nat.add (Nat.mul (Nat.mul 4 (2 ^ pExtra.length)) errNum) (Nat.mul (Nat.mul 3 E0) (Nat.mul q base)))
    (Nat.mul (Nat.mul 3 D) (Nat.mul q base))


private theorem prod_sub_one_div : ∀ (ps : List ℕ),
    (∀ p ∈ ps, 1 ≤ p) →
    (∀ p ∈ ps, (p : ℝ) ≠ 0) →
    (ps.map (fun p : ℕ => ((p : ℝ) - 1) / p)).prod =
      (((ps.map (fun p => p - 1)).prod : ℕ) : ℝ) / (ps.prod : ℝ)
  | [], _, _ => by simp
  | p :: ps, h1, h0 => by
    have hp1 := h1 p List.mem_cons_self
    have hp0 := h0 p List.mem_cons_self
    have hps0 : (ps.prod : ℝ) ≠ 0 := by
      have : 0 < ps.prod := List.prod_pos fun r hr => Nat.pos_of_ne_zero (by exact_mod_cast h0 r (List.mem_cons_of_mem p hr))
      exact_mod_cast this.ne'
    have hrec := prod_sub_one_div ps (fun r hr => h1 r (List.mem_cons_of_mem p hr))
      (fun r hr => h0 r (List.mem_cons_of_mem p hr))
    simp only [List.map_cons, List.prod_cons, hrec, Nat.cast_mul, Nat.cast_sub hp1]
    field_simp [hp0, hps0]
    ring


def BaseBounds (base phiBase dLo dHi : ℕ) : Prop :=
  pBase base base = phiBase ∧
  ∀ m : ℕ, phiBase * m ≤ base * pBase base m + dLo ∧ base * pBase base m ≤ phiBase * m + dHi


theorem baseBounds_of_checkBaseAux (base phiBase dLo dHi : ℕ) (hb : 0 < base)
    (h : checkBaseAux base phiBase dLo dHi base 0 0 = true) :
    BaseBounds base phiBase dLo dHi :=
  pBase_all_of_checkBaseAux base phiBase dLo dHi hb h


private theorem coprime_of_mul_inv_fast {q base inv : ℕ} (hinv : q * inv % base = 1) : q.Coprime base := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd q base ∣ q * inv := dvd_mul_of_dvd_left (Nat.gcd_dvd_left q base) inv
  have hd2 : Nat.gcd q base ∣ base := Nat.gcd_dvd_right q base
  have hd3 : Nat.gcd q base ∣ q * inv % base := (Nat.dvd_mod_iff hd2).mpr hd1
  rw [hinv] at hd3
  exact Nat.dvd_one.mp hd3


private theorem coprime_shift_inv_fast {q base inv a k : ℕ} (hq_cop : q.Coprime base)
    (hinv : q * inv % base = 1) (hk : k = a * inv) (i : ℕ) :
    (a + q * i).Coprime base ↔ (k + i).Coprime base := by
  have hmod : (a + q * i) % base = (q * (k + i)) % base := by
    have hqk : q * k % base = a % base := by
      rw [hk, show q * (a * inv) = a * (q * inv) by ring, Nat.mul_mod, hinv, mul_one, Nat.mod_mod]
    rw [Nat.mul_add, Nat.add_mod a, ← hqk, ← Nat.add_mod]
  have hg : Nat.gcd (a + q * i) base = Nat.gcd (q * (k + i)) base := by
    rw [Nat.gcd_comm (a + q * i), Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
  rw [Nat.Coprime, hg, ← Nat.Coprime]
  exact ⟨fun h => Nat.Coprime.coprime_mul_left h, fun h => hq_cop.mul_left h⟩


theorem periodOK_of_inv_univ_of_bounds (q base phiBase dLo dHi inv : ℕ)
    (hq : 0 < q) (hb : 0 < base) (hinv : q * inv % base = 1)
    (hB : BaseBounds base phiBase dLo dHi) :
    periodOK q base phiBase (q * (dLo + dHi + phiBase)) = true := by
  obtain ⟨hbase, hall⟩ := hB
  have hq_cop := coprime_of_mul_inv_fast hinv
  have hp_step : ∀ k : ℕ, pBase base (k + base) = pBase base k + phiBase := fun k => by
    have hdm : (k / base) * base + k % base = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k base
    have h1 : pBase base k = (k / base) * phiBase + pBase base (k % base) := by
      conv_lhs => rw [← hdm]
      exact pBase_mul_add _ _ _ _ hbase
    have h2 : pBase base (k + base) = (k / base + 1) * phiBase + pBase base (k % base) := by
      have hk1 : k + base = (k / base + 1) * base + k % base := by
        conv_lhs => rw [← hdm]
        ring
      rw [hk1]
      exact pBase_mul_add _ _ _ _ hbase
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  unfold periodOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨hq, hb, by nlinarith⟩, fun a ha => ?_⟩
  by_cases hcop : a.Coprime q
  · right
    let k := a * inv
    have haux : ∀ rem j acc, j + rem = base →
        pBase base k + acc = pBase base (k + j) →
        checkPrefixAux q base phiBase (q * (dLo + dHi + phiBase)) a rem j acc = true := by
      intro rem
      induction rem with
      | zero =>
        intro j acc hj hacc
        have hj' : j = base := by omega
        subst hj'
        have hst := hp_step k
        simp only [checkPrefixAux, decide_eq_true_eq]
        omega
      | succ rem ih =>
        intro j acc hj hacc
        simp only [checkPrefixAux, Bool.and_eq_true, decide_eq_true_eq]
        set acc' := if (a + q * j).Coprime base then acc + 1 else acc
        have hacc' : pBase base k + acc' = pBase base (k + (j + 1)) := by
          rw [show k + (j + 1) = (k + j) + 1 by omega]
          conv_rhs => rw [pBase, Finset.sum_range_succ, ← pBase]
          dsimp [acc']
          by_cases hc : (a + q * j).Coprime base
          · have hc2 := (coprime_shift_inv_fast hq_cop hinv rfl j).mp hc
            rw [ite_eq_left hc, ite_eq_left hc2, ← hacc, Nat.add_assoc]
          · have hc2 : ¬ (k + j).Coprime base := fun h => hc ((coprime_shift_inv_fast hq_cop hinv rfl j).mpr h)
            rw [ite_eq_right hc, ite_eq_right hc2, hacc, Nat.add_zero]
        have hpk := hall k
        have hpkj := hall (k + (j + 1))
        rw [← hacc'] at hpkj
        simp only [Nat.mul_add, mul_one] at hpkj
        have hlo1 : phiBase * (j + 1) ≤ base * acc' + (dLo + dHi) := by
          rw [Nat.mul_add, mul_one]; omega
        have hhi1 : base * acc' ≤ phiBase * (j + 1) + (dLo + dHi) := by
          rw [Nat.mul_add, mul_one]; omega
        have hq_lo : q * (phiBase * (j + 1)) ≤ q * (base * acc' + (dLo + dHi)) :=
          Nat.mul_le_mul_left q hlo1
        have hq_hi : q * (base * acc') ≤ q * (phiBase * (j + 1) + (dLo + dHi)) :=
          Nat.mul_le_mul_left q hhi1
        have hqa : phiBase * a ≤ phiBase * q := Nat.mul_le_mul_left phiBase ha.le
        refine ⟨⟨?_, ?_⟩, ih (j + 1) acc' (by omega) hacc'⟩
        · nlinarith only [hpk.1, hpk.2, hq_lo, hq_hi, hqa]
        · nlinarith only [hpk.1, hpk.2, hq_lo, hq_hi, hqa]
    exact haux base 0 0 (Nat.zero_add base) (by simp)
  · left; exact hcop


def checkBasePrimes : ℕ → List ℕ → Bool
  | b, [] => Nat.beq b 1
  | b, p :: rest =>
    Nat.blt 1 p && decide (Nat.Prime p) && Nat.beq (Nat.mod b p) 0 && checkBasePrimes (Nat.div b p) rest


theorem checkBasePrimes_sound : ∀ (ps : List ℕ) (b : ℕ), checkBasePrimes b ps = true →
    b = ps.prod ∧ ∀ p ∈ ps, p.Prime
  | [], b, h => by
    unfold checkBasePrimes at h
    rw [Nat.beq_eq] at h
    exact ⟨h, fun _ hm => by simp at hm⟩
  | p :: rest, b, h => by
    unfold checkBasePrimes at h
    simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, Nat.beq_eq, nat_mod_eq, nat_div_eq] at h
    rcases h with ⟨⟨⟨_, hp⟩, hmod⟩, hrest⟩
    obtain ⟨hb_rest, hps_rest⟩ := checkBasePrimes_sound rest (b / p) hrest
    have hmul : b = p * (b / p) := by
      have := Nat.div_add_mod b p
      rw [hmod, Nat.add_zero] at this
      exact this.symm
    refine ⟨by rw [hmul, hb_rest, List.prod_cons], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hp
    · exact hps_rest q hq'


private theorem coprime_prod_iff : ∀ (ps : List ℕ) (j : ℕ),
    (∀ p ∈ ps, p.Prime) → (j.Coprime ps.prod ↔ ∀ p ∈ ps, ¬ (p ∣ j))
  | [], j, _ => by simp
  | p :: rest, j, hps => by
    have hp := hps p List.mem_cons_self
    have hrest := coprime_prod_iff rest j (fun q hq => hps q (List.mem_cons_of_mem p hq))
    rw [List.prod_cons, Nat.coprime_mul_iff_right, hrest, List.forall_mem_cons]
    have hcp : j.Coprime p ↔ ¬ (p ∣ j) := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd
    rw [hcp]


def sieveMaskAux (nPad : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: rest, acc =>
    Bmor10797aConv.forceN acc fun acc =>
    let cnt := Nat.div (Nat.add nPad (Nat.sub p 1)) p
    sieveMaskAux nPad rest (Nat.lor acc (Bmor10797aConv.fastOnes p cnt))


private theorem nat_shl_eq' (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b


private theorem testBit_fastOnes (w n t : ℕ) (hw : 0 < w) :
    (Bmor10797aConv.fastOnes w n).testBit t = (decide (t / w < n) && decide (t % w = 0)) := by
  rw [Bmor10797aConv.fastOnes_eq, Bmor10797aCore.word_testBit w n _ (fun _ _ => Nat.one_lt_two_pow (by omega))]
  by_cases h : t < w * n
  · have hq : t / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm]; exact h)
    rw [ite_eq_left h, decide_eq_true hq, Bool.true_and]
    by_cases hm : t % w = 0
    · simp [hm]
    · rw [decide_eq_false hm]
      exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hm)
  · have hq : ¬ (t / w < n) := fun hlt => h (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hw).mp hlt)
    rw [ite_eq_right h, decide_eq_false hq, Bool.false_and]


private theorem testBit_sieveMaskAux (nPad : ℕ) :
    ∀ (ps : List ℕ) (acc j : ℕ), (∀ p ∈ ps, 1 < p) → j < nPad →
      (sieveMaskAux nPad ps acc).testBit j = (acc.testBit j || decide (∃ p ∈ ps, p ∣ j))
  | [], acc, j, _, _ => by simp [sieveMaskAux]
  | p :: rest, acc, j, hps, hj => by
    have hp1 : 1 < p := hps p List.mem_cons_self
    have hp0 : 0 < p := by omega
    have hcnt : j / p < (nPad + (p - 1)) / p := by
      refine (Nat.div_lt_iff_lt_mul hp0).mpr ?_
      have h1 : nPad ≤ ((nPad + (p - 1)) / p) * p := by
        have hdm := Nat.div_add_mod (nPad + (p - 1)) p
        have hmlt : (nPad + (p - 1)) % p < p := Nat.mod_lt _ hp0
        rw [Nat.mul_comm]
        omega
      have h2 : (j / p) * p ≤ j := Nat.div_mul_le_self j p
      omega
    have hfo : (Bmor10797aConv.fastOnes p ((nPad + (p - 1)) / p)).testBit j = decide (p ∣ j) := by
      rw [testBit_fastOnes p _ j hp0, decide_eq_true hcnt, Bool.true_and]
      by_cases hpd : p ∣ j
      · simp [hpd, Nat.mod_eq_zero_of_dvd hpd]
      · have hnz : j % p ≠ 0 := fun hz => hpd (Nat.dvd_of_mod_eq_zero hz)
        simp [hpd, hnz]
    have hrec := testBit_sieveMaskAux nPad rest (Nat.lor acc (Bmor10797aConv.fastOnes p ((nPad + (p - 1)) / p))) j
      (fun q hq => hps q (List.mem_cons_of_mem p hq)) hj
    unfold sieveMaskAux
    rw [Bmor10797aConv.forceN_eq]
    change (sieveMaskAux nPad rest (Nat.lor acc (Bmor10797aConv.fastOnes p ((nPad + (p - 1)) / p)))).testBit j = _
    rw [hrec]
    change (((acc ||| Bmor10797aConv.fastOnes p ((nPad + (p - 1)) / p)).testBit j) || decide (∃ p ∈ rest, p ∣ j)) = _
    rw [Nat.testBit_or, hfo]
    by_cases hacc : acc.testBit j <;> by_cases hpd : p ∣ j <;> simp [hacc, hpd]


def mkFastWidenMasksAux (wIn wOut k : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | m + 1 =>
    let powM := Nat.shiftLeft 1 m
    let bIn := Nat.mul wIn powM
    let pStep := Nat.mul 2 (Nat.mul wOut powM)
    let cnt := Nat.sub (Nat.sub k 1) m
    let m0 := Bmor10797aConv.repeatStride cnt pStep (Nat.sub (Nat.shiftLeft 1 bIn) 1)
    let m1 := Nat.shiftLeft m0 bIn
    let sh := Nat.mul (Nat.sub wOut wIn) powM
    (m0, m1, sh) :: mkFastWidenMasksAux wIn wOut k m


def applyFastWiden : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], z => z
  | (m0, m1, sh) :: rest, z =>
    Bmor10797aConv.forceN z fun z =>
    applyFastWiden rest (Nat.add (Nat.land z m0) (Nat.shiftLeft (Nat.land z m1) sh))


theorem applyFastWiden_eq (wIn wOut k : ℕ) :
    ∀ m z, applyFastWiden (mkFastWidenMasksAux wIn wOut k m) z = Bmor10797aConv.widenLoop wIn wOut k m z
  | 0, _ => rfl
  | m + 1, z => by
    unfold mkFastWidenMasksAux applyFastWiden Bmor10797aConv.widenLoop
    rw [Bmor10797aConv.forceN_eq, applyFastWiden_eq wIn wOut k m]
    congr 1
    simp only [Bmor10797aConv.widenStep, Bmor10797aConv.forceN_eq, nat_add_eq, nat_land_eq, nat_shl_eq', nat_mul_eq, nat_sub_eq,
      Nat.shiftLeft_eq, one_mul]


def prefixSum64Aux (maskL : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | rem + 1, step, x =>
    Bmor10797aConv.forceN x fun x =>
    let y := Nat.land (Nat.add x (Nat.shiftLeft x (Nat.mul 64 step))) maskL
    prefixSum64Aux maskL rem (Nat.mul 2 step) y


private def psWin (f : ℕ → ℕ) (step r : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico (r + 1 - step) (r + 1), f i


private theorem psWin_step (f : ℕ → ℕ) (step r : ℕ) :
    psWin f step r + (if r < step then 0 else psWin f step (r - step)) = psWin f (2 * step) r := by
  by_cases hrs : r < step
  · have h1 : r + 1 - step = 0 := by omega
    have h2 : r + 1 - 2 * step = 0 := by omega
    simp [hrs, psWin, h1, h2]
  · rw [if_neg hrs]
    have hge : step ≤ r := by omega
    have hr1 : r - step + 1 = r + 1 - step := by omega
    unfold psWin
    rw [hr1, add_comm]
    have hle1 : r + 1 - 2 * step ≤ r + 1 - step := Nat.sub_le_sub_left (by omega) (r + 1)
    rw [Nat.sub_sub, ← two_mul]
    exact Finset.sum_Ico_consecutive f hle1 (Nat.sub_le (r + 1) step)


private theorem prefixSum64Step_eq (f : ℕ → ℕ) (hf : (∑ i ∈ Finset.range 4096, f i) < 2 ^ 64)
    (step : ℕ) :
    Nat.land (Nat.add (word (2 ^ 64) 4096 (psWin f step))
      (Nat.shiftLeft (word (2 ^ 64) 4096 (psWin f step)) (Nat.mul 64 step)))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) =
    word (2 ^ 64) 4096 (psWin f (2 * step)) := by
  let F := psWin f step
  let G := fun r => if r < step then 0 else F (r - step)
  have hF_le : ∀ r < 4096, F r < 2 ^ 64 := fun r hr => by
    have hsub : Finset.Ico (r + 1 - step) (r + 1) ⊆ Finset.range 4096 := fun i hi =>
      Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le (by omega))
    exact (Finset.sum_le_sum_of_subset hsub).trans_lt hf
  have hFG_lt : ∀ r < 4096, F r + G r < 2 ^ 64 := fun r hr => by
    have hsub : Finset.Ico (r + 1 - 2 * step) (r + 1) ⊆ Finset.range 4096 := fun i hi =>
      Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le (by omega))
    have hps := psWin_step f step r
    dsimp only [F, G] at hps ⊢
    rw [hps]
    exact (Finset.sum_le_sum_of_subset hsub).trans_lt hf
  have hsh : Nat.shiftLeft (word (2 ^ 64) 4096 F) (Nat.mul 64 step) = word (2 ^ 64) (step + 4096) G := by
    rw [nat_shl_eq, Nat.shiftLeft_eq, nat_mul_eq, pow_mul, word_split (2 ^ 64) step 4096 G]
    have hz : word (2 ^ 64) step G = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp [G, Finset.mem_range.mp hi]
    have hr_eq : word (2 ^ 64) 4096 (fun j => G (step + j)) = word (2 ^ 64) 4096 F := by
      apply word_congr; intro j _
      simp [G]
    rw [hz, zero_add, hr_eq, mul_comm]
  have hsh2 : word (2 ^ 64) (step + 4096) G =
      word (2 ^ 64) 4096 G + (2 ^ 64) ^ 4096 * word (2 ^ 64) step (fun j => G (4096 + j)) := by
    rw [show step + 4096 = 4096 + step by omega]
    exact word_split (2 ^ 64) 4096 step G
  have hmask : Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1 = (2 ^ 64) ^ 4096 - 1 := by
    rw [nat_sub_eq, nat_shl_eq', one_mul, nat_mul_eq, pow_mul]
  have hpow64 : (2 ^ 64) ^ 4096 = 2 ^ 262144 := by rw [← pow_mul]
  rw [nat_land_eq, nat_add_eq, hsh, hsh2, hmask, hpow64, Nat.and_two_pow_sub_one_eq_mod, ← hpow64]
  have hreorg : word (2 ^ 64) 4096 F + (word (2 ^ 64) 4096 G + (2 ^ 64) ^ 4096 * word (2 ^ 64) step fun j => G (4096 + j)) =
      word (2 ^ 64) 4096 (fun r => F r + G r) + word (2 ^ 64) step (fun j => G (4096 + j)) * (2 ^ 64) ^ 4096 := by
    rw [← add_assoc, word_add, mul_comm ((2 ^ 64) ^ 4096)]
  change (word (2 ^ 64) 4096 F + (word (2 ^ 64) 4096 G + (2 ^ 64) ^ 4096 * word (2 ^ 64) step fun j => G (4096 + j))) % (2 ^ 64) ^ 4096 = _
  rw [hreorg, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (word_bound _ _ _ (Nat.two_pow_pos 64) hFG_lt)]
  apply word_congr; intro r _
  exact psWin_step f step r


private theorem prefixSum64Aux_eq (f : ℕ → ℕ) (hf : (∑ i ∈ Finset.range 4096, f i) < 2 ^ 64) :
    ∀ rem step, step = 2 ^ (12 - rem) → rem ≤ 12 →
      prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) rem step (word (2 ^ 64) 4096 (psWin f step)) =
      word (2 ^ 64) 4096 (fun r => ∑ i ∈ Finset.range (r + 1), f i)
  | 0, step, hstep, _ => by
    unfold prefixSum64Aux
    apply word_congr; intro r hr
    have hs : step = 4096 := by simpa using hstep
    have h0 : r + 1 - step = 0 := by omega
    simp only [psWin, h0, Nat.Ico_zero_eq_range]
  | rem + 1, step, hstep, hrem => by
    unfold prefixSum64Aux
    rw [Bmor10797aConv.forceN_eq]
    dsimp only
    rw [prefixSum64Step_eq f hf step]
    have hrec := prefixSum64Aux_eq f hf rem (2 * step)
      (by rw [hstep, show 12 - rem = (12 - (rem + 1)) + 1 by omega, pow_succ']) (by omega)
    simpa [nat_mul_eq] using hrec


private theorem psWin_one (f : ℕ → ℕ) : psWin f 1 = f := by
  funext r
  simp [psWin, Nat.add_sub_cancel]


def checkBaseBlocksAux (base phiBase dLo dHi copMask : ℕ) (wMasks : List (ℕ × ℕ × ℕ))
    (mask4096 maskL rep64 bias62 signMask phiRamp : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, j0, acc0 =>
    Bmor10797aConv.forceN j0 fun j0 =>
    Bmor10797aConv.forceN acc0 fun acc0 =>
    Bmor10797aConv.forceN (Nat.land (Nat.shiftRight copMask j0) mask4096) fun bits =>
    Bmor10797aConv.forceN (applyFastWiden wMasks bits) fun w =>
    Bmor10797aConv.forceN (prefixSum64Aux maskL 12 1 w) fun P =>
    Bmor10797aConv.forceN (Nat.mul base P) fun baseP =>
    let loNeg := Nat.add (Nat.mul (Nat.mul phiBase j0) rep64) phiRamp
    let loPos := Nat.add (Nat.mul (Nat.add (Nat.mul base acc0) dLo) rep64) baseP
    let hiNeg := Nat.add (Nat.mul (Nat.mul base acc0) rep64) baseP
    let hiPos := Nat.add (Nat.mul (Nat.add (Nat.mul phiBase j0) dHi) rep64) phiRamp
    let lastOk :=
      if rem == 0 then
        Nat.blt j0 base &&
        Nat.beq (Nat.add acc0 (Nat.land (Nat.shiftRight P (Nat.mul 64 (Nat.sub (Nat.sub base 1) j0))) (Nat.sub (Nat.shiftLeft 1 64) 1))) phiBase
      else true
    allLeW signMask loNeg loPos &&
    allLeW signMask hiNeg hiPos &&
    lastOk &&
    checkBaseBlocksAux base phiBase dLo dHi copMask wMasks mask4096 maskL rep64 bias62 signMask phiRamp rem
      (Nat.add j0 4096) (Nat.add acc0 (Nat.shiftRight P (Nat.mul 64 4095)))


def forceTriples : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → Bool) → Bool
  | [], f => f []
  | (a, b, c) :: rest, f =>
    Bmor10797aConv.forceN a fun a => Bmor10797aConv.forceN b fun b => Bmor10797aConv.forceN c fun c =>
    forceTriples rest fun rest' => f ((a, b, c) :: rest')


theorem forceTriples_eq : ∀ (xs : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → Bool), forceTriples xs f = f xs
  | [], _ => rfl
  | (a, b, c) :: rest, f => by
    unfold forceTriples
    rw [Bmor10797aConv.forceN_eq, Bmor10797aConv.forceN_eq, Bmor10797aConv.forceN_eq, forceTriples_eq rest]


def checkBaseFast (ps : List ℕ) (base phiBase dLo dHi : ℕ) : Bool :=
  let numBlocks := Nat.div (Nat.add base 4095) 4096
  let nPad := Nat.mul 4096 numBlocks
  checkBasePrimes base ps &&
  Nat.blt 1 base && Nat.blt base (Nat.shiftLeft 1 20) &&
  Nat.ble phiBase base &&
  Nat.blt dLo (Nat.shiftLeft 1 40) && Nat.blt dHi (Nat.shiftLeft 1 40) &&
  Nat.blt 0 numBlocks && Nat.blt numBlocks (Nat.shiftLeft 1 12) &&
  Bmor10797aConv.forceN (Nat.sub (Nat.shiftLeft 1 nPad) 1) fun maskN =>
  Bmor10797aConv.forceN (Nat.xor (Nat.land (sieveMaskAux nPad ps 0) maskN) maskN) fun copMask =>
  forceTriples (mkFastWidenMasksAux 1 64 12 12) fun wMasks =>
  Bmor10797aConv.forceN (Nat.sub (Nat.shiftLeft 1 4096) 1) fun mask4096 =>
  Bmor10797aConv.forceN (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) fun maskL =>
  Bmor10797aConv.forceN (Bmor10797aConv.fastOnes 64 4096) fun rep64 =>
  Bmor10797aConv.forceN (prefixSum64Aux maskL 12 1 rep64) fun ramp64 =>
  Bmor10797aConv.forceN (Nat.shiftLeft 1 62) fun bias62 =>
  Bmor10797aConv.forceN (Nat.mul bias62 rep64) fun signMask =>
  Bmor10797aConv.forceN (Nat.mul phiBase ramp64) fun phiRamp =>
  checkBaseBlocksAux base phiBase dLo dHi copMask wMasks mask4096 maskL rep64 bias62 signMask phiRamp numBlocks 0 0


private theorem pBase_step_diff (base j0 r : ℕ) :
    pBase base (j0 + (r + 1)) = pBase base j0 + ∑ i ∈ Finset.range (r + 1), if (j0 + i).Coprime base then 1 else 0 := by
  unfold pBase
  rw [Finset.sum_range_add]


private theorem checkBaseBlocksAux_sound (base phiBase dLo dHi copMask : ℕ)
    (hb1 : 1 < base) (hb_lt : base < 2 ^ 20) (hphi : phiBase ≤ base) (hdLo : dLo < 2 ^ 40) (hdHi : dHi < 2 ^ 40)
    (nPad : ℕ) (hnPad_lo : base ≤ nPad) (hnPad_hi : nPad < base + 4096)
    (hcop : ∀ j < nPad, copMask.testBit j = decide (j.Coprime base)) :
    ∀ rem j0 acc0,
      j0 + 4096 * rem = nPad →
      rem = 0 ∨ j0 < base →
      j0 ≤ base →
      acc0 = pBase base j0 →
      checkBaseBlocksAux base phiBase dLo dHi copMask (mkFastWidenMasksAux 1 64 12 12)
        (Nat.sub (Nat.shiftLeft 1 4096) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1)
        (Bmor10797aConv.fastOnes 64 4096) (Nat.shiftLeft 1 62)
        (Nat.mul (Nat.shiftLeft 1 62) (Bmor10797aConv.fastOnes 64 4096))
        (Nat.mul phiBase (prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1 (Bmor10797aConv.fastOnes 64 4096)))
        rem j0 acc0 = true →
      (rem = 0 ∨ (pBase base base = phiBase ∧
        ∀ t, j0 ≤ t → t < base →
          phiBase * (t + 1) ≤ base * pBase base (t + 1) + dLo ∧
          base * pBase base (t + 1) ≤ phiBase * (t + 1) + dHi))
  | 0, _, _, _, _, _, _, _ => Or.inl rfl
  | rem + 1, j0, acc0, hpad, hrem_nz, hj0_le, hacc0, hchk => by
    right
    unfold checkBaseBlocksAux at hchk
    simp only [Bmor10797aConv.forceN_eq, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hlo_ok, hhi_ok⟩, hlast_ok⟩, hrec_ok⟩
    have hj0_lt : j0 < base := by
      rcases hrem_nz with h0 | hlt
      · exact absurd h0 (Nat.succ_ne_zero _)
      · exact hlt
    have hrem0_le : rem = 0 → base ≤ j0 + 4096 ∧ base - 1 - j0 < 4096 := fun h0 => by
      have hpad0 : j0 + 4096 = nPad := by subst h0; simpa using hpad
      exact ⟨by omega, by omega⟩
    have hrem_nz_lt : rem ≠ 0 → j0 + 4096 < base ∧ j0 + 4096 + 4096 * rem = nPad := fun hne => by
      have hr1 : 1 ≤ rem := Nat.pos_of_ne_zero hne
      have hr4096 : 4096 ≤ 4096 * rem := Nat.le_mul_of_pos_right 4096 hr1
      have hpad1 : j0 + 4096 + 4096 * rem = nPad := by
        calc j0 + 4096 + 4096 * rem = j0 + 4096 * (rem + 1) := by ring
          _ = nPad := hpad
      exact ⟨by omega, hpad1⟩
    let bfn : ℕ → ℕ := fun r => if (j0 + r).Coprime base then 1 else 0
    have hbfn_2 : ∀ r < 4096, bfn r < 2 ^ 1 := fun r _ => by dsimp [bfn]; split_ifs <;> omega
    have hbfn_sum : (∑ i ∈ Finset.range 4096, bfn i) < 2 ^ 64 := by
      have h1 : (∑ i ∈ Finset.range 4096, bfn i) ≤ ∑ _i ∈ Finset.range 4096, 1 :=
        Finset.sum_le_sum fun i _ => by dsimp [bfn]; split_ifs <;> omega
      have h2 : (∑ _i ∈ Finset.range 4096, 1) = 4096 := by simp
      omega
    have hbits : Nat.land (Nat.shiftRight copMask j0) (Nat.sub (Nat.shiftLeft 1 4096) 1) =
        word (2 ^ 1) 4096 bfn := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [nat_land_eq, nat_sub_eq, nat_shl_eq', one_mul, Nat.and_two_pow_sub_one_eq_mod,
        Nat.testBit_mod_two_pow, nat_shr_eq, Nat.testBit_shiftRight,
        Bmor10797aCore.word_testBit 1 4096 bfn hbfn_2 t]
      by_cases ht : t < 4096
      · have h4k : 4096 ≤ 4096 * (rem + 1) := Nat.le_mul_of_pos_right 4096 (Nat.succ_pos rem)
        have hjt : j0 + t < nPad := by omega
        have htb := hcop (j0 + t) hjt
        rw [one_mul, if_pos ht, decide_eq_true ht, Bool.true_and, Nat.div_one, Nat.mod_one, htb]
        dsimp [bfn]
        by_cases hc : (j0 + t).Coprime base
        · rw [decide_eq_true hc, if_pos hc]; decide
        · rw [decide_eq_false hc, if_neg hc]; decide
      · simp [ht]
    have hw : applyFastWiden (mkFastWidenMasksAux 1 64 12 12) (word (2 ^ 1) 4096 bfn) =
        word (2 ^ 64) 4096 bfn := by
      rw [applyFastWiden_eq, show Bmor10797aConv.widenLoop 1 64 12 12 _ = Bmor10797aConv.widenWord 1 64 12 _ from rfl]
      exact Bmor10797aConv.widenWord_eq 1 64 12 (word (2 ^ 1) 4096 bfn) bfn (by decide) (by simpa using hbfn_2) rfl
    have hP : prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1 (word (2 ^ 64) 4096 bfn) =
        word (2 ^ 64) 4096 (fun r => ∑ i ∈ Finset.range (r + 1), bfn i) := by
      have hp1 := prefixSum64Aux_eq bfn hbfn_sum 12 1 (by simp) (le_refl 12)
      simpa [psWin_one] using hp1
    have hrep64 : Bmor10797aConv.fastOnes 64 4096 = word (2 ^ 64) 4096 (fun _ => 1) :=
      Bmor10797aConv.fastOnes_eq 64 4096
    have hramp64 : prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1 (Bmor10797aConv.fastOnes 64 4096) =
        word (2 ^ 64) 4096 (fun r => r + 1) := by
      rw [hrep64]
      have h1sum : (∑ _i ∈ Finset.range 4096, 1) < 2 ^ 64 := by simp
      have hp1 := prefixSum64Aux_eq (fun _ => 1) h1sum 12 1 (by simp) (le_refl 12)
      simpa [psWin_one] using hp1
    have hsign : Nat.mul (Nat.shiftLeft 1 62) (Bmor10797aConv.fastOnes 64 4096) =
        word (2 ^ 64) 4096 (fun _ => 2 ^ 62) := by
      rw [nat_mul_eq, nat_shl_eq', one_mul, mul_comm]
      exact word_const_mul 64 4096 (2 ^ 62)
    let g : ℕ → ℕ := fun r => ∑ i ∈ Finset.range (r + 1), bfn i
    have hg_le : ∀ r < 4096, g r ≤ r + 1 := fun r _ => by
      dsimp [g]
      calc ∑ i ∈ Finset.range (r + 1), bfn i ≤ ∑ _i ∈ Finset.range (r + 1), 1 :=
            Finset.sum_le_sum fun i _ => by dsimp [bfn]; split_ifs <;> omega
        _ = r + 1 := by simp
    have hacc0_le : acc0 ≤ j0 := by
      rw [hacc0]; unfold pBase
      calc ∑ i ∈ Finset.range j0, (if i.Coprime base then 1 else 0) ≤ ∑ _i ∈ Finset.range j0, 1 :=
            Finset.sum_le_sum fun i _ => by split_ifs <;> omega
        _ = j0 := by simp
    have hloNeg_eq : Nat.add (Nat.mul (Nat.mul phiBase j0) (Bmor10797aConv.fastOnes 64 4096))
        (Nat.mul phiBase (prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1 (Bmor10797aConv.fastOnes 64 4096))) =
        word (2 ^ 64) 4096 (fun r => phiBase * (j0 + r + 1)) := by
      rw [hramp64, hrep64, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq]
      rw [show phiBase * j0 * word (2 ^ 64) 4096 (fun _ => 1) = word (2 ^ 64) 4096 (fun _ => phiBase * j0) by
        simp [word, Finset.mul_sum, mul_assoc]]
      rw [show phiBase * word (2 ^ 64) 4096 (fun r => r + 1) = word (2 ^ 64) 4096 (fun r => phiBase * (r + 1)) by
        simp [word, Finset.mul_sum, mul_assoc]]
      rw [word_add]
      apply word_congr; intro r _; ring
    have hloPos_eq : Nat.add (Nat.mul (Nat.add (Nat.mul base acc0) dLo) (Bmor10797aConv.fastOnes 64 4096))
        (Nat.mul base (prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1 (applyFastWiden (mkFastWidenMasksAux 1 64 12 12) (Nat.land (Nat.shiftRight copMask j0) (Nat.sub (Nat.shiftLeft 1 4096) 1))))) =
        word (2 ^ 64) 4096 (fun r => base * (acc0 + g r) + dLo) := by
      rw [hbits, hw, hP, hrep64, nat_add_eq, nat_mul_eq, nat_add_eq, nat_mul_eq, nat_mul_eq]
      rw [show (base * acc0 + dLo) * word (2 ^ 64) 4096 (fun _ => 1) = word (2 ^ 64) 4096 (fun _ => base * acc0 + dLo) by
        simp [word, Finset.mul_sum, mul_assoc]]
      rw [show base * word (2 ^ 64) 4096 g = word (2 ^ 64) 4096 (fun r => base * g r) by
        simp [word, Finset.mul_sum, mul_assoc]]
      rw [word_add]
      apply word_congr; intro r _; ring
    have hhiNeg_eq : Nat.add (Nat.mul (Nat.mul base acc0) (Bmor10797aConv.fastOnes 64 4096))
        (Nat.mul base (prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1 (applyFastWiden (mkFastWidenMasksAux 1 64 12 12) (Nat.land (Nat.shiftRight copMask j0) (Nat.sub (Nat.shiftLeft 1 4096) 1))))) =
        word (2 ^ 64) 4096 (fun r => base * (acc0 + g r)) := by
      rw [hbits, hw, hP, hrep64, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq]
      rw [show base * acc0 * word (2 ^ 64) 4096 (fun _ => 1) = word (2 ^ 64) 4096 (fun _ => base * acc0) by
        simp [word, Finset.mul_sum, mul_assoc]]
      rw [show base * word (2 ^ 64) 4096 g = word (2 ^ 64) 4096 (fun r => base * g r) by
        simp [word, Finset.mul_sum, mul_assoc]]
      rw [word_add]
      apply word_congr; intro r _; ring
    have hhiPos_eq : Nat.add (Nat.mul (Nat.add (Nat.mul phiBase j0) dHi) (Bmor10797aConv.fastOnes 64 4096))
        (Nat.mul phiBase (prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1 (Bmor10797aConv.fastOnes 64 4096))) =
        word (2 ^ 64) 4096 (fun r => phiBase * (j0 + r + 1) + dHi) := by
      rw [hramp64, hrep64, nat_add_eq, nat_mul_eq, nat_add_eq, nat_mul_eq, nat_mul_eq]
      rw [show (phiBase * j0 + dHi) * word (2 ^ 64) 4096 (fun _ => 1) = word (2 ^ 64) 4096 (fun _ => phiBase * j0 + dHi) by
        simp [word, Finset.mul_sum, mul_assoc]]
      rw [show phiBase * word (2 ^ 64) 4096 (fun r => r + 1) = word (2 ^ 64) 4096 (fun r => phiBase * (r + 1)) by
        simp [word, Finset.mul_sum, mul_assoc]]
      rw [word_add]
      apply word_congr; intro r _; ring
    have h2_42_lt_62 : 2 ^ 42 < 2 ^ 62 := by decide
    have h2_20 : 2 ^ 20 = 1048576 := by decide
    have h2_41 : 2 ^ 41 = 2199023255552 := by decide
    have h2_42 : 2 ^ 42 = 4398046511104 := by decide
    have h2_40 : 2 ^ 40 = 1099511627776 := by decide
    have hphi_lt62 : ∀ r < 4096, phiBase * (j0 + r + 1) < 2 ^ 62 := fun r hr => by
      have hm : phiBase * (j0 + r + 1) ≤ (2 ^ 20) * (2 ^ 20 + 4096) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hm2 : (2 ^ 20) * (2 ^ 20 + 4096) < 2 ^ 42 := by rw [h2_20, h2_42]; omega
      omega
    have hbase_lt62 : ∀ r < 4096, base * (acc0 + g r) + dLo < 2 ^ 62 := fun r hr => by
      have hgr := hg_le r hr
      have hm : base * (acc0 + g r) ≤ (2 ^ 20) * (2 ^ 20 + 4096) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hm2 : (2 ^ 20) * (2 ^ 20 + 4096) < 2 ^ 41 := by rw [h2_20, h2_41]; omega
      have hdl : dLo < 2 ^ 40 := hdLo
      have h4142 : 2 ^ 41 + 2 ^ 40 < 2 ^ 42 := by rw [h2_40, h2_41, h2_42]; omega
      omega
    have hbase0_lt62 : ∀ r < 4096, base * (acc0 + g r) < 2 ^ 62 := fun r hr => by
      have := hbase_lt62 r hr; omega
    have hphiD_lt62 : ∀ r < 4096, phiBase * (j0 + r + 1) + dHi < 2 ^ 62 := fun r hr => by
      have hm : phiBase * (j0 + r + 1) ≤ (2 ^ 20) * (2 ^ 20 + 4096) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hm2 : (2 ^ 20) * (2 ^ 20 + 4096) < 2 ^ 41 := by rw [h2_20, h2_41]; omega
      have hdh : dHi < 2 ^ 40 := hdHi
      have h4142 : 2 ^ 41 + 2 ^ 40 < 2 ^ 42 := by rw [h2_40, h2_41, h2_42]; omega
      omega
    have hlo_lanes := allLeW_sound 64 62 4096 _ _ _
      (fun r => phiBase * (j0 + r + 1)) (fun r => base * (acc0 + g r) + dLo)
      (by decide) hsign hloNeg_eq hloPos_eq hphi_lt62 hbase_lt62 hlo_ok
    have hhi_lanes := allLeW_sound 64 62 4096 _ _ _
      (fun r => base * (acc0 + g r)) (fun r => phiBase * (j0 + r + 1) + dHi)
      (by decide) hsign hhiNeg_eq hhiPos_eq hbase0_lt62 hphiD_lt62 hhi_ok
    have hg_lt64 : ∀ r < 4096, g r < 2 ^ 64 := fun r hr => by
      have := hg_le r hr
      have h4096_64 : 4096 < 2 ^ 64 := by decide
      omega
    have hacc_next : Nat.add acc0 (Nat.shiftRight (prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1
        (applyFastWiden (mkFastWidenMasksAux 1 64 12 12) (Nat.land (Nat.shiftRight copMask j0) (Nat.sub (Nat.shiftLeft 1 4096) 1)))) (Nat.mul 64 4095)) =
        pBase base (j0 + 4096) := by
      rw [nat_add_eq, nat_shr_eq, nat_mul_eq, hbits, hw, hP]
      have hdiv := (word_mod_div (2 ^ 64) 4095 4096 g (Nat.two_pow_pos 64) hg_lt64 (by decide)).2
      rw [← pow_mul, ← Nat.shiftRight_eq_div_pow] at hdiv
      rw [hdiv, show 4096 - 4095 = 1 by decide]
      simp only [word, Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero]
      have hg4095 : g (4095 + 0) = ∑ i ∈ Finset.range (4095 + 1), bfn i := by dsimp [g]
      rw [hg4095, hacc0, ← pBase_step_diff base j0 4095]
    have hblock : ∀ t, j0 ≤ t → t < min base (j0 + 4096) →
        phiBase * (t + 1) ≤ base * pBase base (t + 1) + dLo ∧
        base * pBase base (t + 1) ≤ phiBase * (t + 1) + dHi := fun t ht1 ht2 => by
      have hr_lt : t - j0 < 4096 := by omega
      have h1 := hlo_lanes (t - j0) hr_lt
      have h2 := hhi_lanes (t - j0) hr_lt
      have heq1 : j0 + (t - j0) + 1 = t + 1 := by omega
      have heq2 : acc0 + g (t - j0) = pBase base (t + 1) := by
        rw [hacc0]
        dsimp [g]
        rw [← pBase_step_diff base j0 (t - j0), show j0 + (t - j0 + 1) = t + 1 by omega]
      rw [heq1] at h1 h2
      rw [heq2] at h1 h2
      exact ⟨h1, h2⟩
    by_cases hrem0 : rem = 0
    · obtain ⟨hbase_le_end, hlast_r_lt⟩ := hrem0_le hrem0
      subst hrem0
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq,
        nat_add_eq, nat_land_eq, nat_shr_eq, nat_mul_eq, nat_sub_eq] at hlast_ok
      rcases hlast_ok with ⟨_, hphi_eq⟩
      have hlast_lane : (Nat.shiftRight (prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1
          (applyFastWiden (mkFastWidenMasksAux 1 64 12 12)
            (Nat.land (Nat.shiftRight copMask j0) (Nat.sub (Nat.shiftLeft 1 4096) 1)))) (Nat.mul 64 (base - 1 - j0))) &&&
          ((Nat.sub (Nat.shiftLeft 1 64) 1)) = g (base - 1 - j0) := by
        rw [nat_shr_eq, nat_mul_eq, hbits, hw, hP, nat_sub_eq, nat_shl_eq', one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Bmor10797aConv.lane_word 64 4096 g hg_lt64 hlast_r_lt
      change _ + (((Nat.shiftRight (prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1
          (applyFastWiden (mkFastWidenMasksAux 1 64 12 12)
            (Nat.land (Nat.shiftRight copMask j0) (Nat.sub (Nat.shiftLeft 1 4096) 1)))) (Nat.mul 64 (base - 1 - j0))) &&&
          ((Nat.sub (Nat.shiftLeft 1 64) 1)))) = _ at hphi_eq
      rw [hlast_lane] at hphi_eq
      have hpb_base : pBase base base = phiBase := by
        rw [← hphi_eq, hacc0]; dsimp [g]
        rw [← pBase_step_diff base j0 (base - 1 - j0)]
        have hsum_eq : j0 + (base - 1 - j0 + 1) = base := by omega
        rw [hsum_eq]
      exact ⟨hpb_base, fun t ht1 ht2 => hblock t ht1 (lt_min ht2 (ht2.trans_le hbase_le_end))⟩
    · obtain ⟨hj_next_lt, hpad_next⟩ := hrem_nz_lt hrem0
      have hrec := checkBaseBlocksAux_sound base phiBase dLo dHi copMask hb1 hb_lt hphi hdLo hdHi
        nPad hnPad_lo hnPad_hi hcop
        rem (Nat.add j0 4096) (Nat.add acc0 (Nat.shiftRight (prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1
          (applyFastWiden (mkFastWidenMasksAux 1 64 12 12) (Nat.land (Nat.shiftRight copMask j0) (Nat.sub (Nat.shiftLeft 1 4096) 1)))) (Nat.mul 64 4095)))
        (by rw [nat_add_eq]; exact hpad_next)
        (Or.inr (by rw [nat_add_eq]; exact hj_next_lt))
        (by rw [nat_add_eq]; exact hj_next_lt.le)
        hacc_next
        hrec_ok
      rcases hrec with hr0 | ⟨hpb_eq, hrec_b⟩
      · exact absurd hr0 hrem0
      · refine ⟨hpb_eq, fun t ht1 ht2 => ?_⟩
        by_cases ht_blk : t < j0 + 4096
        · exact hblock t ht1 (lt_min ht2 ht_blk)
        · exact hrec_b t (Nat.le_of_not_lt ht_blk) ht2


theorem baseBounds_of_checkBaseFast (ps : List ℕ) (base phiBase dLo dHi : ℕ)
    (h : checkBaseFast ps base phiBase dLo dHi = true) :
    BaseBounds base phiBase dLo dHi := by
  unfold checkBaseFast at h
  dsimp only at h
  simp only [Bmor10797aConv.forceN_eq, forceTriples_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
    nat_div_eq, nat_add_eq, nat_mul_eq, and_assoc] at h
  rcases h with ⟨hpr, hb1, hb_lt, hphi, hdLo, hdHi, hnum_pos, hnum_lt, hTail⟩
  have hsh20 : Nat.shiftLeft 1 20 = 2 ^ 20 := by rw [nat_shl_eq', one_mul]
  have hsh40 : Nat.shiftLeft 1 40 = 2 ^ 40 := by rw [nat_shl_eq', one_mul]
  have hsh12 : Nat.shiftLeft 1 12 = 2 ^ 12 := by rw [nat_shl_eq', one_mul]
  rw [hsh20] at hb_lt
  rw [hsh40] at hdLo hdHi
  obtain ⟨hprod, hprimes⟩ := checkBasePrimes_sound ps base hpr
  have hps_gt1 : ∀ p ∈ ps, 1 < p := fun p hp => (hprimes p hp).one_lt
  let numBlocks := (base + 4095) / 4096
  let nPad := 4096 * numBlocks
  have hcop_mask : ∀ j < nPad,
      (Nat.xor (Nat.land (sieveMaskAux nPad ps 0) (Nat.sub (Nat.shiftLeft 1 nPad) 1))
        (Nat.sub (Nat.shiftLeft 1 nPad) 1)).testBit j = decide (j.Coprime base) := fun j hj => by
    have hm : (Nat.sub (Nat.shiftLeft 1 nPad) 1).testBit j = true := by
      rw [nat_sub_eq, nat_shl_eq', one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
    change (((sieveMaskAux nPad ps 0 &&& (Nat.sub (Nat.shiftLeft 1 nPad) 1)) ^^^ (Nat.sub (Nat.shiftLeft 1 nPad) 1))).testBit j = _
    rw [Nat.testBit_xor, Nat.testBit_and, hm, Bool.and_true,
      testBit_sieveMaskAux nPad ps 0 j hps_gt1 hj, Nat.zero_testBit, Bool.false_or]
    have hc_iff := coprime_prod_iff ps j hprimes
    rw [← hprod] at hc_iff
    by_cases hcj : j.Coprime base
    · have hnex : ¬ ∃ p ∈ ps, p ∣ j := by push_neg; exact hc_iff.mp hcj
      rw [decide_eq_true hcj, decide_eq_false hnex]; rfl
    · have hex : ∃ p ∈ ps, p ∣ j := by
        by_contra hnot; apply hcj; rw [hc_iff]; intro p hp; exact fun hd => hnot ⟨p, hp, hd⟩
      rw [decide_eq_false hcj, decide_eq_true hex]; rfl
  have hnPad_lo : base ≤ nPad := by
    dsimp [nPad, numBlocks]
    have hdm := Nat.div_add_mod (base + 4095) 4096
    have hmlt : (base + 4095) % 4096 < 4096 := Nat.mod_lt _ (by decide)
    omega
  have hnPad_hi : nPad < base + 4096 := by
    dsimp [nPad, numBlocks]
    have hml : 4096 * ((base + 4095) / 4096) ≤ base + 4095 := Nat.mul_div_le (base + 4095) 4096
    omega
  have hblk_res := checkBaseBlocksAux_sound base phiBase dLo dHi _
    hb1 hb_lt hphi hdLo hdHi nPad hnPad_lo hnPad_hi hcop_mask numBlocks 0 0
    (by simp [nPad]) (Or.inr (by omega)) (Nat.zero_le _) (by simp [pBase]) hTail
  rcases hblk_res with h0 | ⟨hbase_eq, hband⟩
  · omega
  · refine ⟨hbase_eq, fun m => ?_⟩
    have hdm : (m / base) * base + m % base = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m base
    have hm_eq : pBase base m = (m / base) * phiBase + pBase base (m % base) := by
      conv_lhs => rw [← hdm]
      exact pBase_mul_add base phiBase (m / base) (m % base) hbase_eq
    have hr_lt : m % base < base := Nat.mod_lt m (by omega)
    have hr_bnd : phiBase * (m % base) ≤ base * pBase base (m % base) + dLo ∧
        base * pBase base (m % base) ≤ phiBase * (m % base) + dHi := by
      cases hr : m % base with
      | zero => simp [pBase]
      | succ t => exact hband t (Nat.zero_le t) (by omega)
    rw [hm_eq]
    have h1 : base * (m / base) + m % base = m := Nat.div_add_mod m base
    have hdm1 : phiBase * m = base * ((m / base) * phiBase) + phiBase * (m % base) := by
      conv_lhs => rw [← h1]
      ring
    have hdm2 : base * ((m / base) * phiBase + pBase base (m % base)) =
        base * ((m / base) * phiBase) + base * pBase base (m % base) := by ring
    rw [hdm1, hdm2]
    omega


theorem checkDensityCfg_sound {q base phiBase dLo dHi inv wd W errNum E0 D : ℕ}
    {pDiv pExtra : List ℕ}
    (hBase : BaseBounds base phiBase dLo dHi)
    (hok : checkDensityCfg q base phiBase dLo dHi inv wd W pDiv pExtra errNum E0 D = true) :
    ∃ E : ℝ,
      wheel ∣ W ∧
      (∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel)) ∧
      q ∣ W ^ 6 ∧
      ErrorBound q W ((phiWheel : ℝ) / wd) E ∧
      0 ≤ E ∧
      4 * E + 3 * (E0 : ℝ) ≤ 3 * (D : ℝ) := by
  unfold checkDensityCfg at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq,
    nat_mod_eq, nat_mul_eq, nat_add_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq1, hbase⟩, hwd⟩, hW1⟩, hinv⟩, hW_eq⟩, hq_W6⟩, hk_dvd⟩, hw_W⟩, hpEx⟩, herr⟩, hrho⟩, hD_ok⟩ := hok
  have hper_b := periodOK_of_inv_univ_of_bounds q base phiBase dLo dHi inv (by omega) hbase hinv hBase
  have hper_s := periodOK_sound (q := q) (base := base) (phiBase := phiBase) (errNum := q * (dLo + dHi + phiBase)) hq1 hper_b
  rw [← herr] at hper_s
  obtain ⟨hc_q, hc_b, hpair⟩ := checkPrimeListCop_sound q base pExtra hpEx
  have hqb_pos : (0 : ℝ) < (q : ℝ) * base := by positivity
  have herr_ge_phi : phiBase ≤ errNum := by
    rw [herr]
    have : phiBase ≤ dLo + dHi + phiBase := Nat.le_add_left _ _
    exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hE0_rho : (phiBase : ℝ) / ((q : ℝ) * base) ≤ (errNum : ℝ) / ((q : ℝ) * base) :=
    div_le_div_of_nonneg_right (by exact_mod_cast herr_ge_phi) hqb_pos.le
  have hEb := errorBound_list hq1 pExtra base hc_q hc_b hpair (by positivity) hE0_rho hper_s
  have hEbW := Bmor10797aCore.Density.errorBound_mul_dvd_q (Nat.dvd_of_mod_eq_zero hk_dvd) hEb
  rw [hw_W] at hEbW
  have hrho_eq : ((phiBase : ℝ) / ((q : ℝ) * base)) *
      (pExtra.map (fun p : ℕ => ((p : ℝ) - 1) / p)).prod = (phiWheel : ℝ) / wd := by
    have hprod_pos : (pExtra.prod : ℝ) ≠ 0 := by
      have : 0 < pExtra.prod := List.prod_pos fun p hp => (hc_q p hp).1.pos
      exact_mod_cast this.ne'
    have hwd_ne : (wd : ℝ) ≠ 0 := by exact_mod_cast hwd.ne'
    have hmap_eq : (pExtra.map (fun p : ℕ => ((p : ℝ) - 1) / p)).prod =
        (((pExtra.map (fun p => Nat.sub p 1)).prod : ℕ) : ℝ) / (pExtra.prod : ℝ) :=
      prod_sub_one_div pExtra (fun p hp => (hc_q p hp).1.one_lt.le) (fun p hp => by exact_mod_cast (hc_q p hp).1.pos.ne')
    rw [hmap_eq]
    have hrho_r : (phiBase : ℝ) * ((pExtra.map (fun p => Nat.sub p 1)).prod : ℕ) * wd =
        (phiWheel : ℝ) * q * (base * pExtra.prod) := by exact_mod_cast hrho
    field_simp [hqb_pos.ne', hprod_pos, hwd_ne]
    linarith only [hrho_r]
  rw [hrho_eq] at hEbW
  have hWdvd : wheel ∣ W ∧ (∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel)) := by
    rcases hW_eq with rfl | rfl
    · exact ⟨dvd_refl _, fun _ _ => Iff.rfl⟩
    · exact ⟨dvd_mul_right _ _, fun n hn => by rw [Nat.coprime_mul_iff_right]; exact and_iff_left hn⟩
  have hE0_nn : 0 ≤ (((2 ^ pExtra.length : ℕ) : ℝ) * ((errNum : ℝ) / ((q : ℝ) * base))) := by positivity
  have hD_le : 4 * (((2 ^ pExtra.length : ℕ) : ℝ) * ((errNum : ℝ) / ((q : ℝ) * base))) + 3 * (E0 : ℝ) ≤ 3 * (D : ℝ) := by
    have hD_r : 4 * ((2 ^ pExtra.length : ℕ) : ℝ) * (errNum : ℝ) + 3 * (E0 : ℝ) * ((q : ℝ) * base) ≤
        3 * (D : ℝ) * ((q : ℝ) * base) := by exact_mod_cast hD_ok
    rw [show 4 * (((2 ^ pExtra.length : ℕ) : ℝ) * ((errNum : ℝ) / ((q : ℝ) * base))) + 3 * (E0 : ℝ) =
        (4 * ((2 ^ pExtra.length : ℕ) : ℝ) * (errNum : ℝ) + 3 * (E0 : ℝ) * ((q : ℝ) * base)) / ((q : ℝ) * base) by
      field_simp [hqb_pos.ne']]
    exact (div_le_iff₀ hqb_pos).mpr (by linarith only [hD_r])
  exact ⟨_, hWdvd.1, hWdvd.2, Nat.dvd_of_mod_eq_zero hq_W6, hEbW, hE0_nn, hD_le⟩


-- ============================================================
-- Stack-safe sortedK Period Checker
-- ============================================================

def popCheckKBlock (phiBase base dLo dHi q errNum j0 acc0 P mask64 : ℕ) :
    List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [] => some []
  | (k0, a) :: rest =>
    if Nat.blt k0 (Nat.add j0 4096) then
      if Nat.ble j0 k0 && Nat.blt k0 base then
        let accK :=
          if Nat.beq k0 j0 then acc0
          else Nat.add acc0 (Nat.land (Nat.shiftRight P (Nat.mul 64 (Nat.sub (Nat.sub k0 j0) 1))) mask64)
        if checkPairK phiBase base dLo dHi q errNum k0 accK k0 a then
          popCheckKBlock phiBase base dLo dHi q errNum j0 acc0 P mask64 rest
        else none
      else none
    else some ((k0, a) :: rest)


private theorem popCheckKBlock_ok (phiBase base dLo dHi q errNum j0 acc0 P : ℕ)
    (bfn : ℕ → ℕ) (g : ℕ → ℕ)
    (hacc0 : acc0 = pBase base j0)
    (hg_eq : ∀ r < 4096, g r = ∑ i ∈ Finset.range (r + 1), bfn i)
    (hbfn_sum : (∑ i ∈ Finset.range 4096, bfn i) < 2 ^ 64)
    (hP : P = word (2 ^ 64) 4096 g)
    (hpBase_diff : ∀ r < 4096, pBase base (j0 + (r + 1)) = pBase base j0 + g r) :
    ∀ ks ks',
      popCheckKBlock phiBase base dLo dHi q errNum j0 acc0 P (Nat.sub (Nat.shiftLeft 1 64) 1) ks = some ks' →
      ∀ p ∈ ks, p ∈ ks' ∨
        (p.1 < base ∧ j0 ≤ p.1 ∧ p.1 < j0 + 4096 ∧
         phiBase * p.2 + q * (base * pBase base p.1 + dLo) ≤ q * (phiBase * p.1) + errNum ∧
         q * (phiBase * p.1 + dHi + phiBase) ≤ q * (base * pBase base p.1) + phiBase * p.2 + errNum)
  | [], ks', _, _, hp => by simp at hp
  | (k0, a) :: rest, ks', hpop, p, hp => by
    unfold popCheckKBlock at hpop
    by_cases hlt : k0 < j0 + 4096
    · have hlt_b : Nat.blt k0 (Nat.add j0 4096) = true := Nat.blt_eq.mpr (by rw [nat_add_eq]; exact hlt)
      rw [ite_eq_left hlt_b] at hpop
      by_cases hrng : j0 ≤ k0 ∧ k0 < base
      · have hrng_b : (Nat.ble j0 k0 && Nat.blt k0 base) = true := by
          simp [Nat.ble_eq, Nat.blt_eq, hrng]
        rw [ite_eq_left hrng_b] at hpop
        let accK :=
          if Nat.beq k0 j0 then acc0
          else Nat.add acc0 (Nat.land (Nat.shiftRight P (Nat.mul 64 (Nat.sub (Nat.sub k0 j0) 1))) (Nat.sub (Nat.shiftLeft 1 64) 1))
        have haccK_eq : accK = pBase base k0 := by
          dsimp [accK]
          by_cases hkj : k0 = j0
          · have hkjb : Nat.beq k0 j0 = true := Nat.beq_eq.mpr hkj
            rw [ite_eq_left hkjb, hacc0, hkj]
          · have hkjb : Nat.beq k0 j0 = false := by
              rw [Bool.eq_false_iff]; intro h; exact hkj (Nat.beq_eq.mp h)
            simp only [hkjb, Bool.false_eq_true, ↓reduceIte]
            let r := k0 - j0 - 1
            have hr_lt : r < 4096 := by omega
            have hg_lt64 : ∀ s < 4096, g s < 2 ^ 64 := fun s hs => by
              rw [hg_eq s hs]
              have hsub : Finset.range (s + 1) ⊆ Finset.range 4096 :=
                Finset.range_mono (by omega)
              exact (Finset.sum_le_sum_of_subset hsub).trans_lt hbfn_sum
            have hlane : Nat.land (Nat.shiftRight P (Nat.mul 64 (Nat.sub (Nat.sub k0 j0) 1))) (Nat.sub (Nat.shiftLeft 1 64) 1) = g r := by
              change Nat.land (P >>> (64 * r)) (2 ^ 64 - 1) = g r
              rw [nat_land_eq, Nat.and_two_pow_sub_one_eq_mod, hP]
              exact Bmor10797aConv.lane_word 64 4096 g hg_lt64 hr_lt
            change Nat.add acc0 (Nat.land (Nat.shiftRight P (Nat.mul 64 (Nat.sub (Nat.sub k0 j0) 1))) (Nat.sub (Nat.shiftLeft 1 64) 1)) = pBase base k0
            rw [nat_add_eq, hlane, hacc0, ← hpBase_diff r hr_lt]
            have hk_eq : j0 + (r + 1) = k0 := by omega
            rw [hk_eq]
        by_cases hcp : checkPairK phiBase base dLo dHi q errNum k0 accK k0 a = true
        · rw [ite_eq_left hcp] at hpop
          rcases List.mem_cons.mp hp with rfl | htl
          · right
            simp only [checkPairK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hcp
            rw [haccK_eq] at hcp
            exact ⟨hrng.2, hrng.1, hlt, hcp.1.2, hcp.2⟩
          · exact popCheckKBlock_ok phiBase base dLo dHi q errNum j0 acc0 P bfn g hacc0 hg_eq hbfn_sum hP hpBase_diff rest ks' hpop p htl
        · rw [ite_eq_right hcp] at hpop; cases hpop
      · have hrng_b : (Nat.ble j0 k0 && Nat.blt k0 base) = false := by
          rw [Bool.eq_false_iff]; intro h
          simp [Nat.ble_eq, Nat.blt_eq] at h; exact hrng h
        simp only [hrng_b, Bool.false_eq_true, ↓reduceIte] at hpop; cases hpop
    · have hlt_b : Nat.blt k0 (Nat.add j0 4096) = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [Nat.blt_eq, nat_add_eq] at h; exact hlt h
      simp only [hlt_b, Bool.false_eq_true, ↓reduceIte] at hpop
      injection hpop with hks'
      subst hks'
      left; exact hp


def checkSortedKBlocksAux (base phiBase dLo dHi q errNum copMask : ℕ) (wMasks : List (ℕ × ℕ × ℕ))
    (mask4096 maskL mask64 : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, ks => ks.isEmpty
  | rem + 1, j0, acc0, ks =>
    Bmor10797aConv.forceN j0 fun j0 =>
    Bmor10797aConv.forceN acc0 fun acc0 =>
    Bmor10797aConv.forceN (Nat.land (Nat.shiftRight copMask j0) mask4096) fun bits =>
    Bmor10797aConv.forceN (applyFastWiden wMasks bits) fun w =>
    Bmor10797aConv.forceN (prefixSum64Aux maskL 12 1 w) fun P =>
    match popCheckKBlock phiBase base dLo dHi q errNum j0 acc0 P mask64 ks with
    | none => false
    | some ks' =>
      checkSortedKBlocksAux base phiBase dLo dHi q errNum copMask wMasks mask4096 maskL mask64
        rem (Nat.add j0 4096) (Nat.add acc0 (Nat.shiftRight P (Nat.mul 64 4095))) ks'


private theorem checkSortedKBlocksAux_ok (base phiBase dLo dHi q errNum copMask nPad : ℕ)
    (hcop : ∀ j < nPad, copMask.testBit j = decide (j.Coprime base)) :
    ∀ rem j0 acc0 ks,
      j0 + 4096 * rem = nPad →
      acc0 = pBase base j0 →
      checkSortedKBlocksAux base phiBase dLo dHi q errNum copMask (mkFastWidenMasksAux 1 64 12 12)
        (Nat.sub (Nat.shiftLeft 1 4096) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1)
        (Nat.sub (Nat.shiftLeft 1 64) 1) rem j0 acc0 ks = true →
      ∀ p ∈ ks,
        p.1 < base ∧ j0 ≤ p.1 ∧
        phiBase * p.2 + q * (base * pBase base p.1 + dLo) ≤ q * (phiBase * p.1) + errNum ∧
        q * (phiBase * p.1 + dHi + phiBase) ≤ q * (base * pBase base p.1) + phiBase * p.2 + errNum
  | 0, _, _, ks, _, _, hchk, p, hp => by
    unfold checkSortedKBlocksAux at hchk
    cases ks with
    | nil => simp at hp
    | cons _ _ => simp at hchk
  | rem + 1, j0, acc0, ks, hpad, hacc0, hchk, p, hp => by
    unfold checkSortedKBlocksAux at hchk
    simp only [Bmor10797aConv.forceN_eq] at hchk
    let bfn : ℕ → ℕ := fun r => if (j0 + r).Coprime base then 1 else 0
    have hbfn_2 : ∀ r < 4096, bfn r < 2 ^ 1 := fun r _ => by dsimp [bfn]; split_ifs <;> omega
    have hbfn_sum : (∑ i ∈ Finset.range 4096, bfn i) < 2 ^ 64 := by
      have h1 : (∑ i ∈ Finset.range 4096, bfn i) ≤ ∑ _i ∈ Finset.range 4096, 1 :=
        Finset.sum_le_sum fun i _ => by dsimp [bfn]; split_ifs <;> omega
      have h2 : (∑ _i ∈ Finset.range 4096, 1) = 4096 := by simp
      omega
    have hbits : Nat.land (Nat.shiftRight copMask j0) (Nat.sub (Nat.shiftLeft 1 4096) 1) =
        word (2 ^ 1) 4096 bfn := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [nat_land_eq, nat_sub_eq, nat_shl_eq', one_mul, Nat.and_two_pow_sub_one_eq_mod,
        Nat.testBit_mod_two_pow, nat_shr_eq, Nat.testBit_shiftRight,
        Bmor10797aCore.word_testBit 1 4096 bfn hbfn_2 t]
      by_cases ht : t < 4096
      · have h4k : 4096 ≤ 4096 * (rem + 1) := Nat.le_mul_of_pos_right 4096 (Nat.succ_pos rem)
        have hjt : j0 + t < nPad := by omega
        have htb := hcop (j0 + t) hjt
        rw [one_mul, if_pos ht, decide_eq_true ht, Bool.true_and, Nat.div_one, Nat.mod_one, htb]
        dsimp [bfn]
        by_cases hc : (j0 + t).Coprime base
        · rw [decide_eq_true hc, if_pos hc]; decide
        · rw [decide_eq_false hc, if_neg hc]; decide
      · simp [ht]
    have hw : applyFastWiden (mkFastWidenMasksAux 1 64 12 12) (word (2 ^ 1) 4096 bfn) =
        word (2 ^ 64) 4096 bfn := by
      rw [applyFastWiden_eq, show Bmor10797aConv.widenLoop 1 64 12 12 _ = Bmor10797aConv.widenWord 1 64 12 _ from rfl]
      exact Bmor10797aConv.widenWord_eq 1 64 12 (word (2 ^ 1) 4096 bfn) bfn (by decide) (by simpa using hbfn_2) rfl
    let g : ℕ → ℕ := fun r => ∑ i ∈ Finset.range (r + 1), bfn i
    have hP : prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1 (word (2 ^ 64) 4096 bfn) =
        word (2 ^ 64) 4096 g := by
      have hp1 := prefixSum64Aux_eq bfn hbfn_sum 12 1 (by simp) (le_refl 12)
      simpa [psWin_one, g] using hp1
    have hg_lt64 : ∀ r < 4096, g r < 2 ^ 64 := fun r hr => by
      dsimp [g]
      have hsub : Finset.range (r + 1) ⊆ Finset.range 4096 := Finset.range_mono (by omega)
      exact (Finset.sum_le_sum_of_subset hsub).trans_lt hbfn_sum
    have hP_val : prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1
        (applyFastWiden (mkFastWidenMasksAux 1 64 12 12)
          (Nat.land (Nat.shiftRight copMask j0) (Nat.sub (Nat.shiftLeft 1 4096) 1))) = word (2 ^ 64) 4096 g := by
      rw [hbits, hw, hP]
    set P := prefixSum64Aux (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) 12 1
        (applyFastWiden (mkFastWidenMasksAux 1 64 12 12)
          (Nat.land (Nat.shiftRight copMask j0) (Nat.sub (Nat.shiftLeft 1 4096) 1)))
    have hpDiff : ∀ r < 4096, pBase base (j0 + (r + 1)) = pBase base j0 + g r := fun r _ =>
      pBase_step_diff base j0 r
    have hacc_next : Nat.add acc0 (Nat.shiftRight P (Nat.mul 64 4095)) = pBase base (j0 + 4096) := by
      rw [nat_add_eq, nat_shr_eq, nat_mul_eq, hP_val]
      have hdiv := (word_mod_div (2 ^ 64) 4095 4096 g (Nat.two_pow_pos 64) hg_lt64 (by decide)).2
      rw [← pow_mul, ← Nat.shiftRight_eq_div_pow] at hdiv
      rw [hdiv, show 4096 - 4095 = 1 by decide]
      simp only [word, Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero]
      have h4k := hpDiff 4095 (by decide)
      rw [show 4095 + 1 = 4096 by decide] at h4k
      rw [hacc0, ← h4k]
    cases hpop : popCheckKBlock phiBase base dLo dHi q errNum j0 acc0 P (Nat.sub (Nat.shiftLeft 1 64) 1) ks with
    | none => dsimp only [P] at hpop; rw [hpop] at hchk; cases hchk
    | some ks' =>
      dsimp only [P] at hpop; rw [hpop] at hchk
      have hpad_next : Nat.add j0 4096 + 4096 * rem = nPad := by
        rw [nat_add_eq]; calc j0 + 4096 + 4096 * rem = j0 + 4096 * (rem + 1) := by ring
          _ = nPad := hpad
      have hrec := checkSortedKBlocksAux_ok base phiBase dLo dHi q errNum copMask nPad hcop rem
        (Nat.add j0 4096) (Nat.add acc0 (Nat.shiftRight P (Nat.mul 64 4095))) ks' hpad_next hacc_next hchk
      rcases popCheckKBlock_ok phiBase base dLo dHi q errNum j0 acc0 P bfn g hacc0 (fun _ _ => rfl)
          hbfn_sum hP_val hpDiff ks ks' hpop p hp with hmem | ⟨hlt_b, hj_le, _, hb1, hb2⟩
      · have hr := hrec p hmem
        rw [nat_add_eq] at hr
        exact ⟨hr.1, by omega, hr.2.2.1, hr.2.2.2⟩
      · exact ⟨hlt_b, hj_le, hb1, hb2⟩


def checkSortedKFast (ps : List ℕ) (q base phiBase dLo dHi inv errNum : ℕ) (ks : List (ℕ × ℕ)) : Bool :=
  let numBlocks := Nat.div (Nat.add base 4095) 4096
  let nPad := Nat.mul 4096 numBlocks
  checkBasePrimes base ps &&
  Nat.blt 1 base &&
  Nat.blt 0 q &&
  Nat.beq (Nat.mod (Nat.mul q inv) base) 1 &&
  Nat.ble (Nat.mul phiBase q) errNum &&
  Bmor10797aConv.forceN (Nat.sub (Nat.shiftLeft 1 nPad) 1) fun maskN =>
  Bmor10797aConv.forceN (Nat.xor (Nat.land (sieveMaskAux nPad ps 0) maskN) maskN) fun copMask =>
  forceTriples (mkFastWidenMasksAux 1 64 12 12) fun wMasks =>
  Bmor10797aConv.forceN (Nat.sub (Nat.shiftLeft 1 4096) 1) fun mask4096 =>
  Bmor10797aConv.forceN (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 4096)) 1) fun maskL =>
  Bmor10797aConv.forceN (Nat.sub (Nat.shiftLeft 1 64) 1) fun mask64 =>
  checkSortedKBlocksAux base phiBase dLo dHi q errNum copMask wMasks mask4096 maskL mask64 numBlocks 0 0 ks &&
  checkAllCovered q base inv ks


theorem periodOK_of_checkSortedKFast (ps : List ℕ) (q base phiBase dLo dHi inv errNum : ℕ) (ks : List (ℕ × ℕ))
    (hB : BaseBounds base phiBase dLo dHi)
    (h : checkSortedKFast ps q base phiBase dLo dHi inv errNum ks = true) :
    periodOK q base phiBase errNum = true := by
  obtain ⟨hbase, hall⟩ := hB
  unfold checkSortedKFast at h
  dsimp only at h
  simp only [Bmor10797aConv.forceN_eq, forceTriples_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
    Nat.beq_eq, nat_mod_eq, nat_mul_eq, and_assoc] at h
  rcases h with ⟨hpr, hb1, hq0, hinv, herr, hblk, hcov⟩
  obtain ⟨hprod, hprimes⟩ := checkBasePrimes_sound ps base hpr
  have hps_gt1 : ∀ p ∈ ps, 1 < p := fun p hp => (hprimes p hp).one_lt
  let numBlocks := (Nat.add base 4095) / 4096
  let nPad := 4096 * numBlocks
  have hcop_mask : ∀ j < nPad,
      (Nat.xor (Nat.land (sieveMaskAux nPad ps 0) (Nat.sub (Nat.shiftLeft 1 nPad) 1))
        (Nat.sub (Nat.shiftLeft 1 nPad) 1)).testBit j = decide (j.Coprime base) := fun j hj => by
    have hm : (Nat.sub (Nat.shiftLeft 1 nPad) 1).testBit j = true := by
      rw [nat_sub_eq, nat_shl_eq', one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
    change (((sieveMaskAux nPad ps 0 &&& (Nat.sub (Nat.shiftLeft 1 nPad) 1)) ^^^ (Nat.sub (Nat.shiftLeft 1 nPad) 1))).testBit j = _
    rw [Nat.testBit_xor, Nat.testBit_and, hm, Bool.and_true,
      testBit_sieveMaskAux nPad ps 0 j hps_gt1 hj, Nat.zero_testBit, Bool.false_or]
    have hc_iff := coprime_prod_iff ps j hprimes
    rw [← hprod] at hc_iff
    by_cases hcj : j.Coprime base
    · have hnex : ¬ ∃ p ∈ ps, p ∣ j := by push_neg; exact hc_iff.mp hcj
      rw [decide_eq_true hcj, decide_eq_false hnex]; rfl
    · have hex : ∃ p ∈ ps, p ∣ j := by
        by_contra hnot; apply hcj; rw [hc_iff]; intro p hp; exact fun hd => hnot ⟨p, hp, hd⟩
      rw [decide_eq_false hcj, decide_eq_true hex]; rfl
  have hks_ok := checkSortedKBlocksAux_ok base phiBase dLo dHi q errNum _ nPad hcop_mask
    numBlocks 0 0 ks (by simp [nPad, numBlocks]) (by simp [pBase]) hblk
  have hq_cop := coprime_of_mul_inv_fast hinv
  have hp_step : ∀ k : ℕ, pBase base (k + base) = pBase base k + phiBase := fun k => by
    have hdm : (k / base) * base + k % base = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k base
    have h1 : pBase base k = (k / base) * phiBase + pBase base (k % base) := by
      conv_lhs => rw [← hdm]
      exact pBase_mul_add _ _ _ _ hbase
    have h2 : pBase base (k + base) = (k / base + 1) * phiBase + pBase base (k % base) := by
      have hk1 : k + base = (k / base + 1) * base + k % base := by
        conv_lhs => rw [← hdm]
        ring
      rw [hk1]
      exact pBase_mul_add _ _ _ _ hbase
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  unfold periodOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨hq0, by omega, herr⟩, fun a ha => ?_⟩
  by_cases hcop : a.Coprime q
  · right
    unfold checkAllCovered at hcov
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hcov
    obtain ⟨p, hp_mem, hp1, hp2⟩ := (hcov a ha).resolve_left (by simp [hcop])
    obtain ⟨_, _, hlo_r, hhi_r⟩ := hks_ok p hp_mem
    rw [hp1, hp2] at hlo_r hhi_r
    let k := a * inv
    have hk_dm : (k / base) * base + k % base = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k base
    have hPk_eq : pBase base k = (k / base) * phiBase + pBase base (k % base) := by
      conv_lhs => rw [← hk_dm]; exact pBase_mul_add _ _ _ _ hbase
    have hlo_k : phiBase * a + q * (base * pBase base k + dLo) ≤ q * (phiBase * k) + errNum := by
      have hmul : q * (base * pBase base k + dLo) =
          q * (phiBase * ((k / base) * base)) + q * (base * pBase base (k % base) + dLo) := by
        rw [hPk_eq]; ring
      have hmul2 : q * (phiBase * k) = q * (phiBase * ((k / base) * base)) + q * (phiBase * (k % base)) := by
        conv_lhs => rw [← hk_dm]
        ring
      dsimp only [k] at hmul hmul2 ⊢
      linarith only [hlo_r, hmul, hmul2]
    have hhi_k : q * (phiBase * k + dHi + phiBase) ≤ q * (base * pBase base k) + phiBase * a + errNum := by
      have hmul : q * (base * pBase base k) =
          q * (phiBase * ((k / base) * base)) + q * (base * pBase base (k % base)) := by
        rw [hPk_eq]; ring
      have hmul2 : q * (phiBase * k + dHi + phiBase) =
          q * (phiBase * ((k / base) * base)) + q * (phiBase * (k % base) + dHi + phiBase) := by
        conv_lhs => rw [← hk_dm]
        ring
      dsimp only [k] at hmul hmul2 ⊢
      linarith only [hhi_r, hmul, hmul2]
    have haux : ∀ rem j acc, j + rem = base →
        pBase base k + acc = pBase base (k + j) →
        checkPrefixAux q base phiBase errNum a rem j acc = true := by
      intro rem
      induction rem with
      | zero =>
        intro j acc hj hacc
        have hj' : j = base := by omega
        subst hj'
        have hst := hp_step k
        simp only [checkPrefixAux, decide_eq_true_eq]
        omega
      | succ rem ih =>
        intro j acc hj hacc
        simp only [checkPrefixAux, Bool.and_eq_true, decide_eq_true_eq]
        set acc' := if (a + q * j).Coprime base then acc + 1 else acc
        have hacc' : pBase base k + acc' = pBase base (k + (j + 1)) := by
          rw [show k + (j + 1) = (k + j) + 1 by omega]
          conv_rhs => rw [pBase, Finset.sum_range_succ, ← pBase]
          dsimp [acc']
          by_cases hc : (a + q * j).Coprime base
          · have hc2 := (coprime_shift_inv_fast hq_cop hinv rfl j).mp hc
            rw [ite_eq_left hc, ite_eq_left hc2, ← hacc, Nat.add_assoc]
          · have hc2 : ¬ (k + j).Coprime base := fun h => hc ((coprime_shift_inv_fast hq_cop hinv rfl j).mpr h)
            rw [ite_eq_right hc, ite_eq_right hc2, hacc, Nat.add_zero]
        have hb1 := hall (k + (j + 1))
        rw [← hacc'] at hb1
        have hq_lo : q * (phiBase * (k + (j + 1))) ≤ q * (base * (pBase base k + acc') + dLo) :=
          Nat.mul_le_mul_left q hb1.1
        have hq_hi : q * (base * (pBase base k + acc')) ≤ q * (phiBase * (k + (j + 1)) + dHi) :=
          Nat.mul_le_mul_left q hb1.2
        refine ⟨⟨?_, ?_⟩, ih (j + 1) acc' (by omega) hacc'⟩
        · nlinarith only [hlo_k, hq_lo]
        · nlinarith only [hhi_k, hq_hi]
    exact haux base 0 0 (Nat.zero_add base) (by simp)
  · left; exact hcop


def checkDensityCfgOfPeriod (q base phiBase dLo dHi inv wd W : ℕ) (pDiv pExtra : List ℕ)
    (errNum E0 D : ℕ) : Bool :=
  let kMul := if W == wheel then pDiv.prod else q
  let wCop := Nat.mul base pExtra.prod
  Nat.blt 1 q && Nat.blt 0 base && Nat.blt 0 wd && Nat.blt 1 W &&
  Nat.beq (Nat.mod (Nat.mul q inv) base) 1 &&
  (Nat.beq W wheel || Nat.beq W (Nat.mul wheel q)) &&
  Nat.beq (Nat.mod (W ^ 6) q) 0 &&
  Nat.beq (Nat.mod q kMul) 0 &&
  Nat.beq (Nat.mul wCop kMul) W &&
  checkPrimeListCop q base pExtra &&
  Nat.ble phiBase errNum &&
  Nat.beq (Nat.mul (Nat.mul phiBase (pExtra.map (fun p => Nat.sub p 1)).prod) wd)
    (Nat.mul (Nat.mul phiWheel q) wCop) &&
  Nat.ble (Nat.add (Nat.mul (Nat.mul 4 (2 ^ pExtra.length)) errNum) (Nat.mul (Nat.mul 3 E0) (Nat.mul q base)))
    (Nat.mul (Nat.mul 3 D) (Nat.mul q base))


theorem checkDensityCfgOfPeriod_sound {q base phiBase dLo dHi inv wd W errNum E0 D : ℕ}
    {pDiv pExtra : List ℕ}
    (hPer : periodOK q base phiBase errNum = true)
    (hok : checkDensityCfgOfPeriod q base phiBase dLo dHi inv wd W pDiv pExtra errNum E0 D = true) :
    ∃ E : ℝ,
      wheel ∣ W ∧
      (∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel)) ∧
      q ∣ W ^ 6 ∧
      ErrorBound q W ((phiWheel : ℝ) / wd) E ∧
      0 ≤ E ∧
      4 * E + 3 * (E0 : ℝ) ≤ 3 * (D : ℝ) := by
  unfold checkDensityCfgOfPeriod at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq,
    nat_mod_eq, nat_mul_eq, nat_add_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq1, hbase⟩, hwd⟩, _⟩, _⟩, hW_eq⟩, hq_W6⟩, hk_dvd⟩, hw_W⟩, hpEx⟩, herr_ge_phi⟩, hrho⟩, hD_ok⟩ := hok
  have hper_s := periodOK_sound (q := q) (base := base) (phiBase := phiBase) (errNum := errNum) hq1 hPer
  obtain ⟨hc_q, hc_b, hpair⟩ := checkPrimeListCop_sound q base pExtra hpEx
  have hqb_pos : (0 : ℝ) < (q : ℝ) * base := by positivity
  have hE0_rho : (phiBase : ℝ) / ((q : ℝ) * base) ≤ (errNum : ℝ) / ((q : ℝ) * base) :=
    div_le_div_of_nonneg_right (by exact_mod_cast herr_ge_phi) hqb_pos.le
  have hEb := errorBound_list hq1 pExtra base hc_q hc_b hpair (by positivity) hE0_rho hper_s
  have hEbW := Bmor10797aCore.Density.errorBound_mul_dvd_q (Nat.dvd_of_mod_eq_zero hk_dvd) hEb
  rw [hw_W] at hEbW
  have hrho_eq : ((phiBase : ℝ) / ((q : ℝ) * base)) *
      (pExtra.map (fun p : ℕ => ((p : ℝ) - 1) / p)).prod = (phiWheel : ℝ) / wd := by
    have hprod_pos : (pExtra.prod : ℝ) ≠ 0 := by
      have : 0 < pExtra.prod := List.prod_pos fun p hp => (hc_q p hp).1.pos
      exact_mod_cast this.ne'
    have hwd_ne : (wd : ℝ) ≠ 0 := by exact_mod_cast hwd.ne'
    have hmap_eq : (pExtra.map (fun p : ℕ => ((p : ℝ) - 1) / p)).prod =
        (((pExtra.map (fun p => Nat.sub p 1)).prod : ℕ) : ℝ) / (pExtra.prod : ℝ) :=
      prod_sub_one_div pExtra (fun p hp => (hc_q p hp).1.one_lt.le) (fun p hp => by exact_mod_cast (hc_q p hp).1.pos.ne')
    rw [hmap_eq]
    have hrho_r : (phiBase : ℝ) * ((pExtra.map (fun p => Nat.sub p 1)).prod : ℕ) * wd =
        (phiWheel : ℝ) * q * (base * pExtra.prod) := by exact_mod_cast hrho
    field_simp [hqb_pos.ne', hprod_pos, hwd_ne]
    linarith only [hrho_r]
  rw [hrho_eq] at hEbW
  have hWdvd : wheel ∣ W ∧ (∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel)) := by
    rcases hW_eq with rfl | rfl
    · exact ⟨dvd_refl _, fun _ _ => Iff.rfl⟩
    · exact ⟨dvd_mul_right _ _, fun n hn => by rw [Nat.coprime_mul_iff_right]; exact and_iff_left hn⟩
  have hE0_nn : 0 ≤ (((2 ^ pExtra.length : ℕ) : ℝ) * ((errNum : ℝ) / ((q : ℝ) * base))) := by positivity
  have hD_le : 4 * (((2 ^ pExtra.length : ℕ) : ℝ) * ((errNum : ℝ) / ((q : ℝ) * base))) + 3 * (E0 : ℝ) ≤ 3 * (D : ℝ) := by
    have hD_r : 4 * ((2 ^ pExtra.length : ℕ) : ℝ) * (errNum : ℝ) + 3 * (E0 : ℝ) * ((q : ℝ) * base) ≤
        3 * (D : ℝ) * ((q : ℝ) * base) := by exact_mod_cast hD_ok
    rw [show 4 * (((2 ^ pExtra.length : ℕ) : ℝ) * ((errNum : ℝ) / ((q : ℝ) * base))) + 3 * (E0 : ℝ) =
        (4 * ((2 ^ pExtra.length : ℕ) : ℝ) * (errNum : ℝ) + 3 * (E0 : ℝ) * ((q : ℝ) * base)) / ((q : ℝ) * base) by
      field_simp [hqb_pos.ne']]
    exact (div_le_iff₀ hqb_pos).mpr (by linarith only [hD_r])
  exact ⟨_, hWdvd.1, hWdvd.2, Nat.dvd_of_mod_eq_zero hq_W6, hEbW, hE0_nn, hD_le⟩


-- ============================================================
-- Batch Verifier & Soundness
-- ============================================================

def validDimsB : List ℕ → Bool
  | [] => true
  | d :: ds => (Nat.beq d 2 || Nat.beq d 3 || Nat.beq d 4) && validDimsB ds


theorem validDimsB_sound : ∀ ds : List ℕ, validDimsB ds = true → ValidDims ds
  | [], _ => trivial
  | d :: ds, h => by
    unfold validDimsB at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    exact ⟨by rcases h.1 with (rfl | rfl) | rfl <;> simp, validDimsB_sound ds h.2⟩


structure ModCfg where
  q : ℕ
  baseGrp : ℕ
  gi : ℕ
  dims : List ℕ
  h : ℕ
  genVals : List ℕ
  base : ℕ
  phiBase : ℕ
  dLo : ℕ
  dHi : ℕ
  inv : ℕ
  wd : ℕ
  W : ℕ
  pDiv : List ℕ
  pExtra : List ℕ
  epPairs : List (ℕ × ℕ)
  errNum : ℕ
  E0 : ℕ
  D : ℕ
  resv : ℕ
  hiBound : ℕ
  jMin : ℕ
  jMax : ℕ
  winBase : ℕ
  mBlk : ℕ
  kBits : ℕ
  dMax : ℕ
  stride3 : ℕ


structure BatchCfg where
  M : ℕ
  unit : ℕ × ℕ
  loWord : ℕ
  hiWord : ℕ
  b0 : ℕ
  nMax : ℕ
  dTile : ℕ
  nTilesDLog : ℕ
  dMaxBatch : ℕ
  winTileLo : ℕ
  winDrop : ℕ
  nTilesWin : ℕ
  off : ℕ
  bb : ℕ
  lenB : ℕ
  bPageLo : ℕ
  nPages : ℕ
  skip0 : ℕ
  n72 : ℕ
  nCol81 : ℕ
  maxSpan : ℕ
  mods : List ModCfg


def forcePairs {α : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], f => f []
  | (a, b) :: xs, f =>
    Bmor10797aConv.forceN a fun a' =>
    Bmor10797aConv.forceN b fun b' =>
    forcePairs xs fun xs' => f ((a', b') :: xs')


theorem forcePairs_eq {α : Type} (xs : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → α) : forcePairs xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨a, b⟩; simp only [forcePairs, Bmor10797aConv.forceN_eq, ih]


def forceTriplesA {α : Type} : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → α) → α
  | [], f => f []
  | (a, b, c) :: xs, f =>
    Bmor10797aConv.forceN a fun a' =>
    Bmor10797aConv.forceN b fun b' =>
    Bmor10797aConv.forceN c fun c' =>
    forceTriplesA xs fun xs' => f ((a', b', c') :: xs')


theorem forceTriplesA_eq {α : Type} (xs : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → α) :
    forceTriplesA xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨a, b, c⟩; simp only [forceTriplesA, Bmor10797aConv.forceN_eq, ih]


def forcePlan {α : Type} : Split72Plan → (Split72Plan → α) → α
  | .leaf t27 m24, f =>
    forceTriplesA t27 fun t27' =>
    Bmor10797aConv.forceN m24 fun m24' =>
    f (.leaf t27' m24')
  | .node wLo tLo mLo tHi mHi l r, f =>
    Bmor10797aConv.forceN wLo fun wLo' =>
    forceTriplesA tLo fun tLo' =>
    Bmor10797aConv.forceN mLo fun mLo' =>
    forceTriplesA tHi fun tHi' =>
    Bmor10797aConv.forceN mHi fun mHi' =>
    forcePlan l fun l' =>
    forcePlan r fun r' =>
    f (.node wLo' tLo' mLo' tHi' mHi' l' r')


theorem forcePlan_eq {α : Type} (p : Split72Plan) (f : Split72Plan → α) : forcePlan p f = f p := by
  induction p generalizing f with
  | leaf t27 m24 => simp only [forcePlan, forceTriplesA_eq, Bmor10797aConv.forceN_eq]
  | node wLo tLo mLo tHi mHi l r ihl ihr =>
    simp only [forcePlan, forceTriplesA_eq, Bmor10797aConv.forceN_eq, ihl, ihr]


def forceRefTreeStride {α : Type} (st : RefTreeStateStride) (f : RefTreeStateStride → α) : α :=
  match st with
  | ⟨ok, loW, hiDiffW, es, dCur, dLogs, rCur⟩ =>
    if ok then
      f ⟨true, loW, hiDiffW, es, dCur, dLogs, rCur⟩
    else
      f ⟨false, loW, hiDiffW, es, dCur, dLogs, rCur⟩


theorem forceRefTreeStride_eq {α : Type} (st : RefTreeStateStride) (f : RefTreeStateStride → α) :
    forceRefTreeStride st f = f st := by
  cases st with
  | mk ok loW hiDiffW es dCur dLogs rCur =>
    cases ok <;> rfl


def forcePairsStrict {α : Type} (xs : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → α) : α :=
  @List.rec (ℕ × ℕ) (fun _ => List (ℕ × ℕ) → α) (fun acc => f acc.reverse)
    (fun p _ ih acc =>
      Bmor10797aEngine.forceN p.1 fun a =>
      Bmor10797aEngine.forceN p.2 fun b =>
      ih ((a, b) :: acc)) xs []


theorem forcePairsStrict_eq {α : Type} (xs : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → α) :
    forcePairsStrict xs f = f xs := by
  unfold forcePairsStrict
  have h : ∀ l acc, @List.rec (ℕ × ℕ) (fun _ => List (ℕ × ℕ) → α) (fun a => f a.reverse)
      (fun p _ ih a => Bmor10797aEngine.forceN p.1 fun x => Bmor10797aEngine.forceN p.2 fun y => ih ((x, y) :: a)) l acc =
      f (acc.reverse ++ l) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons p l ih =>
      intro acc
      change Bmor10797aEngine.forceN p.1 (fun x => Bmor10797aEngine.forceN p.2 fun y => _) = _
      rw [Bmor10797aEngine.forceN_eq, Bmor10797aEngine.forceN_eq, ih]
      simp [List.reverse_cons, List.append_assoc]
  simpa using h xs []


def forceS3BCtx {α : Type} (ctx : S3BCtx) (f : S3BCtx → α) : α :=
  match ctx with
  | ⟨off, winBase, mBlk, pref2, pref3, pref4, pref5, pref6, sh7,
      oW1, oWhi1, mW_w1, b29_1, b32_1, mWin, mT7s, mPref2, mPref3, mPref4, mPref5, mPref6,
      mCol81, B81m1, B81m1Sq, bmsK1, refLo2Sh, refHi2Sh⟩ =>
    Bmor10797aEngine.forceN off fun off =>
    Bmor10797aEngine.forceN winBase fun winBase =>
    Bmor10797aEngine.forceN mBlk fun mBlk =>
    Bmor10797aEngine.forceN pref2 fun pref2 =>
    Bmor10797aEngine.forceN pref3 fun pref3 =>
    Bmor10797aEngine.forceN pref4 fun pref4 =>
    Bmor10797aEngine.forceN pref5 fun pref5 =>
    Bmor10797aEngine.forceN pref6 fun pref6 =>
    Bmor10797aEngine.forceN sh7 fun sh7 =>
    Bmor10797aEngine.forceN oW1 fun oW1 =>
    Bmor10797aEngine.forceN oWhi1 fun oWhi1 =>
    Bmor10797aEngine.forceN mW_w1 fun mW_w1 =>
    Bmor10797aEngine.forceN b29_1 fun b29_1 =>
    Bmor10797aEngine.forceN b32_1 fun b32_1 =>
    Bmor10797aEngine.forceN mWin fun mWin =>
    Bmor10797aEngine.forceN mT7s fun mT7s =>
    Bmor10797aEngine.forceN mPref2 fun mPref2 =>
    Bmor10797aEngine.forceN mPref3 fun mPref3 =>
    Bmor10797aEngine.forceN mPref4 fun mPref4 =>
    Bmor10797aEngine.forceN mPref5 fun mPref5 =>
    Bmor10797aEngine.forceN mPref6 fun mPref6 =>
    Bmor10797aEngine.forceN mCol81 fun mCol81 =>
    Bmor10797aEngine.forceN B81m1 fun B81m1 =>
    Bmor10797aEngine.forceN B81m1Sq fun B81m1Sq =>
    forcePairsStrict bmsK1 fun bmsK1 =>
    Bmor10797aEngine.forceN refLo2Sh fun refLo2Sh =>
    Bmor10797aEngine.forceN refHi2Sh fun refHi2Sh =>
    f ⟨off, winBase, mBlk, pref2, pref3, pref4, pref5, pref6, sh7,
      oW1, oWhi1, mW_w1, b29_1, b32_1, mWin, mT7s, mPref2, mPref3, mPref4, mPref5, mPref6,
      mCol81, B81m1, B81m1Sq, bmsK1, refLo2Sh, refHi2Sh⟩


theorem forceS3BCtx_eq {α : Type} (ctx : S3BCtx) (f : S3BCtx → α) : forceS3BCtx ctx f = f ctx := by
  unfold forceS3BCtx
  simp only [Bmor10797aEngine.forceN_eq, forcePairsStrict_eq]


def mkModS3BCtx (off nCol81 : ℕ) (m : ModCfg) (len7s : ℕ) (st : RefTreeStateStride) : S3BCtx :=
  let pref2 := Nat.sub m.winBase (Nat.mul 2 off)
  let pref3 := Nat.sub m.winBase (Nat.mul 3 off)
  let pref4 := Nat.sub m.winBase (Nat.mul 4 off)
  let pref5 := Nat.sub m.winBase (Nat.mul 5 off)
  let pref6 := Nat.sub m.winBase (Nat.mul 6 off)
  let sh7 := Nat.sub (Nat.mul 7 off) m.winBase
  let oW := fastOnes 81 m.mBlk
  let oW1 := fastOnes 81 (Nat.add m.mBlk 1)
  let oWhi1 := Nat.shiftLeft oW1 80
  let mW_w1 := Nat.mul oW1 (Nat.sub (2 ^ 27) 1)
  let b29_1 := Nat.mul oW1 (Nat.shiftLeft 1 29)
  let b32_1 := Nat.mul oW1 (Nat.shiftLeft 1 32)
  let mWin := Nat.sub (Nat.shiftLeft 1 (Nat.mul 27 (Nat.mul 3 m.mBlk))) 1
  let mT7s := Nat.sub (Nat.shiftLeft 1 (Nat.mul 27 len7s)) 1
  let mPref2 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 27 pref2)) 1
  let mPref3 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 27 pref3)) 1
  let mPref4 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 27 pref4)) 1
  let mPref5 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 27 pref5)) 1
  let mPref6 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 27 pref6)) 1
  let mCol81 := Nat.mul (fastOnes 81 nCol81) (Nat.sub (2 ^ 27) 1)
  let B81m1 := Nat.sub (2 ^ 81) 1
  let B81m1Sq := Nat.mul B81m1 B81m1
  let bmsK1 := (mkBitSelMasksK 81 m.kBits m.mBlk).map fun p => (p.1, Nat.shiftLeft p.2 81)
  let refLo2Sh := Nat.shiftLeft (shl162 st.loW) 81
  let refHi2Sh := Nat.add (Nat.sub (Nat.shiftLeft 1 75) 1)
    (Nat.shiftLeft (Nat.sub (Nat.mul oW (Nat.shiftLeft 1 73)) (shl162 st.hiDiffW)) 81)
  ⟨off, m.winBase, m.mBlk, pref2, pref3, pref4, pref5, pref6, sh7,
    oW1, oWhi1, mW_w1, b29_1, b32_1, mWin, mT7s, mPref2, mPref3, mPref4, mPref5, mPref6,
    mCol81, B81m1, B81m1Sq, bmsK1, refLo2Sh, refHi2Sh⟩


def verifyModFromBatch (cfg : BatchCfg) (edgesWin dLogList : List ℕ) (tb : List ℕ) (m : ModCfg) : Bool :=
  let pref2 := Nat.sub m.winBase (Nat.mul 2 cfg.off)
  let pref3 := Nat.sub m.winBase (Nat.mul 3 cfg.off)
  let pref4 := Nat.sub m.winBase (Nat.mul 4 cfg.off)
  let pref5 := Nat.sub m.winBase (Nat.mul 5 cfg.off)
  let pref6 := Nat.sub m.winBase (Nat.mul 6 cfg.off)
  let sh7 := Nat.sub (Nat.mul 7 cfg.off) m.winBase
  let winLen := Nat.mul 3 m.mBlk
  let len2 := Nat.add pref2 winLen
  let len3 := Nat.add pref3 winLen
  let len4 := Nat.add pref4 winLen
  let len5 := Nat.add pref5 winLen
  let len6 := Nat.add pref6 winLen
  let len7 := Nat.sub winLen sh7
  let len7s := Nat.sub len7 7
  Nat.blt 0 m.h &&
  Nat.ble (Nat.mul (Nat.mul 2 m.dims.prod) m.h) 256 &&
  validDimsB m.dims &&
  checkUnitTable m.q m.dims m.h m.genVals &&
  Nat.ble (Nat.add cfg.bb 1) m.winBase &&
  Nat.blt m.winBase (2 ^ 22) &&
  Nat.blt 0 m.mBlk &&
  Nat.blt (Nat.mul 3 m.mBlk) (2 ^ 19) &&
  Nat.ble m.mBlk (2 ^ m.kBits) &&
  Nat.ble m.kBits 20 &&
  Nat.ble (Nat.add (Nat.mul 2 cfg.off) 2) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 3 cfg.off) 3) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 4 cfg.off) 4) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 5 cfg.off) 5) m.winBase &&
  Nat.ble (Nat.add (Nat.mul 6 cfg.off) 6) m.winBase &&
  Nat.ble m.winBase (Nat.mul 7 cfg.off) &&
  Nat.ble sh7 winLen &&
  Nat.ble 7 len7 &&
  Nat.ble pref2 (Nat.mul 3 cfg.nCol81) &&
  Nat.ble len2 2097152 &&
  Nat.ble len2 (Nat.add cfg.lenB cfg.lenB) &&
  Nat.ble len7 2097152 &&
  Nat.blt 0 m.stride3 &&
  Nat.ble (Nat.mul 3 m.stride3) m.jMin &&
  Nat.beq m.jMin (Nat.add m.winBase 8) &&
  Nat.blt m.jMin m.jMax &&
  Nat.beq (Nat.mod (Nat.sub m.jMax m.jMin) (Nat.mul 3 m.stride3)) 0 &&
  Nat.ble (Nat.add m.jMax 1) (Nat.add m.winBase winLen) &&
  Nat.ble m.dMax cfg.dMaxBatch &&
  Nat.ble cfg.b0 (Nat.div (Nat.sub m.jMin (Nat.mul 3 m.stride3)) 256) &&
  Nat.blt (Nat.div (Nat.add m.jMax (Nat.mul 3 m.stride3)) 256) (Nat.add cfg.b0 cfg.nMax) &&
  let phiQ := Nat.mul (Nat.mul 2 m.dims.prod) m.h
  Bmor10797aConv.forceN (Nat.mul (fastOnes 27 cfg.lenB) 255) fun mLenB =>
  Bmor10797aConv.forceListN ((List.range phiQ).map fun i =>
    extractRes tb m.baseGrp mLenB (unitElem m.q m.dims m.h m.genVals i)) fun T1 =>
  Bmor10797aConv.forceN (sumT1Vec T1) fun s1 =>
  Bmor10797aConv.forceN (Bmor10797aConv.widenWord 27 80 (Nat.add (Nat.log2 cfg.lenB) 1) s1) fun s1w =>
  Bmor10797aConv.forceN (sMulStep80 s1w s1w (Nat.min cfg.lenB len2) (Nat.min cfg.lenB len2) len2) fun s2w =>
  Bmor10797aConv.forceN (sMulStep80 s2w s1w (Nat.min len2 len3) (Nat.min cfg.lenB len3) len3) fun s3w =>
  Bmor10797aConv.forceN (sMulStep80 s2w s2w (Nat.min len2 len4) (Nat.min len2 len4) len4) fun s4w =>
  Bmor10797aConv.forceN (sMulStep80 s4w s1w (Nat.min len4 len5) (Nat.min cfg.lenB len5) len5) fun s5w =>
  Bmor10797aConv.forceN (sMulStep80 s5w s1w (Nat.min len5 len6) (Nat.min cfg.lenB len6) len6) fun s6w =>
  Bmor10797aConv.forceN (sMulStep80 s6w s1w (Nat.min len6 len7) (Nat.min cfg.lenB len7) len7) fun s7w =>
  Nat.beq (Nat.land s2w (Nat.mul (fastOnes 80 len2) (Nat.sub (2 ^ 27) 1))) s2w &&
  Nat.beq (Nat.land s3w (Nat.mul (fastOnes 80 len3) (Nat.sub (2 ^ 27) 1))) s3w &&
  Nat.beq (Nat.land s4w (Nat.mul (fastOnes 80 len4) (Nat.sub (2 ^ 27) 1))) s4w &&
  Nat.beq (Nat.land s5w (Nat.mul (fastOnes 80 len5) (Nat.sub (2 ^ 27) 1))) s5w &&
  Nat.beq (Nat.land s6w (Nat.mul (fastOnes 80 len6) (Nat.sub (2 ^ 27) 1))) s6w &&
  Nat.beq (Nat.land s7w (Nat.mul (fastOnes 80 len7) (Nat.sub (2 ^ 27) 1))) s7w &&
  Bmor10797aConv.forceListN (runSq27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add cfg.lenB cfg.lenB)) 16) len2 T1) fun T2 =>
  Bmor10797aConv.forceListN (runCyc27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add len2 cfg.lenB)) 16) len3 T2 T1) fun T3 =>
  Bmor10797aConv.forceListN (runSq27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add len2 len2)) 16) len4 T2) fun T4 =>
  Bmor10797aConv.forceListN (runCyc27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add len4 cfg.lenB)) 16) len5 T4 T1) fun T5 =>
  Bmor10797aConv.forceListN (runCyc27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add len5 cfg.lenB)) 16) len6 T5 T1) fun T6 =>
  Bmor10797aConv.forceListN (runCyc27 m.dims m.h (Nat.add (Nat.mul 27 (Nat.add len6 cfg.lenB)) 16) len7 T6 T1) fun T7 =>
  let m20 := Nat.sub (2 ^ 20) 1
  let m21 := Nat.sub (2 ^ 21) 1
  checkWordMask (Nat.mul (fastOnes 27 cfg.lenB) m20) T1 &&
  checkWordMask (Nat.mul (fastOnes 27 len2) m20) T2 &&
  checkWordMask (Nat.mul (fastOnes 27 len3) m21) T3 &&
  checkWordMask (Nat.mul (fastOnes 27 len4) m20) T4 &&
  checkWordMask (Nat.mul (fastOnes 27 len5) m20) T5 &&
  checkWordMask (Nat.mul (fastOnes 27 len6) m20) T6 &&
  checkWordMask (Nat.mul (fastOnes 27 len7) m20) T7 &&
  Bmor10797aConv.forceN (Nat.mul (Nat.mul (Nat.mul 420 cfg.M) F) m.wd) fun dDen =>
  Bmor10797aConv.forceN (Nat.mul F m.wd) fun fWd =>
  Bmor10797aConv.forceN (Nat.mul 420 phiWheel) fun c420phi =>
  Bmor10797aConv.forceN (Nat.mul (Nat.mul (Nat.mul 420 F) phiWheel) B0) fun c420FphiB =>
  match advanceRegNat m.W c420FphiB (Nat.sub cfg.bb cfg.M) 36 0 (dLogList.drop 1) RegNat.empty with
  | none => false
  | some (dCur, dLogs, rCur) =>
    let stepS := Nat.mul 3 m.stride3
    let nSteps := Nat.div (Nat.sub m.jMax m.jMin) stepS
    let esMod := takeStride stepS (Nat.add nSteps 3)
      (edgesWin.drop (Nat.sub (Nat.sub m.jMin stepS) (Nat.add (Nat.mul 256 cfg.winTileLo) cfg.winDrop)))
    forceRefTreeStride (buildRefTreeStride m.stride3 cfg.M (Nat.sub cfg.bb cfg.M) m.D phiQ dDen fWd c420phi c420FphiB
      m.W m.resv m.winBase m.jMin m.jMax m.hiBound cfg.dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73)
      20 0 (Nat.add nSteps 1) esMod dCur dLogs rCur) fun st =>
    st.ok &&
    forceS3BCtx (mkModS3BCtx cfg.off cfg.nCol81 m len7s st) fun ctx =>
    loopS3B27 ctx 1 T1 T2 T3 T4 T5 T6 T7 &&
    checkEndpointCfg m.q m.wd m.W m.pDiv m.epPairs m.E0 &&
    checkDensityCfg m.q m.base m.phiBase m.dLo m.dHi m.inv m.wd m.W m.pDiv m.pExtra m.errNum m.E0 m.D


def verifyBatch (cfg : BatchCfg) : Bool :=
  let mOk :=
    (Nat.beq cfg.M 8192 && Nat.beq cfg.unit.1 unit8192.1 && Nat.beq cfg.unit.2 unit8192.2) ||
    (Nat.beq cfg.M 6656 && Nat.beq cfg.unit.1 unit6656.1 && Nat.beq cfg.unit.2 unit6656.2) ||
    (Nat.beq cfg.M 10240 && Nat.beq cfg.unit.1 unit10240.1 && Nat.beq cfg.unit.2 unit10240.2) ||
    (Nat.beq cfg.M 24576 && Nat.beq cfg.unit.1 unit24576.1 && Nat.beq cfg.unit.2 unit24576.2) ||
    (Nat.beq cfg.M 13312 && Nat.beq cfg.unit.1 unit13312.1 && Nat.beq cfg.unit.2 unit13312.2) ||
    (Nat.beq cfg.M 14336 && Nat.beq cfg.unit.1 unit14336.1 && Nat.beq cfg.unit.2 unit14336.2) ||
    (Nat.beq cfg.M 19456 && Nat.beq cfg.unit.1 unit19456.1 && Nat.beq cfg.unit.2 unit19456.2)
  let specs := cfg.mods.map fun m => (m.q, m.baseGrp, m.gi)
  forceTriplesA specs fun specs =>
  let specsG := (specs.map fun t => t.2.2).sum
  let ps := specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg)
  forceTriplesA ps fun ps =>
  Bmor10797aConv.forceN (Nat.mul (Nat.sub (Nat.shiftLeft 1 224) 1) repFast) fun rIn =>
  Bmor10797aConv.forceN (Nat.mul (Nat.sub (Nat.shiftLeft 1 48) 1) repFast) fun oMask =>
  mOk &&
  Nat.blt 0 cfg.M && Nat.blt cfg.M 100000 &&
  Nat.ble cfg.M cfg.bb &&
  Nat.blt 0 cfg.nMax &&
  Nat.ble (Nat.add cfg.b0 cfg.nMax) 16384 &&
  Nat.blt 0 cfg.nTilesDLog &&
  Nat.ble 37 cfg.dMaxBatch &&
  Nat.blt cfg.dMaxBatch 9409 &&
  Nat.ble (Nat.add cfg.b0 cfg.nTilesDLog) (Nat.add cfg.b0 cfg.nMax) &&
  Nat.ble 1 cfg.off &&
  Nat.ble cfg.off cfg.bb &&
  Nat.ble cfg.b0 (Nat.div cfg.off 256) &&
  Nat.blt (Nat.div (Nat.add cfg.bb 1) 256) (Nat.add cfg.b0 cfg.nMax) &&
  Nat.ble (Nat.add cfg.off cfg.lenB) (Nat.add cfg.bb 1) &&
  Nat.beq (Nat.add cfg.off cfg.lenB) (Nat.add cfg.bb 1) &&
  Nat.ble cfg.lenB 2097152 &&
  Nat.ble cfg.lenB (Nat.mul 3 cfg.nCol81) &&
  Nat.ble cfg.nCol81 520000 &&
  Nat.ble (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) cfg.off) 37 &&
  Nat.ble (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) cfg.bb) B0 &&
  Nat.blt B0 (fastEdge cfg.unit (atIndex (atIndex cfg.unit 256)) (Nat.add cfg.bb 1)) &&
  Nat.ble cfg.b0 cfg.winTileLo &&
  Nat.ble (Nat.add cfg.winTileLo cfg.nTilesWin) (Nat.add cfg.b0 cfg.nMax) &&
  Nat.blt 0 cfg.nPages &&
  Nat.ble cfg.b0 cfg.bPageLo &&
  Nat.ble (Nat.add cfg.bPageLo (Nat.mul cfg.nPages (Nat.shiftLeft 1 cfg.dTile))) (Nat.sub (Nat.add cfg.b0 cfg.nMax) 1) &&
  Nat.beq cfg.off (Nat.add (Nat.mul 256 cfg.bPageLo) cfg.skip0) &&
  Nat.ble (Nat.add cfg.skip0 cfg.lenB) (Nat.mul cfg.nPages (Nat.shiftLeft 1 (Nat.add 8 cfg.dTile))) &&
  Nat.ble 1 cfg.n72 && Nat.ble cfg.n72 128 &&
  Nat.ble cfg.maxSpan cap &&
  checkSpecsAux 0 specs specsG &&
  Nat.ble specsG (Nat.mul 3 cfg.n72) &&
  (cfg.mods.all fun m => Nat.blt 1 m.q && Nat.ble cfg.maxSpan (Nat.mul 253 m.q) &&
    Nat.ble (Nat.add (Nat.mul 256 cfg.winTileLo) cfg.winDrop) (Nat.sub m.jMin (Nat.mul 3 m.stride3)) &&
    Nat.ble (Nat.sub (Nat.add (Nat.add m.jMax (Nat.mul 3 m.stride3)) 1) (Nat.add (Nat.mul 256 cfg.winTileLo) cfg.winDrop))
      (Nat.sub (Nat.mul 256 cfg.nTilesWin) cfg.winDrop)) &&
  checkMicroFast (Nat.shiftLeft 1 113) cfg.unit cfg.loWord cfg.hiWord &&
  checkTilesAt cfg.loWord cfg.hiWord (atIndex cfg.unit 256) cfg.nMax cfg.b0 &&
  match buildDLogListG (mkUnpackMasks 8) cfg.loWord (atIndex cfg.unit 256) cfg.b0 cfg.nTilesDLog cfg.dMaxBatch with
  | none => false
  | some dLogList =>
    Bmor10797aConv.forceListN dLogList fun dLogList =>
    edgesWinGStrict (mkUnpackMasks 8) cfg.loWord (atIndex cfg.unit 256) cfg.winTileLo cfg.winDrop cfg.nTilesWin fun edgesWin =>
    Bmor10797aConv.forceN (Nat.sub (2 ^ 288) 1) fun m288 =>
    Bmor10797aConv.forceN (Nat.sub (2 ^ 48) 1) fun m48 =>
    Bmor10797aConv.forceN (p72Of cfg.n72) fun p72 =>
    Bmor10797aConv.forceN (p72Log cfg.n72) fun d72 =>
    match evalBatchPagesTree ps cfg.maxSpan p72 d72 cfg.loWord m288 m48
        rIn oMask (atIndex cfg.unit 256) cfg.dTile cfg.bPageLo cfg.nPages with
    | none => false
    | some bank =>
      Bmor10797aConv.forceListN bank fun bank =>
      Bmor10797aConv.forceListN (trimBatchBank cfg.skip0 (Nat.mul (fastOnes 27 cfg.lenB) (Nat.sub (2 ^ 24) 1)) bank) fun tb =>
      cfg.mods.all fun m => verifyModFromBatch cfg edgesWin dLogList tb m


theorem sMul_bound_step {q M off len1 len2 lenOut k1 k2 lenB bb : ℕ} {unit : ℕ × ℕ} {loWord hiWord : ℕ}
    {b0 nMax : ℕ}
    (hM : 0 < M) (hu : Covers M 1 unit) (hm : checkMicro unit loWord hiWord = true)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off) (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1)) (hlenB : off + lenB = bb + 1)
    (hq : 1 < q)
    (hl1_pos : 0 < len1) (hl2_pos : 0 < len2) (hlOut_pos : 0 < lenOut) (hlOut_cap : lenOut ≤ 2097152)
    (hlen1 : k1 = 1 ∧ len1 = lenB ∨ lenOut ≤ len1)
    (hlen2 : k2 = 1 ∧ len2 = lenB ∨ lenOut ≤ len2)
    {S1 S2 : ℕ} {u1 u2 : ℕ → ℕ}
    (hS1 : S1 = word (2 ^ 80) len1 u1) (hS2 : S2 = word (2 ^ 80) len2 u2)
    (hu1_lt : ∀ i < len1, u1 i < 2 ^ 27) (hu2_lt : ∀ j < len2, u2 j < 2 ^ 27)
    (hu1_tc : ∀ r < len1, totalCount q M k1 (k1 * off + r) ≤ u1 r)
    (hu2_tc : ∀ r < len2, totalCount q M k2 (k2 * off + r) ≤ u2 r)
    (hmask : Nat.land (sMulStep80 S1 S2 (Nat.min len1 lenOut) (Nat.min len2 lenOut) lenOut)
      (fastOnes 80 lenOut * (2 ^ 27 - 1)) =
      sMulStep80 S1 S2 (Nat.min len1 lenOut) (Nat.min len2 lenOut) lenOut) :
    ∃ uOut : ℕ → ℕ,
      sMulStep80 S1 S2 (Nat.min len1 lenOut) (Nat.min len2 lenOut) lenOut = word (2 ^ 80) lenOut uOut ∧
      (∀ r < lenOut, totalCount q M (k1 + k2) ((k1 + k2) * off + r) ≤ uOut r) ∧
      (∀ r < lenOut, uOut r < 2 ^ 27) := by
  obtain ⟨uOut, hsOut, huOut_eq, huOut_lt⟩ := sMulStep80_sound_27 len1 len2 lenOut S1 S2 u1 u2
    hl1_pos hl2_pos hlOut_pos hlOut_cap hS1 hS2 hu1_lt hu2_lt _ rfl hmask
  refine ⟨uOut, hsOut, fun r hr => ?_, huOut_lt⟩
  rw [huOut_eq r hr]
  exact totalCount_conv_le hM hu hm b0 nMax off bb lenB hp hoff_rng hbb_rng hoff_pos hoff_37 hbb_gt hlenB
    q k1 k2 len1 len2 lenOut hq hlen1 hlen2 u1 u2
    (fun s hs => hu1_tc s (lt_of_lt_of_le hs (Nat.min_le_left _ _)))
    (fun s hs => hu2_tc s (lt_of_lt_of_le hs (Nat.min_le_left _ _))) r hr


theorem count_le_totalCount_mem {q M k r : ℕ} {c : ℕ} (hc : c ∈ unitsFinset q) :
    count q wheel B0 (logBin M) k c r ≤ totalCount q M k r := by
  unfold totalCount
  exact Finset.single_le_sum
    (f := fun c => Bmor10797aCore.BinTransfer.count q wheel B0 (logBin M) k c r)
    (fun _ _ => Nat.zero_le _) hc


theorem lane_lt_of_word_mask {len : ℕ} {vs : List ℕ} {f : ℕ → ℕ → ℕ}
    (hmask : checkWordMask (fastOnes 27 len * (2 ^ 20 - 1)) vs = true)
    (hvs_eq : ∀ i < vs.length, vs.getD i 0 = word (2 ^ 27) len (f i))
    (h27 : ∀ i < vs.length, ∀ r < len, f i r < 2 ^ 27) :
    ∀ i < vs.length, ∀ r < len, f i r < 2 ^ 20 := by
  intro i hi r hr
  have hcw := (checkWordMask_sound 27 20 len (fastOnes 27 len * (2 ^ 20 - 1))
    (by decide) (by decide) rfl vs hmask i hi).2 r hr
  rw [hvs_eq i hi, Bmor10797aConv.lane_word 27 len (f i) (h27 i hi) hr] at hcw
  exact hcw


theorem lane_lt21_of_word_mask {len : ℕ} {vs : List ℕ} {f : ℕ → ℕ → ℕ}
    (hmask : checkWordMask (fastOnes 27 len * (2 ^ 21 - 1)) vs = true)
    (hvs_eq : ∀ i < vs.length, vs.getD i 0 = word (2 ^ 27) len (f i))
    (h27 : ∀ i < vs.length, ∀ r < len, f i r < 2 ^ 27) :
    ∀ i < vs.length, ∀ r < len, f i r < 2 ^ 21 := by
  intro i hi r hr
  have hcw := (checkWordMask_sound 27 21 len (fastOnes 27 len * (2 ^ 21 - 1))
    (by decide) (by decide) rfl vs hmask i hi).2 r hr
  rw [hvs_eq i hi, Bmor10797aConv.lane_word 27 len (f i) (h27 i hi) hr] at hcw
  exact hcw


lemma hes_bd_aux {nSteps stride3 jMin jMax winTileLo winDrop nTilesWin : ℕ}
    (hjLt : jMin < jMax) (hmS : 3 * stride3 ≤ jMin)
    (hjMax : jMax = jMin + nSteps * (3 * stride3))
    (hm1 : 256 * winTileLo + winDrop ≤ jMin - 3 * stride3)
    (hm2 : jMax + 3 * stride3 + 1 - (256 * winTileLo + winDrop) ≤ 256 * nTilesWin - winDrop) :
    jMin - 3 * stride3 - (256 * winTileLo + winDrop) + (nSteps + 3 - 1) * (3 * stride3) <
      256 * nTilesWin - winDrop := by
  have h31 : nSteps + 3 - 1 = nSteps + 2 := by omega
  have h1 : (nSteps + 3 - 1) * (3 * stride3) = nSteps * (3 * stride3) + 2 * (3 * stride3) := by rw [h31]; ring
  rw [h1]
  omega

end Bmor10797aEngine
end
