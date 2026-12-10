import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bP1

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv


set_option maxHeartbeats 1200000 in
private theorem checkOneRes27_words_ok {winBase mBlk kBits salt prefLo prefHi : ℕ}
    (hwb_ge : 12 ≤ winBase) (hwb_lt : winBase < 2 ^ 22)
    (hmBlk_pos : 0 < mBlk) (hmBlk_lt : mBlk < 2 ^ 18) (hmBlk_kB : mBlk ≤ 2 ^ kBits)
    (hsalt : salt < 512)
    (ctx : S3BCtx)
    (loFn2 hiFn2 : ℕ → ℕ)
    (hoW1 : ctx.oW1 = fastOnes 81 (mBlk + 1)) (hoWhi1 : ctx.oWhi1 = ctx.oW1 <<< 80)
    (hmW1 : ctx.mW_w1 = ctx.oW1 * (2 ^ 27 - 1))
    (hb29_1 : ctx.b29_1 = ctx.oW1 * (1 <<< 29)) (hb32_1 : ctx.b32_1 = ctx.oW1 * (1 <<< 32))
    (hbms1 : ctx.bmsK1 = (mkBitSelMasksK 81 kBits mBlk).map fun p => (p.1, Nat.shiftLeft p.2 81))
    (hlo2 : ctx.refLo2Sh = word (2 ^ 81) mBlk loFn2 <<< 81)
    (hhi2 : ctx.refHi2Sh = (2 ^ 75 - 1) + (word (2 ^ 81) mBlk hiFn2 <<< 81))
    (hlt_ref : ∀ m < mBlk, loFn2 m < 2 ^ 74 ∧ hiFn2 m < 2 ^ 74)
    (w2uFn w3uFn w4uFn w5uFn w6uFn w7uFn w2sFn w3sFn w4sFn w5sFn w6sFn w7sFn : ℕ → ℕ)
    (bw2u : ∀ t < 3 * mBlk, w2uFn t < 2 ^ 20) (bw3u : ∀ t < 3 * mBlk, w3uFn t < 2 ^ 21)
    (bw4u : ∀ t < 3 * mBlk, w4uFn t < 2 ^ 20) (bw5u : ∀ t < 3 * mBlk, w5uFn t < 2 ^ 20)
    (bw6u : ∀ t < 3 * mBlk, w6uFn t < 2 ^ 20) (bw7u : ∀ t < 3 * mBlk, w7uFn t < 2 ^ 20)
    (bw2s : ∀ t < 3 * mBlk, w2sFn t < 2 ^ 20) (bw3s : ∀ t < 3 * mBlk, w3sFn t < 2 ^ 21)
    (bw4s : ∀ t < 3 * mBlk, w4sFn t < 2 ^ 20) (bw5s : ∀ t < 3 * mBlk, w5sFn t < 2 ^ 20)
    (bw6s : ∀ t < 3 * mBlk, w6sFn t < 2 ^ 20) (bw7s : ∀ t < 3 * mBlk, w7sFn t < 2 ^ 20)
    (evLoW odLoW sLoW evHiW odHiW sHiW : ℕ)
    (wevLo : evLoW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (11 * salt) (win_evFn w2uFn w4uFn w6uFn)))
    (wodLo : odLoW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (71 * salt) (win_odFn w3sFn w5sFn w7sFn)))
    (wsLo : sLoW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (6 * salt) (win_sFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn)))
    (wevHi : evHiW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (11 * salt) (win_evFn w2sFn w4sFn w6sFn)))
    (wodHi : odHiW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (71 * salt) (win_odFn w3uFn w5uFn w7uFn)))
    (wsHi : sHiW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (6 * salt) (win_sFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn)))
    (hpref_lt : prefLo < 1 <<< 72 ∧ prefHi < 1 <<< 72)
    (hctx_wb : ctx.winBase = winBase) (hctx_mBlk : ctx.mBlk = mBlk)
    (hcore : checkOneRes27Core ctx salt prefLo prefHi evLoW odLoW sLoW evHiW odHiW sHiW = true) :
    ∀ m < mBlk,
      let u := 3 * m + 2
      (loFn2 m ≤
        prefLo + ∑ t ∈ Finset.range (u + 1), win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t) ∧
      (prefHi + ∑ t ∈ Finset.range (u + 1), win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t ≤
        hiFn2 m) := by
  unfold checkOneRes27Core at hcore
  dsimp only at hcore
  simp only [fBeq_eq, hctx_wb, hctx_mBlk, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_shr_eq, nat_shl_eq,
    Bool.and_eq_true] at hcore
  rcases hcore with ⟨hchkLo2, hchkHi2⟩
  let winLen := 3 * mBlk
  let mBlk1 := mBlk + 1
  let winLen1 := 3 * mBlk1
  have hBA : B_A = 2 ^ 29 := by decide
  have hBC : B_C = 2 ^ 32 := by decide
  let evLoP := pad3Fn (11 * salt) (win_evFn w2uFn w4uFn w6uFn)
  let odLoP := pad3Fn (71 * salt) (win_odFn w3sFn w5sFn w7sFn)
  let sLoP := pad3Fn (6 * salt) (win_sFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn)
  let evHiP := pad3Fn (11 * salt) (win_evFn w2sFn w4sFn w6sFn)
  let odHiP := pad3Fn (71 * salt) (win_odFn w3uFn w5uFn w7uFn)
  let sHiP := pad3Fn (6 * salt) (win_sFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn)
  have bevLo : ∀ t < winLen1, evLoP t < 2 ^ 27 := fun t ht => by
    dsimp [evLoP, pad3Fn]; split_ifs with h3
    · omega
    · have ht' : t - 3 < winLen := by omega
      have := bw2u _ ht'; have := bw4u _ ht'; have := bw6u _ ht'; dsimp [win_evFn]; omega
  have bodLo : ∀ t < winLen1, odLoP t < 2 ^ 27 := fun t ht => by
    dsimp [odLoP, pad3Fn]; split_ifs with h3
    · omega
    · have ht' : t - 3 < winLen := by omega
      have := bw3s _ ht'; have := bw5s _ ht'; have := bw7s _ ht'; dsimp [win_odFn]; omega
  have bsLo : ∀ t < winLen1, sLoP t < 2 ^ 27 := fun t ht => by
    dsimp [sLoP, pad3Fn]; split_ifs with h3
    · omega
    · have ht' : t - 3 < winLen := by omega
      have := bw2u _ ht'; have := bw3s _ ht'; have := bw4u _ ht'; have := bw5s _ ht'; have := bw6u _ ht'; have := bw7s _ ht'
      dsimp [win_sFn]; omega
  have bevHi : ∀ t < winLen1, evHiP t < 2 ^ 27 := fun t ht => by
    dsimp [evHiP, pad3Fn]; split_ifs with h3
    · omega
    · have ht' : t - 3 < winLen := by omega
      have := bw2s _ ht'; have := bw4s _ ht'; have := bw6s _ ht'; dsimp [win_evFn]; omega
  have bodHi : ∀ t < winLen1, odHiP t < 2 ^ 27 := fun t ht => by
    dsimp [odHiP, pad3Fn]; split_ifs with h3
    · omega
    · have ht' : t - 3 < winLen := by omega
      have := bw3u _ ht'; have := bw5u _ ht'; have := bw7u _ ht'; dsimp [win_odFn]; omega
  have bsHi : ∀ t < winLen1, sHiP t < 2 ^ 27 := fun t ht => by
    dsimp [sHiP, pad3Fn]; split_ifs with h3
    · omega
    · have ht' : t - 3 < winLen := by omega
      have := bw2s _ ht'; have := bw3u _ ht'; have := bw4s _ ht'; have := bw5u _ ht'; have := bw6s _ ht'; have := bw7u _ ht'
      dsimp [win_sFn]; omega
  have spMod (d : ℕ) (hd : d < 3) (fn : ℕ → ℕ) (bfn : ∀ t < winLen1, fn t < 2 ^ 27) :
      ((word (2 ^ 27) winLen1 fn >>> (27 * d)).land ctx.mW_w1) = word (2 ^ 81) mBlk1 (fun m => fn (3 * m + d)) := by
    rw [hmW1, hoW1]
    simpa only [show 3 * 27 = 81 by decide] using splitMod3_eq 27 mBlk1 d fn (by decide) hd bfn
  let aSalt := B_A - 101 * salt
  let cSaltLo := B_C - 2520 * salt
  let cSaltHi := 2520 * salt
  let aLoP : ℕ → ℕ := fun t => if t < 3 then aSalt else win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn (t - 3)
  let cLoP : ℕ → ℕ := fun t => if t < 3 then cSaltLo else win_cLoFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn (t - 3)
  let aHiP : ℕ → ℕ := fun t => if t < 3 then aSalt else win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn (t - 3)
  let cHiP : ℕ → ℕ := fun t => if t < 3 then cSaltHi else win_cHiFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn (t - 3)
  have haLo_ok : ∀ t < winLen1, 35 * evLoP t ≤ B_A + 4 * odLoP t ∧ aLoP t < 2 ^ 30 := fun t ht => by
    dsimp [evLoP, odLoP, aLoP, pad3Fn]; split_ifs with h3
    · dsimp [aSalt]; rw [hBA]; omega
    · have ht' : t - 3 < winLen := by omega
      have h1 := bw2u _ ht'; have h2 := bw4u _ ht'; have h3' := bw6u _ ht'
      have h4 := bw3s _ ht'; have h5 := bw5s _ ht'; have h6 := bw7s _ ht'
      dsimp [win_aFn, win_evFn, win_odFn]; rw [hBA]; omega
  have hcLo_ok : ∀ t < winLen1, 420 * sLoP t ≤ B_C ∧ cLoP t ≤ 2 ^ 32 := fun t ht => by
    dsimp [sLoP, cLoP, pad3Fn]; split_ifs with h3
    · dsimp [cSaltLo]; rw [hBC]; omega
    · have ht' : t - 3 < winLen := by omega
      have h1 := bw2u _ ht'; have h2 := bw3s _ ht'; have h3' := bw4u _ ht'
      have h4 := bw5s _ ht'; have h5 := bw6u _ ht'; have h6 := bw7s _ ht'
      dsimp [win_cLoFn, win_sFn]; rw [hBC]; omega
  have haHi_ok : ∀ t < winLen1, 35 * evHiP t ≤ B_A + 4 * odHiP t ∧ aHiP t < 2 ^ 30 := fun t ht => by
    dsimp [evHiP, odHiP, aHiP, pad3Fn]; split_ifs with h3
    · dsimp [aSalt]; rw [hBA]; omega
    · have ht' : t - 3 < winLen := by omega
      have h1 := bw2s _ ht'; have h2 := bw4s _ ht'; have h3' := bw6s _ ht'
      have h4 := bw3u _ ht'; have h5 := bw5u _ ht'; have h6 := bw7u _ ht'
      dsimp [win_aFn, win_evFn, win_odFn]; rw [hBA]; omega
  have hcHi_lt : ∀ t < winLen1, cHiP t < 2 ^ 32 := fun t ht => by
    dsimp [cHiP]; split_ifs with h3
    · dsimp [cSaltHi]; omega
    · have ht' : t - 3 < winLen := by omega
      have h1 := bw2s _ ht'; have h2 := bw3u _ ht'; have h3' := bw4s _ ht'
      have h4 := bw5u _ ht'; have h5 := bw6s _ ht'; have h6 := bw7u _ ht'
      dsimp [win_cHiFn, win_sFn]; omega
  have hb29_w : ctx.b29_1 = word (2 ^ 81) mBlk1 (fun _ => B_A) := by
    rw [hb29_1, hoW1]; exact word_const_mul 81 mBlk1 B_A
  have hb32_w : ctx.b32_1 = word (2 ^ 81) mBlk1 (fun _ => B_C) := by
    rw [hb32_1, hoW1]; exact word_const_mul 81 mBlk1 B_C
  rw [wevLo, wodLo, wsLo] at hchkLo2
  rw [wevHi, wodHi, wsHi] at hchkHi2
  have waLo (d : ℕ) (hd : d < 3) :
      ctx.b29_1 + 4 * ((word (2 ^ 27) winLen1 odLoP >>> (27 * d)).land ctx.mW_w1) -
        35 * ((word (2 ^ 27) winLen1 evLoP >>> (27 * d)).land ctx.mW_w1) =
      word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m + d)) := by
    rw [spMod d hd _ bodLo, spMod d hd _ bevLo, hb29_w, mul_word, mul_word, word_add,
      word_sub (2 ^ 81) mBlk1 _ _ (fun m hm => (haLo_ok _ (by omega)).1)]
    apply word_congr; intro m _
    dsimp [odLoP, evLoP, aLoP, pad3Fn, aSalt]
    cases m with
    | zero => simp [hd, aSalt]; rw [hBA]; omega
    | succ m' =>
      have hnot : ¬ 3 * (m' + 1) + d < 3 := by omega
      simp [hnot, win_aFn, show 3 * (m' + 1) + d - 3 = 3 * m' + d by omega]
  have wcLo (d : ℕ) (hd : d < 3) :
      ctx.b32_1 - 420 * ((word (2 ^ 27) winLen1 sLoP >>> (27 * d)).land ctx.mW_w1) =
      word (2 ^ 81) mBlk1 (fun m => cLoP (3 * m + d)) := by
    rw [spMod d hd _ bsLo, hb32_w, mul_word,
      word_sub (2 ^ 81) mBlk1 _ _ (fun m hm => (hcLo_ok _ (by omega)).1)]
    apply word_congr; intro m _
    dsimp [sLoP, cLoP, pad3Fn, cSaltLo]
    cases m with
    | zero => simp [hd, cSaltLo]; omega
    | succ m' =>
      have hnot : ¬ 3 * (m' + 1) + d < 3 := by omega
      simp [hnot, win_cLoFn, show 3 * (m' + 1) + d - 3 = 3 * m' + d by omega]
  have waHi (d : ℕ) (hd : d < 3) :
      ctx.b29_1 + 4 * ((word (2 ^ 27) winLen1 odHiP >>> (27 * d)).land ctx.mW_w1) -
        35 * ((word (2 ^ 27) winLen1 evHiP >>> (27 * d)).land ctx.mW_w1) =
      word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m + d)) := by
    rw [spMod d hd _ bodHi, spMod d hd _ bevHi, hb29_w, mul_word, mul_word, word_add,
      word_sub (2 ^ 81) mBlk1 _ _ (fun m hm => (haHi_ok _ (by omega)).1)]
    apply word_congr; intro m _
    dsimp [odHiP, evHiP, aHiP, pad3Fn, aSalt]
    cases m with
    | zero => simp [hd, aSalt]; rw [hBA]; omega
    | succ m' =>
      have hnot : ¬ 3 * (m' + 1) + d < 3 := by omega
      simp [hnot, win_aFn, show 3 * (m' + 1) + d - 3 = 3 * m' + d by omega]
  have wcHi (d : ℕ) (hd : d < 3) :
      420 * ((word (2 ^ 27) winLen1 sHiP >>> (27 * d)).land ctx.mW_w1) =
      word (2 ^ 81) mBlk1 (fun m => cHiP (3 * m + d)) := by
    rw [spMod d hd _ bsHi, mul_word]
    apply word_congr; intro m _
    dsimp [sHiP, cHiP, pad3Fn, cSaltHi]
    cases m with
    | zero => simp [hd, cSaltHi]; omega
    | succ m' =>
      have hnot : ¬ 3 * (m' + 1) + d < 3 := by omega
      simp [hnot, win_cHiFn, show 3 * (m' + 1) + d - 3 = 3 * m' + d by omega]
  have waLo0 := waLo 0 (by decide); have waLo1 := waLo 1 (by decide); have waLo2 := waLo 2 (by decide)
  have wcLo0 := wcLo 0 (by decide); have wcLo1 := wcLo 1 (by decide); have wcLo2 := wcLo 2 (by decide)
  have waHi0 := waHi 0 (by decide); have waHi1 := waHi 1 (by decide); have waHi2 := waHi 2 (by decide)
  have wcHi0 := wcHi 0 (by decide); have wcHi1 := wcHi 1 (by decide); have wcHi2 := wcHi 2 (by decide)
  simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, Nat.mul_one] at waLo0 wcLo0 waHi0 wcHi0 waLo1 wcLo1 waHi1 wcHi1
  have h54 : 27 * 2 = 54 := by decide
  rw [h54] at waLo2 wcLo2 waHi2 wcHi2
  rw [waLo0, waLo1, waLo2, wcLo0, wcLo1, wcLo2] at hchkLo2
  rw [waHi0, waHi1, waHi2, wcHi0, wcHi1, wcHi2] at hchkHi2
  let aLoTailFn : ℕ → ℕ := fun m =>
    win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn (3 * m) +
    win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn (3 * m + 1) +
    win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn (3 * m + 2)
  let aHiTailFn : ℕ → ℕ := fun m =>
    win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn (3 * m) +
    win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn (3 * m + 1) +
    win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn (3 * m + 2)
  have haLo_sum : word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m)) +
      word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m + 1)) +
      word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m + 2)) =
      3 * aSalt + (word (2 ^ 81) mBlk aLoTailFn <<< 81) := by
    dsimp [mBlk1]
    rw [word_add, word_add]
    trans word (2 ^ 81) (mBlk + 1) (fun i => if i = 0 then 3 * aSalt else aLoTailFn (i - 1))
    · apply word_congr; intro m _
      cases m with
      | zero => simp [aLoP]; omega
      | succ m' =>
        have h0 : ¬ 3 * (m' + 1) < 3 := by omega
        have h1 : ¬ 3 * (m' + 1) + 1 < 3 := by omega
        have h2 : ¬ 3 * (m' + 1) + 2 < 3 := by omega
        simp [aLoP, aLoTailFn, h0, h1, h2, show 3 * (m' + 1) - 3 = 3 * m' by omega,
          show 3 * (m' + 1) + 1 - 3 = 3 * m' + 1 by omega, show 3 * (m' + 1) + 2 - 3 = 3 * m' + 2 by omega]
    · exact (word81_cons_eq (3 * aSalt) mBlk aLoTailFn).symm
  have haHi_sum : word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m)) +
      word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m + 1)) +
      word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m + 2)) =
      3 * aSalt + (word (2 ^ 81) mBlk aHiTailFn <<< 81) := by
    dsimp [mBlk1]
    rw [word_add, word_add]
    trans word (2 ^ 81) (mBlk + 1) (fun i => if i = 0 then 3 * aSalt else aHiTailFn (i - 1))
    · apply word_congr; intro m _
      cases m with
      | zero => simp [aHiP]; omega
      | succ m' =>
        have h0 : ¬ 3 * (m' + 1) < 3 := by omega
        have h1 : ¬ 3 * (m' + 1) + 1 < 3 := by omega
        have h2 : ¬ 3 * (m' + 1) + 2 < 3 := by omega
        simp [aHiP, aHiTailFn, h0, h1, h2, show 3 * (m' + 1) - 3 = 3 * m' by omega,
          show 3 * (m' + 1) + 1 - 3 = 3 * m' + 1 by omega, show 3 * (m' + 1) + 2 - 3 = 3 * m' + 2 by omega]
    · exact (word81_cons_eq (3 * aSalt) mBlk aHiTailFn).symm
  have hcSalt3_81 : 3 * aSalt < 2 ^ 81 := by
    have : aSalt ≤ 2 ^ 29 := by dsimp [aSalt]; rw [hBA]; exact Nat.sub_le _ _
    omega
  have hs_zero : salt = salt + (0 <<< 81) := by simp
  have hbmLo : bitMulNF salt (word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m)) +
      word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m + 1)) +
      word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m + 2))) ctx.bmsK1 =
      salt + (word (2 ^ 81) mBlk (fun m => m * aLoTailFn m) <<< 81) := by
    rw [haLo_sum, hbms1]
    conv_lhs => arg 1; rw [hs_zero]
    rw [bitMulNF_shift81 (3 * aSalt) (word (2 ^ 81) mBlk aLoTailFn) hcSalt3_81]
    refine congrArg (fun x => salt + (x <<< 81)) ?_
    exact bitMulNF_mkK_eq kBits mBlk hmBlk_kB aLoTailFn (fun m hm => by
      have h1 := (haLo_ok (3 + 3 * m) (by omega)).2
      have h2 := (haLo_ok (3 + (3 * m + 1)) (by omega)).2
      have h3 := (haLo_ok (3 + (3 * m + 2)) (by omega)).2
      dsimp [aLoP] at h1 h2 h3
      have ha1 : ¬ 3 + 3 * m < 3 := by omega
      have ha2 : ¬ 3 + (3 * m + 1) < 3 := by omega
      have ha3 : ¬ 3 + (3 * m + 2) < 3 := by omega
      simp only [ha1, ha2, ha3, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2 h3
      dsimp [aLoTailFn]; omega) _ rfl
  have hbmHi : bitMulNF salt (word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m)) +
      word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m + 1)) +
      word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m + 2))) ctx.bmsK1 =
      salt + (word (2 ^ 81) mBlk (fun m => m * aHiTailFn m) <<< 81) := by
    rw [haHi_sum, hbms1]
    conv_lhs => arg 1; rw [hs_zero]
    rw [bitMulNF_shift81 (3 * aSalt) (word (2 ^ 81) mBlk aHiTailFn) hcSalt3_81]
    refine congrArg (fun x => salt + (x <<< 81)) ?_
    exact bitMulNF_mkK_eq kBits mBlk hmBlk_kB aHiTailFn (fun m hm => by
      have h1 := (haHi_ok (3 + 3 * m) (by omega)).2
      have h2 := (haHi_ok (3 + (3 * m + 1)) (by omega)).2
      have h3 := (haHi_ok (3 + (3 * m + 2)) (by omega)).2
      dsimp [aHiP] at h1 h2 h3
      have ha1 : ¬ 3 + 3 * m < 3 := by omega
      have ha2 : ¬ 3 + (3 * m + 1) < 3 := by omega
      have ha3 : ¬ 3 + (3 * m + 2) < 3 := by omega
      simp only [ha1, ha2, ha3, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2 h3
      dsimp [aHiTailFn]; omega) _ rfl
  rw [hbmLo] at hchkLo2
  rw [hbmHi] at hchkHi2
  let kLo := (winBase + 1) * (3 * (B_A - 101 * salt)) + 3 * (B_C - 2520 * salt) + 3 * salt
  let kHi := (winBase + 1) * (3 * (B_A - 101 * salt)) + 3 * (2520 * salt) + 3 * salt
  let sLoTermFn := win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn
  let sHiTermFn := win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn
  let blkLoFn : ℕ → ℕ := fun m => sLoTermFn (3 * m) + sLoTermFn (3 * m + 1) + sLoTermFn (3 * m + 2)
  let blkHiFn : ℕ → ℕ := fun m => sHiTermFn (3 * m) + sHiTermFn (3 * m + 1) + sHiTermFn (3 * m + 2)
  let blkLoFn1 : ℕ → ℕ := fun i => if i = 0 then kLo else blkLoFn (i - 1)
  let blkHiFn1 : ℕ → ℕ := fun i => if i = 0 then kHi else blkHiFn (i - 1)
  have hblkLo_w : winBase * (word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m)) +
      word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m + 1)) +
      word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m + 2))) +
      (word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m + 1)) +
       2 * word (2 ^ 81) mBlk1 (fun m => aLoP (3 * m + 2))) +
      (word (2 ^ 81) mBlk1 (fun m => cLoP (3 * m)) +
       word (2 ^ 81) mBlk1 (fun m => cLoP (3 * m + 1)) +
       word (2 ^ 81) mBlk1 (fun m => cLoP (3 * m + 2))) +
      3 * (salt + (word (2 ^ 81) mBlk (fun m => m * aLoTailFn m) <<< 81)) =
      word (2 ^ 81) mBlk1 blkLoFn1 := by
    have hmul3 : 3 * (salt + (word (2 ^ 81) mBlk (fun m => m * aLoTailFn m) <<< 81)) =
        word (2 ^ 81) mBlk1 (fun i => if i = 0 then 3 * salt else 3 * ((i - 1) * aLoTailFn (i - 1))) := by
      dsimp [mBlk1]
      rw [Nat.mul_add, Nat.shiftLeft_eq, ← mul_assoc, mul_word, ← Nat.shiftLeft_eq]
      exact word81_cons_eq (3 * salt) mBlk (fun m => 3 * (m * aLoTailFn m))
    rw [hmul3]; simp_rw [word_add, mul_word, word_add]
    apply word_congr; intro m _
    cases m with
    | zero =>
      simp [aLoP, cLoP, blkLoFn1, kLo, aSalt, cSaltLo]; ring
    | succ m' =>
      have h0 : ¬ 3 * (m' + 1) < 3 := by omega
      have h1 : ¬ 3 * (m' + 1) + 1 < 3 := by omega
      have h2 : ¬ 3 * (m' + 1) + 2 < 3 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        aLoP, cLoP, h0, h1, h2, aLoTailFn, blkLoFn1, blkLoFn, sLoTermFn, win_sLoTerm,
        show 3 * (m' + 1) - 3 = 3 * m' by omega,
        show 3 * (m' + 1) + 1 - 3 = 3 * m' + 1 by omega,
        show 3 * (m' + 1) + 2 - 3 = 3 * m' + 2 by omega]
      ring
  have hblkHi_w : winBase * (word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m)) +
      word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m + 1)) +
      word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m + 2))) +
      (word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m + 1)) +
       2 * word (2 ^ 81) mBlk1 (fun m => aHiP (3 * m + 2))) +
      (word (2 ^ 81) mBlk1 (fun m => cHiP (3 * m)) +
       word (2 ^ 81) mBlk1 (fun m => cHiP (3 * m + 1)) +
       word (2 ^ 81) mBlk1 (fun m => cHiP (3 * m + 2))) +
      3 * (salt + (word (2 ^ 81) mBlk (fun m => m * aHiTailFn m) <<< 81)) =
      word (2 ^ 81) mBlk1 blkHiFn1 := by
    have hmul3 : 3 * (salt + (word (2 ^ 81) mBlk (fun m => m * aHiTailFn m) <<< 81)) =
        word (2 ^ 81) mBlk1 (fun i => if i = 0 then 3 * salt else 3 * ((i - 1) * aHiTailFn (i - 1))) := by
      dsimp [mBlk1]
      rw [Nat.mul_add, Nat.shiftLeft_eq, ← mul_assoc, mul_word, ← Nat.shiftLeft_eq]
      exact word81_cons_eq (3 * salt) mBlk (fun m => 3 * (m * aHiTailFn m))
    rw [hmul3]; simp_rw [word_add, mul_word, word_add]
    apply word_congr; intro m _
    cases m with
    | zero =>
      simp [aHiP, cHiP, blkHiFn1, kHi, aSalt, cSaltHi]; ring
    | succ m' =>
      have h0 : ¬ 3 * (m' + 1) < 3 := by omega
      have h1 : ¬ 3 * (m' + 1) + 1 < 3 := by omega
      have h2 : ¬ 3 * (m' + 1) + 2 < 3 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        aHiP, cHiP, h0, h1, h2, aHiTailFn, blkHiFn1, blkHiFn, sHiTermFn, win_sHiTerm,
        show 3 * (m' + 1) - 3 = 3 * m' by omega,
        show 3 * (m' + 1) + 1 - 3 = 3 * m' + 1 by omega,
        show 3 * (m' + 1) + 2 - 3 = 3 * m' + 2 by omega]
      ring
  rw [hblkLo_w] at hchkLo2
  rw [hblkHi_w] at hchkHi2
  have hkLo_lt : kLo < 2 ^ 54 := by
    have h1 : B_A - 101 * salt ≤ 2 ^ 29 := by rw [hBA]; exact Nat.sub_le _ _
    have h2 : winBase + 1 ≤ 2 ^ 22 := hwb_lt
    have h3 : (winBase + 1) * (3 * (B_A - 101 * salt)) ≤ 2 ^ 22 * (3 * 2 ^ 29) := Nat.mul_le_mul h2 (by omega)
    have h4 : B_C - 2520 * salt ≤ 2 ^ 32 := by rw [hBC]; exact Nat.sub_le _ _
    dsimp [kLo]; omega
  have hkHi_lt : kHi < 2 ^ 54 := by
    have h1 : B_A - 101 * salt ≤ 2 ^ 29 := by rw [hBA]; exact Nat.sub_le _ _
    have h2 : winBase + 1 ≤ 2 ^ 22 := hwb_lt
    have h3 : (winBase + 1) * (3 * (B_A - 101 * salt)) ≤ 2 ^ 22 * (3 * 2 ^ 29) := Nat.mul_le_mul h2 (by omega)
    dsimp [kHi]; omega
  have bsLoTerm : ∀ t < winLen, sLoTermFn t < 2 ^ 54 := fun t ht => by
    have h1 := (haLo_ok (3 + t) (by omega)).2
    have h2 := (hcLo_ok (3 + t) (by omega)).2
    dsimp [aLoP, cLoP] at h1 h2
    have hnot : ¬ 3 + t < 3 := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2
    have h3 : winBase + t < 2 ^ 23 := by omega
    have h4 : (winBase + t) * win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t < 2 ^ 23 * 2 ^ 30 :=
      (Nat.mul_le_mul_right _ h3.le).trans_lt (Nat.mul_lt_mul_of_pos_left h1 (by positivity))
    dsimp [sLoTermFn, win_sLoTerm]; omega
  have bsHiTerm : ∀ t < winLen, sHiTermFn t < 2 ^ 54 := fun t ht => by
    have h1 := (haHi_ok (3 + t) (by omega)).2
    have h2 := hcHi_lt (3 + t) (by omega)
    dsimp [aHiP, cHiP] at h1 h2
    have hnot : ¬ 3 + t < 3 := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2
    have h3 : winBase + t < 2 ^ 23 := by omega
    have h4 : (winBase + t) * win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t < 2 ^ 23 * 2 ^ 30 :=
      (Nat.mul_le_mul_right _ h3.le).trans_lt (Nat.mul_lt_mul_of_pos_left h1 (by positivity))
    dsimp [sHiTermFn, win_sHiTerm]; omega
  have hpsLo_cap : ∀ i < mBlk1, (∑ j ∈ Finset.range (i + 1), blkLoFn1 j) < 2 ^ 76 := fun i hi => by
    have hle : ∀ j ∈ Finset.range (i + 1), blkLoFn1 j ≤ 3 * 2 ^ 54 := fun j hj => by
      have hj' := Finset.mem_range.mp hj
      cases j with
      | zero => dsimp [blkLoFn1]; omega
      | succ j' =>
        have := bsLoTerm (3 * j') (by omega); have := bsLoTerm (3 * j' + 1) (by omega); have := bsLoTerm (3 * j' + 2) (by omega)
        dsimp [blkLoFn1, blkLoFn]; omega
    calc ∑ j ∈ Finset.range (i + 1), blkLoFn1 j ≤ ∑ _j ∈ Finset.range (i + 1), 3 * 2 ^ 54 := Finset.sum_le_sum hle
      _ = (i + 1) * (3 * 2 ^ 54) := by simp
      _ ≤ (2 ^ 18 + 1) * (3 * 2 ^ 54) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 76 := by decide
  have hpsHi_cap : ∀ i < mBlk1, (∑ j ∈ Finset.range (i + 1), blkHiFn1 j) < 2 ^ 76 := fun i hi => by
    have hle : ∀ j ∈ Finset.range (i + 1), blkHiFn1 j ≤ 3 * 2 ^ 54 := fun j hj => by
      have hj' := Finset.mem_range.mp hj
      cases j with
      | zero => dsimp [blkHiFn1]; omega
      | succ j' =>
        have := bsHiTerm (3 * j') (by omega); have := bsHiTerm (3 * j' + 1) (by omega); have := bsHiTerm (3 * j' + 2) (by omega)
        dsimp [blkHiFn1, blkHiFn]; omega
    calc ∑ j ∈ Finset.range (i + 1), blkHiFn1 j ≤ ∑ _j ∈ Finset.range (i + 1), 3 * 2 ^ 54 := Finset.sum_le_sum hle
      _ = (i + 1) * (3 * 2 ^ 54) := by simp
      _ ≤ (2 ^ 18 + 1) * (3 * 2 ^ 54) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 76 := by decide
  have hpsLo_eq : prefixSum 81 mBlk1 (word (2 ^ 81) mBlk1 blkLoFn1) =
      word (2 ^ 81) mBlk1 (fun i => ∑ j ∈ Finset.range (i + 1), blkLoFn1 j) :=
    prefixSum_eq 81 mBlk1 _ blkLoFn1 (fun i hi => (hpsLo_cap i hi).trans (by decide)) rfl
  have hpsHi_eq : prefixSum 81 mBlk1 (word (2 ^ 81) mBlk1 blkHiFn1) =
      word (2 ^ 81) mBlk1 (fun i => ∑ j ∈ Finset.range (i + 1), blkHiFn1 j) :=
    prefixSum_eq 81 mBlk1 _ blkHiFn1 (fun i hi => (hpsHi_cap i hi).trans (by decide)) rfl
  rw [hpsLo_eq] at hchkLo2
  rw [hpsHi_eq] at hchkHi2
  have hpow72 : 1 <<< 72 = 2 ^ 72 := by decide
  rw [hpow72] at hpref_lt
  have hvLo_w : ctx.oW1 * prefLo + word (2 ^ 81) mBlk1 (fun i => ∑ j ∈ Finset.range (i + 1), blkLoFn1 j) =
      word (2 ^ 81) mBlk1 (fun i => prefLo + ∑ j ∈ Finset.range (i + 1), blkLoFn1 j) := by
    rw [hoW1, word_const_mul, word_add]
  have hvHi_w : ctx.oW1 * prefHi + word (2 ^ 81) mBlk1 (fun i => ∑ j ∈ Finset.range (i + 1), blkHiFn1 j) =
      word (2 ^ 81) mBlk1 (fun i => prefHi + ∑ j ∈ Finset.range (i + 1), blkHiFn1 j) := by
    rw [hoW1, word_const_mul, word_add]
  rw [hvLo_w] at hchkLo2
  rw [hvHi_w] at hchkHi2
  have hoWhi_w : ctx.oWhi1 = word (2 ^ 81) mBlk1 (fun _ => 2 ^ 80) := by
    rw [hoWhi1, hoW1, Nat.shiftLeft_eq, word_const_mul]
  let refLoFn1 : ℕ → ℕ := fun i => if i = 0 then kLo else loFn2 (i - 1) + kLo
  let refHiFn1 : ℕ → ℕ := fun i => if i = 0 then (2 ^ 75 - 1) + kHi else hiFn2 (i - 1) + kHi
  have hrefLo_w : ctx.refLo2Sh + ctx.oW1 * kLo = word (2 ^ 81) mBlk1 refLoFn1 := by
    have h0 : ctx.refLo2Sh = word (2 ^ 81) mBlk1 (fun i => if i = 0 then 0 else loFn2 (i - 1)) := by
      dsimp [mBlk1]
      rw [hlo2, ← Nat.zero_add (word (2 ^ 81) mBlk loFn2 <<< 81)]
      exact word81_cons_eq 0 mBlk loFn2
    rw [h0, hoW1, word_const_mul, word_add]
    apply word_congr; intro i _
    cases i <;> simp [refLoFn1]
  have hrefHi_w : ctx.refHi2Sh + ctx.oW1 * kHi = word (2 ^ 81) mBlk1 refHiFn1 := by
    have h0 : ctx.refHi2Sh = word (2 ^ 81) mBlk1 (fun i => if i = 0 then 2 ^ 75 - 1 else hiFn2 (i - 1)) := by
      dsimp [mBlk1]
      rw [hhi2]
      exact word81_cons_eq (2 ^ 75 - 1) mBlk hiFn2
    rw [h0, hoW1, word_const_mul, word_add]
    apply word_congr; intro i _
    cases i <;> simp [refHiFn1]
  rw [hrefLo_w] at hchkLo2
  rw [hrefHi_w] at hchkHi2
  have bvLo : ∀ i < mBlk1, prefLo + ∑ j ∈ Finset.range (i + 1), blkLoFn1 j < 2 ^ 80 := fun i hi => by
    have := hpsLo_cap i hi; omega
  have bvHi : ∀ i < mBlk1, prefHi + ∑ j ∈ Finset.range (i + 1), blkHiFn1 j < 2 ^ 80 := fun i hi => by
    have := hpsHi_cap i hi; omega
  have brefLo : ∀ i < mBlk1, refLoFn1 i < 2 ^ 80 := fun i hi => by
    dsimp [refLoFn1]; split_ifs with h0
    · omega
    · have := (hlt_ref (i - 1) (by omega)).1; omega
  have brefHi : ∀ i < mBlk1, refHiFn1 i < 2 ^ 80 := fun i hi => by
    dsimp [refHiFn1]; split_ifs with h0
    · omega
    · have := (hlt_ref (i - 1) (by omega)).2; omega
  have hLo2 : ∀ i < mBlk1, refLoFn1 i ≤ prefLo + ∑ j ∈ Finset.range (i + 1), blkLoFn1 j :=
    allLeW_sound 81 80 mBlk1 ctx.oWhi1 _ _ refLoFn1 _ (by decide) hoWhi_w rfl rfl brefLo bvLo hchkLo2
  have hHi2 : ∀ i < mBlk1, prefHi + ∑ j ∈ Finset.range (i + 1), blkHiFn1 j ≤ refHiFn1 i :=
    allLeW_sound 81 80 mBlk1 ctx.oWhi1 _ _ _ refHiFn1 (by decide) hoWhi_w rfl rfl bvHi brefHi hchkHi2
  have hsum_blkLo : ∀ m, (∑ j ∈ Finset.range (m + 2), blkLoFn1 j) = kLo + ∑ j ∈ Finset.range (m + 1), blkLoFn j := fun m => by
    rw [Finset.sum_range_succ']
    have hz : blkLoFn1 0 = kLo := rfl
    rw [hz, add_comm]
    rfl
  have hsum_blkHi : ∀ m, (∑ j ∈ Finset.range (m + 2), blkHiFn1 j) = kHi + ∑ j ∈ Finset.range (m + 1), blkHiFn j := fun m => by
    rw [Finset.sum_range_succ']
    have hz : blkHiFn1 0 = kHi := rfl
    rw [hz, add_comm]
    rfl
  intro m hm_blk
  dsimp only
  have hm1_lt : m + 1 < mBlk1 := by omega
  constructor
  · have h1 := hLo2 (m + 1) hm1_lt
    simp only [refLoFn1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h1
    rw [hsum_blkLo m] at h1
    have hb := sum_range_block3 m sLoTermFn
    change ∑ t ∈ Finset.range (3 * m + 2 + 1), sLoTermFn t = ∑ j ∈ Finset.range (m + 1), blkLoFn j at hb
    rw [hb]; omega
  · have h1 := hHi2 (m + 1) hm1_lt
    simp only [refHiFn1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h1
    rw [hsum_blkHi m] at h1
    have hb := sum_range_block3 m sHiTermFn
    change ∑ t ∈ Finset.range (3 * m + 2 + 1), sHiTermFn t = ∑ j ∈ Finset.range (m + 1), blkHiFn j at hb
    rw [hb]; omega


set_option maxHeartbeats 1200000 in
private theorem checkOneRes27Win_sound {winBase mBlk kBits salt prefLo prefHi : ℕ}
    (hwb_ge : 12 ≤ winBase) (hwb_lt : winBase < 2 ^ 22)
    (hmBlk_pos : 0 < mBlk) (hmBlk_lt : mBlk < 2 ^ 18) (hmBlk_kB : mBlk ≤ 2 ^ kBits)
    (hsalt : salt < 512)
    (ctx : S3BCtx)
    (loFn2 hiFn2 : ℕ → ℕ)
    (hoW1 : ctx.oW1 = fastOnes 81 (mBlk + 1)) (hoWhi1 : ctx.oWhi1 = ctx.oW1 <<< 80)
    (hmW1 : ctx.mW_w1 = ctx.oW1 * (2 ^ 27 - 1))
    (hb29_1 : ctx.b29_1 = ctx.oW1 * (1 <<< 29)) (hb32_1 : ctx.b32_1 = ctx.oW1 * (1 <<< 32))
    (hbms1 : ctx.bmsK1 = (mkBitSelMasksK 81 kBits mBlk).map fun p => (p.1, Nat.shiftLeft p.2 81))
    (hlo2 : ctx.refLo2Sh = word (2 ^ 81) mBlk loFn2 <<< 81)
    (hhi2 : ctx.refHi2Sh = (2 ^ 75 - 1) + (word (2 ^ 81) mBlk hiFn2 <<< 81))
    (hlt_ref : ∀ m < mBlk, loFn2 m < 2 ^ 74 ∧ hiFn2 m < 2 ^ 74)
    (t2 t3 t4 t5 t6 t7 : ℕ)
    (w2uFn w3uFn w4uFn w5uFn w6uFn w7uFn w2sFn w3sFn w4sFn w5sFn w6sFn w7sFn : ℕ → ℕ)
    (hw2u : t2 >>> (27 * ctx.pref2) = word (2 ^ 27) (3 * mBlk) w2uFn)
    (hw3u : t3 >>> (27 * ctx.pref3) = word (2 ^ 27) (3 * mBlk) w3uFn)
    (hw4u : t4 >>> (27 * ctx.pref4) = word (2 ^ 27) (3 * mBlk) w4uFn)
    (hw5u : t5 >>> (27 * ctx.pref5) = word (2 ^ 27) (3 * mBlk) w5uFn)
    (hw6u : t6 >>> (27 * ctx.pref6) = word (2 ^ 27) (3 * mBlk) w6uFn)
    (hw7u : t7 <<< (27 * ctx.sh7) = word (2 ^ 27) (3 * mBlk) w7uFn)
    (hw2s : Nat.land (t2 >>> (27 * (ctx.pref2 - 2))) ctx.mWin = word (2 ^ 27) (3 * mBlk) w2sFn)
    (hw3s : Nat.land (t3 >>> (27 * (ctx.pref3 - 3))) ctx.mWin = word (2 ^ 27) (3 * mBlk) w3sFn)
    (hw4s : Nat.land (t4 >>> (27 * (ctx.pref4 - 4))) ctx.mWin = word (2 ^ 27) (3 * mBlk) w4sFn)
    (hw5s : Nat.land (t5 >>> (27 * (ctx.pref5 - 5))) ctx.mWin = word (2 ^ 27) (3 * mBlk) w5sFn)
    (hw6s : Nat.land (t6 >>> (27 * (ctx.pref6 - 6))) ctx.mWin = word (2 ^ 27) (3 * mBlk) w6sFn)
    (hw7s : (Nat.land t7 ctx.mT7s) <<< (27 * (ctx.sh7 + 7)) = word (2 ^ 27) (3 * mBlk) w7sFn)
    (bw2u : ∀ t < 3 * mBlk, w2uFn t < 2 ^ 20) (bw3u : ∀ t < 3 * mBlk, w3uFn t < 2 ^ 21)
    (bw4u : ∀ t < 3 * mBlk, w4uFn t < 2 ^ 20) (bw5u : ∀ t < 3 * mBlk, w5uFn t < 2 ^ 20)
    (bw6u : ∀ t < 3 * mBlk, w6uFn t < 2 ^ 20) (bw7u : ∀ t < 3 * mBlk, w7uFn t < 2 ^ 20)
    (bw2s : ∀ t < 3 * mBlk, w2sFn t < 2 ^ 20) (bw3s : ∀ t < 3 * mBlk, w3sFn t < 2 ^ 21)
    (bw4s : ∀ t < 3 * mBlk, w4sFn t < 2 ^ 20) (bw5s : ∀ t < 3 * mBlk, w5sFn t < 2 ^ 20)
    (bw6s : ∀ t < 3 * mBlk, w6sFn t < 2 ^ 20) (bw7s : ∀ t < 3 * mBlk, w7sFn t < 2 ^ 20)
    (hpref_lt : prefLo < 1 <<< 72 ∧ prefHi < 1 <<< 72)
    (hctx_wb : ctx.winBase = winBase) (hctx_mBlk : ctx.mBlk = mBlk)
    (hwin : checkOneRes27Win ctx salt prefLo prefHi t2 t3 t4 t5 t6 t7 = true) :
    ∀ m < mBlk,
      let u := 3 * m + 2
      (loFn2 m ≤
        prefLo + ∑ t ∈ Finset.range (u + 1), win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t) ∧
      (prefHi + ∑ t ∈ Finset.range (u + 1), win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t ≤
        hiFn2 m) := by
  have bw2u_27 : ∀ t < 3 * mBlk, w2uFn t < 2 ^ 27 := fun t ht => (bw2u t ht).trans (by decide)
  have bw3u_27 : ∀ t < 3 * mBlk, w3uFn t < 2 ^ 27 := fun t ht => (bw3u t ht).trans (by decide)
  have bw4u_27 : ∀ t < 3 * mBlk, w4uFn t < 2 ^ 27 := fun t ht => (bw4u t ht).trans (by decide)
  have bw5u_27 : ∀ t < 3 * mBlk, w5uFn t < 2 ^ 27 := fun t ht => (bw5u t ht).trans (by decide)
  have bw6u_27 : ∀ t < 3 * mBlk, w6uFn t < 2 ^ 27 := fun t ht => (bw6u t ht).trans (by decide)
  have bw7u_27 : ∀ t < 3 * mBlk, w7uFn t < 2 ^ 27 := fun t ht => (bw7u t ht).trans (by decide)
  have bw2s_27 : ∀ t < 3 * mBlk, w2sFn t < 2 ^ 27 := fun t ht => (bw2s t ht).trans (by decide)
  have bw3s_27 : ∀ t < 3 * mBlk, w3sFn t < 2 ^ 27 := fun t ht => (bw3s t ht).trans (by decide)
  have bw4s_27 : ∀ t < 3 * mBlk, w4sFn t < 2 ^ 27 := fun t ht => (bw4s t ht).trans (by decide)
  have bw5s_27 : ∀ t < 3 * mBlk, w5sFn t < 2 ^ 27 := fun t ht => (bw5s t ht).trans (by decide)
  have bw6s_27 : ∀ t < 3 * mBlk, w6sFn t < 2 ^ 27 := fun t ht => (bw6s t ht).trans (by decide)
  have bw7s_27 : ∀ t < 3 * mBlk, w7sFn t < 2 ^ 27 := fun t ht => (bw7s t ht).trans (by decide)
  have pad3_sum (s1 s2 : ℕ) (f1 f2 : ℕ → ℕ) :
      word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn s1 f1) + word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn s2 f2) =
      word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (s1 + s2) (fun t => f1 t + f2 t)) := by
    rw [word_add]; apply word_congr; intro t _; dsimp [pad3Fn]; split_ifs <;> omega
  have pad3_mul (c s : ℕ) (f : ℕ → ℕ) :
      c * word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn s f) =
      word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (c * s) (fun t => c * f t)) := by
    rw [mul_word]; apply word_congr; intro t _; dsimp [pad3Fn]; split_ifs <;> omega
  let s3 := salt + (salt <<< 27) + (salt <<< 54)
  let w2uW := s3 + ((t2 >>> (27 * ctx.pref2)) <<< 81)
  let w2sW := s3 + (((t2 >>> (27 * (ctx.pref2 - 2))).land ctx.mWin) <<< 81)
  let w3uW := s3 + ((t3 >>> (27 * ctx.pref3)) <<< 81)
  let w3sW := s3 + (((t3 >>> (27 * (ctx.pref3 - 3))).land ctx.mWin) <<< 81)
  let w4uW := s3 + ((t4 >>> (27 * ctx.pref4)) <<< 81)
  let w4sW := s3 + (((t4 >>> (27 * (ctx.pref4 - 4))).land ctx.mWin) <<< 81)
  let w5uW := s3 + ((t5 >>> (27 * ctx.pref5)) <<< 81)
  let w5sW := s3 + (((t5 >>> (27 * (ctx.pref5 - 5))).land ctx.mWin) <<< 81)
  let w6uW := s3 + ((t6 >>> (27 * ctx.pref6)) <<< 81)
  let w6sW := s3 + (((t6 >>> (27 * (ctx.pref6 - 6))).land ctx.mWin) <<< 81)
  let w7uW := s3 + (t7 <<< (81 + 27 * ctx.sh7))
  let w7sW := s3 + ((t7.land ctx.mT7s) <<< (81 + 27 * (ctx.sh7 + 7)))
  let evLoW := 6 * w2uW + 3 * w4uW + 2 * w6uW
  let odLoW := 35 * w3sW + 21 * w5sW + 15 * w7sW
  let sLoW := w2uW + w3sW + (w4uW + w5sW) + (w6uW + w7sW)
  let evHiW := 6 * w2sW + 3 * w4sW + 2 * w6sW
  let odHiW := 35 * w3uW + 21 * w5uW + 15 * w7uW
  let sHiW := w2sW + w3uW + (w4sW + w5uW) + (w6sW + w7uW)
  have hcore : checkOneRes27Core ctx salt prefLo prefHi evLoW odLoW sLoW evHiW odHiW sHiW = true := by
    unfold checkOneRes27Win at hwin
    simp only [fBeq_eq] at hwin
    exact hwin
  have ew2u : w2uW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w2uFn) :=
    word27_pad3_eq salt mBlk w2uFn (by omega) bw2u_27 _ hw2u
  have ew3u : w3uW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w3uFn) :=
    word27_pad3_eq salt mBlk w3uFn (by omega) bw3u_27 _ hw3u
  have ew4u : w4uW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w4uFn) :=
    word27_pad3_eq salt mBlk w4uFn (by omega) bw4u_27 _ hw4u
  have ew5u : w5uW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w5uFn) :=
    word27_pad3_eq salt mBlk w5uFn (by omega) bw5u_27 _ hw5u
  have ew6u : w6uW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w6uFn) :=
    word27_pad3_eq salt mBlk w6uFn (by omega) bw6u_27 _ hw6u
  have ew7u : w7uW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w7uFn) := by
    dsimp [w7uW, s3]
    have hs3 : t7 <<< (81 + 27 * ctx.sh7) = (t7 <<< (27 * ctx.sh7)) <<< 81 := by
      rw [Nat.shiftLeft_eq, add_comm 81, pow_add, ← mul_assoc, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq]
    rw [hs3]
    exact word27_pad3_eq salt mBlk w7uFn (by omega) bw7u_27 _ hw7u
  have ew2s : w2sW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w2sFn) :=
    word27_pad3_eq salt mBlk w2sFn (by omega) bw2s_27 _ hw2s
  have ew3s : w3sW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w3sFn) :=
    word27_pad3_eq salt mBlk w3sFn (by omega) bw3s_27 _ hw3s
  have ew4s : w4sW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w4sFn) :=
    word27_pad3_eq salt mBlk w4sFn (by omega) bw4s_27 _ hw4s
  have ew5s : w5sW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w5sFn) :=
    word27_pad3_eq salt mBlk w5sFn (by omega) bw5s_27 _ hw5s
  have ew6s : w6sW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w6sFn) :=
    word27_pad3_eq salt mBlk w6sFn (by omega) bw6s_27 _ hw6s
  have ew7s : w7sW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn salt w7sFn) := by
    dsimp [w7sW, s3]
    have hs3 : (t7 &&& ctx.mT7s) <<< (81 + 27 * (ctx.sh7 + 7)) =
        ((t7 &&& ctx.mT7s) <<< (27 * (ctx.sh7 + 7))) <<< 81 := by
      rw [Nat.shiftLeft_eq, add_comm 81, pow_add, ← mul_assoc, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq]
    rw [hs3]
    exact word27_pad3_eq salt mBlk w7sFn (by omega) bw7s_27 _ hw7s
  have wevLo : evLoW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (11 * salt) (win_evFn w2uFn w4uFn w6uFn)) := by
    dsimp [evLoW]; rw [ew2u, ew4u, ew6u, pad3_mul, pad3_mul, pad3_mul, pad3_sum, pad3_sum]
    apply word_congr; intro t _; dsimp [pad3Fn, win_evFn]; split_ifs <;> omega
  have wodLo : odLoW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (71 * salt) (win_odFn w3sFn w5sFn w7sFn)) := by
    dsimp [odLoW]; rw [ew3s, ew5s, ew7s, pad3_mul, pad3_mul, pad3_mul, pad3_sum, pad3_sum]
    apply word_congr; intro t _; dsimp [pad3Fn, win_odFn]; split_ifs <;> omega
  have wsLo : sLoW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (6 * salt) (win_sFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn)) := by
    dsimp [sLoW]; rw [ew2u, ew3s, ew4u, ew5s, ew6u, ew7s, pad3_sum, pad3_sum, pad3_sum, pad3_sum, pad3_sum]
    apply word_congr; intro t _; dsimp [pad3Fn, win_sFn]; split_ifs <;> omega
  have wevHi : evHiW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (11 * salt) (win_evFn w2sFn w4sFn w6sFn)) := by
    dsimp [evHiW]; rw [ew2s, ew4s, ew6s, pad3_mul, pad3_mul, pad3_mul, pad3_sum, pad3_sum]
    apply word_congr; intro t _; dsimp [pad3Fn, win_evFn]; split_ifs <;> omega
  have wodHi : odHiW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (71 * salt) (win_odFn w3uFn w5uFn w7uFn)) := by
    dsimp [odHiW]; rw [ew3u, ew5u, ew7u, pad3_mul, pad3_mul, pad3_mul, pad3_sum, pad3_sum]
    apply word_congr; intro t _; dsimp [pad3Fn, win_odFn]; split_ifs <;> omega
  have wsHi : sHiW = word (2 ^ 27) (3 * (mBlk + 1)) (pad3Fn (6 * salt) (win_sFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn)) := by
    dsimp [sHiW]; rw [ew2s, ew3u, ew4s, ew5u, ew6s, ew7u, pad3_sum, pad3_sum, pad3_sum, pad3_sum, pad3_sum]
    apply word_congr; intro t _; dsimp [pad3Fn, win_sFn]; split_ifs <;> omega
  exact checkOneRes27_words_ok hwb_ge hwb_lt hmBlk_pos hmBlk_lt hmBlk_kB hsalt ctx loFn2 hiFn2
    hoW1 hoWhi1 hmW1 hb29_1 hb32_1 hbms1 hlo2 hhi2 hlt_ref
    w2uFn w3uFn w4uFn w5uFn w6uFn w7uFn w2sFn w3sFn w4sFn w5sFn w6sFn w7sFn
    bw2u bw3u bw4u bw5u bw6u bw7u bw2s bw3s bw4s bw5s bw6s bw7s
    evLoW odLoW sLoW evHiW odHiW sHiW wevLo wodLo wsLo wevHi wodHi wsHi hpref_lt hctx_wb hctx_mBlk hcore


theorem highTerm_shift_win_Z {M0v off winBase : ℕ} (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (q k pref u : ℕ) (hwb : k * off + pref = winBase) (a : ℕ)
    (cFn wuFn : ℕ → ℕ)
    (hcFn : ∀ r, cFn r = count q wheel B0 (logBin M0v) k a (k * off + r))
    (hwuFn : ∀ i, wuFn i = cFn (pref + i)) :
    (highTerm q wheel B0 (logBin M0v) k a (winBase + u) : ℤ) =
      ((∑ i ∈ Finset.range pref, (k * off + i) * cFn i : ℕ) : ℤ) +
      (k : ℤ) * ((∑ i ∈ Finset.range pref, cFn i : ℕ) : ℤ) +
      ∑ t ∈ Finset.range (u + 1), (((winBase + t + k : ℕ) : ℤ) * (wuFn t : ℤ)) := by
  have hp_eq := Psum_shift_eq (winBase := winBase) hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q k pref u hwb.symm a
  have hq_eq := Qsum_shift_eq (winBase := winBase) hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q k pref u hwb.symm a
  have hc_sum : (∑ i ∈ Finset.range pref, cFn i) =
      ∑ i ∈ Finset.range pref, count q wheel B0 (logBin M0v) k a (k * off + i) :=
    Finset.sum_congr rfl fun i _ => hcFn i
  have hqc_sum : (∑ i ∈ Finset.range pref, (k * off + i) * cFn i) =
      ∑ i ∈ Finset.range pref, (k * off + i) * count q wheel B0 (logBin M0v) k a (k * off + i) :=
    Finset.sum_congr rfl fun i _ => by rw [hcFn i]
  have hpt : (∑ t ∈ Finset.range (u + 1), wuFn t) =
      ∑ t ∈ Finset.range (u + 1), count q wheel B0 (logBin M0v) k a (winBase + t) :=
    Finset.sum_congr rfl fun t _ => by rw [hwuFn t, hcFn, show k * off + (pref + t) = winBase + t by omega]
  have hwu : (∑ t ∈ Finset.range (u + 1), (winBase + t) * wuFn t) =
      ∑ t ∈ Finset.range (u + 1), (winBase + t) * count q wheel B0 (logBin M0v) k a (winBase + t) :=
    Finset.sum_congr rfl fun t _ => by rw [hwuFn t, hcFn, show k * off + (pref + t) = winBase + t by omega]
  have hc : (∑ t ∈ Finset.range (u + 1), (((winBase + t + k : ℕ) : ℤ) * (wuFn t : ℤ))) =
      ((∑ t ∈ Finset.range (u + 1), (winBase + t) * wuFn t : ℕ) : ℤ) +
      (k : ℤ) * ((∑ t ∈ Finset.range (u + 1), wuFn t : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  unfold highTerm
  rw [hq_eq, hp_eq, ← hc_sum, ← hqc_sum, ← hpt, ← hwu, hc]
  push_cast
  ring


theorem lowTerm_shift_win_Z {M0v off winBase : ℕ} (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (q k pref u : ℕ) (hwb : k * off + pref = winBase) (hk_pref : k ≤ pref) (a : ℕ)
    (cFn wsFn : ℕ → ℕ)
    (hcFn : ∀ r, cFn r = count q wheel B0 (logBin M0v) k a (k * off + r))
    (hwsFn : ∀ i, wsFn i = cFn (pref - k + i))
    (hle : ∑ r ∈ Finset.range k, (winBase - k + r) * cFn (pref - k + r) ≤
      ∑ i ∈ Finset.range pref, (k * off + i) * cFn i) :
    (lowTerm q wheel B0 (logBin M0v) k a (winBase + u) : ℤ) =
      (((∑ i ∈ Finset.range pref, (k * off + i) * cFn i : ℕ) : ℤ) -
       ((∑ r ∈ Finset.range k, (winBase - k + r) * cFn (pref - k + r) : ℕ) : ℤ)) +
      ∑ t ∈ Finset.range (u + 1), (((winBase + t - k : ℕ) : ℤ) * (wsFn t : ℤ)) := by
  have hl_eq := Qsum_shift_sub_eq (winBase := winBase) hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q k pref u hk_pref hwb.symm a
  have hqc_sum : (∑ i ∈ Finset.range pref, (k * off + i) * cFn i) =
      ∑ i ∈ Finset.range pref, (k * off + i) * count q wheel B0 (logBin M0v) k a (k * off + i) :=
    Finset.sum_congr rfl fun i _ => by rw [hcFn i]
  have htail_sum : (∑ r ∈ Finset.range k, (winBase - k + r) * cFn (pref - k + r)) =
      ∑ r ∈ Finset.range k, (winBase - k + r) * count q wheel B0 (logBin M0v) k a (k * off + (pref - k + r)) :=
    Finset.sum_congr rfl fun r _ => by rw [hcFn]
  have hws : (∑ t ∈ Finset.range (u + 1), (winBase + t - k) * wsFn t) =
      ∑ t ∈ Finset.range (u + 1), (winBase + t - k) * count q wheel B0 (logBin M0v) k a (winBase + t - k) :=
    Finset.sum_congr rfl fun t _ => by rw [hwsFn t, hcFn, show k * off + (pref - k + t) = winBase + t - k by omega]
  unfold lowTerm
  rw [hl_eq, ← hqc_sum, ← htail_sum, ← hws]
  simp only [Nat.cast_add, Nat.cast_sub hle, Nat.cast_sum, Nat.cast_mul]


set_option maxHeartbeats 1200000 in
theorem checkOneRes27_sound {M0v off bb lenB winBase mBlk kBits nCol81 len2 len3 len4 len5 len6 len7 len7s salt : ℕ}
    (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hbb_eq : off + lenB = bb + 1) (hwb_ge : bb + 1 ≤ winBase) (hwb_lt : winBase < 2 ^ 22)
    (hmBlk_pos : 0 < mBlk) (hmBlk_lt : mBlk < 2 ^ 18) (hmBlk_kB : mBlk ≤ 2 ^ kBits)
    (hnCol : nCol81 ≤ 520000) (hlenB_col : lenB ≤ 3 * nCol81)
    (hsalt : salt < 512)
    (q a : ℕ) (ctx : S3BCtx)
    (hctx_off : ctx.off = off) (hctx_wb : ctx.winBase = winBase) (hctx_mBlk : ctx.mBlk = mBlk)
    (hpref2 : ctx.pref2 = winBase - 2 * off) (hpref3 : ctx.pref3 = winBase - 3 * off)
    (hpref4 : ctx.pref4 = winBase - 4 * off) (hpref5 : ctx.pref5 = winBase - 5 * off)
    (hpref6 : ctx.pref6 = winBase - 6 * off) (hsh7 : ctx.sh7 = 7 * off - winBase)
    (hwb2 : 2 * off + 2 ≤ winBase) (hwb3 : 3 * off + 3 ≤ winBase)
    (hwb4 : 4 * off + 4 ≤ winBase) (hwb5 : 5 * off + 5 ≤ winBase)
    (hwb6 : 6 * off + 6 ≤ winBase) (hwb7 : winBase ≤ 7 * off)
    (hl2 : ctx.pref2 + 3 * mBlk = len2) (hl3 : ctx.pref3 + 3 * mBlk = len3)
    (hl4 : ctx.pref4 + 3 * mBlk = len4) (hl5 : ctx.pref5 + 3 * mBlk = len5)
    (hl6 : ctx.pref6 + 3 * mBlk = len6) (hl7 : ctx.sh7 + len7 = 3 * mBlk)
    (hl7s : len7s + 7 = len7)
    (hp2_col : ctx.pref2 ≤ 3 * nCol81) (hp3_col : ctx.pref3 ≤ 3 * nCol81)
    (hp4_col : ctx.pref4 ≤ 3 * nCol81) (hp5_col : ctx.pref5 ≤ 3 * nCol81) (hp6_col : ctx.pref6 ≤ 3 * nCol81)
    (loFn2 hiFn2 : ℕ → ℕ)
    (hoW1 : ctx.oW1 = fastOnes 81 (mBlk + 1))
    (hoWhi1 : ctx.oWhi1 = ctx.oW1 <<< 80)
    (hmW1 : ctx.mW_w1 = ctx.oW1 * (2 ^ 27 - 1))
    (hb29_1 : ctx.b29_1 = ctx.oW1 * (1 <<< 29))
    (hb32_1 : ctx.b32_1 = ctx.oW1 * (1 <<< 32))
    (hmWin : ctx.mWin = (1 <<< (27 * (3 * mBlk))) - 1)
    (hmT7s : ctx.mT7s = (1 <<< (27 * len7s)) - 1)
    (hmP2 : ctx.mPref2 = (1 <<< (27 * ctx.pref2)) - 1)
    (hmP3 : ctx.mPref3 = (1 <<< (27 * ctx.pref3)) - 1)
    (hmP4 : ctx.mPref4 = (1 <<< (27 * ctx.pref4)) - 1)
    (hmP5 : ctx.mPref5 = (1 <<< (27 * ctx.pref5)) - 1)
    (hmP6 : ctx.mPref6 = (1 <<< (27 * ctx.pref6)) - 1)
    (hmCol : ctx.mCol81 = fastOnes 81 nCol81 * (2 ^ 27 - 1))
    (hB81 : ctx.B81m1 = 2 ^ 81 - 1)
    (hB81Sq : ctx.B81m1Sq = ctx.B81m1 * ctx.B81m1)
    (hbms1 : ctx.bmsK1 = (mkBitSelMasksK 81 kBits mBlk).map fun p => (p.1, Nat.shiftLeft p.2 81))
    (hlo2 : ctx.refLo2Sh = word (2 ^ 81) mBlk loFn2 <<< 81)
    (hhi2 : ctx.refHi2Sh = (2 ^ 75 - 1) + (word (2 ^ 81) mBlk hiFn2 <<< 81))
    (hlt_ref : ∀ m < mBlk, loFn2 m < 2 ^ 74 ∧ hiFn2 m < 2 ^ 74)
    (t1 t2 t3 t4 t5 t6 t7 : ℕ)
    (ht1 : t1 = word (2 ^ 27) lenB (fun r => count q wheel B0 (logBin M0v) 1 a (off + r)))
    (ht2 : t2 = word (2 ^ 27) len2 (fun r => count q wheel B0 (logBin M0v) 2 a (2 * off + r)))
    (ht3 : t3 = word (2 ^ 27) len3 (fun r => count q wheel B0 (logBin M0v) 3 a (3 * off + r)))
    (ht4 : t4 = word (2 ^ 27) len4 (fun r => count q wheel B0 (logBin M0v) 4 a (4 * off + r)))
    (ht5 : t5 = word (2 ^ 27) len5 (fun r => count q wheel B0 (logBin M0v) 5 a (5 * off + r)))
    (ht6 : t6 = word (2 ^ 27) len6 (fun r => count q wheel B0 (logBin M0v) 6 a (6 * off + r)))
    (ht7 : t7 = word (2 ^ 27) len7 (fun r => count q wheel B0 (logBin M0v) 7 a (7 * off + r)))
    (hc1 : ∀ r < lenB, count q wheel B0 (logBin M0v) 1 a (off + r) < 2 ^ 20)
    (hc2 : ∀ r < len2, count q wheel B0 (logBin M0v) 2 a (2 * off + r) < 2 ^ 20)
    (hc3 : ∀ r < len3, count q wheel B0 (logBin M0v) 3 a (3 * off + r) < 2 ^ 21)
    (hc4 : ∀ r < len4, count q wheel B0 (logBin M0v) 4 a (4 * off + r) < 2 ^ 20)
    (hc5 : ∀ r < len5, count q wheel B0 (logBin M0v) 5 a (5 * off + r) < 2 ^ 20)
    (hc6 : ∀ r < len6, count q wheel B0 (logBin M0v) 6 a (6 * off + r) < 2 ^ 20)
    (hc7 : ∀ r < len7, count q wheel B0 (logBin M0v) 7 a (7 * off + r) < 2 ^ 20)
    (hok : checkOneRes27 ctx salt t1 t2 t3 t4 t5 t6 t7 = true) :
    ∀ m < mBlk,
      let u := 3 * m + 2
      let j := winBase + u
      let L := fun k => lowTerm q wheel B0 (logBin M0v) k a j
      let U := fun k => highTerm q wheel B0 (logBin M0v) k a j
      ((loFn2 m : ℤ) - (B_ref + B_winLo winBase u) ≤
        420 * (L 1 : ℤ) - 210 * U 2 + 140 * L 3 - 105 * U 4 + 84 * L 5 - 70 * U 6 + 60 * L 7) ∧
      (420 * (U 1 : ℤ) - 210 * L 2 + 140 * U 3 - 105 * L 4 + 84 * U 5 - 70 * L 6 + 60 * U 7 ≤
        (hiFn2 m : ℤ) - (B_ref + B_winHi winBase u)) := by
  have h2_wb : 2 * off + ctx.pref2 = winBase := by
    rw [hpref2, add_comm, Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hwb2)]
  have h3_wb : 3 * off + ctx.pref3 = winBase := by
    rw [hpref3, add_comm, Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hwb3)]
  have h4_wb : 4 * off + ctx.pref4 = winBase := by
    rw [hpref4, add_comm, Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hwb4)]
  have h5_wb : 5 * off + ctx.pref5 = winBase := by
    rw [hpref5, add_comm, Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hwb5)]
  have h6_wb : 6 * off + ctx.pref6 = winBase := by
    rw [hpref6, add_comm, Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hwb6)]
  have h7_wb : winBase + ctx.sh7 = 7 * off := by
    rw [hsh7, add_comm, Nat.sub_add_cancel hwb7]
  have h2_ge : 2 ≤ ctx.pref2 := by rw [hpref2]; exact Nat.le_sub_of_add_le (by rw [add_comm]; exact hwb2)
  have h3_ge : 3 ≤ ctx.pref3 := by rw [hpref3]; exact Nat.le_sub_of_add_le (by rw [add_comm]; exact hwb3)
  have h4_ge : 4 ≤ ctx.pref4 := by rw [hpref4]; exact Nat.le_sub_of_add_le (by rw [add_comm]; exact hwb4)
  have h5_ge : 5 ≤ ctx.pref5 := by rw [hpref5]; exact Nat.le_sub_of_add_le (by rw [add_comm]; exact hwb5)
  have h6_ge : 6 ≤ ctx.pref6 := by rw [hpref6]; exact Nat.le_sub_of_add_le (by rw [add_comm]; exact hwb6)
  have h2_len : ctx.pref2 - 2 + 2 = ctx.pref2 := Nat.sub_add_cancel h2_ge
  have h3_len : ctx.pref3 - 3 + 3 = ctx.pref3 := Nat.sub_add_cancel h3_ge
  have h4_len : ctx.pref4 - 4 + 4 = ctx.pref4 := Nat.sub_add_cancel h4_ge
  have h5_len : ctx.pref5 - 5 + 5 = ctx.pref5 := Nat.sub_add_cancel h5_ge
  have h6_len : ctx.pref6 - 6 + 6 = ctx.pref6 := Nat.sub_add_cancel h6_ge
  have hw12 : 12 ≤ winBase :=
    le_trans (le_trans (by decide : 12 ≤ 6 * 1 + 6) (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hoff_pos) 6)) hwb6
  have hp2_off : winBase - 2 = 2 * off + (ctx.pref2 - 2) :=
    Nat.sub_eq_of_eq_add (by rw [add_assoc, h2_len, h2_wb])
  have hp3_off : winBase - 3 = 3 * off + (ctx.pref3 - 3) :=
    Nat.sub_eq_of_eq_add (by rw [add_assoc, h3_len, h3_wb])
  have hp4_off : winBase - 4 = 4 * off + (ctx.pref4 - 4) :=
    Nat.sub_eq_of_eq_add (by rw [add_assoc, h4_len, h4_wb])
  have hp5_off : winBase - 5 = 5 * off + (ctx.pref5 - 5) :=
    Nat.sub_eq_of_eq_add (by rw [add_assoc, h5_len, h5_wb])
  have hp6_off : winBase - 6 = 6 * off + (ctx.pref6 - 6) :=
    Nat.sub_eq_of_eq_add (by rw [add_assoc, h6_len, h6_wb])
  have hp2_le : ctx.pref2 ≤ len2 := (Nat.le_add_right _ _).trans_eq hl2
  have hp3_le : ctx.pref3 ≤ len3 := (Nat.le_add_right _ _).trans_eq hl3
  have hp4_le : ctx.pref4 ≤ len4 := (Nat.le_add_right _ _).trans_eq hl4
  have hp5_le : ctx.pref5 ≤ len5 := (Nat.le_add_right _ _).trans_eq hl5
  have hp6_le : ctx.pref6 ≤ len6 := (Nat.le_add_right _ _).trans_eq hl6
  have ht2_bd : ctx.pref2 - 2 + 2 ≤ len2 := by rw [h2_len]; exact hp2_le
  have ht3_bd : ctx.pref3 - 3 + 3 ≤ len3 := by rw [h3_len]; exact hp3_le
  have ht4_bd : ctx.pref4 - 4 + 4 ≤ len4 := by rw [h4_len]; exact hp4_le
  have ht5_bd : ctx.pref5 - 5 + 5 ≤ len5 := by rw [h5_len]; exact hp5_le
  have ht6_bd : ctx.pref6 - 6 + 6 ≤ len6 := by rw [h6_len]; exact hp6_le
  have hc1_27 : ∀ r < lenB, count q wheel B0 (logBin M0v) 1 a (off + r) < 2 ^ 27 :=
    fun r hr => (hc1 r hr).trans (by decide)
  have hc2_27 : ∀ r < len2, count q wheel B0 (logBin M0v) 2 a (2 * off + r) < 2 ^ 27 :=
    fun r hr => (hc2 r hr).trans (by decide)
  have hc3_27 : ∀ r < len3, count q wheel B0 (logBin M0v) 3 a (3 * off + r) < 2 ^ 27 :=
    fun r hr => (hc3 r hr).trans (by decide)
  have hc4_27 : ∀ r < len4, count q wheel B0 (logBin M0v) 4 a (4 * off + r) < 2 ^ 27 :=
    fun r hr => (hc4 r hr).trans (by decide)
  have hc5_27 : ∀ r < len5, count q wheel B0 (logBin M0v) 5 a (5 * off + r) < 2 ^ 27 :=
    fun r hr => (hc5 r hr).trans (by decide)
  have hc6_27 : ∀ r < len6, count q wheel B0 (logBin M0v) 6 a (6 * off + r) < 2 ^ 27 :=
    fun r hr => (hc6 r hr).trans (by decide)
  have hc7_27 : ∀ r < len7, count q wheel B0 (logBin M0v) 7 a (7 * off + r) < 2 ^ 27 :=
    fun r hr => (hc7 r hr).trans (by decide)
  let c1Fn := fun r => count q wheel B0 (logBin M0v) 1 a (off + r)
  let c2Fn := fun r => count q wheel B0 (logBin M0v) 2 a (2 * off + r)
  let c3Fn := fun r => count q wheel B0 (logBin M0v) 3 a (3 * off + r)
  let c4Fn := fun r => count q wheel B0 (logBin M0v) 4 a (4 * off + r)
  let c5Fn := fun r => count q wheel B0 (logBin M0v) 5 a (5 * off + r)
  let c6Fn := fun r => count q wheel B0 (logBin M0v) 6 a (6 * off + r)
  let c7Fn := fun r => count q wheel B0 (logBin M0v) 7 a (7 * off + r)
  have ht2_p : Nat.land t2 ctx.mPref2 = word (2 ^ 27) ctx.pref2 c2Fn := by
    rw [hmP2, ht2]; change word (2 ^ 27) len2 c2Fn &&& ((1 <<< (27 * ctx.pref2)) - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact word_mod_two_pow_prefix 27 len2 ctx.pref2 c2Fn hp2_le hc2_27
  have ht3_p : Nat.land t3 ctx.mPref3 = word (2 ^ 27) ctx.pref3 c3Fn := by
    rw [hmP3, ht3]; change word (2 ^ 27) len3 c3Fn &&& ((1 <<< (27 * ctx.pref3)) - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact word_mod_two_pow_prefix 27 len3 ctx.pref3 c3Fn hp3_le hc3_27
  have ht4_p : Nat.land t4 ctx.mPref4 = word (2 ^ 27) ctx.pref4 c4Fn := by
    rw [hmP4, ht4]; change word (2 ^ 27) len4 c4Fn &&& ((1 <<< (27 * ctx.pref4)) - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact word_mod_two_pow_prefix 27 len4 ctx.pref4 c4Fn hp4_le hc4_27
  have ht5_p : Nat.land t5 ctx.mPref5 = word (2 ^ 27) ctx.pref5 c5Fn := by
    rw [hmP5, ht5]; change word (2 ^ 27) len5 c5Fn &&& ((1 <<< (27 * ctx.pref5)) - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact word_mod_two_pow_prefix 27 len5 ctx.pref5 c5Fn hp5_le hc5_27
  have ht6_p : Nat.land t6 ctx.mPref6 = word (2 ^ 27) ctx.pref6 c6Fn := by
    rw [hmP6, ht6]; change word (2 ^ 27) len6 c6Fn &&& ((1 <<< (27 * ctx.pref6)) - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact word_mod_two_pow_prefix 27 len6 ctx.pref6 c6Fn hp6_le hc6_27
  have hpq1 := foldPQMod3_sound nCol81 lenB t1 c1Fn hnCol hlenB_col (fun r hr => (hc1 r hr).trans (by decide)) ht1
  have hpq2 := foldPQMod3_sound nCol81 ctx.pref2 (Nat.land t2 ctx.mPref2) c2Fn hnCol hp2_col (fun r hr => (hc2 r (hr.trans_le hp2_le)).trans (by decide)) ht2_p
  have hpq3 := foldPQMod3_sound nCol81 ctx.pref3 (Nat.land t3 ctx.mPref3) c3Fn hnCol hp3_col (fun r hr => hc3 r (hr.trans_le hp3_le)) ht3_p
  have hpq4 := foldPQMod3_sound nCol81 ctx.pref4 (Nat.land t4 ctx.mPref4) c4Fn hnCol hp4_col (fun r hr => (hc4 r (hr.trans_le hp4_le)).trans (by decide)) ht4_p
  have hpq5 := foldPQMod3_sound nCol81 ctx.pref5 (Nat.land t5 ctx.mPref5) c5Fn hnCol hp5_col (fun r hr => (hc5 r (hr.trans_le hp5_le)).trans (by decide)) ht5_p
  have hpq6 := foldPQMod3_sound nCol81 ctx.pref6 (Nat.land t6 ctx.mPref6) c6Fn hnCol hp6_col (fun r hr => (hc6 r (hr.trans_le hp6_le)).trans (by decide)) ht6_p
  rw [← hmCol, ← hB81, ← hB81Sq] at hpq1 hpq2 hpq3 hpq4 hpq5 hpq6
  have htail2 : tailQ (winBase - 2) 2 (t2 >>> (27 * (ctx.pref2 - 2))) =
      ∑ r ∈ Finset.range 2, (winBase - 2 + r) * c2Fn (ctx.pref2 - 2 + r) := by
    rw [ht2]; exact tailQ_eq 2 (winBase - 2) (ctx.pref2 - 2) len2 c2Fn ht2_bd hc2_27
  have htail3 : tailQ (winBase - 3) 3 (t3 >>> (27 * (ctx.pref3 - 3))) =
      ∑ r ∈ Finset.range 3, (winBase - 3 + r) * c3Fn (ctx.pref3 - 3 + r) := by
    rw [ht3]; exact tailQ_eq 3 (winBase - 3) (ctx.pref3 - 3) len3 c3Fn ht3_bd hc3_27
  have htail4 : tailQ (winBase - 4) 4 (t4 >>> (27 * (ctx.pref4 - 4))) =
      ∑ r ∈ Finset.range 4, (winBase - 4 + r) * c4Fn (ctx.pref4 - 4 + r) := by
    rw [ht4]; exact tailQ_eq 4 (winBase - 4) (ctx.pref4 - 4) len4 c4Fn ht4_bd hc4_27
  have htail5 : tailQ (winBase - 5) 5 (t5 >>> (27 * (ctx.pref5 - 5))) =
      ∑ r ∈ Finset.range 5, (winBase - 5 + r) * c5Fn (ctx.pref5 - 5 + r) := by
    rw [ht5]; exact tailQ_eq 5 (winBase - 5) (ctx.pref5 - 5) len5 c5Fn ht5_bd hc5_27
  have htail6 : tailQ (winBase - 6) 6 (t6 >>> (27 * (ctx.pref6 - 6))) =
      ∑ r ∈ Finset.range 6, (winBase - 6 + r) * c6Fn (ctx.pref6 - 6 + r) := by
    rw [ht6]; exact tailQ_eq 6 (winBase - 6) (ctx.pref6 - 6) len6 c6Fn ht6_bd hc6_27
  unfold checkOneRes27 at hok
  simp only [forcePair_eq] at hok
  simp only [hpq1, hpq2, hpq3, hpq4, hpq5, hpq6, hctx_off, hctx_wb,
    nat_add_eq, nat_mul_eq, nat_sub_eq, nat_shr_eq, nat_shl_eq] at hok
  rw [show (2 * off) * ∑ i ∈ Finset.range ctx.pref2, c2Fn i + ∑ i ∈ Finset.range ctx.pref2, i * c2Fn i =
      ∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i by
        simp_rw [Nat.add_mul, Finset.sum_add_distrib, Finset.mul_sum]] at hok
  rw [show off * ∑ i ∈ Finset.range lenB, c1Fn i + ∑ i ∈ Finset.range lenB, i * c1Fn i =
      ∑ i ∈ Finset.range lenB, (off + i) * c1Fn i by
        simp_rw [Nat.add_mul, Finset.sum_add_distrib, Finset.mul_sum]] at hok
  rw [show (3 * off) * ∑ i ∈ Finset.range ctx.pref3, c3Fn i + ∑ i ∈ Finset.range ctx.pref3, i * c3Fn i =
      ∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i by
        simp_rw [Nat.add_mul, Finset.sum_add_distrib, Finset.mul_sum]] at hok
  rw [show (4 * off) * ∑ i ∈ Finset.range ctx.pref4, c4Fn i + ∑ i ∈ Finset.range ctx.pref4, i * c4Fn i =
      ∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i by
        simp_rw [Nat.add_mul, Finset.sum_add_distrib, Finset.mul_sum]] at hok
  rw [show (5 * off) * ∑ i ∈ Finset.range ctx.pref5, c5Fn i + ∑ i ∈ Finset.range ctx.pref5, i * c5Fn i =
      ∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i by
        simp_rw [Nat.add_mul, Finset.sum_add_distrib, Finset.mul_sum]] at hok
  rw [show (6 * off) * ∑ i ∈ Finset.range ctx.pref6, c6Fn i + ∑ i ∈ Finset.range ctx.pref6, i * c6Fn i =
      ∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i by
        simp_rw [Nat.add_mul, Finset.sum_add_distrib, Finset.mul_sum]] at hok
  change (if !(Nat.ble _ _ && Nat.ble _ _) then false else _) = true at hok
  obtain ⟨hpref_ok, hok⟩ := of_if_not_false hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hpref_ok
  simp only [fBeq_eq] at hok
  change (if !(Nat.blt _ _ && Nat.blt _ _) then false else _) = true at hok
  obtain ⟨hpref_lt, hok⟩ := of_if_not_false hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hpref_lt
  let winLen := 3 * mBlk
  let w2uFn : ℕ → ℕ := fun i => c2Fn (ctx.pref2 + i)
  let w3uFn : ℕ → ℕ := fun i => c3Fn (ctx.pref3 + i)
  let w4uFn : ℕ → ℕ := fun i => c4Fn (ctx.pref4 + i)
  let w5uFn : ℕ → ℕ := fun i => c5Fn (ctx.pref5 + i)
  let w6uFn : ℕ → ℕ := fun i => c6Fn (ctx.pref6 + i)
  let w7uFn : ℕ → ℕ := fun i => if ctx.sh7 ≤ i then c7Fn (i - ctx.sh7) else 0
  let w2sFn : ℕ → ℕ := fun i => c2Fn (ctx.pref2 - 2 + i)
  let w3sFn : ℕ → ℕ := fun i => c3Fn (ctx.pref3 - 3 + i)
  let w4sFn : ℕ → ℕ := fun i => c4Fn (ctx.pref4 - 4 + i)
  let w5sFn : ℕ → ℕ := fun i => c5Fn (ctx.pref5 - 5 + i)
  let w6sFn : ℕ → ℕ := fun i => c6Fn (ctx.pref6 - 6 + i)
  let w7sFn : ℕ → ℕ := fun i => if ctx.sh7 + 7 ≤ i then c7Fn (i - (ctx.sh7 + 7)) else 0
  have hw2u : t2 >>> (27 * ctx.pref2) = word (2 ^ 27) winLen w2uFn := sliceWin_tail_eq len2 ctx.pref2 winLen c2Fn hc2_27 hl2 t2 ht2
  have hw3u : t3 >>> (27 * ctx.pref3) = word (2 ^ 27) winLen w3uFn := sliceWin_tail_eq len3 ctx.pref3 winLen c3Fn hc3_27 hl3 t3 ht3
  have hw4u : t4 >>> (27 * ctx.pref4) = word (2 ^ 27) winLen w4uFn := sliceWin_tail_eq len4 ctx.pref4 winLen c4Fn hc4_27 hl4 t4 ht4
  have hw5u : t5 >>> (27 * ctx.pref5) = word (2 ^ 27) winLen w5uFn := sliceWin_tail_eq len5 ctx.pref5 winLen c5Fn hc5_27 hl5 t5 ht5
  have hw6u : t6 >>> (27 * ctx.pref6) = word (2 ^ 27) winLen w6uFn := sliceWin_tail_eq len6 ctx.pref6 winLen c6Fn hc6_27 hl6 t6 ht6
  have hw7u : t7 <<< (27 * ctx.sh7) = word (2 ^ 27) winLen w7uFn := sliceWin_pad0_eq ctx.sh7 len7 winLen c7Fn hl7 t7 ht7
  have hw2s : Nat.land (t2 >>> (27 * (ctx.pref2 - 2))) ctx.mWin = word (2 ^ 27) winLen w2sFn := by
    rw [hmWin]; exact sliceWin_mid_eq len2 (ctx.pref2 - 2) winLen c2Fn hc2_27 (by omega) t2 ht2
  have hw3s : Nat.land (t3 >>> (27 * (ctx.pref3 - 3))) ctx.mWin = word (2 ^ 27) winLen w3sFn := by
    rw [hmWin]; exact sliceWin_mid_eq len3 (ctx.pref3 - 3) winLen c3Fn hc3_27 (by omega) t3 ht3
  have hw4s : Nat.land (t4 >>> (27 * (ctx.pref4 - 4))) ctx.mWin = word (2 ^ 27) winLen w4sFn := by
    rw [hmWin]; exact sliceWin_mid_eq len4 (ctx.pref4 - 4) winLen c4Fn hc4_27 (by omega) t4 ht4
  have hw5s : Nat.land (t5 >>> (27 * (ctx.pref5 - 5))) ctx.mWin = word (2 ^ 27) winLen w5sFn := by
    rw [hmWin]; exact sliceWin_mid_eq len5 (ctx.pref5 - 5) winLen c5Fn hc5_27 (by omega) t5 ht5
  have hw6s : Nat.land (t6 >>> (27 * (ctx.pref6 - 6))) ctx.mWin = word (2 ^ 27) winLen w6sFn := by
    rw [hmWin]; exact sliceWin_mid_eq len6 (ctx.pref6 - 6) winLen c6Fn hc6_27 (by omega) t6 ht6
  have hw7s : (Nat.land t7 ctx.mT7s) <<< (27 * (ctx.sh7 + 7)) = word (2 ^ 27) winLen w7sFn := by
    rw [hmT7s]; exact sliceWin_pad0_trunc_eq (ctx.sh7 + 7) len7 len7s winLen c7Fn hc7_27 (by omega) (by omega) t7 ht7
  have bw2u : ∀ t < winLen, w2uFn t < 2 ^ 20 := fun t ht => hc2 _ (by omega)
  have bw3u : ∀ t < winLen, w3uFn t < 2 ^ 21 := fun t ht => hc3 _ (by omega)
  have bw4u : ∀ t < winLen, w4uFn t < 2 ^ 20 := fun t ht => hc4 _ (by omega)
  have bw5u : ∀ t < winLen, w5uFn t < 2 ^ 20 := fun t ht => hc5 _ (by omega)
  have bw6u : ∀ t < winLen, w6uFn t < 2 ^ 20 := fun t ht => hc6 _ (by omega)
  have bw7u : ∀ t < winLen, w7uFn t < 2 ^ 20 := fun t ht => by
    dsimp [w7uFn]; split_ifs; exact hc7 _ (by omega); positivity
  have bw2s : ∀ t < winLen, w2sFn t < 2 ^ 20 := fun t ht => hc2 _ (by omega)
  have bw3s : ∀ t < winLen, w3sFn t < 2 ^ 21 := fun t ht => hc3 _ (by omega)
  have bw4s : ∀ t < winLen, w4sFn t < 2 ^ 20 := fun t ht => hc4 _ (by omega)
  have bw5s : ∀ t < winLen, w5sFn t < 2 ^ 20 := fun t ht => hc5 _ (by omega)
  have bw6s : ∀ t < winLen, w6sFn t < 2 ^ 20 := fun t ht => hc6 _ (by omega)
  have bw7s : ∀ t < winLen, w7sFn t < 2 ^ 20 := fun t ht => by
    dsimp [w7sFn]; split_ifs; exact hc7 _ (by omega); positivity
  set prefLo := (B_ref + 420 * ∑ i ∈ Finset.range lenB, (off + i) * c1Fn i +
      (140 * ((∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i) - tailQ (winBase - 3) 3 (t3 >>> (27 * (ctx.pref3 - 3)))) +
       84 * ((∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i) - tailQ (winBase - 5) 5 (t5 >>> (27 * (ctx.pref5 - 5)))))) -
      (210 * ((∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i) + 2 * ∑ i ∈ Finset.range ctx.pref2, c2Fn i) +
       (105 * ((∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i) + 4 * ∑ i ∈ Finset.range ctx.pref4, c4Fn i) +
        70 * ((∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i) + 6 * ∑ i ∈ Finset.range ctx.pref6, c6Fn i)))
  set prefHi := (B_ref + 420 * ((∑ i ∈ Finset.range lenB, (off + i) * c1Fn i) + ∑ i ∈ Finset.range lenB, c1Fn i) +
      (140 * ((∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i) + 3 * ∑ i ∈ Finset.range ctx.pref3, c3Fn i) +
       84 * ((∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i) + 5 * ∑ i ∈ Finset.range ctx.pref5, c5Fn i))) -
      (210 * ((∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i) - tailQ (winBase - 2) 2 (t2 >>> (27 * (ctx.pref2 - 2)))) +
       (105 * ((∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i) - tailQ (winBase - 4) 4 (t4 >>> (27 * (ctx.pref4 - 4)))) +
        70 * ((∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i) - tailQ (winBase - 6) 6 (t6 >>> (27 * (ctx.pref6 - 6))))))
  have hwords := checkOneRes27Win_sound hw12 hwb_lt hmBlk_pos hmBlk_lt hmBlk_kB hsalt ctx loFn2 hiFn2
    hoW1 hoWhi1 hmW1 hb29_1 hb32_1 hbms1 hlo2 hhi2 hlt_ref t2 t3 t4 t5 t6 t7
    w2uFn w3uFn w4uFn w5uFn w6uFn w7uFn w2sFn w3sFn w4sFn w5sFn w6sFn w7sFn
    hw2u hw3u hw4u hw5u hw6u hw7u hw2s hw3s hw4s hw5s hw6s hw7s
    bw2u bw3u bw4u bw5u bw6u bw7u bw2s bw3s bw4s bw5s bw6s bw7s
    hpref_lt hctx_wb hctx_mBlk hok
  clear hok hw2u hw3u hw4u hw5u hw6u hw7u hw2s hw3s hw4s hw5s hw6s hw7s hpq1 hpq2 hpq3 hpq4 hpq5 hpq6
  intro m hm_blk
  dsimp only
  let u := 3 * m + 2
  have hu_lt : u < winLen := by
    have hwin : winLen = 3 * mBlk := rfl
    have hm' : m + 1 ≤ mBlk := hm_blk
    dsimp [u]; omega
  have hlo_ineq := (hwords m hm_blk).1
  have hhi_ineq := (hwords m hm_blk).2
  have hp7_eq := c7_Psum_shift (winBase := winBase) hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q ctx.sh7 u h7_wb a
  have hq7_eq := c7_Qsum_shift (winBase := winBase) hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q ctx.sh7 u h7_wb a
  have hl1_eq := lowTerm_one_eq hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 hbb_rng hbb_gt hbb_eq hwb_ge q u a
  have hh1_eq := highTerm_one_eq hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 hbb_rng hbb_gt hbb_eq hwb_ge q u a
  have hl7_eq := c7_Qsum_shift_sub (winBase := winBase) hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q ctx.sh7 u hwb6 h7_wb a
  have ht2_le : tailQ (winBase - 2) 2 (t2 >>> (27 * (ctx.pref2 - 2))) ≤ ∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i := by
    rw [htail2]; exact tailQ_le (winBase - 2) (2 * off) (ctx.pref2 - 2) 2 ctx.pref2 c2Fn hp2_off h2_len.le
  have ht3_le : tailQ (winBase - 3) 3 (t3 >>> (27 * (ctx.pref3 - 3))) ≤ ∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i := by
    rw [htail3]; exact tailQ_le (winBase - 3) (3 * off) (ctx.pref3 - 3) 3 ctx.pref3 c3Fn hp3_off h3_len.le
  have ht4_le : tailQ (winBase - 4) 4 (t4 >>> (27 * (ctx.pref4 - 4))) ≤ ∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i := by
    rw [htail4]; exact tailQ_le (winBase - 4) (4 * off) (ctx.pref4 - 4) 4 ctx.pref4 c4Fn hp4_off h4_len.le
  have ht5_le : tailQ (winBase - 5) 5 (t5 >>> (27 * (ctx.pref5 - 5))) ≤ ∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i := by
    rw [htail5]; exact tailQ_le (winBase - 5) (5 * off) (ctx.pref5 - 5) 5 ctx.pref5 c5Fn hp5_off h5_len.le
  have ht6_le : tailQ (winBase - 6) 6 (t6 >>> (27 * (ctx.pref6 - 6))) ≤ ∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i := by
    rw [htail6]; exact tailQ_le (winBase - 6) (6 * off) (ctx.pref6 - 6) 6 ctx.pref6 c6Fn hp6_off h6_len.le
  have hsum_lo_Z := checkOneRes27_sumLo_Z winBase u hw12 w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn
    (fun t ht => bw2u t (Nat.lt_of_le_of_lt ht hu_lt)) (fun t ht => bw3s t (Nat.lt_of_le_of_lt ht hu_lt))
    (fun t ht => bw4u t (Nat.lt_of_le_of_lt ht hu_lt)) (fun t ht => bw5s t (Nat.lt_of_le_of_lt ht hu_lt))
    (fun t ht => bw6u t (Nat.lt_of_le_of_lt ht hu_lt)) (fun t ht => bw7s t (Nat.lt_of_le_of_lt ht hu_lt))
  have hsum_hi_Z := checkOneRes27_sumHi_Z winBase u hw12 w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn
    (fun t ht => bw2s t (Nat.lt_of_le_of_lt ht hu_lt)) (fun t ht => bw3u t (Nat.lt_of_le_of_lt ht hu_lt))
    (fun t ht => bw4s t (Nat.lt_of_le_of_lt ht hu_lt)) (fun t ht => bw5u t (Nat.lt_of_le_of_lt ht hu_lt))
    (fun t ht => bw6s t (Nat.lt_of_le_of_lt ht hu_lt)) (fun t ht => bw7u t (Nat.lt_of_le_of_lt ht hu_lt))
  have hz_prefLo : (prefLo : ℤ) =
      (B_ref : ℤ) + 420 * (lowTerm q wheel B0 (logBin M0v) 1 a (winBase + u) : ℤ) +
      140 * ((∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i : ℕ) -
        (∑ r ∈ Finset.range 3, (winBase - 3 + r) * c3Fn (ctx.pref3 - 3 + r) : ℕ)) +
      84 * ((∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i : ℕ) -
        (∑ r ∈ Finset.range 5, (winBase - 5 + r) * c5Fn (ctx.pref5 - 5 + r) : ℕ)) -
      210 * ((∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i : ℕ) + 2 * (∑ i ∈ Finset.range ctx.pref2, c2Fn i : ℕ)) -
      105 * ((∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i : ℕ) + 4 * (∑ i ∈ Finset.range ctx.pref4, c4Fn i : ℕ)) -
      70 * ((∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i : ℕ) + 6 * (∑ i ∈ Finset.range ctx.pref6, c6Fn i : ℕ)) := by
    dsimp [prefLo]
    rw [Nat.cast_sub hpref_ok.1]
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [Nat.cast_sub ht3_le, Nat.cast_sub ht5_le, ← hl1_eq, htail3, htail5]
    ring
  have hz_prefHi : (prefHi : ℤ) =
      (B_ref : ℤ) + 420 * (highTerm q wheel B0 (logBin M0v) 1 a (winBase + u) : ℤ) +
      140 * ((∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i : ℕ) + 3 * (∑ i ∈ Finset.range ctx.pref3, c3Fn i : ℕ)) +
      84 * ((∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i : ℕ) + 5 * (∑ i ∈ Finset.range ctx.pref5, c5Fn i : ℕ)) -
      210 * ((∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i : ℕ) -
        (∑ r ∈ Finset.range 2, (winBase - 2 + r) * c2Fn (ctx.pref2 - 2 + r) : ℕ)) -
      105 * ((∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i : ℕ) -
        (∑ r ∈ Finset.range 4, (winBase - 4 + r) * c4Fn (ctx.pref4 - 4 + r) : ℕ)) -
      70 * ((∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i : ℕ) -
        (∑ r ∈ Finset.range 6, (winBase - 6 + r) * c6Fn (ctx.pref6 - 6 + r) : ℕ)) := by
    dsimp [prefHi]
    rw [Nat.cast_sub hpref_ok.2]
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [← Nat.cast_add (∑ i ∈ Finset.range lenB, (off + i) * c1Fn i) (∑ i ∈ Finset.range lenB, c1Fn i),
      ← hh1_eq, Nat.cast_sub ht2_le, Nat.cast_sub ht4_le, Nat.cast_sub ht6_le, htail2, htail4, htail6]
    ring
  have hx2u := highTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 2 ctx.pref2 u h2_wb a c2Fn w2uFn (fun _ => rfl) (fun _ => rfl)
  have hx4u := highTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 4 ctx.pref4 u h4_wb a c4Fn w4uFn (fun _ => rfl) (fun _ => rfl)
  have hx6u := highTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 6 ctx.pref6 u h6_wb a c6Fn w6uFn (fun _ => rfl) (fun _ => rfl)
  have hx3u := highTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 3 ctx.pref3 u h3_wb a c3Fn w3uFn (fun _ => rfl) (fun _ => rfl)
  have hx5u := highTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 5 ctx.pref5 u h5_wb a c5Fn w5uFn (fun _ => rfl) (fun _ => rfl)
  have hx7u : (highTerm q wheel B0 (logBin M0v) 7 a (winBase + u) : ℤ) =
      ∑ t ∈ Finset.range (u + 1), (((winBase + t + 7 : ℕ) : ℤ) * (w7uFn t : ℤ)) := by
    unfold highTerm
    rw [hq7_eq, hp7_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    change ((winBase + t : ℕ) : ℤ) * (w7uFn t : ℤ) + 7 * (w7uFn t : ℤ) =
      ((winBase + t + 7 : ℕ) : ℤ) * (w7uFn t : ℤ)
    simp only [Nat.cast_add]; ring
  have hx2s := lowTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 2 ctx.pref2 u h2_wb h2_ge a c2Fn w2sFn (fun _ => rfl) (fun _ => rfl) (by rw [← htail2]; exact ht2_le)
  have hx3s := lowTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 3 ctx.pref3 u h3_wb h3_ge a c3Fn w3sFn (fun _ => rfl) (fun _ => rfl) (by rw [← htail3]; exact ht3_le)
  have hx4s := lowTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 4 ctx.pref4 u h4_wb h4_ge a c4Fn w4sFn (fun _ => rfl) (fun _ => rfl) (by rw [← htail4]; exact ht4_le)
  have hx5s := lowTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 5 ctx.pref5 u h5_wb h5_ge a c5Fn w5sFn (fun _ => rfl) (fun _ => rfl) (by rw [← htail5]; exact ht5_le)
  have hx6s := lowTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 6 ctx.pref6 u h6_wb h6_ge a c6Fn w6sFn (fun _ => rfl) (fun _ => rfl) (by rw [← htail6]; exact ht6_le)
  have hx7s : (lowTerm q wheel B0 (logBin M0v) 7 a (winBase + u) : ℤ) =
      ∑ t ∈ Finset.range (u + 1), (((winBase + t - 7 : ℕ) : ℤ) * (w7sFn t : ℤ)) := by
    rw [hl7_eq, Nat.cast_sum]; simp only [Nat.cast_mul]; rfl
  constructor
  · have hloZ : ((loFn2 m : ℕ) : ℤ) ≤
        (prefLo : ℤ) + ((∑ t ∈ Finset.range (u + 1), win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℕ) : ℤ) := by exact_mod_cast hlo_ineq
    exact lo_combine_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloZ hz_prefLo hsum_lo_Z hx2u hx3s hx4u hx5s hx6u hx7s
  · have hhiZ : (prefHi : ℤ) + ((∑ t ∈ Finset.range (u + 1), win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℕ) : ℤ) ≤
        ((hiFn2 m : ℕ) : ℤ) := by exact_mod_cast hhi_ineq
    exact hi_combine_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hhiZ hz_prefHi hsum_hi_Z hx2s hx3u hx4s hx5u hx6s hx7u

end Bmor10797aEngine
end
