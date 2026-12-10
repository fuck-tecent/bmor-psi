import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bP4

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv


private theorem word21_pad3_eq (s K : ℕ) (f : ℕ → ℕ) (hs : s < 2 ^ 21) (hf : ∀ i < 3 * K, f i < 2 ^ 21)
    (z : ℕ) (hz : z = word (2 ^ 21) (3 * K) f) :
    s + (s <<< 21) + (s <<< 42) + (z <<< 63) = word (2 ^ 21) (3 * (K + 1)) (pad3Fn s f) := by
  have h1 : word (2 ^ 21) 3 (fun _ => s) = s + (s <<< 21) + (s <<< 42) := by
    simp [word, Finset.sum_range_succ, Nat.shiftLeft_eq]
  rw [← h1, hz, show 3 * (K + 1) = 3 + 3 * K by ring, word_split (2 ^ 21) 3 (3 * K)]
  have hl : word (2 ^ 21) 3 (pad3Fn s f) = word (2 ^ 21) 3 (fun _ => s) := by
    apply word_congr; intro t ht; simp [pad3Fn, ht]
  have hr : word (2 ^ 21) (3 * K) (fun j => pad3Fn s f (3 + j)) = word (2 ^ 21) (3 * K) f := by
    apply word_congr; intro t _
    have hnot : ¬ 3 + t < 3 := by omega
    simp [pad3Fn, hnot]
  rw [hl, hr, Nat.shiftLeft_eq, ← pow_mul, show 21 * 3 = 63 by decide, mul_comm (2 ^ 63)]


private theorem word63_cons_eq (c0 N : ℕ) (f : ℕ → ℕ) :
    c0 + (word (2 ^ 63) N f <<< 63) = word (2 ^ 63) (N + 1) (fun i => if i = 0 then c0 else f (i - 1)) := by
  rw [show N + 1 = 1 + N by omega, word_split (2 ^ 63) 1 N]
  have hl : word (2 ^ 63) 1 (fun i => if i = 0 then c0 else f (i - 1)) = c0 := by
    simp [word]
  have hr : word (2 ^ 63) N (fun j => if 1 + j = 0 then c0 else f (1 + j - 1)) = word (2 ^ 63) N f := by
    apply word_congr; intro j _; simp
  rw [hl, hr, pow_one, Nat.shiftLeft_eq, mul_comm _ (2 ^ 63)]


private theorem mkBlk63Slice_eq {mBlk : ℕ} (ctx : S3BCtx21)
    (hmW63 : ctx.mW_w1_63 = fastOnes 63 (mBlk + 1) * (2 ^ 21 - 1))
    (hb29_63 : ctx.b29_63 = fastOnes 63 (mBlk + 1) * (1 <<< 29))
    (w2Fn w3Fn w4Fn w5Fn w6Fn w7Fn aP sP : ℕ → ℕ)
    (bw2 : ∀ t < 3 * (mBlk + 1), w2Fn t < 2 ^ 20)
    (bw3 : ∀ t < 3 * (mBlk + 1), w3Fn t < 2 ^ 21)
    (bw4 : ∀ t < 3 * (mBlk + 1), w4Fn t < 2 ^ 21)
    (bw5 : ∀ t < 3 * (mBlk + 1), w5Fn t < 2 ^ 20)
    (bw6 : ∀ t < 3 * (mBlk + 1), w6Fn t < 2 ^ 20)
    (bw7 : ∀ t < 3 * (mBlk + 1), w7Fn t < 2 ^ 20)
    (haP : ∀ t < 3 * (mBlk + 1), aP t = B_A + 4 * (35 * w3Fn t + 21 * w5Fn t + 15 * w7Fn t) -
      35 * (6 * w2Fn t + 3 * w4Fn t + 2 * w6Fn t))
    (hsP : ∀ t < 3 * (mBlk + 1), sP t = w2Fn t + w3Fn t + w4Fn t + w5Fn t + w6Fn t + w7Fn t)
    (d : ℕ) (hd : d < 3) :
    mkBlk63Slice ctx.mW_w1_63 ctx.b29_63 (21 * d)
      (word (2 ^ 21) (3 * (mBlk + 1)) w2Fn)
      (word (2 ^ 21) (3 * (mBlk + 1)) w3Fn)
      (word (2 ^ 21) (3 * (mBlk + 1)) w4Fn)
      (word (2 ^ 21) (3 * (mBlk + 1)) w5Fn)
      (word (2 ^ 21) (3 * (mBlk + 1)) w6Fn)
      (word (2 ^ 21) (3 * (mBlk + 1)) w7Fn) =
      (word (2 ^ 63) (mBlk + 1) (fun m => aP (3 * m + d)),
       word (2 ^ 63) (mBlk + 1) (fun m => sP (3 * m + d))) := by
  let mBlk1 := mBlk + 1
  let winLen1 := 3 * mBlk1
  have bw2' : ∀ t < winLen1, w2Fn t < 2 ^ 21 := fun t ht => (bw2 t ht).trans (by decide)
  have bw5' : ∀ t < winLen1, w5Fn t < 2 ^ 21 := fun t ht => (bw5 t ht).trans (by decide)
  have bw6' : ∀ t < winLen1, w6Fn t < 2 ^ 21 := fun t ht => (bw6 t ht).trans (by decide)
  have bw7' : ∀ t < winLen1, w7Fn t < 2 ^ 21 := fun t ht => (bw7 t ht).trans (by decide)
  have hsh_ite (w : ℕ) : (if Nat.beq (21 * d) 0 then w else Nat.shiftRight w (21 * d)) =
      Nat.shiftRight w (21 * d) := by
    by_cases h0 : d = 0
    · subst h0; simp [show Nat.beq 0 0 = true by rfl]
    · have hne : Nat.beq (21 * d) 0 = false := by
        rw [Bool.eq_false_iff]; intro h; have := Nat.beq_eq.mp h; omega
      simp [hne]
  have spMod (fn : ℕ → ℕ) (bfn : ∀ t < winLen1, fn t < 2 ^ 21) :
      Nat.land (Nat.shiftRight (word (2 ^ 21) winLen1 fn) (21 * d)) ctx.mW_w1_63 =
        word (2 ^ 63) mBlk1 (fun m => fn (3 * m + d)) := by
    rw [hmW63, nat_shr_eq]
    simpa only [show 3 * 21 = 63 by decide] using splitMod3_eq 21 mBlk1 d fn (by decide) hd bfn
  have hBA : B_A = 2 ^ 29 := by decide
  have hb29_w : ctx.b29_63 = word (2 ^ 63) mBlk1 (fun _ => B_A) := by
    rw [hb29_63]; exact word_const_mul 63 mBlk1 B_A
  unfold mkBlk63Slice
  simp only [hsh_ite]
  rw [spMod w2Fn bw2', spMod w3Fn bw3, spMod w4Fn bw4, spMod w5Fn bw5', spMod w6Fn bw6', spMod w7Fn bw7']
  simp only [nat_add_eq, nat_mul_eq]
  have hev : 6 * word (2 ^ 63) mBlk1 (fun m => w2Fn (3 * m + d)) +
      3 * word (2 ^ 63) mBlk1 (fun m => w4Fn (3 * m + d)) +
      2 * word (2 ^ 63) mBlk1 (fun m => w6Fn (3 * m + d)) =
      word (2 ^ 63) mBlk1 (fun m => 6 * w2Fn (3 * m + d) + 3 * w4Fn (3 * m + d) + 2 * w6Fn (3 * m + d)) := by
    rw [mul_word, mul_word, mul_word, word_add, word_add]
  have hod : 35 * word (2 ^ 63) mBlk1 (fun m => w3Fn (3 * m + d)) +
      21 * word (2 ^ 63) mBlk1 (fun m => w5Fn (3 * m + d)) +
      15 * word (2 ^ 63) mBlk1 (fun m => w7Fn (3 * m + d)) =
      word (2 ^ 63) mBlk1 (fun m => 35 * w3Fn (3 * m + d) + 21 * w5Fn (3 * m + d) + 15 * w7Fn (3 * m + d)) := by
    rw [mul_word, mul_word, mul_word, word_add, word_add]
  have hs : word (2 ^ 63) mBlk1 (fun m => w2Fn (3 * m + d)) + word (2 ^ 63) mBlk1 (fun m => w3Fn (3 * m + d)) +
      (word (2 ^ 63) mBlk1 (fun m => w4Fn (3 * m + d)) + word (2 ^ 63) mBlk1 (fun m => w5Fn (3 * m + d))) +
      (word (2 ^ 63) mBlk1 (fun m => w6Fn (3 * m + d)) + word (2 ^ 63) mBlk1 (fun m => w7Fn (3 * m + d))) =
      word (2 ^ 63) mBlk1 (fun m => sP (3 * m + d)) := by
    simp_rw [word_add]
    apply word_congr; intro m hm
    rw [hsP (3 * m + d) (by omega)]; ring
  rw [hev, hod, hs, hb29_w, mul_word, mul_word, word_add, nat_sub_eq]
  have ha_le : ∀ m < mBlk1,
      35 * (6 * w2Fn (3 * m + d) + 3 * w4Fn (3 * m + d) + 2 * w6Fn (3 * m + d)) ≤
      B_A + 4 * (35 * w3Fn (3 * m + d) + 21 * w5Fn (3 * m + d) + 15 * w7Fn (3 * m + d)) := fun m hm => by
    have hm' : 3 * m + d < winLen1 := by omega
    have := bw2 _ hm'; have := bw4 _ hm'; have := bw6 _ hm'
    rw [hBA]; omega
  rw [word_sub (2 ^ 63) mBlk1 _ _ ha_le]
  have ha_eq : word (2 ^ 63) mBlk1 (fun m => B_A + 4 * (35 * w3Fn (3 * m + d) + 21 * w5Fn (3 * m + d) + 15 * w7Fn (3 * m + d)) -
      35 * (6 * w2Fn (3 * m + d) + 3 * w4Fn (3 * m + d) + 2 * w6Fn (3 * m + d))) =
      word (2 ^ 63) mBlk1 (fun m => aP (3 * m + d)) := by
    apply word_congr; intro m hm; exact (haP (3 * m + d) (by omega)).symm
  exact Prod.ext ha_eq rfl


set_option maxHeartbeats 1200000 in
private theorem checkOneRes21_words_ok {winBase mBlk kBits salt prefLo prefHi : ℕ}
    (hwb_ge : 12 ≤ winBase) (hwb_lt : winBase < 2 ^ 22)
    (hmBlk_pos : 0 < mBlk) (hmBlk_lt : mBlk < 2 ^ 18) (hmBlk_kB : mBlk ≤ 2 ^ kBits)
    (hsalt : salt < 512)
    (ctx : S3BCtx21)
    (loFn2 hiFn2 : ℕ → ℕ)
    (hoW1 : ctx.oW1 = fastOnes 81 (mBlk + 1)) (hoWhi1 : ctx.oWhi1 = ctx.oW1 <<< 80)
    (hmW81 : ctx.mW81 = (1 <<< (81 * (mBlk + 1))) - 1)
    (hmW1_63 : ctx.mW_w1_63 = fastOnes 63 (mBlk + 1) * (2 ^ 21 - 1))
    (hb29_63 : ctx.b29_63 = fastOnes 63 (mBlk + 1) * (1 <<< 29))
    (hb32_63 : ctx.b32_63 = fastOnes 63 (mBlk + 1) * (1 <<< 32))
    (hbms1_63 : ctx.bmsK1_63 = (mkBitSelMasksK 63 kBits mBlk).map fun p => (p.1, Nat.shiftLeft p.2 63))
    (hwMasks : ctx.wMasks63_81 = mkFastWidenMasksAux 63 81 (kBits + 1) (kBits + 1))
    (hlo2 : ctx.refLo2Sh = word (2 ^ 81) mBlk loFn2 <<< 81)
    (hhi2 : ctx.refHi2Sh = (2 ^ 75 - 1) + (word (2 ^ 81) mBlk hiFn2 <<< 81))
    (hlt_ref : ∀ m < mBlk, loFn2 m < 2 ^ 74 ∧ hiFn2 m < 2 ^ 74)
    (w2uFn w3uFn w4uFn w5uFn w6uFn w7uFn w2sFn w3sFn w4sFn w5sFn w6sFn w7sFn : ℕ → ℕ)
    (bw2u : ∀ t < 3 * mBlk, w2uFn t < 2 ^ 20) (bw3u : ∀ t < 3 * mBlk, w3uFn t < 2 ^ 21)
    (bw4u : ∀ t < 3 * mBlk, w4uFn t < 2 ^ 21) (bw5u : ∀ t < 3 * mBlk, w5uFn t < 2 ^ 20)
    (bw6u : ∀ t < 3 * mBlk, w6uFn t < 2 ^ 20) (bw7u : ∀ t < 3 * mBlk, w7uFn t < 2 ^ 20)
    (bw2s : ∀ t < 3 * mBlk, w2sFn t < 2 ^ 20) (bw3s : ∀ t < 3 * mBlk, w3sFn t < 2 ^ 21)
    (bw4s : ∀ t < 3 * mBlk, w4sFn t < 2 ^ 21) (bw5s : ∀ t < 3 * mBlk, w5sFn t < 2 ^ 20)
    (bw6s : ∀ t < 3 * mBlk, w6sFn t < 2 ^ 20) (bw7s : ∀ t < 3 * mBlk, w7sFn t < 2 ^ 20)
    (w2u w3s w4u w5s w6u w7s w2s w3u w4s w5u w6s w7u : ℕ)
    (ew2u : w2u = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w2uFn))
    (ew3s : w3s = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w3sFn))
    (ew4u : w4u = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w4uFn))
    (ew5s : w5s = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w5sFn))
    (ew6u : w6u = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w6uFn))
    (ew7s : w7s = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w7sFn))
    (ew2s : w2s = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w2sFn))
    (ew3u : w3u = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w3uFn))
    (ew4s : w4s = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w4sFn))
    (ew5u : w5u = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w5uFn))
    (ew6s : w6s = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w6sFn))
    (ew7u : w7u = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w7uFn))
    (hpref_lt : prefLo < 1 <<< 72 ∧ prefHi < 1 <<< 72)
    (hctx_wb : ctx.winBase = winBase) (hctx_mBlk : ctx.mBlk = mBlk)
    (hcore : checkOneRes21Core ctx salt prefLo prefHi w2u w3s w4u w5s w6u w7s w2s w3u w4s w5u w6s w7u = true) :
    ∀ m < mBlk,
      let u := 3 * m + 2
      (loFn2 m ≤
        prefLo + ∑ t ∈ Finset.range (u + 1), win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t) ∧
      (prefHi + ∑ t ∈ Finset.range (u + 1), win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t ≤
        hiFn2 m) := by
  let winLen := 3 * mBlk
  let mBlk1 := mBlk + 1
  let winLen1 := 3 * mBlk1
  have hBA : B_A = 2 ^ 29 := by decide
  have hBC : B_C = 2 ^ 32 := by decide
  let aSalt := B_A - 101 * salt
  let cSaltLo := B_C - 2520 * salt
  let cSaltHi := 2520 * salt
  let aLoP : ℕ → ℕ := fun t => if t < 3 then aSalt else win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn (t - 3)
  let cLoP : ℕ → ℕ := fun t => if t < 3 then cSaltLo else win_cLoFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn (t - 3)
  let aHiP : ℕ → ℕ := fun t => if t < 3 then aSalt else win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn (t - 3)
  let cHiP : ℕ → ℕ := fun t => if t < 3 then cSaltHi else win_cHiFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn (t - 3)
  have pad_lt20 {fn : ℕ → ℕ} (bfn : ∀ t < winLen, fn t < 2 ^ 20) : ∀ t < winLen1, pad3Fn salt fn t < 2 ^ 20 := fun t ht => by
    dsimp [pad3Fn]; split_ifs; omega; exact bfn _ (by omega)
  have pad_lt21 {fn : ℕ → ℕ} (bfn : ∀ t < winLen, fn t < 2 ^ 21) : ∀ t < winLen1, pad3Fn salt fn t < 2 ^ 21 := fun t ht => by
    dsimp [pad3Fn]; split_ifs; omega; exact bfn _ (by omega)
  have haLo_ok : ∀ t < winLen1, aLoP t = B_A + 4 * (35 * pad3Fn salt w3sFn t + 21 * pad3Fn salt w5sFn t + 15 * pad3Fn salt w7sFn t) -
      35 * (6 * pad3Fn salt w2uFn t + 3 * pad3Fn salt w4uFn t + 2 * pad3Fn salt w6uFn t) ∧ aLoP t < 2 ^ 30 := fun t ht => by
    dsimp [aLoP, pad3Fn, aSalt, win_aFn, win_odFn, win_evFn]; split_ifs with h3
    · rw [hBA]; omega
    · have ht' : t - 3 < winLen := by omega
      have := bw2u _ ht'; have := bw3s _ ht'; have := bw4u _ ht'; have := bw5s _ ht'; have := bw6u _ ht'; have := bw7s _ ht'
      rw [hBA]; omega
  have hcLo_ok : ∀ t < winLen1, cLoP t = B_C - 420 * (pad3Fn salt w2uFn t + pad3Fn salt w3sFn t + pad3Fn salt w4uFn t +
      pad3Fn salt w5sFn t + pad3Fn salt w6uFn t + pad3Fn salt w7sFn t) ∧ cLoP t ≤ 2 ^ 32 := fun t ht => by
    dsimp [cLoP, pad3Fn, cSaltLo, win_cLoFn, win_sFn]; split_ifs with h3
    · rw [hBC]; omega
    · have ht' : t - 3 < winLen := by omega
      have := bw2u _ ht'; have := bw3s _ ht'; have := bw4u _ ht'; have := bw5s _ ht'; have := bw6u _ ht'; have := bw7s _ ht'
      rw [hBC]; omega
  have haHi_ok : ∀ t < winLen1, aHiP t = B_A + 4 * (35 * pad3Fn salt w3uFn t + 21 * pad3Fn salt w5uFn t + 15 * pad3Fn salt w7uFn t) -
      35 * (6 * pad3Fn salt w2sFn t + 3 * pad3Fn salt w4sFn t + 2 * pad3Fn salt w6sFn t) ∧ aHiP t < 2 ^ 30 := fun t ht => by
    dsimp [aHiP, pad3Fn, aSalt, win_aFn, win_odFn, win_evFn]; split_ifs with h3
    · rw [hBA]; omega
    · have ht' : t - 3 < winLen := by omega
      have := bw2s _ ht'; have := bw3u _ ht'; have := bw4s _ ht'; have := bw5u _ ht'; have := bw6s _ ht'; have := bw7u _ ht'
      rw [hBA]; omega
  have hcHi_ok : ∀ t < winLen1, cHiP t = 420 * (pad3Fn salt w2sFn t + pad3Fn salt w3uFn t + pad3Fn salt w4sFn t +
      pad3Fn salt w5uFn t + pad3Fn salt w6sFn t + pad3Fn salt w7uFn t) ∧ cHiP t < 2 ^ 32 := fun t ht => by
    dsimp [cHiP, pad3Fn, cSaltHi, win_cHiFn, win_sFn]; split_ifs with h3
    · omega
    · have ht' : t - 3 < winLen := by omega
      have := bw2s _ ht'; have := bw3u _ ht'; have := bw4s _ ht'; have := bw5u _ ht'; have := bw6s _ ht'; have := bw7u _ ht'
      omega
  let aLoTailFn : ℕ → ℕ := fun m =>
    win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn (3 * m) +
    win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn (3 * m + 1) +
    win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn (3 * m + 2)
  let aHiTailFn : ℕ → ℕ := fun m =>
    win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn (3 * m) +
    win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn (3 * m + 1) +
    win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn (3 * m + 2)
  let sLoTermFn := win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn
  let sHiTermFn := win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn
  let blkLoFn : ℕ → ℕ := fun m => sLoTermFn (3 * m) + sLoTermFn (3 * m + 1) + sLoTermFn (3 * m + 2)
  let blkHiFn : ℕ → ℕ := fun m => sHiTermFn (3 * m) + sHiTermFn (3 * m + 1) + sHiTermFn (3 * m + 2)
  let kLo := (winBase + 1) * (3 * (B_A - 101 * salt)) + 3 * (B_C - 2520 * salt) + 3 * salt
  let kHi := (winBase + 1) * (3 * (B_A - 101 * salt)) + 3 * (2520 * salt) + 3 * salt
  let blkLoFn1 : ℕ → ℕ := fun i => if i = 0 then kLo else blkLoFn (i - 1)
  let blkHiFn1 : ℕ → ℕ := fun i => if i = 0 then kHi else blkHiFn (i - 1)
  have hkLo_lt : kLo < 2 ^ 54 := by
    have h1 : B_A - 101 * salt ≤ 2 ^ 29 := by rw [hBA]; exact Nat.sub_le _ _
    have h3 : (winBase + 1) * (3 * (B_A - 101 * salt)) ≤ 2 ^ 22 * (3 * 2 ^ 29) := Nat.mul_le_mul hwb_lt (by omega)
    have h4 : B_C - 2520 * salt ≤ 2 ^ 32 := by rw [hBC]; exact Nat.sub_le _ _
    dsimp [kLo]; omega
  have hkHi_lt : kHi < 2 ^ 54 := by
    have h1 : B_A - 101 * salt ≤ 2 ^ 29 := by rw [hBA]; exact Nat.sub_le _ _
    have h3 : (winBase + 1) * (3 * (B_A - 101 * salt)) ≤ 2 ^ 22 * (3 * 2 ^ 29) := Nat.mul_le_mul hwb_lt (by omega)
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
    have h2 := (hcHi_ok (3 + t) (by omega)).2
    dsimp [aHiP, cHiP] at h1 h2
    have hnot : ¬ 3 + t < 3 := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2
    have h3 : winBase + t < 2 ^ 23 := by omega
    have h4 : (winBase + t) * win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t < 2 ^ 23 * 2 ^ 30 :=
      (Nat.mul_le_mul_right _ h3.le).trans_lt (Nat.mul_lt_mul_of_pos_left h1 (by positivity))
    dsimp [sHiTermFn, win_sHiTerm]; omega
  have bblkLo1_63 : ∀ i < mBlk1, blkLoFn1 i < 2 ^ 63 := fun i hi => by
    cases i with
    | zero => exact hkLo_lt.trans (by decide)
    | succ j' =>
      have := bsLoTerm (3 * j') (by omega)
      have := bsLoTerm (3 * j' + 1) (by omega)
      have := bsLoTerm (3 * j' + 2) (by omega)
      dsimp [blkLoFn1, blkLoFn]; omega
  have bblkHi1_63 : ∀ i < mBlk1, blkHiFn1 i < 2 ^ 63 := fun i hi => by
    cases i with
    | zero => exact hkHi_lt.trans (by decide)
    | succ j' =>
      have := bsHiTerm (3 * j') (by omega)
      have := bsHiTerm (3 * j' + 1) (by omega)
      have := bsHiTerm (3 * j' + 2) (by omega)
      dsimp [blkHiFn1, blkHiFn]; omega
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
  have hmBlk1_le_pow : mBlk1 ≤ 2 ^ (kBits + 1) := by
    have hpow_ge : 1 ≤ 2 ^ kBits := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have heval_lo : evalOneRes21Branch true ctx salt prefLo w2u w3s w4u w5s w6u w7s =
      word (2 ^ 81) mBlk1 (fun i => prefLo + ∑ j ∈ Finset.range (i + 1), blkLoFn1 j) := by
    let sLoP : ℕ → ℕ := fun t => pad3Fn salt w2uFn t + pad3Fn salt w3sFn t + pad3Fn salt w4uFn t +
      pad3Fn salt w5sFn t + pad3Fn salt w6uFn t + pad3Fn salt w7sFn t
    have hmk (d : ℕ) (hd : d < 3) :
        mkBlk63Slice ctx.mW_w1_63 ctx.b29_63 (21 * d) w2u w3s w4u w5s w6u w7s =
          (word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + d)), word (2 ^ 63) mBlk1 (fun m => sLoP (3 * m + d))) := by
      rw [ew2u, ew3s, ew4u, ew5s, ew6u, ew7s]
      exact mkBlk63Slice_eq ctx hmW1_63 hb29_63 _ _ _ _ _ _ aLoP sLoP
        (pad_lt20 bw2u) (pad_lt21 bw3s) (pad_lt21 bw4u) (pad_lt20 bw5s) (pad_lt20 bw6u) (pad_lt20 bw7s)
        (fun t ht => (haLo_ok t ht).1) (fun t _ => rfl) d hd
    have hmk0 := hmk 0 (by decide)
    have hmk1 := hmk 1 (by decide)
    have hmk2 := hmk 2 (by decide)
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, show 21 * 2 = 42 by decide] at hmk0 hmk1 hmk2
    unfold evalOneRes21Branch
    rw [hmk0, hmk1, hmk2]
    dsimp only
    simp only [↓reduceIte, fBeq_eq, hctx_wb, nat_add_eq, nat_mul_eq, nat_sub_eq]
    have hcLo_sum : 3 * ctx.b32_63 - 420 * (word (2 ^ 63) mBlk1 (fun m => sLoP (3 * m)) +
        word (2 ^ 63) mBlk1 (fun m => sLoP (3 * m + 1)) +
        word (2 ^ 63) mBlk1 (fun m => sLoP (3 * m + 2))) =
        word (2 ^ 63) mBlk1 (fun m => cLoP (3 * m)) +
        word (2 ^ 63) mBlk1 (fun m => cLoP (3 * m + 1)) +
        word (2 ^ 63) mBlk1 (fun m => cLoP (3 * m + 2)) := by
      have hb32_w : 3 * ctx.b32_63 = word (2 ^ 63) mBlk1 (fun _ => 3 * B_C) := by
        rw [hb32_63, ← mul_assoc, mul_comm 3 (fastOnes 63 mBlk1), mul_assoc]
        exact word_const_mul 63 mBlk1 (3 * B_C)
      rw [hb32_w, word_add, word_add, mul_word]
      have hs_le : ∀ m < mBlk1,
          420 * (sLoP (3 * m) + sLoP (3 * m + 1) + sLoP (3 * m + 2)) ≤ 3 * B_C := fun m hm => by
        have h0 := (hcLo_ok (3 * m) (by omega)).1
        have h1 := (hcLo_ok (3 * m + 1) (by omega)).1
        have h2 := (hcLo_ok (3 * m + 2) (by omega)).1
        have hb0 := (hcLo_ok (3 * m) (by omega)).2
        have hb1 := (hcLo_ok (3 * m + 1) (by omega)).2
        have hb2 := (hcLo_ok (3 * m + 2) (by omega)).2
        dsimp only [sLoP]
        have hs0 : 420 * (pad3Fn salt w2uFn (3 * m) + pad3Fn salt w3sFn (3 * m) + pad3Fn salt w4uFn (3 * m) +
            pad3Fn salt w5sFn (3 * m) + pad3Fn salt w6uFn (3 * m) + pad3Fn salt w7sFn (3 * m)) ≤ B_C := by
          have ht0 := pad_lt20 bw2u (3 * m) (by omega); have ht1 := pad_lt21 bw3s (3 * m) (by omega)
          have ht2 := pad_lt21 bw4u (3 * m) (by omega); have ht3 := pad_lt20 bw5s (3 * m) (by omega)
          have ht4 := pad_lt20 bw6u (3 * m) (by omega); have ht5 := pad_lt20 bw7s (3 * m) (by omega)
          rw [hBC]; omega
        have hs1 : 420 * (pad3Fn salt w2uFn (3 * m + 1) + pad3Fn salt w3sFn (3 * m + 1) + pad3Fn salt w4uFn (3 * m + 1) +
            pad3Fn salt w5sFn (3 * m + 1) + pad3Fn salt w6uFn (3 * m + 1) + pad3Fn salt w7sFn (3 * m + 1)) ≤ B_C := by
          have ht0 := pad_lt20 bw2u (3 * m + 1) (by omega); have ht1 := pad_lt21 bw3s (3 * m + 1) (by omega)
          have ht2 := pad_lt21 bw4u (3 * m + 1) (by omega); have ht3 := pad_lt20 bw5s (3 * m + 1) (by omega)
          have ht4 := pad_lt20 bw6u (3 * m + 1) (by omega); have ht5 := pad_lt20 bw7s (3 * m + 1) (by omega)
          rw [hBC]; omega
        have hs2 : 420 * (pad3Fn salt w2uFn (3 * m + 2) + pad3Fn salt w3sFn (3 * m + 2) + pad3Fn salt w4uFn (3 * m + 2) +
            pad3Fn salt w5sFn (3 * m + 2) + pad3Fn salt w6uFn (3 * m + 2) + pad3Fn salt w7sFn (3 * m + 2)) ≤ B_C := by
          have ht0 := pad_lt20 bw2u (3 * m + 2) (by omega); have ht1 := pad_lt21 bw3s (3 * m + 2) (by omega)
          have ht2 := pad_lt21 bw4u (3 * m + 2) (by omega); have ht3 := pad_lt20 bw5s (3 * m + 2) (by omega)
          have ht4 := pad_lt20 bw6u (3 * m + 2) (by omega); have ht5 := pad_lt20 bw7s (3 * m + 2) (by omega)
          rw [hBC]; omega
        omega
      rw [word_sub (2 ^ 63) mBlk1 _ _ hs_le, word_add, word_add]
      apply word_congr; intro m hm
      rw [(hcLo_ok (3 * m) (by omega)).1, (hcLo_ok (3 * m + 1) (by omega)).1, (hcLo_ok (3 * m + 2) (by omega)).1]
      dsimp only [sLoP]
      have hs0 : 420 * (pad3Fn salt w2uFn (3 * m) + pad3Fn salt w3sFn (3 * m) + pad3Fn salt w4uFn (3 * m) +
          pad3Fn salt w5sFn (3 * m) + pad3Fn salt w6uFn (3 * m) + pad3Fn salt w7sFn (3 * m)) ≤ B_C := by
        have := pad_lt20 bw2u (3 * m) (by omega); have := pad_lt21 bw3s (3 * m) (by omega)
        have := pad_lt21 bw4u (3 * m) (by omega); have := pad_lt20 bw5s (3 * m) (by omega)
        have := pad_lt20 bw6u (3 * m) (by omega); have := pad_lt20 bw7s (3 * m) (by omega)
        rw [hBC]; omega
      have hs1 : 420 * (pad3Fn salt w2uFn (3 * m + 1) + pad3Fn salt w3sFn (3 * m + 1) + pad3Fn salt w4uFn (3 * m + 1) +
          pad3Fn salt w5sFn (3 * m + 1) + pad3Fn salt w6uFn (3 * m + 1) + pad3Fn salt w7sFn (3 * m + 1)) ≤ B_C := by
        have := pad_lt20 bw2u (3 * m + 1) (by omega); have := pad_lt21 bw3s (3 * m + 1) (by omega)
        have := pad_lt21 bw4u (3 * m + 1) (by omega); have := pad_lt20 bw5s (3 * m + 1) (by omega)
        have := pad_lt20 bw6u (3 * m + 1) (by omega); have := pad_lt20 bw7s (3 * m + 1) (by omega)
        rw [hBC]; omega
      have hs2 : 420 * (pad3Fn salt w2uFn (3 * m + 2) + pad3Fn salt w3sFn (3 * m + 2) + pad3Fn salt w4uFn (3 * m + 2) +
          pad3Fn salt w5sFn (3 * m + 2) + pad3Fn salt w6uFn (3 * m + 2) + pad3Fn salt w7sFn (3 * m + 2)) ≤ B_C := by
        have := pad_lt20 bw2u (3 * m + 2) (by omega); have := pad_lt21 bw3s (3 * m + 2) (by omega)
        have := pad_lt21 bw4u (3 * m + 2) (by omega); have := pad_lt20 bw5s (3 * m + 2) (by omega)
        have := pad_lt20 bw6u (3 * m + 2) (by omega); have := pad_lt20 bw7s (3 * m + 2) (by omega)
        rw [hBC]; omega
      omega
    rw [hcLo_sum]
    have haLo_sum : word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m)) +
        word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + 1)) +
        word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + 2)) =
        3 * aSalt + (word (2 ^ 63) mBlk aLoTailFn <<< 63) := by
      dsimp [mBlk1]; rw [word_add, word_add]
      trans word (2 ^ 63) (mBlk + 1) (fun i => if i = 0 then 3 * aSalt else aLoTailFn (i - 1))
      · apply word_congr; intro m _; cases m with
        | zero => simp [aLoP]; omega
        | succ m' =>
          have h0 : ¬ 3 * (m' + 1) < 3 := by omega
          have h1 : ¬ 3 * (m' + 1) + 1 < 3 := by omega
          have h2 : ¬ 3 * (m' + 1) + 2 < 3 := by omega
          simp [aLoP, aLoTailFn, h0, h1, h2, show 3 * (m' + 1) - 3 = 3 * m' by omega,
            show 3 * (m' + 1) + 1 - 3 = 3 * m' + 1 by omega, show 3 * (m' + 1) + 2 - 3 = 3 * m' + 2 by omega]
      · exact (word63_cons_eq (3 * aSalt) mBlk aLoTailFn).symm
    have hcSalt3_63 : 3 * aSalt < 2 ^ 63 := by
      have : aSalt ≤ 2 ^ 29 := by dsimp [aSalt]; rw [hBA]; exact Nat.sub_le _ _
      omega
    have hbmLo : bitMulNF salt (word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m)) +
        word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + 1)) +
        word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + 2))) ctx.bmsK1_63 =
        salt + (word (2 ^ 63) mBlk (fun m => m * aLoTailFn m) <<< 63) := by
      rw [haLo_sum, hbms1_63]
      conv_lhs => arg 1; rw [show salt = salt + (0 <<< 63) by simp]
      rw [bitMulNF_shift63 (3 * aSalt) (word (2 ^ 63) mBlk aLoTailFn) hcSalt3_63]
      refine congrArg (fun x => salt + (x <<< 63)) ?_
      exact bitMulNF_mkK_63_eq kBits mBlk hmBlk_kB aLoTailFn (fun m hm => by
        have h1 := (haLo_ok (3 + 3 * m) (by omega)).2
        have h2 := (haLo_ok (3 + (3 * m + 1)) (by omega)).2
        have h3 := (haLo_ok (3 + (3 * m + 2)) (by omega)).2
        dsimp [aLoP] at h1 h2 h3
        have ha1 : ¬ 3 + 3 * m < 3 := by omega
        have ha2 : ¬ 3 + (3 * m + 1) < 3 := by omega
        have ha3 : ¬ 3 + (3 * m + 2) < 3 := by omega
        simp only [ha1, ha2, ha3, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2 h3
        dsimp [aLoTailFn]; omega) _ rfl
    have hblk63_w : winBase * (word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m)) +
        word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + 1)) +
        word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + 2))) +
        (word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + 1)) +
         2 * word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + 2))) +
        (word (2 ^ 63) mBlk1 (fun m => cLoP (3 * m)) +
         word (2 ^ 63) mBlk1 (fun m => cLoP (3 * m + 1)) +
         word (2 ^ 63) mBlk1 (fun m => cLoP (3 * m + 2))) +
        3 * bitMulNF salt (word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m)) +
          word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + 1)) +
          word (2 ^ 63) mBlk1 (fun m => aLoP (3 * m + 2))) ctx.bmsK1_63 =
        word (2 ^ 63) mBlk1 blkLoFn1 := by
      rw [hbmLo]
      have hmul3 : 3 * (salt + (word (2 ^ 63) mBlk (fun m => m * aLoTailFn m) <<< 63)) =
          word (2 ^ 63) mBlk1 (fun i => if i = 0 then 3 * salt else 3 * ((i - 1) * aLoTailFn (i - 1))) := by
        dsimp [mBlk1]; rw [Nat.mul_add, Nat.shiftLeft_eq, ← mul_assoc, mul_word, ← Nat.shiftLeft_eq]
        exact word63_cons_eq (3 * salt) mBlk (fun m => 3 * (m * aLoTailFn m))
      rw [hmul3]; simp_rw [word_add, mul_word, word_add]
      apply word_congr; intro m _
      cases m with
      | zero => simp [aLoP, cLoP, blkLoFn1, kLo, aSalt, cSaltLo]; ring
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
    let blkLoExt := fun i => if i < mBlk1 then blkLoFn1 i else 0
    have hblk_ext63 : word (2 ^ 63) mBlk1 blkLoFn1 = word (2 ^ 63) (2 ^ (kBits + 1)) blkLoExt := by
      rw [word_congr _ _ _ _ fun i hi => (ite_eq_left hi).symm]
      exact word_zero_tail (2 ^ 63) mBlk1 (2 ^ (kBits + 1)) blkLoExt hmBlk1_le_pow (fun k hk _ => ite_eq_right (by omega))
    have hblk_ext81 : word (2 ^ 81) mBlk1 blkLoFn1 = word (2 ^ 81) (2 ^ (kBits + 1)) blkLoExt := by
      rw [word_congr _ _ _ _ fun i hi => (ite_eq_left hi).symm]
      exact word_zero_tail (2 ^ 81) mBlk1 (2 ^ (kBits + 1)) blkLoExt hmBlk1_le_pow (fun k hk _ => ite_eq_right (by omega))
    have hwiden : applyFastWiden ctx.wMasks63_81 (word (2 ^ 63) mBlk1 blkLoFn1) = word (2 ^ 81) mBlk1 blkLoFn1 := by
      rw [hwMasks, applyFastWiden_eq,
        show Bmor10797aConv.widenLoop 63 81 (kBits + 1) (kBits + 1) _ =
          Bmor10797aConv.widenWord 63 81 (kBits + 1) _ from rfl,
        hblk_ext63]
      refine (Bmor10797aConv.widenWord_eq 63 81 (kBits + 1) _ blkLoExt (by decide) ?_ rfl).trans hblk_ext81.symm
      intro i _; dsimp [blkLoExt]; split_ifs with hi
      · exact bblkLo1_63 i hi
      · positivity
    rw [hblk63_w, hwiden]
    have hps_eq : Nat.land (word (2 ^ 81) mBlk1 blkLoFn1 * ctx.oW1) ctx.mW81 =
        word (2 ^ 81) mBlk1 (fun i => ∑ j ∈ Finset.range (i + 1), blkLoFn1 j) := by
      rw [hoW1, hmW81]
      exact prefixSum_eq 81 mBlk1 _ blkLoFn1 (fun i hi => (hpsLo_cap i hi).trans (by decide)) rfl
    rw [hps_eq, hoW1, word_const_mul, word_add]
  have heval_hi : evalOneRes21Branch false ctx salt prefHi w2s w3u w4s w5u w6s w7u =
      word (2 ^ 81) mBlk1 (fun i => prefHi + ∑ j ∈ Finset.range (i + 1), blkHiFn1 j) := by
    let sHiP : ℕ → ℕ := fun t => pad3Fn salt w2sFn t + pad3Fn salt w3uFn t + pad3Fn salt w4sFn t +
      pad3Fn salt w5uFn t + pad3Fn salt w6sFn t + pad3Fn salt w7uFn t
    have hmk (d : ℕ) (hd : d < 3) :
        mkBlk63Slice ctx.mW_w1_63 ctx.b29_63 (21 * d) w2s w3u w4s w5u w6s w7u =
          (word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + d)), word (2 ^ 63) mBlk1 (fun m => sHiP (3 * m + d))) := by
      rw [ew2s, ew3u, ew4s, ew5u, ew6s, ew7u]
      exact mkBlk63Slice_eq ctx hmW1_63 hb29_63 _ _ _ _ _ _ aHiP sHiP
        (pad_lt20 bw2s) (pad_lt21 bw3u) (pad_lt21 bw4s) (pad_lt20 bw5u) (pad_lt20 bw6s) (pad_lt20 bw7u)
        (fun t ht => (haHi_ok t ht).1) (fun t _ => rfl) d hd
    have hmk0 := hmk 0 (by decide)
    have hmk1 := hmk 1 (by decide)
    have hmk2 := hmk 2 (by decide)
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, show 21 * 2 = 42 by decide] at hmk0 hmk1 hmk2
    unfold evalOneRes21Branch
    rw [hmk0, hmk1, hmk2]
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, fBeq_eq, hctx_wb, nat_add_eq, nat_mul_eq]
    have hcHi_sum : 420 * (word (2 ^ 63) mBlk1 (fun m => sHiP (3 * m)) +
        word (2 ^ 63) mBlk1 (fun m => sHiP (3 * m + 1)) +
        word (2 ^ 63) mBlk1 (fun m => sHiP (3 * m + 2))) =
        word (2 ^ 63) mBlk1 (fun m => cHiP (3 * m)) +
        word (2 ^ 63) mBlk1 (fun m => cHiP (3 * m + 1)) +
        word (2 ^ 63) mBlk1 (fun m => cHiP (3 * m + 2)) := by
      rw [word_add, word_add, mul_word, word_add, word_add]
      apply word_congr; intro m hm
      rw [(hcHi_ok (3 * m) (by omega)).1, (hcHi_ok (3 * m + 1) (by omega)).1, (hcHi_ok (3 * m + 2) (by omega)).1]
      dsimp only [sHiP]; ring
    rw [hcHi_sum]
    have haHi_sum : word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m)) +
        word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + 1)) +
        word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + 2)) =
        3 * aSalt + (word (2 ^ 63) mBlk aHiTailFn <<< 63) := by
      dsimp [mBlk1]; rw [word_add, word_add]
      trans word (2 ^ 63) (mBlk + 1) (fun i => if i = 0 then 3 * aSalt else aHiTailFn (i - 1))
      · apply word_congr; intro m _; cases m with
        | zero => simp [aHiP]; omega
        | succ m' =>
          have h0 : ¬ 3 * (m' + 1) < 3 := by omega
          have h1 : ¬ 3 * (m' + 1) + 1 < 3 := by omega
          have h2 : ¬ 3 * (m' + 1) + 2 < 3 := by omega
          simp [aHiP, aHiTailFn, h0, h1, h2, show 3 * (m' + 1) - 3 = 3 * m' by omega,
            show 3 * (m' + 1) + 1 - 3 = 3 * m' + 1 by omega, show 3 * (m' + 1) + 2 - 3 = 3 * m' + 2 by omega]
      · exact (word63_cons_eq (3 * aSalt) mBlk aHiTailFn).symm
    have hcSalt3_63 : 3 * aSalt < 2 ^ 63 := by
      have : aSalt ≤ 2 ^ 29 := by dsimp [aSalt]; rw [hBA]; exact Nat.sub_le _ _
      omega
    have hbmHi : bitMulNF salt (word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m)) +
        word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + 1)) +
        word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + 2))) ctx.bmsK1_63 =
        salt + (word (2 ^ 63) mBlk (fun m => m * aHiTailFn m) <<< 63) := by
      rw [haHi_sum, hbms1_63]
      conv_lhs => arg 1; rw [show salt = salt + (0 <<< 63) by simp]
      rw [bitMulNF_shift63 (3 * aSalt) (word (2 ^ 63) mBlk aHiTailFn) hcSalt3_63]
      refine congrArg (fun x => salt + (x <<< 63)) ?_
      exact bitMulNF_mkK_63_eq kBits mBlk hmBlk_kB aHiTailFn (fun m hm => by
        have h1 := (haHi_ok (3 + 3 * m) (by omega)).2
        have h2 := (haHi_ok (3 + (3 * m + 1)) (by omega)).2
        have h3 := (haHi_ok (3 + (3 * m + 2)) (by omega)).2
        dsimp [aHiP] at h1 h2 h3
        have ha1 : ¬ 3 + 3 * m < 3 := by omega
        have ha2 : ¬ 3 + (3 * m + 1) < 3 := by omega
        have ha3 : ¬ 3 + (3 * m + 2) < 3 := by omega
        simp only [ha1, ha2, ha3, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2 h3
        dsimp [aHiTailFn]; omega) _ rfl
    have hblk63_w : winBase * (word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m)) +
        word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + 1)) +
        word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + 2))) +
        (word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + 1)) +
         2 * word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + 2))) +
        (word (2 ^ 63) mBlk1 (fun m => cHiP (3 * m)) +
         word (2 ^ 63) mBlk1 (fun m => cHiP (3 * m + 1)) +
         word (2 ^ 63) mBlk1 (fun m => cHiP (3 * m + 2))) +
        3 * bitMulNF salt (word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m)) +
          word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + 1)) +
          word (2 ^ 63) mBlk1 (fun m => aHiP (3 * m + 2))) ctx.bmsK1_63 =
        word (2 ^ 63) mBlk1 blkHiFn1 := by
      rw [hbmHi]
      have hmul3 : 3 * (salt + (word (2 ^ 63) mBlk (fun m => m * aHiTailFn m) <<< 63)) =
          word (2 ^ 63) mBlk1 (fun i => if i = 0 then 3 * salt else 3 * ((i - 1) * aHiTailFn (i - 1))) := by
        dsimp [mBlk1]; rw [Nat.mul_add, Nat.shiftLeft_eq, ← mul_assoc, mul_word, ← Nat.shiftLeft_eq]
        exact word63_cons_eq (3 * salt) mBlk (fun m => 3 * (m * aHiTailFn m))
      rw [hmul3]; simp_rw [word_add, mul_word, word_add]
      apply word_congr; intro m _
      cases m with
      | zero => simp [aHiP, cHiP, blkHiFn1, kHi, aSalt, cSaltHi]; ring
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
    let blkHiExt := fun i => if i < mBlk1 then blkHiFn1 i else 0
    have hblk_ext63 : word (2 ^ 63) mBlk1 blkHiFn1 = word (2 ^ 63) (2 ^ (kBits + 1)) blkHiExt := by
      rw [word_congr _ _ _ _ fun i hi => (ite_eq_left hi).symm]
      exact word_zero_tail (2 ^ 63) mBlk1 (2 ^ (kBits + 1)) blkHiExt hmBlk1_le_pow (fun k hk _ => ite_eq_right (by omega))
    have hblk_ext81 : word (2 ^ 81) mBlk1 blkHiFn1 = word (2 ^ 81) (2 ^ (kBits + 1)) blkHiExt := by
      rw [word_congr _ _ _ _ fun i hi => (ite_eq_left hi).symm]
      exact word_zero_tail (2 ^ 81) mBlk1 (2 ^ (kBits + 1)) blkHiExt hmBlk1_le_pow (fun k hk _ => ite_eq_right (by omega))
    have hwiden : applyFastWiden ctx.wMasks63_81 (word (2 ^ 63) mBlk1 blkHiFn1) = word (2 ^ 81) mBlk1 blkHiFn1 := by
      rw [hwMasks, applyFastWiden_eq,
        show Bmor10797aConv.widenLoop 63 81 (kBits + 1) (kBits + 1) _ =
          Bmor10797aConv.widenWord 63 81 (kBits + 1) _ from rfl,
        hblk_ext63]
      refine (Bmor10797aConv.widenWord_eq 63 81 (kBits + 1) _ blkHiExt (by decide) ?_ rfl).trans hblk_ext81.symm
      intro i _; dsimp [blkHiExt]; split_ifs with hi
      · exact bblkHi1_63 i hi
      · positivity
    rw [hblk63_w, hwiden]
    have hps_eq : Nat.land (word (2 ^ 81) mBlk1 blkHiFn1 * ctx.oW1) ctx.mW81 =
        word (2 ^ 81) mBlk1 (fun i => ∑ j ∈ Finset.range (i + 1), blkHiFn1 j) := by
      rw [hoW1, hmW81]
      exact prefixSum_eq 81 mBlk1 _ blkHiFn1 (fun i hi => (hpsHi_cap i hi).trans (by decide)) rfl
    rw [hps_eq, hoW1, word_const_mul, word_add]
  unfold checkOneRes21Core at hcore
  simp only [fBeq_eq, hctx_wb, nat_add_eq, nat_mul_eq, nat_sub_eq, Bool.and_eq_true] at hcore
  rw [heval_lo, heval_hi] at hcore
  rcases hcore with ⟨hchkLo2, hchkHi2⟩
  change allLeW ctx.oWhi1 (ctx.refLo2Sh + ctx.oW1 * kLo) _ = true at hchkLo2
  change allLeW ctx.oWhi1 _ (ctx.refHi2Sh + ctx.oW1 * kHi) = true at hchkHi2
  have hpow72 : 1 <<< 72 = 2 ^ 72 := by decide
  rw [hpow72] at hpref_lt
  have hoWhi_w : ctx.oWhi1 = word (2 ^ 81) mBlk1 (fun _ => 2 ^ 80) := by
    rw [hoWhi1, hoW1, Nat.shiftLeft_eq, word_const_mul]
  let refLoFn1 : ℕ → ℕ := fun i => if i = 0 then kLo else loFn2 (i - 1) + kLo
  let refHiFn1 : ℕ → ℕ := fun i => if i = 0 then (2 ^ 75 - 1) + kHi else hiFn2 (i - 1) + kHi
  have hrefLo_w : ctx.refLo2Sh + ctx.oW1 * kLo = word (2 ^ 81) mBlk1 refLoFn1 := by
    have h0 : ctx.refLo2Sh = word (2 ^ 81) mBlk1 (fun i => if i = 0 then 0 else loFn2 (i - 1)) := by
      dsimp [mBlk1]; rw [hlo2, ← Nat.zero_add (word (2 ^ 81) mBlk loFn2 <<< 81)]; exact word81_cons_eq 0 mBlk loFn2
    rw [h0, hoW1, word_const_mul, word_add]; apply word_congr; intro i _; cases i <;> simp [refLoFn1]
  have hrefHi_w : ctx.refHi2Sh + ctx.oW1 * kHi = word (2 ^ 81) mBlk1 refHiFn1 := by
    have h0 : ctx.refHi2Sh = word (2 ^ 81) mBlk1 (fun i => if i = 0 then 2 ^ 75 - 1 else hiFn2 (i - 1)) := by
      dsimp [mBlk1]; rw [hhi2]; exact word81_cons_eq (2 ^ 75 - 1) mBlk hiFn2
    rw [h0, hoW1, word_const_mul, word_add]; apply word_congr; intro i _; cases i <;> simp [refHiFn1]
  rw [hrefLo_w] at hchkLo2
  rw [hrefHi_w] at hchkHi2
  have bvLo : ∀ i < mBlk1, prefLo + ∑ j ∈ Finset.range (i + 1), blkLoFn1 j < 2 ^ 80 := fun i hi => by
    have := hpsLo_cap i hi; omega
  have bvHi : ∀ i < mBlk1, prefHi + ∑ j ∈ Finset.range (i + 1), blkHiFn1 j < 2 ^ 80 := fun i hi => by
    have := hpsHi_cap i hi; omega
  have brefLo : ∀ i < mBlk1, refLoFn1 i < 2 ^ 80 := fun i hi => by
    dsimp [refLoFn1]; split_ifs with h0; omega; have := (hlt_ref (i - 1) (by omega)).1; omega
  have brefHi : ∀ i < mBlk1, refHiFn1 i < 2 ^ 80 := fun i hi => by
    dsimp [refHiFn1]; split_ifs with h0; omega; have := (hlt_ref (i - 1) (by omega)).2; omega
  have hLo2 : ∀ i < mBlk1, refLoFn1 i ≤ prefLo + ∑ j ∈ Finset.range (i + 1), blkLoFn1 j :=
    allLeW_sound 81 80 mBlk1 ctx.oWhi1 _ _ refLoFn1 _ (by decide) hoWhi_w rfl rfl brefLo bvLo hchkLo2
  have hHi2 : ∀ i < mBlk1, prefHi + ∑ j ∈ Finset.range (i + 1), blkHiFn1 j ≤ refHiFn1 i :=
    allLeW_sound 81 80 mBlk1 ctx.oWhi1 _ _ _ refHiFn1 (by decide) hoWhi_w rfl rfl bvHi brefHi hchkHi2
  have hsum_blkLo : ∀ m, (∑ j ∈ Finset.range (m + 2), blkLoFn1 j) = kLo + ∑ j ∈ Finset.range (m + 1), blkLoFn j := fun m => by
    rw [Finset.sum_range_succ']; change _ = kLo + _; rw [add_comm]; rfl
  have hsum_blkHi : ∀ m, (∑ j ∈ Finset.range (m + 2), blkHiFn1 j) = kHi + ∑ j ∈ Finset.range (m + 1), blkHiFn j := fun m => by
    rw [Finset.sum_range_succ']; change _ = kHi + _; rw [add_comm]; rfl
  intro m hm_blk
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
private theorem checkOneRes21Win_sound {winBase mBlk kBits salt prefLo prefHi : ℕ}
    (hwb_ge : 12 ≤ winBase) (hwb_lt : winBase < 2 ^ 22)
    (hmBlk_pos : 0 < mBlk) (hmBlk_lt : mBlk < 2 ^ 18) (hmBlk_kB : mBlk ≤ 2 ^ kBits)
    (hsalt : salt < 512)
    (ctx : S3BCtx21)
    (loFn2 hiFn2 : ℕ → ℕ)
    (hoW1 : ctx.oW1 = fastOnes 81 (mBlk + 1)) (hoWhi1 : ctx.oWhi1 = ctx.oW1 <<< 80)
    (hmW81 : ctx.mW81 = (1 <<< (81 * (mBlk + 1))) - 1)
    (hmW1_63 : ctx.mW_w1_63 = fastOnes 63 (mBlk + 1) * (2 ^ 21 - 1))
    (hb29_63 : ctx.b29_63 = fastOnes 63 (mBlk + 1) * (1 <<< 29))
    (hb32_63 : ctx.b32_63 = fastOnes 63 (mBlk + 1) * (1 <<< 32))
    (hbms1_63 : ctx.bmsK1_63 = (mkBitSelMasksK 63 kBits mBlk).map fun p => (p.1, Nat.shiftLeft p.2 63))
    (hwMasks : ctx.wMasks63_81 = mkFastWidenMasksAux 63 81 (kBits + 1) (kBits + 1))
    (hlo2 : ctx.refLo2Sh = word (2 ^ 81) mBlk loFn2 <<< 81)
    (hhi2 : ctx.refHi2Sh = (2 ^ 75 - 1) + (word (2 ^ 81) mBlk hiFn2 <<< 81))
    (hlt_ref : ∀ m < mBlk, loFn2 m < 2 ^ 74 ∧ hiFn2 m < 2 ^ 74)
    (t2 t3 t4 t5 t6 t7 : ℕ)
    (w2uFn w3uFn w4uFn w5uFn w6uFn w7uFn w2sFn w3sFn w4sFn w5sFn w6sFn w7sFn : ℕ → ℕ)
    (hw2u : t2 >>> (21 * ctx.pref2) = word (2 ^ 21) (3 * mBlk) w2uFn)
    (hw3u : t3 >>> (21 * ctx.pref3) = word (2 ^ 21) (3 * mBlk) w3uFn)
    (hw4u : t4 >>> (21 * ctx.pref4) = word (2 ^ 21) (3 * mBlk) w4uFn)
    (hw5u : t5 >>> (21 * ctx.pref5) = word (2 ^ 21) (3 * mBlk) w5uFn)
    (hw6u : t6 >>> (21 * ctx.pref6) = word (2 ^ 21) (3 * mBlk) w6uFn)
    (hw7u : t7 <<< (21 * ctx.sh7) = word (2 ^ 21) (3 * mBlk) w7uFn)
    (hw2s : Nat.land (t2 >>> (21 * (ctx.pref2 - 2))) ctx.mWin = word (2 ^ 21) (3 * mBlk) w2sFn)
    (hw3s : Nat.land (t3 >>> (21 * (ctx.pref3 - 3))) ctx.mWin = word (2 ^ 21) (3 * mBlk) w3sFn)
    (hw4s : Nat.land (t4 >>> (21 * (ctx.pref4 - 4))) ctx.mWin = word (2 ^ 21) (3 * mBlk) w4sFn)
    (hw5s : Nat.land (t5 >>> (21 * (ctx.pref5 - 5))) ctx.mWin = word (2 ^ 21) (3 * mBlk) w5sFn)
    (hw6s : Nat.land (t6 >>> (21 * (ctx.pref6 - 6))) ctx.mWin = word (2 ^ 21) (3 * mBlk) w6sFn)
    (hw7s : (Nat.land t7 ctx.mT7s) <<< (21 * (ctx.sh7 + 7)) = word (2 ^ 21) (3 * mBlk) w7sFn)
    (bw2u : ∀ t < 3 * mBlk, w2uFn t < 2 ^ 20) (bw3u : ∀ t < 3 * mBlk, w3uFn t < 2 ^ 21)
    (bw4u : ∀ t < 3 * mBlk, w4uFn t < 2 ^ 21) (bw5u : ∀ t < 3 * mBlk, w5uFn t < 2 ^ 20)
    (bw6u : ∀ t < 3 * mBlk, w6uFn t < 2 ^ 20) (bw7u : ∀ t < 3 * mBlk, w7uFn t < 2 ^ 20)
    (bw2s : ∀ t < 3 * mBlk, w2sFn t < 2 ^ 20) (bw3s : ∀ t < 3 * mBlk, w3sFn t < 2 ^ 21)
    (bw4s : ∀ t < 3 * mBlk, w4sFn t < 2 ^ 21) (bw5s : ∀ t < 3 * mBlk, w5sFn t < 2 ^ 20)
    (bw6s : ∀ t < 3 * mBlk, w6sFn t < 2 ^ 20) (bw7s : ∀ t < 3 * mBlk, w7sFn t < 2 ^ 20)
    (hpref_lt : prefLo < 1 <<< 72 ∧ prefHi < 1 <<< 72)
    (hctx_wb : ctx.winBase = winBase) (hctx_mBlk : ctx.mBlk = mBlk)
    (hwin : checkOneRes21Win ctx salt prefLo prefHi t2 t3 t4 t5 t6 t7 = true) :
    ∀ m < mBlk,
      let u := 3 * m + 2
      (loFn2 m ≤
        prefLo + ∑ t ∈ Finset.range (u + 1), win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t) ∧
      (prefHi + ∑ t ∈ Finset.range (u + 1), win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t ≤
        hiFn2 m) := by
  let s3 := salt + (salt <<< 21) + (salt <<< 42)
  let w2uW := s3 + ((t2 >>> (21 * ctx.pref2)) <<< 63)
  let w2sW := s3 + (((t2 >>> (21 * (ctx.pref2 - 2))).land ctx.mWin) <<< 63)
  let w3uW := s3 + ((t3 >>> (21 * ctx.pref3)) <<< 63)
  let w3sW := s3 + (((t3 >>> (21 * (ctx.pref3 - 3))).land ctx.mWin) <<< 63)
  let w4uW := s3 + ((t4 >>> (21 * ctx.pref4)) <<< 63)
  let w4sW := s3 + (((t4 >>> (21 * (ctx.pref4 - 4))).land ctx.mWin) <<< 63)
  let w5uW := s3 + ((t5 >>> (21 * ctx.pref5)) <<< 63)
  let w5sW := s3 + (((t5 >>> (21 * (ctx.pref5 - 5))).land ctx.mWin) <<< 63)
  let w6uW := s3 + ((t6 >>> (21 * ctx.pref6)) <<< 63)
  let w6sW := s3 + (((t6 >>> (21 * (ctx.pref6 - 6))).land ctx.mWin) <<< 63)
  let w7uW := s3 + (t7 <<< (63 + 21 * ctx.sh7))
  let w7sW := s3 + ((t7.land ctx.mT7s) <<< (63 + 21 * (ctx.sh7 + 7)))
  have hcore : checkOneRes21Core ctx salt prefLo prefHi w2uW w3sW w4uW w5sW w6uW w7sW w2sW w3uW w4sW w5uW w6sW w7uW = true := by
    unfold checkOneRes21Win at hwin
    simp only [fBeq_eq] at hwin
    exact hwin
  have ew2u := word21_pad3_eq salt mBlk w2uFn (by omega) (fun t ht => (bw2u t ht).trans (by decide)) _ hw2u
  have ew3u := word21_pad3_eq salt mBlk w3uFn (by omega) bw3u _ hw3u
  have ew4u := word21_pad3_eq salt mBlk w4uFn (by omega) bw4u _ hw4u
  have ew5u := word21_pad3_eq salt mBlk w5uFn (by omega) (fun t ht => (bw5u t ht).trans (by decide)) _ hw5u
  have ew6u := word21_pad3_eq salt mBlk w6uFn (by omega) (fun t ht => (bw6u t ht).trans (by decide)) _ hw6u
  have ew7u : w7uW = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w7uFn) := by
    dsimp [w7uW, s3]
    have hs3 : t7 <<< (63 + 21 * ctx.sh7) = (t7 <<< (21 * ctx.sh7)) <<< 63 := by
      rw [Nat.shiftLeft_eq, add_comm 63, pow_add, ← mul_assoc, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq]
    rw [hs3]
    exact word21_pad3_eq salt mBlk w7uFn (by omega) (fun t ht => (bw7u t ht).trans (by decide)) _ hw7u
  have ew2s := word21_pad3_eq salt mBlk w2sFn (by omega) (fun t ht => (bw2s t ht).trans (by decide)) _ hw2s
  have ew3s := word21_pad3_eq salt mBlk w3sFn (by omega) bw3s _ hw3s
  have ew4s := word21_pad3_eq salt mBlk w4sFn (by omega) bw4s _ hw4s
  have ew5s := word21_pad3_eq salt mBlk w5sFn (by omega) (fun t ht => (bw5s t ht).trans (by decide)) _ hw5s
  have ew6s := word21_pad3_eq salt mBlk w6sFn (by omega) (fun t ht => (bw6s t ht).trans (by decide)) _ hw6s
  have ew7s : w7sW = word (2 ^ 21) (3 * (mBlk + 1)) (pad3Fn salt w7sFn) := by
    dsimp [w7sW, s3]
    have hs3 : (t7 &&& ctx.mT7s) <<< (63 + 21 * (ctx.sh7 + 7)) =
        ((t7 &&& ctx.mT7s) <<< (21 * (ctx.sh7 + 7))) <<< 63 := by
      rw [Nat.shiftLeft_eq, add_comm 63, pow_add, ← mul_assoc, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq]
    rw [hs3]
    exact word21_pad3_eq salt mBlk w7sFn (by omega) (fun t ht => (bw7s t ht).trans (by decide)) _ hw7s
  exact checkOneRes21_words_ok hwb_ge hwb_lt hmBlk_pos hmBlk_lt hmBlk_kB hsalt ctx loFn2 hiFn2
    hoW1 hoWhi1 hmW81 hmW1_63 hb29_63 hb32_63 hbms1_63 hwMasks hlo2 hhi2 hlt_ref
    w2uFn w3uFn w4uFn w5uFn w6uFn w7uFn w2sFn w3sFn w4sFn w5sFn w6sFn w7sFn
    bw2u bw3u bw4u bw5u bw6u bw7u bw2s bw3s bw4s bw5s bw6s bw7s
    w2uW w3sW w4uW w5sW w6uW w7sW w2sW w3uW w4sW w5uW w6sW w7uW
    ew2u ew3s ew4u ew5s ew6u ew7s ew2s ew3u ew4s ew5u ew6s ew7u hpref_lt hctx_wb hctx_mBlk hcore


set_option maxHeartbeats 1200000 in
theorem checkOneRes21_sound {M0v off bb lenB winBase mBlk kBits nCol63 len2 len3 len4 len5 len6 len7 len7s salt : ℕ}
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
    (hnCol : nCol63 ≤ 520000) (hlenB_col : lenB ≤ 3 * nCol63)
    (hsalt : salt < 512)
    (q a : ℕ) (ctx : S3BCtx21)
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
    (hp2_col : ctx.pref2 ≤ 3 * nCol63) (hp3_col : ctx.pref3 ≤ 3 * nCol63)
    (hp4_col : ctx.pref4 ≤ 3 * nCol63) (hp5_col : ctx.pref5 ≤ 3 * nCol63) (hp6_col : ctx.pref6 ≤ 3 * nCol63)
    (loFn2 hiFn2 : ℕ → ℕ)
    (hoW1 : ctx.oW1 = fastOnes 81 (mBlk + 1))
    (hoWhi1 : ctx.oWhi1 = ctx.oW1 <<< 80)
    (hmW81 : ctx.mW81 = (1 <<< (81 * (mBlk + 1))) - 1)
    (hmW1_63 : ctx.mW_w1_63 = fastOnes 63 (mBlk + 1) * (2 ^ 21 - 1))
    (hb29_63 : ctx.b29_63 = fastOnes 63 (mBlk + 1) * (1 <<< 29))
    (hb32_63 : ctx.b32_63 = fastOnes 63 (mBlk + 1) * (1 <<< 32))
    (hmWin : ctx.mWin = (1 <<< (21 * (3 * mBlk))) - 1)
    (hmT7s : ctx.mT7s = (1 <<< (21 * len7s)) - 1)
    (hmP2 : ctx.mPref2 = (1 <<< (21 * ctx.pref2)) - 1)
    (hmP3 : ctx.mPref3 = (1 <<< (21 * ctx.pref3)) - 1)
    (hmP4 : ctx.mPref4 = (1 <<< (21 * ctx.pref4)) - 1)
    (hmP5 : ctx.mPref5 = (1 <<< (21 * ctx.pref5)) - 1)
    (hmP6 : ctx.mPref6 = (1 <<< (21 * ctx.pref6)) - 1)
    (hmCol63 : ctx.mCol63 = fastOnes 63 nCol63 * (2 ^ 21 - 1))
    (hB63 : ctx.B63m1 = 2 ^ 63 - 1)
    (hB63Sq : ctx.B63m1Sq = ctx.B63m1 * ctx.B63m1)
    (hbms1_63 : ctx.bmsK1_63 = (mkBitSelMasksK 63 kBits mBlk).map fun p => (p.1, Nat.shiftLeft p.2 63))
    (hwMasks : ctx.wMasks63_81 = mkFastWidenMasksAux 63 81 (kBits + 1) (kBits + 1))
    (hlo2 : ctx.refLo2Sh = word (2 ^ 81) mBlk loFn2 <<< 81)
    (hhi2 : ctx.refHi2Sh = (2 ^ 75 - 1) + (word (2 ^ 81) mBlk hiFn2 <<< 81))
    (hlt_ref : ∀ m < mBlk, loFn2 m < 2 ^ 74 ∧ hiFn2 m < 2 ^ 74)
    (t1 t2 t3 t4 t5 t6 t7 : ℕ)
    (ht1 : t1 = word (2 ^ 21) lenB (fun r => count q wheel B0 (logBin M0v) 1 a (off + r)))
    (ht2 : t2 = word (2 ^ 21) len2 (fun r => count q wheel B0 (logBin M0v) 2 a (2 * off + r)))
    (ht3 : t3 = word (2 ^ 21) len3 (fun r => count q wheel B0 (logBin M0v) 3 a (3 * off + r)))
    (ht4 : t4 = word (2 ^ 21) len4 (fun r => count q wheel B0 (logBin M0v) 4 a (4 * off + r)))
    (ht5 : t5 = word (2 ^ 21) len5 (fun r => count q wheel B0 (logBin M0v) 5 a (5 * off + r)))
    (ht6 : t6 = word (2 ^ 21) len6 (fun r => count q wheel B0 (logBin M0v) 6 a (6 * off + r)))
    (ht7 : t7 = word (2 ^ 21) len7 (fun r => count q wheel B0 (logBin M0v) 7 a (7 * off + r)))
    (hc1 : ∀ r < lenB, count q wheel B0 (logBin M0v) 1 a (off + r) < 2 ^ 20)
    (hc2 : ∀ r < len2, count q wheel B0 (logBin M0v) 2 a (2 * off + r) < 2 ^ 20)
    (hc3 : ∀ r < len3, count q wheel B0 (logBin M0v) 3 a (3 * off + r) < 2 ^ 21)
    (hc4 : ∀ r < len4, count q wheel B0 (logBin M0v) 4 a (4 * off + r) < 2 ^ 21)
    (hc5 : ∀ r < len5, count q wheel B0 (logBin M0v) 5 a (5 * off + r) < 2 ^ 20)
    (hc6 : ∀ r < len6, count q wheel B0 (logBin M0v) 6 a (6 * off + r) < 2 ^ 20)
    (hc7 : ∀ r < len7, count q wheel B0 (logBin M0v) 7 a (7 * off + r) < 2 ^ 20)
    (hok : checkOneRes21 ctx salt t1 t2 t3 t4 t5 t6 t7 = true) :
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
  have hwb_12 : 12 ≤ winBase := by omega
  let c1Fn := fun r => count q wheel B0 (logBin M0v) 1 a (off + r)
  let c2Fn := fun r => count q wheel B0 (logBin M0v) 2 a (2 * off + r)
  let c3Fn := fun r => count q wheel B0 (logBin M0v) 3 a (3 * off + r)
  let c4Fn := fun r => count q wheel B0 (logBin M0v) 4 a (4 * off + r)
  let c5Fn := fun r => count q wheel B0 (logBin M0v) 5 a (5 * off + r)
  let c6Fn := fun r => count q wheel B0 (logBin M0v) 6 a (6 * off + r)
  let c7Fn := fun r => count q wheel B0 (logBin M0v) 7 a (7 * off + r)
  have hc1_21 : ∀ r < lenB, c1Fn r < 2 ^ 21 := fun r hr => (hc1 r hr).trans (by decide)
  have hc2_21 : ∀ r < len2, c2Fn r < 2 ^ 21 := fun r hr => (hc2 r hr).trans (by decide)
  have hc5_21 : ∀ r < len5, c5Fn r < 2 ^ 21 := fun r hr => (hc5 r hr).trans (by decide)
  have hc6_21 : ∀ r < len6, c6Fn r < 2 ^ 21 := fun r hr => (hc6 r hr).trans (by decide)
  have hc7_21 : ∀ r < len7, c7Fn r < 2 ^ 21 := fun r hr => (hc7 r hr).trans (by decide)
  have hp2_le_l2 : ctx.pref2 ≤ len2 := hl2 ▸ Nat.le_add_right _ _
  have hp3_le_l3 : ctx.pref3 ≤ len3 := hl3 ▸ Nat.le_add_right _ _
  have hp4_le_l4 : ctx.pref4 ≤ len4 := hl4 ▸ Nat.le_add_right _ _
  have hp5_le_l5 : ctx.pref5 ≤ len5 := hl5 ▸ Nat.le_add_right _ _
  have hp6_le_l6 : ctx.pref6 ≤ len6 := hl6 ▸ Nat.le_add_right _ _
  have ht2p : Nat.land t2 ctx.mPref2 = word (2 ^ 21) ctx.pref2 c2Fn := by
    have h := sliceWord_eq 21 len2 0 ctx.pref2 c2Fn hc2_21 (by simpa only [Nat.zero_add] using hp2_le_l2)
    rw [Nat.mul_zero, Nat.shiftRight_zero, ← ht2, ← hmP2] at h
    simpa only [Nat.zero_add] using h
  have ht3p : Nat.land t3 ctx.mPref3 = word (2 ^ 21) ctx.pref3 c3Fn := by
    have h := sliceWord_eq 21 len3 0 ctx.pref3 c3Fn hc3 (by simpa only [Nat.zero_add] using hp3_le_l3)
    rw [Nat.mul_zero, Nat.shiftRight_zero, ← ht3, ← hmP3] at h
    simpa only [Nat.zero_add] using h
  have ht4p : Nat.land t4 ctx.mPref4 = word (2 ^ 21) ctx.pref4 c4Fn := by
    have h := sliceWord_eq 21 len4 0 ctx.pref4 c4Fn hc4 (by simpa only [Nat.zero_add] using hp4_le_l4)
    rw [Nat.mul_zero, Nat.shiftRight_zero, ← ht4, ← hmP4] at h
    simpa only [Nat.zero_add] using h
  have ht5p : Nat.land t5 ctx.mPref5 = word (2 ^ 21) ctx.pref5 c5Fn := by
    have h := sliceWord_eq 21 len5 0 ctx.pref5 c5Fn hc5_21 (by simpa only [Nat.zero_add] using hp5_le_l5)
    rw [Nat.mul_zero, Nat.shiftRight_zero, ← ht5, ← hmP5] at h
    simpa only [Nat.zero_add] using h
  have ht6p : Nat.land t6 ctx.mPref6 = word (2 ^ 21) ctx.pref6 c6Fn := by
    have h := sliceWord_eq 21 len6 0 ctx.pref6 c6Fn hc6_21 (by simpa only [Nat.zero_add] using hp6_le_l6)
    rw [Nat.mul_zero, Nat.shiftRight_zero, ← ht6, ← hmP6] at h
    simpa only [Nat.zero_add] using h
  have hfp1 : foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq t1 =
      (∑ i ∈ Finset.range lenB, c1Fn i, ∑ i ∈ Finset.range lenB, i * c1Fn i) := by
    rw [hmCol63, hB63Sq, hB63]
    exact foldPQMod3_63_sound nCol63 lenB t1 c1Fn hnCol hlenB_col hc1_21 ht1
  have hfp2 : foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t2 ctx.mPref2) =
      (∑ i ∈ Finset.range ctx.pref2, c2Fn i, ∑ i ∈ Finset.range ctx.pref2, i * c2Fn i) := by
    rw [hmCol63, hB63Sq, hB63]
    exact foldPQMod3_63_sound nCol63 ctx.pref2 (Nat.land t2 ctx.mPref2) c2Fn hnCol hp2_col (fun i hi => hc2_21 i (hi.trans_le hp2_le_l2)) ht2p
  have hfp3 : foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t3 ctx.mPref3) =
      (∑ i ∈ Finset.range ctx.pref3, c3Fn i, ∑ i ∈ Finset.range ctx.pref3, i * c3Fn i) := by
    rw [hmCol63, hB63Sq, hB63]
    exact foldPQMod3_63_sound nCol63 ctx.pref3 (Nat.land t3 ctx.mPref3) c3Fn hnCol hp3_col (fun i hi => hc3 i (hi.trans_le hp3_le_l3)) ht3p
  have hfp4 : foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t4 ctx.mPref4) =
      (∑ i ∈ Finset.range ctx.pref4, c4Fn i, ∑ i ∈ Finset.range ctx.pref4, i * c4Fn i) := by
    rw [hmCol63, hB63Sq, hB63]
    exact foldPQMod3_63_sound nCol63 ctx.pref4 (Nat.land t4 ctx.mPref4) c4Fn hnCol hp4_col (fun i hi => hc4 i (hi.trans_le hp4_le_l4)) ht4p
  have hfp5 : foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t5 ctx.mPref5) =
      (∑ i ∈ Finset.range ctx.pref5, c5Fn i, ∑ i ∈ Finset.range ctx.pref5, i * c5Fn i) := by
    rw [hmCol63, hB63Sq, hB63]
    exact foldPQMod3_63_sound nCol63 ctx.pref5 (Nat.land t5 ctx.mPref5) c5Fn hnCol hp5_col (fun i hi => hc5_21 i (hi.trans_le hp5_le_l5)) ht5p
  have hfp6 : foldPQMod3_63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t6 ctx.mPref6) =
      (∑ i ∈ Finset.range ctx.pref6, c6Fn i, ∑ i ∈ Finset.range ctx.pref6, i * c6Fn i) := by
    rw [hmCol63, hB63Sq, hB63]
    exact foldPQMod3_63_sound nCol63 ctx.pref6 (Nat.land t6 ctx.mPref6) c6Fn hnCol hp6_col (fun i hi => hc6_21 i (hi.trans_le hp6_le_l6)) ht6p
  have htail2 : tailQ21 (winBase - 2) 2 (t2 >>> (21 * (ctx.pref2 - 2))) =
      ∑ r ∈ Finset.range 2, (winBase - 2 + r) * c2Fn (ctx.pref2 - 2 + r) := by
    rw [ht2]; exact tailQ21_eq 2 (winBase - 2) (ctx.pref2 - 2) len2 c2Fn (Nat.sub_add_cancel h2_ge ▸ hp2_le_l2) hc2_21
  have htail3 : tailQ21 (winBase - 3) 3 (t3 >>> (21 * (ctx.pref3 - 3))) =
      ∑ r ∈ Finset.range 3, (winBase - 3 + r) * c3Fn (ctx.pref3 - 3 + r) := by
    rw [ht3]; exact tailQ21_eq 3 (winBase - 3) (ctx.pref3 - 3) len3 c3Fn (Nat.sub_add_cancel h3_ge ▸ hp3_le_l3) hc3
  have htail4 : tailQ21 (winBase - 4) 4 (t4 >>> (21 * (ctx.pref4 - 4))) =
      ∑ r ∈ Finset.range 4, (winBase - 4 + r) * c4Fn (ctx.pref4 - 4 + r) := by
    rw [ht4]; exact tailQ21_eq 4 (winBase - 4) (ctx.pref4 - 4) len4 c4Fn (Nat.sub_add_cancel h4_ge ▸ hp4_le_l4) hc4
  have htail5 : tailQ21 (winBase - 5) 5 (t5 >>> (21 * (ctx.pref5 - 5))) =
      ∑ r ∈ Finset.range 5, (winBase - 5 + r) * c5Fn (ctx.pref5 - 5 + r) := by
    rw [ht5]; exact tailQ21_eq 5 (winBase - 5) (ctx.pref5 - 5) len5 c5Fn (Nat.sub_add_cancel h5_ge ▸ hp5_le_l5) hc5_21
  have htail6 : tailQ21 (winBase - 6) 6 (t6 >>> (21 * (ctx.pref6 - 6))) =
      ∑ r ∈ Finset.range 6, (winBase - 6 + r) * c6Fn (ctx.pref6 - 6 + r) := by
    rw [ht6]; exact tailQ21_eq 6 (winBase - 6) (ctx.pref6 - 6) len6 c6Fn (Nat.sub_add_cancel h6_ge ▸ hp6_le_l6) hc6_21
  have hQ_eq (k pref : ℕ) (f : ℕ → ℕ) :
      k * off * (∑ i ∈ Finset.range pref, f i) + ∑ i ∈ Finset.range pref, i * f i =
      ∑ i ∈ Finset.range pref, (k * off + i) * f i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hQ_sub (k pref : ℕ) (hk : k ≤ pref) (f : ℕ → ℕ) (hwb : k * off + pref = winBase) :
      ∑ r ∈ Finset.range k, (winBase - k + r) * f (pref - k + r) ≤ ∑ i ∈ Finset.range pref, (k * off + i) * f i := by
    have hp : pref = (pref - k) + k := (Nat.sub_add_cancel hk).symm
    conv_rhs => rw [hp, Finset.sum_range_add]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_)) (Nat.le_add_left _ _)
    have hidx : k * off + (pref - k + r) = winBase - k + r := by omega
    rw [hidx]
  have ht2_le := hQ_sub 2 ctx.pref2 h2_ge c2Fn h2_wb
  have ht3_le := hQ_sub 3 ctx.pref3 h3_ge c3Fn h3_wb
  have ht4_le := hQ_sub 4 ctx.pref4 h4_ge c4Fn h4_wb
  have ht5_le := hQ_sub 5 ctx.pref5 h5_ge c5Fn h5_wb
  have ht6_le := hQ_sub 6 ctx.pref6 h6_ge c6Fn h6_wb
  unfold checkOneRes21 at hok
  rw [hfp1, hfp2, hfp3, hfp4, hfp5, hfp6] at hok
  simp only [forcePair_eq, hctx_off, hctx_wb, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_shr_eq, nat_shl_eq] at hok
  have hQ1 : off * (∑ i ∈ Finset.range lenB, c1Fn i) + ∑ i ∈ Finset.range lenB, i * c1Fn i =
      ∑ i ∈ Finset.range lenB, (off + i) * c1Fn i := by
    simpa only [one_mul] using hQ_eq 1 lenB c1Fn
  rw [hQ1, hQ_eq 2 ctx.pref2 c2Fn, hQ_eq 3 ctx.pref3 c3Fn, hQ_eq 4 ctx.pref4 c4Fn,
    hQ_eq 5 ctx.pref5 c5Fn, hQ_eq 6 ctx.pref6 c6Fn] at hok
  change (if !(Nat.ble _ _ && Nat.ble _ _) then false else _) = true at hok
  obtain ⟨hpref_ok, hok⟩ := of_if_not_false hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hpref_ok
  simp only [fBeq_eq] at hok
  change (if !(Nat.blt _ _ && Nat.blt _ _) then false else _) = true at hok
  obtain ⟨hpref_lt, hok⟩ := of_if_not_false hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hpref_lt
  focus
    have hpref_ok' :
        210 * ((∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i) + 2 * ∑ i ∈ Finset.range ctx.pref2, c2Fn i) +
          (105 * ((∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i) + 4 * ∑ i ∈ Finset.range ctx.pref4, c4Fn i) +
           70 * ((∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i) + 6 * ∑ i ∈ Finset.range ctx.pref6, c6Fn i)) ≤
        B_ref + 420 * ∑ i ∈ Finset.range lenB, (off + i) * c1Fn i +
          (140 * ((∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i) -
            tailQ21 (winBase - 3) 3 (t3 >>> (21 * (ctx.pref3 - 3)))) +
           84 * ((∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i) -
            tailQ21 (winBase - 5) 5 (t5 >>> (21 * (ctx.pref5 - 5))))) ∧
        210 * ((∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i) -
            tailQ21 (winBase - 2) 2 (t2 >>> (21 * (ctx.pref2 - 2)))) +
          (105 * ((∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i) -
            tailQ21 (winBase - 4) 4 (t4 >>> (21 * (ctx.pref4 - 4)))) +
           70 * ((∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i) -
            tailQ21 (winBase - 6) 6 (t6 >>> (21 * (ctx.pref6 - 6))))) ≤
        B_ref + 420 * ((∑ i ∈ Finset.range lenB, (off + i) * c1Fn i) + ∑ i ∈ Finset.range lenB, c1Fn i) +
          (140 * ((∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i) + 3 * ∑ i ∈ Finset.range ctx.pref3, c3Fn i) +
           84 * ((∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i) + 5 * ∑ i ∈ Finset.range ctx.pref5, c5Fn i)) :=
      hpref_ok
    let prefLo :=
      B_ref + 420 * ∑ i ∈ Finset.range lenB, (off + i) * c1Fn i +
        (140 * ((∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i) -
          tailQ21 (winBase - 3) 3 (t3 >>> (21 * (ctx.pref3 - 3)))) +
         84 * ((∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i) -
          tailQ21 (winBase - 5) 5 (t5 >>> (21 * (ctx.pref5 - 5))))) -
      (210 * ((∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i) + 2 * ∑ i ∈ Finset.range ctx.pref2, c2Fn i) +
       (105 * ((∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i) + 4 * ∑ i ∈ Finset.range ctx.pref4, c4Fn i) +
        70 * ((∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i) + 6 * ∑ i ∈ Finset.range ctx.pref6, c6Fn i)))
    let prefHi :=
      B_ref + 420 * ((∑ i ∈ Finset.range lenB, (off + i) * c1Fn i) + ∑ i ∈ Finset.range lenB, c1Fn i) +
        (140 * ((∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i) + 3 * ∑ i ∈ Finset.range ctx.pref3, c3Fn i) +
         84 * ((∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i) + 5 * ∑ i ∈ Finset.range ctx.pref5, c5Fn i)) -
      (210 * ((∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i) -
          tailQ21 (winBase - 2) 2 (t2 >>> (21 * (ctx.pref2 - 2)))) +
       (105 * ((∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i) -
          tailQ21 (winBase - 4) 4 (t4 >>> (21 * (ctx.pref4 - 4)))) +
        70 * ((∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i) -
          tailQ21 (winBase - 6) 6 (t6 >>> (21 * (ctx.pref6 - 6))))))
    have hpref_lt' : prefLo < 1 <<< 72 ∧ prefHi < 1 <<< 72 := hpref_lt
    let w2uFn := fun i => c2Fn (ctx.pref2 + i)
    let w3uFn := fun i => c3Fn (ctx.pref3 + i)
    let w4uFn := fun i => c4Fn (ctx.pref4 + i)
    let w5uFn := fun i => c5Fn (ctx.pref5 + i)
    let w6uFn := fun i => c6Fn (ctx.pref6 + i)
    let w7uFn := fun t => if ctx.sh7 ≤ t then c7Fn (t - ctx.sh7) else 0
    let w2sFn := fun i => c2Fn (ctx.pref2 - 2 + i)
    let w3sFn := fun i => c3Fn (ctx.pref3 - 3 + i)
    let w4sFn := fun i => c4Fn (ctx.pref4 - 4 + i)
    let w5sFn := fun i => c5Fn (ctx.pref5 - 5 + i)
    let w6sFn := fun i => c6Fn (ctx.pref6 - 6 + i)
    let w7sFn := fun t => if ctx.sh7 + 7 ≤ t then c7Fn (t - (ctx.sh7 + 7)) else 0
    have hwin_s := checkOneRes21Win_sound hwb_12 hwb_lt hmBlk_pos hmBlk_lt hmBlk_kB hsalt ctx loFn2 hiFn2
      hoW1 hoWhi1 hmW81 hmW1_63 hb29_63 hb32_63 hbms1_63 hwMasks hlo2 hhi2 hlt_ref
      t2 t3 t4 t5 t6 t7
      w2uFn w3uFn w4uFn w5uFn w6uFn w7uFn w2sFn w3sFn w4sFn w5sFn w6sFn w7sFn
      (sliceWin21_tail_eq len2 ctx.pref2 (3 * mBlk) c2Fn hc2_21 hl2 t2 ht2)
      (sliceWin21_tail_eq len3 ctx.pref3 (3 * mBlk) c3Fn hc3 hl3 t3 ht3)
      (sliceWin21_tail_eq len4 ctx.pref4 (3 * mBlk) c4Fn hc4 hl4 t4 ht4)
      (sliceWin21_tail_eq len5 ctx.pref5 (3 * mBlk) c5Fn hc5_21 hl5 t5 ht5)
      (sliceWin21_tail_eq len6 ctx.pref6 (3 * mBlk) c6Fn hc6_21 hl6 t6 ht6)
      (sliceWin21_pad0_eq ctx.sh7 len7 (3 * mBlk) c7Fn hl7 t7 ht7)
      (by rw [hmWin]; exact sliceWin21_mid_eq len2 (ctx.pref2 - 2) (3 * mBlk) c2Fn hc2_21 (by omega) t2 ht2)
      (by rw [hmWin]; exact sliceWin21_mid_eq len3 (ctx.pref3 - 3) (3 * mBlk) c3Fn hc3 (by omega) t3 ht3)
      (by rw [hmWin]; exact sliceWin21_mid_eq len4 (ctx.pref4 - 4) (3 * mBlk) c4Fn hc4 (by omega) t4 ht4)
      (by rw [hmWin]; exact sliceWin21_mid_eq len5 (ctx.pref5 - 5) (3 * mBlk) c5Fn hc5_21 (by omega) t5 ht5)
      (by rw [hmWin]; exact sliceWin21_mid_eq len6 (ctx.pref6 - 6) (3 * mBlk) c6Fn hc6_21 (by omega) t6 ht6)
      (by rw [hmT7s]; exact sliceWin21_pad0_trunc_eq (ctx.sh7 + 7) len7 len7s (3 * mBlk) c7Fn hc7_21 (by omega) (by omega) t7 ht7)
      (fun t ht => hc2 _ (by omega)) (fun t ht => hc3 _ (by omega)) (fun t ht => hc4 _ (by omega))
      (fun t ht => hc5 _ (by omega)) (fun t ht => hc6 _ (by omega))
      (fun t ht => by dsimp [w7uFn]; split_ifs with hs; exact hc7 _ (by omega); omega)
      (fun t ht => hc2 _ (by omega)) (fun t ht => hc3 _ (by omega)) (fun t ht => hc4 _ (by omega))
      (fun t ht => hc5 _ (by omega)) (fun t ht => hc6 _ (by omega))
      (fun t ht => by dsimp [w7sFn]; split_ifs with hs; exact hc7 _ (by omega); omega)
      hpref_lt' hctx_wb hctx_mBlk hok
    intro m hm_lt
    let u := 3 * m + 2
    have hu_lt : u < 3 * mBlk := by omega
    obtain ⟨hlo_ineq, hhi_ineq⟩ := hwin_s m hm_lt
    have hsum_lo_Z := checkOneRes21_sumLo_Z winBase u hwb_12 w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn
      (fun t ht => hc2 _ (by omega)) (fun t ht => hc3 _ (by omega)) (fun t ht => hc4 _ (by omega))
      (fun t ht => hc5 _ (by omega)) (fun t ht => hc6 _ (by omega))
      (fun t ht => by dsimp [w7uFn, w7sFn]; split_ifs with hs; exact hc7 _ (by omega); omega)
    have hsum_hi_Z := checkOneRes21_sumHi_Z winBase u hwb_12 w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn
      (fun t ht => hc2 _ (by omega)) (fun t ht => hc3 _ (by omega)) (fun t ht => hc4 _ (by omega))
      (fun t ht => hc5 _ (by omega)) (fun t ht => hc6 _ (by omega))
      (fun t ht => by dsimp [w7uFn]; split_ifs with hs; exact hc7 _ (by omega); omega)
    have hwb_le_u : bb + 1 ≤ winBase + u := le_trans hwb_ge (Nat.le_add_right _ _)
    have hl1_eq := lowTerm_one_eq hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 hbb_rng hbb_gt hbb_eq hwb_ge q u a
    have hh1_eq := highTerm_one_eq hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 hbb_rng hbb_gt hbb_eq hwb_ge q u a
    have hl7_eq := c7_Qsum_shift_sub (winBase := winBase) hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q ctx.sh7 u hwb6 h7_wb a
    have hq7_eq : Qsum q wheel B0 (logBin M0v) 7 a (winBase + u) =
        ∑ t ∈ Finset.range (u + 1), (winBase + t) * w7uFn t := by
      unfold Qsum
      by_cases hu_lt7 : u < ctx.sh7
      · have lhs0 : (∑ i ∈ Finset.range (winBase + u + 1), i * count q wheel B0 (logBin M0v) 7 a i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 7 a i
              (by have hi' := Finset.mem_range.mp hi; omega), mul_zero]
        have rhs0 : (∑ t ∈ Finset.range (u + 1), (winBase + t) * w7uFn t) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have ht' := Finset.mem_range.mp ht; dsimp [w7uFn]; rw [ite_eq_right (by omega), mul_zero]
        rw [lhs0, rhs0]
      · have hwin7 : winBase + u + 1 = winBase + ctx.sh7 + (u + 1 - ctx.sh7) := by omega
        rw [hwin7, Finset.sum_range_add]
        have hz7 : (∑ x ∈ Finset.range (winBase + ctx.sh7), x * count q wheel B0 (logBin M0v) 7 a x) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 7 a x
              (by have hx' := Finset.mem_range.mp hx; omega), mul_zero]
        rw [hz7, zero_add]
        have htr : ∑ x ∈ Finset.range (u + 1 - ctx.sh7), (winBase + ctx.sh7 + x) * count q wheel B0 (logBin M0v) 7 a (winBase + ctx.sh7 + x) =
            ∑ x ∈ Finset.range (u + 1 - ctx.sh7), (winBase + (ctx.sh7 + x)) * w7uFn (ctx.sh7 + x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [w7uFn, c7Fn]
          have h1 : ctx.sh7 ≤ ctx.sh7 + x := Nat.le_add_right _ _
          rw [ite_eq_left h1, Nat.add_sub_cancel_left, ← Nat.add_assoc, h7_wb]
        rw [htr]
        have hsplit : u + 1 = ctx.sh7 + (u + 1 - ctx.sh7) := by omega
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        have hzrhs : (∑ t ∈ Finset.range ctx.sh7, (winBase + t) * w7uFn t) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have ht' := Finset.mem_range.mp ht; dsimp [w7uFn]; rw [ite_eq_right (by omega), mul_zero]
        rw [hzrhs, zero_add]
    have hp7_eq := c7_Psum_shift hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q ctx.sh7 u h7_wb a
    have hq7_high : (highTerm q wheel B0 (logBin M0v) 7 a (winBase + u) : ℤ) =
        ∑ t ∈ Finset.range (u + 1), (((winBase + t + 7 : ℕ) : ℤ) * (w7uFn t : ℤ)) := by
      unfold highTerm
      rw [hq7_eq, hp7_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [w7uFn, c7Fn]; split_ifs with hsh
      · push_cast; ring
      · simp
    have hl7_low : (lowTerm q wheel B0 (logBin M0v) 7 a (winBase + u) : ℤ) =
        ∑ t ∈ Finset.range (u + 1), (((winBase + t - 7 : ℕ) : ℤ) * (w7sFn t : ℤ)) := by
      rw [hl7_eq, Nat.cast_sum]; simp only [Nat.cast_mul]; rfl
    have ht2_le : tailQ21 (winBase - 2) 2 (t2 >>> (21 * (ctx.pref2 - 2))) ≤ ∑ i ∈ Finset.range ctx.pref2, (2 * off + i) * c2Fn i := by
      rw [htail2]; exact tailQ_le (winBase - 2) (2 * off) (ctx.pref2 - 2) 2 ctx.pref2 c2Fn (Nat.sub_eq_of_eq_add (by rw [add_assoc, Nat.sub_add_cancel h2_ge, h2_wb])) (Nat.sub_add_cancel h2_ge).le
    have ht3_le : tailQ21 (winBase - 3) 3 (t3 >>> (21 * (ctx.pref3 - 3))) ≤ ∑ i ∈ Finset.range ctx.pref3, (3 * off + i) * c3Fn i := by
      rw [htail3]; exact tailQ_le (winBase - 3) (3 * off) (ctx.pref3 - 3) 3 ctx.pref3 c3Fn (Nat.sub_eq_of_eq_add (by rw [add_assoc, Nat.sub_add_cancel h3_ge, h3_wb])) (Nat.sub_add_cancel h3_ge).le
    have ht4_le : tailQ21 (winBase - 4) 4 (t4 >>> (21 * (ctx.pref4 - 4))) ≤ ∑ i ∈ Finset.range ctx.pref4, (4 * off + i) * c4Fn i := by
      rw [htail4]; exact tailQ_le (winBase - 4) (4 * off) (ctx.pref4 - 4) 4 ctx.pref4 c4Fn (Nat.sub_eq_of_eq_add (by rw [add_assoc, Nat.sub_add_cancel h4_ge, h4_wb])) (Nat.sub_add_cancel h4_ge).le
    have ht5_le : tailQ21 (winBase - 5) 5 (t5 >>> (21 * (ctx.pref5 - 5))) ≤ ∑ i ∈ Finset.range ctx.pref5, (5 * off + i) * c5Fn i := by
      rw [htail5]; exact tailQ_le (winBase - 5) (5 * off) (ctx.pref5 - 5) 5 ctx.pref5 c5Fn (Nat.sub_eq_of_eq_add (by rw [add_assoc, Nat.sub_add_cancel h5_ge, h5_wb])) (Nat.sub_add_cancel h5_ge).le
    have ht6_le : tailQ21 (winBase - 6) 6 (t6 >>> (21 * (ctx.pref6 - 6))) ≤ ∑ i ∈ Finset.range ctx.pref6, (6 * off + i) * c6Fn i := by
      rw [htail6]; exact tailQ_le (winBase - 6) (6 * off) (ctx.pref6 - 6) 6 ctx.pref6 c6Fn (Nat.sub_eq_of_eq_add (by rw [add_assoc, Nat.sub_add_cancel h6_ge, h6_wb])) (Nat.sub_add_cancel h6_ge).le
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
      rw [Nat.cast_sub hpref_ok'.1]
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
      rw [Nat.cast_sub hpref_ok'.2]
      simp only [Nat.cast_add, Nat.cast_mul]
      rw [← Nat.cast_add (∑ i ∈ Finset.range lenB, (off + i) * c1Fn i) (∑ i ∈ Finset.range lenB, c1Fn i),
        ← hh1_eq, Nat.cast_sub ht2_le, Nat.cast_sub ht4_le, Nat.cast_sub ht6_le, htail2, htail4, htail6]
      ring
    have hx2u := highTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 2 ctx.pref2 u h2_wb a c2Fn w2uFn (fun _ => rfl) (fun _ => rfl)
    have hx4u := highTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 4 ctx.pref4 u h4_wb a c4Fn w4uFn (fun _ => rfl) (fun _ => rfl)
    have hx6u := highTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 6 ctx.pref6 u h6_wb a c6Fn w6uFn (fun _ => rfl) (fun _ => rfl)
    have hx3u := highTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 3 ctx.pref3 u h3_wb a c3Fn w3uFn (fun _ => rfl) (fun _ => rfl)
    have hx5u := highTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 5 ctx.pref5 u h5_wb a c5Fn w5uFn (fun _ => rfl) (fun _ => rfl)
    have hx2s := lowTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 2 ctx.pref2 u h2_wb h2_ge a c2Fn w2sFn (fun _ => rfl) (fun _ => rfl) (by rw [← htail2]; exact ht2_le)
    have hx3s := lowTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 3 ctx.pref3 u h3_wb h3_ge a c3Fn w3sFn (fun _ => rfl) (fun _ => rfl) (by rw [← htail3]; exact ht3_le)
    have hx4s := lowTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 4 ctx.pref4 u h4_wb h4_ge a c4Fn w4sFn (fun _ => rfl) (fun _ => rfl) (by rw [← htail4]; exact ht4_le)
    have hx5s := lowTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 5 ctx.pref5 u h5_wb h5_ge a c5Fn w5sFn (fun _ => rfl) (fun _ => rfl) (by rw [← htail5]; exact ht5_le)
    have hx6s := lowTerm_shift_win_Z hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37 q 6 ctx.pref6 u h6_wb h6_ge a c6Fn w6sFn (fun _ => rfl) (fun _ => rfl) (by rw [← htail6]; exact ht6_le)
    constructor
    · have hloZ : ((loFn2 m : ℕ) : ℤ) ≤
          (prefLo : ℤ) + ((∑ t ∈ Finset.range (u + 1), win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℕ) : ℤ) := by exact_mod_cast hlo_ineq
      exact lo_combine_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloZ hz_prefLo hsum_lo_Z hx2u hx3s hx4u hx5s hx6u hl7_low
    · have hhiZ : (prefHi : ℤ) + ((∑ t ∈ Finset.range (u + 1), win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℕ) : ℤ) ≤
          ((hiFn2 m : ℕ) : ℤ) := by exact_mod_cast hhi_ineq
      exact hi_combine_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hhiZ hz_prefHi hsum_hi_Z hx2s hx3u hx4s hx5u hx6s hq7_high


def loopS3B21 (ctx : S3BCtx21) (salt : ℕ) :
    List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | [], [], [], [], [], [], [] => true
  | t1 :: r1, t2 :: r2, t3 :: r3, t4 :: r4, t5 :: r5, t6 :: r6, t7 :: r7 =>
    checkOneRes21 ctx salt t1 t2 t3 t4 t5 t6 t7 &&
      Bmor10797aEngine.forceN (Nat.add salt 1) fun salt' =>
      loopS3B21 ctx salt' r1 r2 r3 r4 r5 r6 r7
  | _, _, _, _, _, _, _ => false


theorem loopS3B21_get (ctx : S3BCtx21) :
    ∀ salt T1 T2 T3 T4 T5 T6 T7,
      loopS3B21 ctx salt T1 T2 T3 T4 T5 T6 T7 = true →
      T2.length = T1.length ∧ T3.length = T1.length ∧ T4.length = T1.length ∧
      T5.length = T1.length ∧ T6.length = T1.length ∧ T7.length = T1.length ∧
      ∀ i < T1.length,
        checkOneRes21 ctx (salt + i) (T1.getD i 0) (T2.getD i 0) (T3.getD i 0)
          (T4.getD i 0) (T5.getD i 0) (T6.getD i 0) (T7.getD i 0) = true
  | _, [], [], [], [], [], [], [], _ => by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => by simp at hi⟩
  | salt, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, h => by
    unfold loopS3B21 at h
    rw [Bmor10797aEngine.forceN_eq, Bool.and_eq_true] at h
    have hrec := loopS3B21_get ctx (Nat.add salt 1) _ _ _ _ _ _ _ h.2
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
  | _, [], _ :: _, _, _, _, _, _, h => by simp [loopS3B21] at h
  | _, _ :: _, [], _, _, _, _, _, h => by simp [loopS3B21] at h
  | _, _ :: _, _ :: _, [], _, _, _, _, h => by simp [loopS3B21] at h
  | _, _ :: _, _ :: _, _ :: _, [], _, _, _, h => by simp [loopS3B21] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [loopS3B21] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => by simp [loopS3B21] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], h => by simp [loopS3B21] at h


-- ============================================================
-- Multi-Zone Decreasing-Stride Reference Builder & Bank72_21 Verifier
-- ============================================================

structure ModCfg21 where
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
  zones : List (ℕ × ℕ)


def extractZoneEdges (m288 winTileLo : ℕ) (ewinTiles : List ℕ) (jBase stepS cnt : ℕ) : List ℕ :=
  let tLo := Nat.sub (Nat.div jBase 256) winTileLo
  let localDrop := Nat.sub jBase (Nat.mul 256 (Nat.add winTileLo tLo))
  extractStrideTilesAux m288 stepS cnt localDrop (dropN tLo ewinTiles)


theorem extractZoneEdges_spec {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax winTileLo nTilesWin : ℕ)
    (hb : b0 ≤ winTileLo) (hw : winTileLo + nTilesWin ≤ b0 + nMax) (h16 : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (ewinTiles : List ℕ)
    (hewin : ewinTiles = buildTileWords loWord (atIndex unit 256) winTileLo nTilesWin)
    (jBase stepS cnt : ℕ) (hcnt : 0 < cnt)
    (hjLo : winTileLo ≤ jBase / 256)
    (hjHi : (jBase + (cnt - 1) * stepS) / 256 < winTileLo + nTilesWin) :
    let out := extractZoneEdges (Nat.sub (Nat.shiftLeft 1 288) 1) winTileLo ewinTiles jBase stepS cnt
    out.length = cnt ∧
    ∀ i < cnt, out.getD i 0 = fastEdge unit (atIndex (atIndex unit 256)) (jBase + i * stepS) := by
  let tLo := jBase / 256 - winTileLo
  let tHi := (jBase + (cnt - 1) * stepS) / 256
  let tCnt := tHi - (winTileLo + tLo) + 1
  let localDrop := jBase - 256 * (winTileLo + tLo)
  have hdiv_le : jBase / 256 ≤ tHi := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hwt_eq : winTileLo + tLo = jBase / 256 := by omega
  have hcov : tLo + tCnt ≤ nTilesWin := by dsimp [tCnt]; omega
  have hmul_lo : 256 * (jBase / 256) ≤ jBase := by rw [mul_comm]; exact Nat.div_mul_le_self jBase 256
  have hmul_hi : jBase + (cnt - 1) * stepS < 256 * (tHi + 1) := by
    have := Nat.lt_div_mul_add (a := jBase + (cnt - 1) * stepS) (by decide : 0 < 256); dsimp [tHi]; omega
  have hdrop_lt : localDrop < 256 := by dsimp [localDrop]; rw [hwt_eq]; have := Nat.lt_div_mul_add (a := jBase) (by decide : 0 < 256); omega
  have hlast : localDrop + (cnt - 1) * stepS < 256 * tCnt := by
    have h2 : 256 * tCnt = 256 * (tHi + 1) - 256 * (jBase / 256) := by
      dsimp [tCnt]; rw [hwt_eq, ← Nat.sub_add_comm hdiv_le, Nat.mul_sub_left_distrib]
    dsimp [localDrop]; rw [hwt_eq]; omega
  have hewin_map : ewinTiles = (List.range nTilesWin).map fun i =>
      packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
        ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seedPowS (atIndex unit 256) (winTileLo + i)).1 := by
    rw [hewin]; unfold buildTileWords; simp only [fBeq_eq, buildTileWordsAux_spec, List.append_nil]
  have hTile_drop : ∀ k, (winTileLo + tLo) + k < winTileLo + tLo + tCnt →
      k < (ewinTiles.drop tLo).length ∧
      (ewinTiles.drop tLo).getD k 0 = packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
        ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seedPowS (atIndex unit 256) (winTileLo + tLo + k)).1 := by
    intro k hk
    have hk_lt_tCnt : k < tCnt := Nat.lt_of_add_lt_add_left hk
    have hk_win : tLo + k < nTilesWin := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt_tCnt tLo) hcov
    rw [hewin_map, List.length_drop, List.length_map, List.length_range]
    refine ⟨Nat.lt_sub_of_add_lt (by rw [Nat.add_comm]; exact hk_win), ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map,
      List.getElem?_range hk_win, Option.map_some, Option.getD_some, Nat.add_assoc]
  have hcov_aux : cnt = 0 ∨ (winTileLo + tLo) + (localDrop + (cnt - 1) * stepS) / 256 < winTileLo + tLo + tCnt :=
    Or.inr (Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr (by rw [Nat.mul_comm tCnt 256]; exact hlast)) (winTileLo + tLo))
  have hsp := extractStrideTilesAux_spec hu hm (winTileLo + tLo) (winTileLo + tLo + tCnt) stepS
    (by omega) (fun t ht1 ht2 => hp t (by omega) (by omega))
    cnt (winTileLo + tLo) localDrop (ewinTiles.drop tLo) le_rfl hdrop_lt hTile_drop hcov_aux
  unfold extractZoneEdges
  dsimp only at hsp ⊢
  rw [dropN_eq]
  refine ⟨hsp.1, fun i hi => (hsp.2 i hi).trans ?_⟩
  congr 1; dsimp [localDrop]; rw [hwt_eq]; omega


def firstZoneStride : List (ℕ × ℕ) → ℕ
  | (s, _) :: _ => s
  | [] => 0


structure RefZonesAcc where
  ok : Bool
  loW : ℕ
  hiDiffW : ℕ
  uEnd : ℕ
  mEnd : ℕ
  prevS : ℕ
  dCur : ℕ
  dLogs : List ℕ
  rCur : RegNat


def forceRefZonesAcc (acc : RefZonesAcc) (f : RefZonesAcc → Bool) : Bool :=
  match acc with
  | ⟨ok, loW, hiDiffW, uEnd, mEnd, prevS, dCur, dLogs, rCur⟩ =>
    if ok then
      @fBeq Bool loW fun loW =>
      @fBeq Bool hiDiffW fun hiDiffW =>
      f ⟨true, loW, hiDiffW, uEnd, mEnd, prevS, dCur, dLogs, rCur⟩
    else
      f ⟨false, loW, hiDiffW, uEnd, mEnd, prevS, dCur, dLogs, rCur⟩


theorem forceRefZonesAcc_eq (acc : RefZonesAcc) (f : RefZonesAcc → Bool) : forceRefZonesAcc acc f = f acc := by
  cases acc with
  | mk ok loW hiDiffW uEnd mEnd prevS dCur dLogs rCur =>
    cases ok <;> simp only [forceRefZonesAcc, fBeq_eq, ↓reduceIte, Bool.false_eq_true]


def buildRefZonesAux (fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
    W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 : ℕ)
    (ewinTiles dLogList : List ℕ) : List (ℕ × ℕ) → RefZonesAcc → RefZonesAcc
  | [], acc => acc
  | (s, n) :: rest, acc =>
    if !acc.ok then acc else
    let stepS := Nat.mul 3 s
    let u0 := Nat.add acc.uEnd stepS
    let mStart := Nat.add acc.mEnd s
    let jBase := Nat.add winBase acc.uEnd
    let es := extractZoneEdges m288 winTileLo ewinTiles jBase stepS (Nat.add n 2)
    let st := buildRefTreeStrideFast u0 s M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
      fuel 0 n es acc.dCur acc.dLogs acc.rCur
    if !st.ok then
      ⟨false, acc.loW, acc.hiDiffW, acc.uEnd, acc.mEnd, s, st.dCur, st.dLogs, st.rCur⟩
    else
      @fBeq RefZonesAcc (Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart))) fun loW' =>
      @fBeq RefZonesAcc (Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart))) fun hiDiffW' =>
      buildRefZonesAux fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
        W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList rest
        ⟨true, loW', hiDiffW', Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
          s, st.dCur, st.dLogs, st.rCur⟩


def buildRefZonesFast (fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
    W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 : ℕ)
    (ewinTiles dLogList : List ℕ) (zones : List (ℕ × ℕ)) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat) : RefZonesAcc :=
  match zones with
  | [] => ⟨false, 0, 0, 0, 0, 0, dCur, dLogs, rCur⟩
  | (s0, n0) :: rest =>
    let stepS0 := Nat.mul 3 s0
    let es0 := extractZoneEdges m288 winTileLo ewinTiles (Nat.sub jMin stepS0) stepS0 (Nat.add n0 3)
    let st0 := buildRefTreeStrideFast 8 s0 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
      fuel 0 (Nat.add n0 1) es0 dCur dLogs rCur
    if !st0.ok then
      ⟨false, 0, 0, 0, 0, s0, st0.dCur, st0.dLogs, st0.rCur⟩
    else
      @fBeq RefZonesAcc (Nat.shiftLeft st0.loW 162) fun loW0 =>
      @fBeq RefZonesAcc (Nat.shiftLeft st0.hiDiffW 162) fun hiDiffW0 =>
      buildRefZonesAux fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
        W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList rest
        ⟨true, loW0, hiDiffW0, Nat.add 8 (Nat.mul n0 stepS0), Nat.add 2 (Nat.mul n0 s0),
          s0, st0.dCur, st0.dLogs, st0.rCur⟩


theorem word_shift_stride_embed (mStart stride3 nNodes mBlk : ℕ)
    (hS : 0 < stride3) (hn : 0 < nNodes) (hfit : mStart + (nNodes - 1) * stride3 < mBlk)
    (f : ℕ → ℕ) (hf : ∀ t < nNodes, f t < 2 ^ 81) :
    Nat.shiftLeft (word (2 ^ (81 * stride3)) nNodes f) (Nat.mul 81 mStart) =
      word (2 ^ 81) mBlk (fun m => if mStart ≤ m ∧ (m - mStart) % stride3 = 0 ∧ (m - mStart) / stride3 < nNodes
        then f ((m - mStart) / stride3) else 0) := by
  let g : ℕ → ℕ := fun m => if mStart ≤ m ∧ (m - mStart) % stride3 = 0 ∧ (m - mStart) / stride3 < nNodes
    then f ((m - mStart) / stride3) else 0
  rw [nat_shl_eq, nat_mul_eq, Nat.shiftLeft_eq]
  simp only [word]
  rw [Finset.sum_mul]
  let S := (Finset.range mBlk).filter (fun m => mStart ≤ m ∧ (m - mStart) % stride3 = 0 ∧ (m - mStart) / stride3 < nNodes)
  have hrhs : (∑ m ∈ Finset.range mBlk, g m * (2 ^ 81) ^ m) = ∑ m ∈ S, f ((m - mStart) / stride3) * (2 ^ 81) ^ m := by
    have hs1 : (∑ m ∈ Finset.range mBlk, g m * (2 ^ 81) ^ m) =
        ∑ m ∈ Finset.range mBlk, if mStart ≤ m ∧ (m - mStart) % stride3 = 0 ∧ (m - mStart) / stride3 < nNodes
          then f ((m - mStart) / stride3) * (2 ^ 81) ^ m else 0 := by
      apply Finset.sum_congr rfl; intro m _
      dsimp [g]; split_ifs with h <;> simp [h]
    rw [hs1, ← Finset.sum_filter]
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun m _ => (m - mStart) / stride3) ?_ ?_ ?_ ?_
  · intro m hm
    have hm' := Finset.mem_filter.mp hm
    exact Finset.mem_range.mpr hm'.2.2.2
  · intro m1 hm1 m2 hm2 heq
    have h1 := (Finset.mem_filter.mp hm1).2
    have h2 := (Finset.mem_filter.mp hm2).2
    have hd1 := Nat.div_add_mod (m1 - mStart) stride3
    have hd2 := Nat.div_add_mod (m2 - mStart) stride3
    rw [h1.2.1, add_zero] at hd1
    rw [h2.2.1, add_zero] at hd2
    have hm_sub : stride3 * ((m1 - mStart) / stride3) = stride3 * ((m2 - mStart) / stride3) :=
      congrArg (stride3 * ·) heq
    have hm12 : m1 - mStart = m2 - mStart := hd1.symm.trans (hm_sub.trans hd2)
    have ha1 := h1.1; have ha2 := h2.1
    omega
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    refine ⟨mStart + t * stride3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega, ?_, ?_⟩, ?_⟩
    · have : t * stride3 ≤ (nNodes - 1) * stride3 := Nat.mul_le_mul_right _ (by omega)
      omega
    · simp [Nat.add_sub_cancel_left]
    · simp [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hS, ht']
    · simp [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hS]
  · intro m hm
    have hm' := (Finset.mem_filter.mp hm).2
    have hd := Nat.div_add_mod (m - mStart) stride3
    rw [hm'.2.1, add_zero, mul_comm] at hd
    have ha1 := hm'.1
    have heq_m : m = mStart + ((m - mStart) / stride3) * stride3 := by omega
    rw [mul_assoc]
    refine congrArg (f ((m - mStart) / stride3) * ·) ?_
    conv_lhs => rw [heq_m]
    rw [← pow_mul, ← pow_mul,
      show 81 * (mStart + (m - mStart) / stride3 * stride3) = 81 * stride3 * ((m - mStart) / stride3) + 81 * mStart by ring,
      pow_add]


theorem checkZonesTail_j_mono : ∀ (zs : List (ℕ × ℕ)) (jCur prevS jMax : ℕ),
    checkZonesTail jCur prevS jMax zs = true → jCur ≤ jMax
  | [], _, _, _, h => by simp only [checkZonesTail, Nat.beq_eq] at h; omega
  | (s, n) :: rest, jCur, prevS, jMax, h => by
    unfold checkZonesTail at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_add_eq, nat_mul_eq] at h
    have hrec := checkZonesTail_j_mono rest _ s jMax h.2
    omega


private theorem buildRefZonesAux_false {fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
    W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 : ℕ}
    {ewinTiles dLogList : List ℕ} :
    ∀ zs (acc : RefZonesAcc), acc.ok = false →
      (buildRefZonesAux fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
        W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList zs acc).ok = false
  | [], acc, h => h
  | (_, _) :: _, acc, h => by simp [buildRefZonesAux, h]


def ZoneNodeOk (M0v bLog wd D q resv W winBase jMin jMax hiBound : ℕ)
    (edge : ℕ → ℕ) (loFn hiDiffFn : ℕ → ℕ) (j m s : ℕ) : Prop :=
  j = winBase + (3 * m + 2) ∧
  100000 ≤ edge j ∧ edge j ≤ 1200000000000 ∧
  100000 ≤ edge (j + 3 * s) ∧ edge (j - 3 * s) ≤ edge j ∧ edge j ≤ edge (j + 3 * s) ∧
  (j = jMin → edge j ≤ 10000000000) ∧ (j = jMax → hiBound ≤ edge j) ∧
  ∃ rNode : Reg, Reg.Correct M0v W (edge j / B0) rNode ∧
    nodeCheckRStride (3 * s) M0v B0 bLog wd D q resv (edge (j - 3 * s)) (edge j) (edge (j + 3 * s)) j rNode
      ((loFn m : ℤ) - ((B_ref + B_winLo winBase (3 * m + 2) : ℕ) : ℤ) + (bias : ℤ)).toNat
      (((2 ^ 73 - hiDiffFn m : ℕ) : ℤ) - ((B_ref + B_winHi winBase (3 * m + 2) : ℕ) : ℤ) + (bias : ℤ)).toNat = true


private theorem aux_branch_ok (rest : List (ℕ × ℕ)) (stepS mStart s n : ℕ)
    (acc : RefZonesAcc) (st : RefTreeStateStride)
    (F : List (ℕ × ℕ) → RefZonesAcc → RefZonesAcc)
    (hacc : acc.ok = true)
    (hres : (if !acc.ok then acc else if !st.ok then ⟨false, acc.loW, acc.hiDiffW, acc.uEnd, acc.mEnd, s, st.dCur, st.dLogs, st.rCur⟩ else
      @fBeq RefZonesAcc (Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart))) fun loW' =>
      @fBeq RefZonesAcc (Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart))) fun hiDiffW' =>
      F rest ⟨true, loW', hiDiffW', Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
        s, st.dCur, st.dLogs, st.rCur⟩).ok = true) :
    st.ok = true ∧
    (if !acc.ok then acc else if !st.ok then ⟨false, acc.loW, acc.hiDiffW, acc.uEnd, acc.mEnd, s, st.dCur, st.dLogs, st.rCur⟩ else
      @fBeq RefZonesAcc (Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart))) fun loW' =>
      @fBeq RefZonesAcc (Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart))) fun hiDiffW' =>
      F rest ⟨true, loW', hiDiffW', Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
        s, st.dCur, st.dLogs, st.rCur⟩) =
    F rest ⟨true, Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart)),
      Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart)),
      Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
      s, st.dCur, st.dLogs, st.rCur⟩ := by
  simp only [hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
  cases hst : st.ok with
  | false => rw [hst] at hres; cases hres
  | true =>
    refine ⟨rfl, ?_⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fBeq_eq]


private theorem buildRefZonesAux_step
    (fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 : ℕ)
    (ewinTiles dLogList : List ℕ) (s n : ℕ) (rest : List (ℕ × ℕ)) (acc : RefZonesAcc)
    (hacc : acc.ok = true)
    (hres : (buildRefZonesAux fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList ((s, n) :: rest) acc).ok = true) :
    let stepS := Nat.mul 3 s
    let u0 := Nat.add acc.uEnd stepS
    let mStart := Nat.add acc.mEnd s
    let jBase := Nat.add winBase acc.uEnd
    let es := extractZoneEdges m288 winTileLo ewinTiles jBase stepS (Nat.add n 2)
    let st := buildRefTreeStrideFast u0 s M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
      fuel 0 n es acc.dCur acc.dLogs acc.rCur
    st.ok = true ∧
    buildRefZonesAux fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList ((s, n) :: rest) acc =
    buildRefZonesAux fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList rest
      ⟨true, Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart)),
        Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart)),
        Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
        s, st.dCur, st.dLogs, st.rCur⟩ := by
  rw [buildRefZonesAux.eq_2] at hres
  have hstep := aux_branch_ok rest (Nat.mul 3 s) (Nat.add acc.mEnd s) s n acc _
    (buildRefZonesAux fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 ewinTiles dLogList)
    hacc hres
  refine ⟨hstep.1, ?_⟩
  conv_lhs => rw [buildRefZonesAux.eq_2]
  exact hstep.2


set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem buildRefZonesAux_sound
    {fuel M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC
      W resv winBase mBlk jMin jMax hiBound dMaxBatch b0 nMax winTileLo nTilesWin s0 : ℕ}
    (hfuel : 2 ^ 19 ≤ 2 ^ fuel)
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hc3 : c420fWd = Nat.mul 420 fWd) (hdDenPhiM : dDenPhiM = dDen.mul (phiQ.mul M0v))
    (hresvPhi : resvPhi = resv.mul phiQ) (hc840 : c840phi = Nat.mul 840 phiQ)
    (hwbBA : wbBA = winBase.mul B_A) (hwbBABC : wbBABC = wbBA.add B_C)
    (hdMax_lt : dMaxBatch < 9409) (hwb_lt : winBase < 2 ^ 22)
    (hM_wb : M0v ≤ winBase) (hjMin : jMin = winBase + 8)
    (hs0_pos : 0 < s0) (hs0_jMin : 3 * s0 ≤ jMin)
    (hwinLen_ub : 3 * mBlk + 3 * s0 < 2 ^ 19)
    (hjMax_ub : jMax + 1 ≤ winBase + 3 * mBlk)
    {unit : ℕ × ℕ} (hu : Covers M0v 1 unit) {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (hb : b0 ≤ winTileLo) (hw : winTileLo + nTilesWin ≤ b0 + nMax) (h16 : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (ewinTiles dLogList : List ℕ)
    (hewin : ewinTiles = buildTileWords loWord (atIndex unit 256) winTileLo nTilesWin)
    (htLo_le : winTileLo ≤ (jMin - 3 * s0) / 256)
    (htHi_lt : (jMax + 3 * s0) / 256 < winTileLo + nTilesWin)
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d) :
    ∀ (zs : List (ℕ × ℕ)) (acc : RefZonesAcc) (loFnIn hiDiffFnIn : ℕ → ℕ)
      (nodesIn : List (ℕ × ℕ × ℕ)),
      acc.ok = true →
      acc.loW = word (2 ^ 81) mBlk loFnIn →
      acc.hiDiffW = word (2 ^ 81) mBlk hiDiffFnIn →
      (∀ m, acc.mEnd < m → loFnIn m = 0 ∧ hiDiffFnIn m = 0) →
      (∀ m < mBlk, loFnIn m < 2 ^ 72 ∧ hiDiffFnIn m ≤ 2 ^ 73) →
      acc.uEnd = 3 * acc.mEnd + 2 →
      acc.mEnd < mBlk →
      jMin ≤ winBase + acc.uEnd →
      0 < acc.prevS → acc.prevS ≤ s0 →
      acc.dLogs = dLogList.drop (acc.dCur + 1) →
      RegNat.Inv c420FphiB (bLog - M0v) acc.rCur →
      Reg.Correct M0v W acc.dCur acc.rCur.toReg →
      acc.dCur ≤ dMaxBatch →
      checkZonesTail (winBase + acc.uEnd) acc.prevS jMax zs = true →
      nodesIn ≠ [] →
      (nodesIn.getLast!).1 = winBase + acc.uEnd →
      (nodesIn.getLast!).2.2 = acc.prevS →
      (∀ t, t + 1 < nodesIn.length →
        let nA := nodesIn.getD t (0, 0, 0)
        let nB := nodesIn.getD (t + 1) (0, 0, 0)
        nB.1 = nA.1 + 3 * nB.2.2 ∧ 0 < nB.2.2 ∧ nB.2.2 ≤ nA.2.2) →
      (∀ nd ∈ nodesIn, nd.2.1 ≤ acc.mEnd ∧ nd.2.1 < mBlk ∧
        ZoneNodeOk M0v bLog wd D q resv W winBase jMin jMax hiBound
          (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loFnIn hiDiffFnIn nd.1 nd.2.1 nd.2.2) →
      (buildRefZonesAux fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
        ewinTiles dLogList zs acc).ok = true →
      ∃ loFnOut hiDiffFnOut : ℕ → ℕ, ∃ nodesOut : List (ℕ × ℕ × ℕ),
        have res := buildRefZonesAux fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
          dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
          ewinTiles dLogList zs acc
        res.loW = word (2 ^ 81) mBlk loFnOut ∧
        res.hiDiffW = word (2 ^ 81) mBlk hiDiffFnOut ∧
        (∀ m < mBlk, loFnOut m < 2 ^ 72 ∧ hiDiffFnOut m ≤ 2 ^ 73) ∧
        (∀ m < mBlk, m ≤ acc.mEnd → loFnOut m = loFnIn m ∧ hiDiffFnOut m = hiDiffFnIn m) ∧
        nodesIn.head! = nodesOut.head! ∧
        (nodesOut.getLast!).1 = jMax ∧
        nodesOut.length = nodesIn.length + (zs.map Prod.snd).sum ∧
        (∀ t, t + 1 < nodesOut.length →
          let nA := nodesOut.getD t (0, 0, 0)
          let nB := nodesOut.getD (t + 1) (0, 0, 0)
          nB.1 = nA.1 + 3 * nB.2.2 ∧ 0 < nB.2.2 ∧ nB.2.2 ≤ nA.2.2) ∧
        (∀ nd ∈ nodesOut, nd.2.1 < mBlk ∧
          ZoneNodeOk M0v bLog wd D q resv W winBase jMin jMax hiBound
            (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loFnOut hiDiffFnOut nd.1 nd.2.1 nd.2.2)
  | [], acc, loFnIn, hiDiffFnIn, nodesIn, _, hloW, hhiW, _, hbdIn, _, _, _, _, _, _, _, _, _,
      hchk, hne, hlast1, _, hadj, hnodesIn, _ => by
    simp only [checkZonesTail, Nat.beq_eq] at hchk
    refine ⟨loFnIn, hiDiffFnIn, nodesIn, hloW, hhiW, hbdIn, fun _ _ _ => ⟨rfl, rfl⟩, rfl,
      by rw [hlast1, hchk], by simp, hadj, fun nd hnd => ⟨(hnodesIn nd hnd).2.1, (hnodesIn nd hnd).2.2⟩⟩
  | (s, n) :: rest, acc, loFnIn, hiDiffFnIn, nodesIn, hacc_ok, hloW, hhiW, hzeroIn, hbdIn,
      huEnd, hmEnd, hjMin_le, hprevS_pos, hprevS_le, hdLogs, hinv, hcor, hdCur,
      hchk, hne, hlast1, hlastS, hadj, hnodesIn, hres_ok => by
    have hchk' := hchk
    unfold checkZonesTail at hchk'
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_add_eq, nat_mul_eq] at hchk'
    rcases hchk' with ⟨⟨⟨hs_pos, hn_pos⟩, hs_le⟩, hchk_rest⟩
    have hjEnd'_le : winBase + acc.uEnd + n * (3 * s) ≤ jMax :=
      checkZonesTail_j_mono rest _ s jMax hchk_rest
    let stepS := Nat.mul 3 s
    let u0 := Nat.add acc.uEnd stepS
    let mStart := Nat.add acc.mEnd s
    let jBase := Nat.add winBase acc.uEnd
    let es := extractZoneEdges (Nat.sub (Nat.shiftLeft 1 288) 1) winTileLo ewinTiles jBase stepS (Nat.add n 2)
    let st := buildRefTreeStrideFast u0 s M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73)
      fuel 0 n es acc.dCur acc.dLogs acc.rCur
    obtain ⟨hst_ok, heq_aux⟩ := buildRefZonesAux_step fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
      ewinTiles dLogList s n rest acc hacc_ok hres_ok
    have hjLo_es : winTileLo ≤ jBase / 256 := by
      have : jMin - 3 * s0 ≤ jBase := by dsimp [jBase]; omega
      exact le_trans htLo_le (Nat.div_le_div_right this)
    have hjHi_es : (jBase + (n + 2 - 1) * stepS) / 256 < winTileLo + nTilesWin := by
      have : jBase + (n + 2 - 1) * stepS ≤ jMax + 3 * s0 := by
        dsimp [jBase, stepS]; rw [add_mul, one_mul]; omega
      exact lt_of_le_of_lt (Nat.div_le_div_right this) htHi_lt
    have hes_sp := extractZoneEdges_spec hu hm b0 nMax winTileLo nTilesWin hb hw h16 hp
      ewinTiles hewin jBase stepS (n + 2) (by omega) hjLo_es hjHi_es
    dsimp only at hes_sp
    have hes_get' : ∀ i < n + 2, es.getD i 0 =
        fastEdge unit (atIndex (atIndex unit 256)) (winBase + u0 - 3 * s + i * (3 * s)) := fun i hi => by
      have heq : winBase + u0 - 3 * s + i * (3 * s) = jBase + i * stepS := by dsimp [jBase, u0, stepS]; omega
      rw [heq]; exact hes_sp.2 i hi
    have hu0_7 : 7 ≤ u0 := by dsimp [u0, stepS]; omega
    have hu0_ub : u0 + n * (3 * s) < 2 ^ 19 := by
      dsimp [u0, stepS]; omega
    have hs_jMin : 3 * s ≤ winBase + u0 := by dsimp [u0, stepS]; omega
    have hjMax_zone : winBase + u0 + (n - 1) * (3 * s) ≤ jMax := by
      dsimp [u0, stepS]
      have : (n - 1) * (3 * s) + 3 * s = n * (3 * s) := by
        calc (n - 1) * (3 * s) + 3 * s = ((n - 1) + 1) * (3 * s) := by ring
          _ = n * (3 * s) := by rw [Nat.sub_add_cancel hn_pos]
      omega
    have hn_fuel : 0 + n ≤ 2 ^ fuel := by
      have : n * (3 * s) ≤ winBase + acc.uEnd + n * (3 * s) - winBase := by omega
      have : n ≤ 3 * mBlk := by nlinarith
      have : 3 * mBlk < 2 ^ 19 := by omega
      omega
    have htree := buildRefTreeStrideFast_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hc3
      hdDenPhiM hresvPhi hc840 hwbBA hwbBABC hdMax_lt hwb_lt hu0_7 hu0_ub hM_wb hs_pos hs_jMin
      (by dsimp [u0]; omega) hjMax_zone unit hu (atIndex (atIndex unit 256)) es dLogList hes_sp.1 hes_get'
      hdLen hdGet fuel 0 n es acc.dCur acc.dLogs acc.rCur (by simpa using hn_fuel) ((Nat.zero_add n).symm ▸ le_refl n) (by simp) hdLogs hinv hcor hdCur hst_ok
    rcases htree with ⟨loFnZ, hiDiffFnZ, hbdZ, hst_lo, hst_hi, _, hdLogs', hinv', hcor', hdCur', hnodesZ⟩
    have hmStart_fit : mStart + (n - 1) * s < mBlk := by
      have heq_u : 3 * (mStart + (n - 1) * s) + 2 = u0 + (n - 1) * (3 * s) := by
        dsimp [mStart, u0, stepS]; rw [huEnd]; ring
      omega
    have hmEnd'_eq : acc.mEnd + n * s = mStart + (n - 1) * s := by
      dsimp [mStart]
      have : s + (n - 1) * s = (1 + (n - 1)) * s := by ring
      rw [add_assoc, this, show 1 + (n - 1) = n by omega]
    have hmEnd'_lt : acc.mEnd + n * s < mBlk := by rw [hmEnd'_eq]; exact hmStart_fit
    let embLo : ℕ → ℕ := fun m =>
      if mStart ≤ m ∧ (m - mStart) % s = 0 ∧ (m - mStart) / s < n then loFnZ ((m - mStart) / s) else 0
    let embHi : ℕ → ℕ := fun m =>
      if mStart ≤ m ∧ (m - mStart) % s = 0 ∧ (m - mStart) / s < n then hiDiffFnZ ((m - mStart) / s) else 0
    have hlo_emb : Nat.shiftLeft st.loW (Nat.mul 81 mStart) = word (2 ^ 81) mBlk embLo := by
      rw [hst_lo]
      exact word_shift_stride_embed mStart s n mBlk hs_pos hn_pos hmStart_fit loFnZ
        (fun t ht => (hbdZ t ht).2.2.2.1)
    have hhi_emb : Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart) = word (2 ^ 81) mBlk embHi := by
      rw [hst_hi]
      exact word_shift_stride_embed mStart s n mBlk hs_pos hn_pos hmStart_fit hiDiffFnZ
        (fun t ht => (hbdZ t ht).2.2.2.2)
    let loFnNext : ℕ → ℕ := fun m => if m ≤ acc.mEnd then loFnIn m else embLo m
    let hiFnNext : ℕ → ℕ := fun m => if m ≤ acc.mEnd then hiDiffFnIn m else embHi m
    have hlo_next_w : Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart)) = word (2 ^ 81) mBlk loFnNext := by
      rw [nat_add_eq, hloW, hlo_emb, word_add]
      apply word_congr; intro m _
      dsimp [loFnNext]; by_cases hmle : m ≤ acc.mEnd
      · rw [if_pos hmle]; dsimp [embLo]; have : ¬ mStart ≤ m := by dsimp [mStart]; omega
        simp [this]
      · rw [if_neg hmle, (hzeroIn m (by omega)).1, zero_add]
    have hhi_next_w : Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart)) = word (2 ^ 81) mBlk hiFnNext := by
      rw [nat_add_eq, hhiW, hhi_emb, word_add]
      apply word_congr; intro m _
      dsimp [hiFnNext]; by_cases hmle : m ≤ acc.mEnd
      · rw [if_pos hmle]; dsimp [embHi]; have : ¬ mStart ≤ m := by dsimp [mStart]; omega
        simp [this]
      · rw [if_neg hmle, (hzeroIn m (by omega)).2, zero_add]
    have hzero_next : ∀ m, acc.mEnd + n * s < m → loFnNext m = 0 ∧ hiFnNext m = 0 := fun m hm_gt => by
      have h1 : ¬ m ≤ acc.mEnd := by omega
      have h2 : ¬ (mStart ≤ m ∧ (m - mStart) % s = 0 ∧ (m - mStart) / s < n) := by
        intro ⟨hge, hmod, hdiv⟩
        have hmul : (m - mStart) / s * s ≤ (n - 1) * s := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hdiv)
        have hdiv_eq : m - mStart = (m - mStart) / s * s := by
          have := Nat.div_add_mod (m - mStart) s
          rw [hmod, add_zero, mul_comm] at this
          exact this.symm
        have hns : (n - 1) * s + s = n * s := by
          calc (n - 1) * s + s = ((n - 1) + 1) * s := by ring
            _ = n * s := by rw [Nat.sub_add_cancel hn_pos]
        have hmStart_eq : mStart = acc.mEnd + s := rfl
        omega
      simp [loFnNext, hiFnNext, embLo, embHi, h1, h2]
    have hbd_next : ∀ m < mBlk, loFnNext m < 2 ^ 72 ∧ hiFnNext m ≤ 2 ^ 73 := fun m hm_lt => by
      dsimp [loFnNext, hiFnNext]; by_cases hmle : m ≤ acc.mEnd
      · rw [if_pos hmle, if_pos hmle]; exact hbdIn m hm_lt
      · rw [if_neg hmle, if_neg hmle]; dsimp [embLo, embHi]; split_ifs with hcond
        · exact ⟨(hbdZ _ hcond.2.2).1, Nat.le.intro (hbdZ _ hcond.2.2).2.2.1⟩
        · exact ⟨by positivity, by positivity⟩
    let newNodes : List (ℕ × ℕ × ℕ) := (List.range n).map fun t => (winBase + u0 + t * stepS, mStart + t * s, s)
    let nodesNext := nodesIn ++ newNodes
    have hnew_ne : newNodes ≠ [] := by dsimp [newNodes]; simp [Nat.ne_of_gt hn_pos]
    have hne_next : nodesNext ≠ [] := List.append_ne_nil_of_right_ne_nil nodesIn hnew_ne
    have hlast_new : newNodes.getLast? = some (winBase + u0 + (n - 1) * stepS, mStart + (n - 1) * s, s) := by
      dsimp [newNodes]
      have hsuc : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
      rw [hsuc, List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    have hlast_next : (nodesNext.getLast!).1 = winBase + (acc.uEnd + n * stepS) ∧ (nodesNext.getLast!).2.2 = s := by
      rw [List.getLast!_eq_getLast?_getD, List.getLast?_append_of_ne_nil _ hnew_ne, hlast_new, Option.getD_some]
      have hu0_eq : u0 + (n - 1) * stepS = acc.uEnd + n * stepS := by
        dsimp [u0]
        calc acc.uEnd + stepS + (n - 1) * stepS = acc.uEnd + (1 + (n - 1)) * stepS := by ring
          _ = acc.uEnd + n * stepS := by rw [show 1 + (n - 1) = n by omega]
      exact ⟨by dsimp only; omega, rfl⟩
    have hadj_next : ∀ t, t + 1 < nodesNext.length →
        let nA := nodesNext.getD t (0, 0, 0)
        let nB := nodesNext.getD (t + 1) (0, 0, 0)
        nB.1 = nA.1 + 3 * nB.2.2 ∧ 0 < nB.2.2 ∧ nB.2.2 ≤ nA.2.2 := by
      intro t ht
      have hlen_in : 1 ≤ nodesIn.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne |>.ne')
      by_cases ht1 : t + 1 < nodesIn.length
      · have heq1 : nodesNext.getD t (0, 0, 0) = nodesIn.getD t (0, 0, 0) := by
          simp [nodesNext, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : t < nodesIn.length)]
        have heq2 : nodesNext.getD (t + 1) (0, 0, 0) = nodesIn.getD (t + 1) (0, 0, 0) := by
          simp [nodesNext, List.getD_eq_getElem?_getD, List.getElem?_append_left ht1]
        dsimp only; rw [heq1, heq2]; exact hadj t ht1
      · by_cases hbd : t + 1 = nodesIn.length
        · have heq1 : nodesNext.getD t (0, 0, 0) = nodesIn.getLast! := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : t < nodesIn.length),
              List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, show nodesIn.length - 1 = t by omega]
            rfl
          have heq2 : nodesNext.getD (t + 1) (0, 0, 0) = newNodes.getD 0 (0, 0, 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hbd, Nat.sub_self, List.getD_eq_getElem?_getD]
          have hn0 : newNodes.getD 0 (0, 0, 0) = (winBase + u0, mStart, s) := by
            simp [newNodes, List.getD_eq_getElem?_getD, hn_pos]
          dsimp only; rw [heq1, heq2, hn0, hlast1, hlastS]
          refine ⟨by dsimp [u0, stepS]; omega, hs_pos, hs_le⟩
        · have hk : t - nodesIn.length + 1 < newNodes.length := by
            rw [List.length_append] at ht; omega
          have heq1 : nodesNext.getD t (0, 0, 0) = newNodes.getD (t - nodesIn.length) (0, 0, 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD]
          have heq2 : nodesNext.getD (t + 1) (0, 0, 0) = newNodes.getD (t - nodesIn.length + 1) (0, 0, 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show t + 1 - nodesIn.length = t - nodesIn.length + 1 by omega, List.getD_eq_getElem?_getD]
          let k := t - nodesIn.length
          have hk1 : k + 1 < n := by simp [newNodes] at hk; exact hk
          have hgetA : newNodes.getD k (0, 0, 0) = (winBase + u0 + k * stepS, mStart + k * s, s) := by
            simp [newNodes, List.getD_eq_getElem?_getD, show k < n by omega]
          have hgetB : newNodes.getD (k + 1) (0, 0, 0) = (winBase + u0 + (k + 1) * stepS, mStart + (k + 1) * s, s) := by
            simp [newNodes, List.getD_eq_getElem?_getD, hk1]
          dsimp only; rw [heq1, heq2]; rw [hgetA, hgetB]
          exact ⟨by dsimp [stepS]; ring, hs_pos, le_rfl⟩
    have hnodes_next : ∀ nd ∈ nodesNext, nd.2.1 ≤ acc.mEnd + n * s ∧ nd.2.1 < mBlk ∧
        ZoneNodeOk M0v bLog wd D q resv W winBase jMin jMax hiBound
          (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loFnNext hiFnNext nd.1 nd.2.1 nd.2.2 := by
      intro nd hnd
      rcases List.mem_append.mp hnd with h1 | h2
      · obtain ⟨hm_le, hm_lt, hzn⟩ := hnodesIn nd h1
        have hlo_e : loFnNext nd.2.1 = loFnIn nd.2.1 := by dsimp [loFnNext]; rw [if_pos hm_le]
        have hhi_e : hiFnNext nd.2.1 = hiDiffFnIn nd.2.1 := by dsimp [hiFnNext]; rw [if_pos hm_le]
        refine ⟨by omega, hm_lt, ?_⟩
        unfold ZoneNodeOk at hzn ⊢
        rw [hlo_e, hhi_e]; exact hzn
      · dsimp [newNodes] at h2
        rcases List.mem_map.mp h2 with ⟨t, ht_mem, rfl⟩
        have ht_lt : t < n := List.mem_range.mp ht_mem
        have hm_val : mStart + t * s ≤ acc.mEnd + n * s := by
          have : t * s ≤ (n - 1) * s := Nat.mul_le_mul_right _ (by omega)
          omega
        have hm_gt : acc.mEnd < mStart + t * s := by dsimp [mStart]; omega
        have hlo_e : loFnNext (mStart + t * s) = loFnZ t := by
          dsimp [loFnNext, embLo]
          rw [if_neg (by omega), if_pos ⟨by omega, by simp [Nat.add_sub_cancel_left], by simp [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs_pos, ht_lt]⟩]
          simp [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs_pos]
        have hhi_e : hiFnNext (mStart + t * s) = hiDiffFnZ t := by
          dsimp [hiFnNext, embHi]
          rw [if_neg (by omega), if_pos ⟨by omega, by simp [Nat.add_sub_cancel_left], by simp [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs_pos, ht_lt]⟩]
          simp [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs_pos]
        have hndZ := hnodesZ t ht_lt
        dsimp only at hndZ
        rw [Nat.zero_add] at hndZ
        have hj_eq : winBase + u0 + t * stepS = winBase + (3 * (mStart + t * s) + 2) := by
          dsimp [u0, mStart, stepS]; rw [huEnd]; ring
        have hj_eq0 : winBase + u0 + t * stepS = winBase + u0 + t * (3 * s) := rfl
        have hu_eq : u0 + t * (3 * s) = 3 * (mStart + t * s) + 2 := by
          dsimp [u0, mStart, stepS]; rw [huEnd]; ring
        have hm_fit : mStart + t * s < mBlk := hm_val.trans_lt hmEnd'_lt
        refine ⟨hm_val, hm_fit, ?_⟩
        unfold ZoneNodeOk
        refine ⟨hj_eq, ?_⟩
        rw [hj_eq0, hlo_e, hhi_e, ← hu_eq]
        exact hndZ
    have hrec_ok : (buildRefZonesAux fuel M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1)
        ewinTiles dLogList rest
        ⟨true, Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart)),
          Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart)),
          Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
          s, st.dCur, st.dLogs, st.rCur⟩).ok = true := by
      rw [← heq_aux]; exact hres_ok
    have hjMin_next : jMin ≤ winBase + Nat.add acc.uEnd (Nat.mul n stepS) :=
      hjMin_le.trans (Nat.add_le_add_left (Nat.le_add_right _ _) winBase)
    have hchk_next : checkZonesTail (winBase + Nat.add acc.uEnd (Nat.mul n stepS)) s jMax rest = true := by
      rw [nat_add_eq, nat_mul_eq]; dsimp [stepS]; rw [← add_assoc]
      exact hchk_rest
    have hrec := buildRefZonesAux_sound hfuel hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hc3
      hdDenPhiM hresvPhi hc840 hwbBA hwbBABC hdMax_lt hwb_lt hM_wb hjMin hs0_pos hs0_jMin
      hwinLen_ub hjMax_ub hu hm hb hw h16 hp ewinTiles dLogList hewin htLo_le htHi_lt hdLen hdGet
      rest ⟨true, Nat.add acc.loW (Nat.shiftLeft st.loW (Nat.mul 81 mStart)),
        Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW (Nat.mul 81 mStart)),
        Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
        s, st.dCur, st.dLogs, st.rCur⟩
      loFnNext hiFnNext nodesNext
      rfl hlo_next_w hhi_next_w hzero_next hbd_next
      (by dsimp only; rw [huEnd]; dsimp [stepS]; ring) hmEnd'_lt hjMin_next hs_pos (le_trans hs_le hprevS_le)
      hdLogs' hinv' hcor' hdCur' hchk_next hne_next hlast_next.1 hlast_next.2 hadj_next hnodes_next hrec_ok
    rcases hrec with ⟨loFnOut, hiFnOut, nodesOut, hloOut, hhiOut, hbdOut, hpresOut, hheadOut, hlastOut, hlenOut, hadjOut, hnodesOut⟩
    rw [← heq_aux] at hloOut hhiOut
    have hhead_same : nodesIn.head! = nodesOut.head! := by
      rw [← hheadOut]
      cases nodesIn with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    refine ⟨loFnOut, hiFnOut, nodesOut, hloOut, hhiOut, hbdOut, fun m hm_lt hm_le => ?_,
      hhead_same, hlastOut, ?_, hadjOut, hnodesOut⟩
    · have hp1 := hpresOut m hm_lt (by dsimp only; rw [nat_add_eq, nat_mul_eq]; omega)
      dsimp [loFnNext, hiFnNext] at hp1
      simpa [if_pos hm_le] using hp1
    · rw [hlenOut, List.length_append]
      simp [newNodes, List.map_cons, List.sum_cons]; ring


theorem fast_branch_ok (rest : List (ℕ × ℕ)) (stepS0 s0 n0 : ℕ)
    (st0 : RefTreeStateStride)
    (F : List (ℕ × ℕ) → RefZonesAcc → RefZonesAcc)
    (hres : (if !st0.ok then ⟨false, 0, 0, 0, 0, s0, st0.dCur, st0.dLogs, st0.rCur⟩ else
      @fBeq RefZonesAcc (Nat.shiftLeft st0.loW 162) fun loW0 =>
      @fBeq RefZonesAcc (Nat.shiftLeft st0.hiDiffW 162) fun hiDiffW0 =>
      F rest ⟨true, loW0, hiDiffW0, Nat.add 8 (Nat.mul n0 stepS0), Nat.add 2 (Nat.mul n0 s0),
        s0, st0.dCur, st0.dLogs, st0.rCur⟩).ok = true) :
    st0.ok = true ∧
    (if !st0.ok then ⟨false, 0, 0, 0, 0, s0, st0.dCur, st0.dLogs, st0.rCur⟩ else
      @fBeq RefZonesAcc (Nat.shiftLeft st0.loW 162) fun loW0 =>
      @fBeq RefZonesAcc (Nat.shiftLeft st0.hiDiffW 162) fun hiDiffW0 =>
      F rest ⟨true, loW0, hiDiffW0, Nat.add 8 (Nat.mul n0 stepS0), Nat.add 2 (Nat.mul n0 s0),
        s0, st0.dCur, st0.dLogs, st0.rCur⟩) =
    F rest ⟨true, Nat.shiftLeft st0.loW 162, Nat.shiftLeft st0.hiDiffW 162,
      Nat.add 8 (Nat.mul n0 stepS0), Nat.add 2 (Nat.mul n0 s0),
      s0, st0.dCur, st0.dLogs, st0.rCur⟩ := by
  cases hst : st0.ok with
  | false => simp only [hst, Bool.not_false, ↓reduceIte] at hres; cases hres
  | true =>
    refine ⟨rfl, ?_⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fBeq_eq]

end Bmor10797aEngine
end
