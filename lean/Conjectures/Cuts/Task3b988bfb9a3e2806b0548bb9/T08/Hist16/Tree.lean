import Mathlib
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.ModCommon3
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.BankA

namespace O08DHist16
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DHistSwap O08DHistTile O08DEdgeTable O08DShortBridge O08DCenter O08DIntegerNode O08DScale16Edges O08DModCommon

noncomputable section

/-! ### 64-bit scalar guard (`sp k < 2 ^ capBits` for `k = 1..7`, via `q = 76`'s 36 coprime rows in `BanksA`) -/

abbrev capBits : ℕ := 20
abbrev capVal : ℕ := 2 ^ capBits

private def idx76 : ℕ → ℕ
  | 1 => 0
  | 3 => 1
  | 5 => 2
  | 7 => 3
  | 9 => 4
  | 11 => 5
  | 13 => 6
  | 15 => 7
  | 17 => 8
  | 21 => 9
  | 23 => 10
  | 25 => 11
  | 27 => 12
  | 29 => 13
  | 31 => 14
  | 33 => 15
  | 35 => 16
  | 37 => 17
  | 39 => 18
  | 41 => 19
  | 43 => 20
  | 45 => 21
  | 47 => 22
  | 49 => 23
  | 51 => 24
  | 53 => 25
  | 55 => 26
  | 59 => 27
  | 61 => 28
  | 63 => 29
  | 65 => 30
  | 67 => 31
  | 69 => 32
  | 71 => 33
  | 73 => 34
  | 75 => 35
  | _ => 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def mEv16Bank : { x : ℕ // x = blockMask 11 16 8 } := by refine ⟨?v, haveI _x : ?v = blockMask 11 16 8 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def mask36Rows : { x : ℕ // x = Nat.sub (Nat.shiftLeft 1 (Nat.mul 36 rowBits)) 1 } := by refine ⟨?v, haveI _x : ?v = Nat.sub (Nat.shiftLeft 1 (Nat.mul 36 rowBits)) 1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev mEv16Bank_hi : mEv16Bank.1 >>> 32760 = 0 := by decide +kernel

private def sumPow2 (m : ℕ) : ℕ → ℕ → ℕ
  | 0, z => Nat.land z m
  | d + 1, z =>
    Bool.casesOn (Nat.beq z 0)
      (Nat.add (sumPow2 m d z) (sumPow2 m d (Nat.shiftRight z (Nat.mul rowBits (Nat.shiftLeft 1 d))))) 0

private noncomputable def bankSumEv (x : ℕ) : ℕ :=
  sumPow2 mEv16Bank.1 6 (Nat.land x mask36Rows.1)

private noncomputable def bankSumOd (x : ℕ) : ℕ :=
  sumPow2 mEv16Bank.1 6 (Nat.shiftRight (Nat.land x mask36Rows.1) 8)

private noncomputable def assembleEvTree : ℕ → BankTree → ℕ
  | 0, BankTree.leaf x => bankSumEv x
  | 0, BankTree.node l _ => assembleEvTree 0 l
  | d + 1, BankTree.node l r =>
    Nat.add (assembleEvTree d l)
      (Nat.shiftLeft (assembleEvTree d r) (Nat.mul rowBits (Nat.shiftLeft 1 d)))
  | _ + 1, BankTree.leaf x => bankSumEv x

private noncomputable def assembleOdTree : ℕ → BankTree → ℕ
  | 0, BankTree.leaf x => bankSumOd x
  | 0, BankTree.node l _ => assembleOdTree 0 l
  | d + 1, BankTree.node l r =>
    Nat.add (assembleOdTree d l)
      (Nat.shiftLeft (assembleOdTree d r) (Nat.mul rowBits (Nat.shiftLeft 1 d)))
  | _ + 1, BankTree.leaf x => bankSumOd x

private noncomputable def sc1Total : ℕ :=
  bindN (nat16 19 (assembleEvTree dBank bankTreeA) (assembleOdTree dBank bankTreeA)) fun w16 =>
  bindN (Nat.land (Nat.shiftRight w16 (Nat.mul 16 o0)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 n1)) 1)) fun sl =>
  expand (D1 + 1) 16 64 sl

private def scMask (k : ℕ) : ℕ := ones 64 (len k) * (2 ^ 64 - 2 ^ capBits)

private def scalarCheckOf (s1 : ℕ) : Bool :=
  decide (Nat.land s1 (scMask 1) = 0) &&
  bindN (md (64 * len 2) (s1 * s1)) fun s2 =>
  decide (Nat.land s2 (scMask 2) = 0) &&
  bindN (md (64 * len 3) (s1 * s2)) fun s3 =>
  decide (Nat.land s3 (scMask 3) = 0) &&
  bindN (md (64 * len 4) (s2 * s2)) fun s4 =>
  decide (Nat.land s4 (scMask 4) = 0) &&
  bindN (md (64 * len 5) (s2 * s3)) fun s5 =>
  decide (Nat.land s5 (scMask 5) = 0) &&
  bindN (md (64 * len 6) (s3 * s3)) fun s6 =>
  decide (Nat.land s6 (scMask 6) = 0) &&
  bindN (md (64 * len 7) (s3 * s4)) fun s7 =>
  decide (Nat.land s7 (scMask 7) = 0)

private noncomputable def scalarCheck : Bool := bindN sc1Total scalarCheckOf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scalar_ok : scalarCheck = true := by decide +kernel

private theorem sumPow2_eq (m : ℕ) : ∀ d z, sumPow2 m d z = ∑ c ∈ range (2 ^ d), ((z >>> (rowBits * c)) &&& m)
  | 0, z => by simp [sumPow2]
  | d + 1, z => by
    cases hbz : Nat.beq z 0 with
    | true =>
      have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
      subst hz; unfold sumPow2; rw [hbz]; simp
    | false =>
      unfold sumPow2; rw [hbz]
      change sumPow2 m d z + sumPow2 m d (z >>> (rowBits * (1 <<< d))) = _
      rw [Nat.one_shiftLeft, sumPow2_eq m d z, sumPow2_eq m d (z >>> (rowBits * 2 ^ d))]
      rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro c _
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← pow_add, ← Nat.mul_add]

private theorem land_mask36_lane (x c : ℕ) :
    lane rowBits c (Nat.land x mask36Rows.1) = if c < 36 then extractRow c x else 0 := by
  change lane rowBits c (x &&& mask36Rows.1) = _
  rw [extractRow_eq]; apply Nat.eq_of_testBit_eq; intro k
  unfold lane
  have hm36 : mask36Rows.1 = 2 ^ (36 * rowBits) - 1 := by
    rw [mask36Rows.2]; change (1 <<< (36 * rowBits)) - 1 = _; rw [Nat.one_shiftLeft]
  by_cases hc : c < 36
  · rw [ite_eq_left hc]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and, hm36, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < rowBits
    · have hlt : rowBits * c + k < 36 * rowBits := by dsimp only [rowBits] at hk ⊢; omega
      simp [hk, hlt]
    · simp [hk]
  · rw [ite_eq_right hc]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and, hm36, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hk : k < rowBits
    · have hge : ¬ rowBits * c + k < 36 * rowBits := by dsimp only [rowBits] at hk ⊢; omega
      simp [hk, hge]
    · simp [hk]

private theorem shr_and_mEv (y c : ℕ) :
    (y >>> (rowBits * c)) &&& mEv16Bank.1 = ev8 11 (lane rowBits c y) := by
  unfold ev8; conv_rhs => rw [← mEv16Bank.2]
  change (y >>> (rowBits * c)) &&& mEv16Bank.1 = (lane rowBits c y) &&& mEv16Bank.1
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  cases hmk : mEv16Bank.1.testBit k with
  | false => simp
  | true =>
    have hk : k < rowBits := by
      by_contra hge
      have hle : 32760 ≤ k := by dsimp only [rowBits] at hge ⊢; omega
      have h0 : (mEv16Bank.1 >>> 32760).testBit (k - 32760) = false := by rw [mEv16Bank_hi]; simp
      rw [Nat.testBit_shiftRight, show 32760 + (k - 32760) = k by omega] at h0
      rw [h0] at hmk; exact Bool.false_ne_true hmk
    unfold lane; simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hk]

private theorem shr8_and_mEv (y c : ℕ) :
    ((y >>> 8) >>> (rowBits * c)) &&& mEv16Bank.1 = od8 11 (lane rowBits c y) := by
  unfold od8; conv_rhs => rw [← mEv16Bank.2]
  change ((y >>> 8) >>> (rowBits * c)) &&& mEv16Bank.1 = ((lane rowBits c y) >>> 8) &&& mEv16Bank.1
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  cases hmk : mEv16Bank.1.testBit k with
  | false => simp
  | true =>
    have hk : k + 8 < rowBits := by
      by_contra hge
      have hle : 32760 ≤ k := by dsimp only [rowBits] at hge ⊢; omega
      have h0 : (mEv16Bank.1 >>> 32760).testBit (k - 32760) = false := by rw [mEv16Bank_hi]; simp
      rw [Nat.testBit_shiftRight, show 32760 + (k - 32760) = k by omega] at h0
      rw [h0] at hmk; exact Bool.false_ne_true hmk
    unfold lane
    have h8k : 8 + k < rowBits := by omega
    have hidx : 8 + (rowBits * c + k) = rowBits * c + (8 + k) := by omega
    simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h8k, hidx]

set_option maxRecDepth 65536 in
private theorem bankSum_eq {t : ℕ} (ht1 : tLo ≤ t) (ht2 : t + bankTiles ≤ tEnd) :
    bankSumEv (bankPackA t) = packed 16 2048 (fun i => ∑ c ∈ range 36, slotAtA (256 * t + 2 * i) (unitSlotsA.getD c 0)) ∧
    bankSumOd (bankPackA t) = packed 16 2048 (fun i => ∑ c ∈ range 36, slotAtA (256 * t + (2 * i + 1)) (unitSlotsA.getD c 0)) := by
  have hrow (c : ℕ) (hc : c < 36) : extractRow c (bankPackA t) = packed 8 (2 ^ 12) (fun b => slotAtA (256 * t + b) (unitSlotsA.getD c 0)) := by
    have hcu : c < unitSlotsA.length := hc.trans_le (by decide)
    rw [bankPackA_extractRow ht1 ht2 hcu]; rfl
  have hfit (c : ℕ) : Fits 8 (2 ^ 12) (fun b => slotAtA (256 * t + b) (unitSlotsA.getD c 0)) := fun b hb =>
    slotAtA_lt _ _ (by omega) (by dsimp only [bankTiles, tEnd] at ht2 hb ⊢; omega)
  have hsplit : range 64 = range 36 ∪ (range 64 \ range 36) := by
    ext c; simp only [mem_union, mem_sdiff, mem_range]; omega
  constructor
  · unfold bankSumEv
    rw [sumPow2_eq]
    have hterm : ∑ c ∈ range (2 ^ 6), (((Nat.land (bankPackA t) mask36Rows.1) >>> (rowBits * c)) &&& mEv16Bank.1) =
        ∑ c ∈ range 36, ev8 11 (extractRow c (bankPackA t)) := by
      have h64 : (2 ^ 6 : ℕ) = 64 := rfl
      rw [h64, hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have hz : ∑ c ∈ range 64 \ range 36, (((Nat.land (bankPackA t) mask36Rows.1) >>> (rowBits * c)) &&& mEv16Bank.1) = 0 := by
        apply Finset.sum_eq_zero; intro c hc
        have hnc : ¬ c < 36 := by simp only [mem_sdiff, mem_range] at hc; exact hc.2
        rw [shr_and_mEv, land_mask36_lane, ite_eq_right hnc]; unfold ev8; change 0 &&& _ = 0; simp
      rw [hz, Nat.add_zero]
      apply Finset.sum_congr rfl; intro c hc
      rw [shr_and_mEv, land_mask36_lane, ite_eq_left (mem_range.mp hc)]
    rw [hterm]
    have haux : ∀ n ≤ 36, ∑ c ∈ range n, ev8 11 (extractRow c (bankPackA t)) =
        packed 16 2048 (fun i => ∑ c ∈ range n, slotAtA (256 * t + 2 * i) (unitSlotsA.getD c 0)) := by
      intro n; induction n with
      | zero => intro _; simp [packed, O08DWords.word]
      | succ n ih =>
        intro hn
        rw [sum_range_succ, ih (by omega), hrow n (by omega), ev8_eq 11 _ (hfit n)]
        change packed 16 2048 _ + packed 16 2048 _ = _
        rw [pack_add]; apply same_pack; intro i _; rw [sum_range_succ]
    exact haux 36 le_rfl
  · unfold bankSumOd
    rw [sumPow2_eq]
    have hterm : ∑ c ∈ range (2 ^ 6), ((((Nat.land (bankPackA t) mask36Rows.1) >>> 8) >>> (rowBits * c)) &&& mEv16Bank.1) =
        ∑ c ∈ range 36, od8 11 (extractRow c (bankPackA t)) := by
      have h64 : (2 ^ 6 : ℕ) = 64 := rfl
      rw [h64, hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have hz : ∑ c ∈ range 64 \ range 36, ((((Nat.land (bankPackA t) mask36Rows.1) >>> 8) >>> (rowBits * c)) &&& mEv16Bank.1) = 0 := by
        apply Finset.sum_eq_zero; intro c hc
        have hnc : ¬ c < 36 := by simp only [mem_sdiff, mem_range] at hc; exact hc.2
        rw [shr8_and_mEv, land_mask36_lane, ite_eq_right hnc]; unfold od8; change (0 >>> 8) &&& _ = 0; simp
      rw [hz, Nat.add_zero]
      apply Finset.sum_congr rfl; intro c hc
      rw [shr8_and_mEv, land_mask36_lane, ite_eq_left (mem_range.mp hc)]
    change ∑ c ∈ range (2 ^ 6), ((((Nat.land (bankPackA t) mask36Rows.1) >>> 8) >>> (rowBits * c)) &&& mEv16Bank.1) = _
    rw [hterm]
    have haux : ∀ n ≤ 36, ∑ c ∈ range n, od8 11 (extractRow c (bankPackA t)) =
        packed 16 2048 (fun i => ∑ c ∈ range n, slotAtA (256 * t + (2 * i + 1)) (unitSlotsA.getD c 0)) := by
      intro n; induction n with
      | zero => intro _; simp [packed, O08DWords.word]
      | succ n ih =>
        intro hn
        rw [sum_range_succ, ih (by omega), hrow n (by omega), od8_eq 11 _ (hfit n)]
        change packed 16 2048 _ + packed 16 2048 _ = _
        rw [pack_add]; apply same_pack; intro i _; rw [sum_range_succ]
    exact haux 36 le_rfl

private theorem assembleEvTree_eq : ∀ d o t, BankOK bankPackA d o t →
    assembleEvTree d t =
      packed rowBits (2 ^ d) (fun i =>
        if o + i < nBanks then packed 16 2048 (fun b => ∑ c ∈ range 36, slotAtA (256 * (tLo + (o + i) * bankTiles) + 2 * b) (unitSlotsA.getD c 0))
        else 0)
  | 0, o, BankTree.leaf x, hok => by
    unfold assembleEvTree; unfold BankOK at hok
    simp only [pow_zero, packed, O08DWords.word, Finset.sum_range_one, mul_one, Nat.add_zero]
    by_cases ho : o < nBanks
    · rw [ite_eq_left ho] at hok ⊢
      have hnbt : nBanks * bankTiles = tEnd - tLo := by decide
      have hmul : o * bankTiles + bankTiles ≤ nBanks * bankTiles := by dsimp only [bankTiles, nBanks] at ho ⊢; omega
      rw [hok]; exact (bankSum_eq (by omega) (by dsimp only [tLo, tEnd] at hnbt ⊢; omega)).1
    · rw [ite_eq_right ho] at hok ⊢
      rw [hok]; unfold bankSumEv; simp [sumPow2_eq]
  | 0, _, BankTree.node _ _, hok => False.elim hok
  | _ + 1, _, BankTree.leaf _, hok => False.elim hok
  | d + 1, o, BankTree.node l r, ⟨hl, hr⟩ => by
    unfold assembleEvTree
    change assembleEvTree d l + (assembleEvTree d r <<< (rowBits * (1 <<< d))) = _
    rw [Nat.one_shiftLeft, assembleEvTree_eq d o l hl, assembleEvTree_eq d (o + 2 ^ d) r hr]
    generalize (rowBits : ℕ) = w
    rw [Nat.shiftLeft_eq, packed_split_shift w d]
    congr 1; congr 1; apply same_pack; intro i _; rw [Nat.add_assoc]

private theorem assembleOdTree_eq : ∀ d o t, BankOK bankPackA d o t →
    assembleOdTree d t =
      packed rowBits (2 ^ d) (fun i =>
        if o + i < nBanks then packed 16 2048 (fun b => ∑ c ∈ range 36, slotAtA (256 * (tLo + (o + i) * bankTiles) + (2 * b + 1)) (unitSlotsA.getD c 0))
        else 0)
  | 0, o, BankTree.leaf x, hok => by
    unfold assembleOdTree; unfold BankOK at hok
    simp only [pow_zero, packed, O08DWords.word, Finset.sum_range_one, mul_one, Nat.add_zero]
    by_cases ho : o < nBanks
    · rw [ite_eq_left ho] at hok ⊢
      have hnbt : nBanks * bankTiles = tEnd - tLo := by decide
      have hmul : o * bankTiles + bankTiles ≤ nBanks * bankTiles := by dsimp only [bankTiles, nBanks] at ho ⊢; omega
      rw [hok]; exact (bankSum_eq (by omega) (by dsimp only [tLo, tEnd] at hnbt ⊢; omega)).2
    · rw [ite_eq_right ho] at hok ⊢
      rw [hok]; unfold bankSumOd; simp [sumPow2_eq]
  | 0, _, BankTree.node _ _, hok => False.elim hok
  | _ + 1, _, BankTree.leaf _, hok => False.elim hok
  | d + 1, o, BankTree.node l r, ⟨hl, hr⟩ => by
    unfold assembleOdTree
    change assembleOdTree d l + (assembleOdTree d r <<< (rowBits * (1 <<< d))) = _
    rw [Nat.one_shiftLeft, assembleOdTree_eq d o l hl, assembleOdTree_eq d (o + 2 ^ d) r hr]
    generalize (rowBits : ℕ) = w
    rw [Nat.shiftLeft_eq, packed_split_shift w d]
    congr 1; congr 1; apply same_pack; intro i _; rw [Nat.add_assoc]

private theorem idx76_ok : allRange 7 76 0 (fun r => decide (!r.Coprime 76 ∨ (idx76 r < 36 ∧ unitSlotsA.getD (idx76 r) 0 = r))) = true := by decide

private theorem unit76_lt : allRange 6 36 0 (fun c => decide (unitSlotsA.getD c 0 < 76)) = true := by decide

private theorem unit76_inj_ok : allRange 6 36 0 (fun a => allRange 6 36 0 (fun b => decide (unitSlotsA.getD a 0 ≠ unitSlotsA.getD b 0 ∨ a = b))) = true := by decide

set_option maxHeartbeats 800000 in
private theorem sc1_eq :
    sc1Total = O08DPackedProducts.packedWord 64 n1 (sp B0 (fun m => logBin m - origin) 1) ∧
    ∀ i < n1, (sp B0 (fun m => logBin m - origin) 1).coeff i < 2 ^ 16 := by
  let F : ℕ → ℕ := fun b => if b / bankBins < nBanks then ∑ c ∈ range 36, slotAtA (256 * tLo + b) (unitSlotsA.getD c 0) else 0
  have hF_fit : Fits 16 (2 ^ 20) F := fun b _ => by
    dsimp only [F]; split_ifs with hq
    · have hblt : b < nBanks * bankBins := by
        have := Nat.div_add_mod b bankBins; have := Nat.mod_lt b (by decide : 0 < bankBins)
        dsimp only [bankBins, nBanks] at hq ⊢; omega
      have hnbb : nBanks * bankBins = 256 * (tEnd - tLo) := by decide
      have h1 := Finset.sum_le_card_nsmul (range 36) (fun c => slotAtA (256 * tLo + b) (unitSlotsA.getD c 0)) 255
        (fun c _ => Nat.le_of_lt_succ (slotAtA_lt _ _ (by omega) (by dsimp only [tLo, tEnd] at hnbb ⊢; omega)))
      simp only [card_range, smul_eq_mul] at h1; omega
    · decide
  have hev_all : assembleEvTree dBank bankTreeA = packed 16 (2 ^ 19) (fun i => F (2 * i)) := by
    rw [assembleEvTree_eq dBank 0 bankTreeA bankTreeA_ok_struct]
    have h0 : packed rowBits (2 ^ dBank) (fun i =>
        if 0 + i < nBanks then packed 16 2048 (fun b => ∑ c ∈ range 36, slotAtA (256 * (tLo + (0 + i) * bankTiles) + 2 * b) (unitSlotsA.getD c 0)) else 0) =
        packed (16 * 2048) (2 ^ dBank) (fun i =>
          packed 16 2048 (fun b => if i < nBanks then ∑ c ∈ range 36, slotAtA (256 * (tLo + i * bankTiles) + 2 * b) (unitSlotsA.getD c 0) else 0)) := by
      apply same_pack; intro i _; rw [Nat.zero_add]
      by_cases hi : i < nBanks
      · rw [ite_eq_left hi]; apply same_pack; intro b _; rw [ite_eq_left hi]
      · rw [ite_eq_right hi]; unfold packed O08DWords.word; symm
        apply Finset.sum_eq_zero; intro b _; dsimp only; rw [ite_eq_right hi, zero_mul]
    rw [h0, packed_nest 16 2048 (2 ^ dBank) (by decide)]
    apply same_pack; intro i _
    dsimp only [F]
    have hd : (2 * i) / bankBins = i / 2048 := by dsimp only [bankBins]; omega
    rw [hd]
    by_cases hq : i / 2048 < nBanks
    · rw [ite_eq_left hq, ite_eq_left hq]
      apply Finset.sum_congr rfl; intro c _
      apply congrArg (fun x => slotAtA x (unitSlotsA.getD c 0))
      dsimp only [bankTiles]; omega
    · rw [ite_eq_right hq, ite_eq_right hq]
  have hod_all : assembleOdTree dBank bankTreeA = packed 16 (2 ^ 19) (fun i => F (2 * i + 1)) := by
    rw [assembleOdTree_eq dBank 0 bankTreeA bankTreeA_ok_struct]
    have h0 : packed rowBits (2 ^ dBank) (fun i =>
        if 0 + i < nBanks then packed 16 2048 (fun b => ∑ c ∈ range 36, slotAtA (256 * (tLo + (0 + i) * bankTiles) + (2 * b + 1)) (unitSlotsA.getD c 0)) else 0) =
        packed (16 * 2048) (2 ^ dBank) (fun i =>
          packed 16 2048 (fun b => if i < nBanks then ∑ c ∈ range 36, slotAtA (256 * (tLo + i * bankTiles) + (2 * b + 1)) (unitSlotsA.getD c 0) else 0)) := by
      apply same_pack; intro i _; rw [Nat.zero_add]
      by_cases hi : i < nBanks
      · rw [ite_eq_left hi]; apply same_pack; intro b _; rw [ite_eq_left hi]
      · rw [ite_eq_right hi]; unfold packed O08DWords.word; symm
        apply Finset.sum_eq_zero; intro b _; dsimp only; rw [ite_eq_right hi, zero_mul]
    rw [h0, packed_nest 16 2048 (2 ^ dBank) (by decide)]
    apply same_pack; intro i _
    dsimp only [F]
    have hd : (2 * i + 1) / bankBins = i / 2048 := by dsimp only [bankBins]; omega
    rw [hd]
    by_cases hq : i / 2048 < nBanks
    · rw [ite_eq_left hq, ite_eq_left hq]
      apply Finset.sum_congr rfl; intro c _
      apply congrArg (fun x => slotAtA x (unitSlotsA.getD c 0))
      dsimp only [bankTiles]; omega
    · rw [ite_eq_right hq, ite_eq_right hq]
  have hF_eq (i : ℕ) (hi : i < n1) :
      F (o0 + i) = (sp B0 (fun m => logBin m - origin) 1).coeff i := by
    have hq : (o0 + i) / bankBins < nBanks := by dsimp only [o0, n1, bankBins, nBanks] at hi ⊢; omega
    dsimp only [F]; rw [ite_eq_left hq]
    have hsum : 256 * tLo + (o0 + i) = origin + i := by dsimp only [tLo, o0, origin]; omega
    have hlo2 : 1 < edge (origin + i) := by
      have hsp := histTile_spec (t := (origin + i) / 256) (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega)
      have h := (hsp.2.2.2.1 ((origin + i) % 256) (Nat.mod_lt _ (by decide))).1
      rw [Nat.div_add_mod] at h; omega
    have hult (c : ℕ) (hc : c < 36) : unitSlotsA.getD c 0 < 76 := by
      have h := (allRange_eq 6 36 0 _ (by decide)).mp unit76_lt c hc
      rwa [Nat.zero_add, decide_eq_true_eq] at h
    have huinj (a b : ℕ) (ha : a < 36) (hb : b < 36) (hab : unitSlotsA.getD a 0 = unitSlotsA.getD b 0) : a = b := by
      have h1 := (allRange_eq 6 36 0 _ (by decide)).mp unit76_inj_ok a ha
      rw [Nat.zero_add] at h1
      have h2 := (allRange_eq 6 36 0 _ (by decide)).mp h1 b hb
      rw [Nat.zero_add, decide_eq_true_eq] at h2
      rcases h2 with hne | heq
      · exact absurd hab hne
      · exact heq
    have hsc : ∑ c ∈ range 36, slotAtA (256 * tLo + (o0 + i)) (unitSlotsA.getD c 0) =
        ∑ c ∈ range 36, count 76 B0 logBin 1 (unitSlotsA.getD c 0) (origin + i) := by
      apply Finset.sum_congr rfl; intro c hc
      have hclt := hult c (mem_range.mp hc)
      have hqs : unitSlotsA.getD c 0 < qsA.sum := hclt.trans_le (by decide)
      unfold slotAtA
      have hsv := slotVal_q76 (clipEdge (256 * tLo + (o0 + i)) + 1)
        (clipEdge (256 * tLo + (o0 + i) + 1) - clipEdge (256 * tLo + (o0 + i))) (unitSlotsA.getD c 0) hclt
      rw [Nat.zero_add] at hsv
      rw [ite_eq_left hqs, hsv, hsum]
      exact cell_row_of_edges logBin 76 B0 (unitSlotsA.getD c 0) (origin + i) (edge (origin + i)) (edge (origin + i + 1)) hclt hlo2
        (fun m hm => hist_cutoff (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega) hm)
        (fun m hm => hist_cutoff (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega) hm)
    rw [hsc, sp_coeff, count_shift logBin atom_ge_origin]
    simp only [Nat.one_mul, O08DBinTransfer.count_tuples]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro t _
    let r0 := O08DAtomTuples.product t % 76
    have hr0 : r0 < 76 := Nat.mod_lt _ (by decide)
    have hcop_prod : (O08DAtomTuples.product t).Coprime 76 := by
      have h1 : O08DAtomTuples.product t = O08DAtomTuples.value (t 0) := by
        unfold O08DAtomTuples.product; simp
      rw [h1]
      exact ((t 0).prop.2.pow_right 6).coprime_dvd_right (by decide : 76 ∣ O08DLogShort.wheel ^ 6)
    have hcop_r0 : r0.Coprime 76 := by
      dsimp only [r0]
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec 76 (O08DAtomTuples.product t), Nat.gcd_comm]
      exact hcop_prod
    have hidx_r0 : idx76 r0 < 36 ∧ unitSlotsA.getD (idx76 r0) 0 = r0 := by
      have h := (allRange_eq 7 76 0 _ (by decide)).mp idx76_ok r0 hr0
      rw [Nat.zero_add, decide_eq_true_eq] at h
      rcases h with hnc | hok
      · exact absurd hcop_r0 (by simpa using hnc)
      · exact hok
    rw [Finset.sum_eq_single (idx76 r0)]
    · have hmod : O08DAtomTuples.product t % 76 = unitSlotsA.getD (idx76 r0) 0 % 76 := by
        rw [hidx_r0.2, Nat.mod_eq_of_lt hr0]
      simp [O08DCountPoly.index_shift logBin atom_ge_origin t, hmod, Nat.mod_one]
    · intro c hc hne
      have hneq : O08DAtomTuples.product t % 76 ≠ unitSlotsA.getD c 0 % 76 := by
        rw [Nat.mod_eq_of_lt (hult c (mem_range.mp hc))]
        intro heq
        exact hne (huinj c (idx76 r0) (mem_range.mp hc) hidx_r0.1 (heq.symm.trans hidx_r0.2.symm))
      exact ite_eq_right (fun h => hneq h.2)
    · intro hnot; exact absurd (mem_range.mpr hidx_r0.1) hnot
  have hre16 : ∀ x s n, Nat.land (Nat.shiftRight x (Nat.mul 16 s)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 n)) 1) =
      packed 16 n (fun i => lane 16 (s + i) x) := fun x s n => by
    change (x >>> (16 * s)) &&& ((1 <<< (16 * n)) - 1) = _
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
    exact extracted 16 s n x (by decide)
  constructor
  · unfold sc1Total; simp only [bindN_eq]
    rw [hev_all, hod_all, nat16_eq 19 F hF_fit, hre16]
    have hsl : packed 16 n1 (fun i => lane 16 (o0 + i) (packed 16 (2 ^ 20) F)) =
        packed 16 (2 ^ (D1 + 1)) (fun i => if i < n1 then (sp B0 (fun m => logBin m - origin) 1).coeff i else 0) := by
      rw [← padded 16 n1 (2 ^ (D1 + 1)) (fun i => lane 16 (o0 + i) (packed 16 (2 ^ 20) F)) (by decide)]
      apply same_pack; intro i _
      split_ifs with hi
      · rw [lane_word 16 (2 ^ 20) F hF_fit (by dsimp only [o0, n1] at hi ⊢; omega), hF_eq i hi]
      · rfl
    have hsp_fit : Fits 16 (2 ^ (D1 + 1)) (fun i => if i < n1 then (sp B0 (fun m => logBin m - origin) 1).coeff i else 0) := fun i _ => by
      dsimp only; split_ifs with hi
      · rw [← hF_eq i hi]; exact hF_fit (o0 + i) (by dsimp only [o0, n1] at hi ⊢; omega)
      · decide
    rw [hsl, expand_eq (D1 + 1) 16 64 (by decide) (by decide) _ hsp_fit]
    have hpw : ∀ (w n : ℕ) (p : Polynomial ℕ), packed w n (fun i => p.coeff i) = O08DPackedProducts.packedWord w n p := fun _ _ _ => rfl
    rw [← hpw, ← padded 64 n1 (2 ^ (D1 + 1)) _ (by decide)]
  · intro i hi
    rw [← hF_eq i hi]
    exact hF_fit (o0 + i) (by dsimp only [o0, n1] at hi ⊢; omega)

private theorem bindN_and_peel {x : ℕ} {a b : ℕ → Bool}
    (h : bindN x (fun y => a y && b y) = true) : a x = true ∧ bindN x b = true := by
  rw [bindN_eq, Bool.and_eq_true] at h
  exact ⟨h.1, by rw [bindN_eq]; exact h.2⟩

private theorem scalarCheckOf_sound {p : ℕ → Polynomial ℕ}
    (hadd : ∀ a b, p a * p b = p (a + b))
    (hp1_deg : (p 1).natDegree < n1)
    (hc1 : ∀ i < n1, (p 1).coeff i < 2 ^ capBits)
    (h : scalarCheckOf (O08DPackedProducts.packedWord 64 n1 (p 1)) = true) :
    (∀ i < len 2, (p 2).coeff i < 2 ^ capBits) ∧
    (∀ i < len 3, (p 3).coeff i < 2 ^ capBits) ∧
    (∀ i < len 4, (p 4).coeff i < 2 ^ capBits) ∧
    (∀ i < len 5, (p 5).coeff i < 2 ^ capBits) ∧
    (∀ i < len 6, (p 6).coeff i < 2 ^ capBits) ∧
    (∀ i < len 7, (p 7).coeff i < 2 ^ capBits) := by
  have hc1_any : ∀ i, (p 1).coeff i < 2 ^ capBits := fun i => by
    by_cases hi : i < n1
    · exact hc1 i hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; decide
  unfold scalarCheckOf at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h2a, h2b⟩ := bindN_and_peel h.2
  rw [decide_eq_true_eq] at h2a
  obtain ⟨hw2, hc2⟩ := scalar64_step (p := p 1) (r := p 1) (n := len 2) (lA := n1) (lB := n1) (cap := capBits)
    (Or.inr hp1_deg) (Or.inr hp1_deg) (by decide) (A := 2 ^ capBits) (B := 2 ^ capBits)
    (fun i _ => hc1_any i) (fun i _ => hc1_any i) (by decide) (by unfold scMask at h2a; exact h2a)
  rw [hadd 1 1] at hw2 hc2
  rw [hw2, bindN_eq] at h2b
  obtain ⟨h3a, h3b⟩ := bindN_and_peel h2b
  rw [decide_eq_true_eq] at h3a
  obtain ⟨hw3, hc3⟩ := scalar64_step (p := p 1) (r := p 2) (n := len 3) (lA := n1) (lB := len 2) (cap := capBits)
    (Or.inr hp1_deg) (Or.inl (by decide)) (by decide) (A := 2 ^ capBits) (B := 2 ^ capBits)
    (fun i _ => hc1_any i) (fun i hi => hc2 i (hi.trans_le (by decide))) (by decide) (by unfold scMask at h3a; exact h3a)
  rw [hadd 1 2] at hw3 hc3
  rw [hw3, bindN_eq] at h3b
  obtain ⟨h4a, h4b⟩ := bindN_and_peel h3b
  rw [decide_eq_true_eq] at h4a
  obtain ⟨hw4, hc4⟩ := scalar64_step (p := p 2) (r := p 2) (n := len 4) (lA := len 2) (lB := len 2) (cap := capBits)
    (Or.inl (by decide)) (Or.inl (by decide)) (by decide) (A := 2 ^ capBits) (B := 2 ^ capBits)
    (fun i hi => hc2 i (hi.trans_le (by decide))) (fun i hi => hc2 i (hi.trans_le (by decide))) (by decide) (by unfold scMask at h4a; exact h4a)
  rw [hadd 2 2] at hw4 hc4
  rw [hw4, bindN_eq] at h4b
  obtain ⟨h5a, h5b⟩ := bindN_and_peel h4b
  rw [decide_eq_true_eq] at h5a
  obtain ⟨_hw5, hc5⟩ := scalar64_step (p := p 2) (r := p 3) (n := len 5) (lA := len 2) (lB := len 3) (cap := capBits)
    (Or.inl (by decide)) (Or.inl (by decide)) (by decide) (A := 2 ^ capBits) (B := 2 ^ capBits)
    (fun i hi => hc2 i (hi.trans_le (by decide))) (fun i hi => hc3 i (hi.trans_le (by decide))) (by decide) (by unfold scMask at h5a; exact h5a)
  rw [hadd 2 3] at hc5
  rw [bindN_eq] at h5b
  obtain ⟨h6a, h6b⟩ := bindN_and_peel h5b
  rw [decide_eq_true_eq] at h6a
  obtain ⟨_hw6, hc6⟩ := scalar64_step (p := p 3) (r := p 3) (n := len 6) (lA := len 3) (lB := len 3) (cap := capBits)
    (Or.inl (by decide)) (Or.inl (by decide)) (by decide) (A := 2 ^ capBits) (B := 2 ^ capBits)
    (fun i hi => hc3 i (hi.trans_le (by decide))) (fun i hi => hc3 i (hi.trans_le (by decide))) (by decide) (by unfold scMask at h6a; exact h6a)
  rw [hadd 3 3] at hc6
  rw [bindN_eq] at h6b
  rw [bindN_eq, decide_eq_true_eq] at h6b
  obtain ⟨_hw7, hc7⟩ := scalar64_step (p := p 3) (r := p 4) (n := len 7) (lA := len 3) (lB := len 4) (cap := capBits)
    (Or.inl (by decide)) (Or.inl (by decide)) (by decide) (A := 2 ^ capBits) (B := 2 ^ capBits)
    (fun i hi => hc3 i (hi.trans_le (by decide))) (fun i hi => hc4 i (hi.trans_le (by decide))) (by decide) (by unfold scMask at h6b; exact h6b)
  rw [hadd 3 4] at hc7
  exact ⟨hc2, hc3, hc4, hc5, hc6, hc7⟩

theorem scalar_cap : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i < len k,
    (sp B0 (fun m => logBin m - origin) k).coeff i < capVal := by
  have hp1_deg : (sp B0 (fun m => logBin m - origin) 1).natDegree < n1 := by
    by_cases h0 : sp B0 (fun m => logBin m - origin) 1 = 0
    · rw [h0, Polynomial.natDegree_zero]; dsimp only [n1]; omega
    · apply (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro i hi
      rw [sp_coeff, O08DBinTransfer.count_tuples]
      apply sum_eq_zero; intro t _
      have hle := atom_le_topBin (t 0)
      have hge := atom_ge_origin (t 0)
      simp only [O08DAtomTuples.index, Fin.sum_univ_one]
      exact ite_eq_right (fun h => by have h1 := h.1; dsimp only [n1, origin, topBin] at hi hle hge h1 ⊢; omega)
  obtain ⟨hw1, h16⟩ := sc1_eq
  have hc1 : ∀ i < n1, (sp B0 (fun m => logBin m - origin) 1).coeff i < 2 ^ capBits := fun i hi =>
    (h16 i hi).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have hsc : scalarCheckOf sc1Total = true := by
    have h0 := scalar_ok
    unfold scalarCheck at h0
    rwa [bindN_eq] at h0
  have hok : scalarCheckOf (O08DPackedProducts.packedWord 64 n1 (sp B0 (fun m => logBin m - origin) 1)) = true :=
    (congrArg scalarCheckOf hw1).symm.trans hsc
  obtain ⟨hc2, hc3, hc4, hc5, hc6, hc7⟩ :=
    scalarCheckOf_sound (p := sp B0 (fun m => logBin m - origin)) (fun a b => (sp_add B0 _ a b).symm) hp1_deg hc1 hok
  intro k hk1 hk7 i hi
  interval_cases k
  · exact hc1 i hi
  · exact hc2 i hi
  · exact hc3 i hi
  · exact hc4 i hi
  · exact hc5 i hi
  · exact hc6 i hi
  · exact hc7 i hi


def lenBits (k : ℕ) : ℕ := 24 * len k

theorem dec7_lenBits : Dec7 lenBits := by
  unfold Dec7 lenBits len; decide

abbrev bV (k : ℕ) : ℕ := ones 24 (len k) * 2 ^ 23
abbrev mW_ext : ℕ := O08DW96.mask96 ((len 2 + 3) / 4) 24
abbrev mR_ext : ℕ := Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (4 * (nodes + 1) + 8))) 1
def blkL (x i : ℕ) : ℕ := getLane (96 * nodes) (2 * i) x
def blkH (x i : ℕ) : ℕ := getLane (96 * nodes) (2 * i + 1) x

def extractLeafWin (mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : LeafWin :=
  extractLeafWinG (4 * start) origin (len 1) (len 2) (len 3) (len 4) (len 5) (len 6) (len 7)
    mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7

def finishLeafWin (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (lw : LeafWin) : ℕ × ℕ :=
  finishLeafWinG nodes (4 * start) origin (len 2) (len 3) (len 4) (len 5) (len 6) (len 7)
    biasLoPack.1 biasHiPack.1 m96 ones96 ramp96 fMasks lw

def coordStep (b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : ℕ × ℕ :=
  coordStepG start nodes deg origin (len 1) (len 2) (len 3) (len 4) (len 5) (len 6) (len 7)
    biasLoPack.1 biasHiPack.1 b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7

theorem finishLeafWin_extract_cast {M96 mLow winMask m96 ones96 ramp96 : ℕ}
    {fMasks : List ℕ}
    (hM96 : M96 = 2 ^ (96 * nodes))
    (hmLow : mLow = O08DW96.mask96 ((len 2 + 3) / 4) 24)
    (hwinMask : winMask = Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (4 * (nodes + 1) + 8))) 1)
    (hm96 : m96 = O08DW96.mask96 (nodes + 1) 24)
    (hones96 : ones96 = ones 96 nodes)
    (hfMasks : fMasks = fastMasksAux 96 deg 1)
    (hramp96 : ramp96 = fastApply ones96 fMasks 0)
    (b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) :
    let p := finishLeafWin m96 ones96 ramp96 fMasks (extractLeafWin mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7)
    let q := coordStep b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7
    ((p.1 : ℕ) : ZMod M96) = ((q.1 : ℕ) : ZMod M96) ∧
    ((p.2 : ℕ) : ZMod M96) = ((q.2 : ℕ) : ZMod M96) := by
  unfold finishLeafWin extractLeafWin coordStep coordStepG
  exact finishLeafWinG_extract_cast (r := 0) (st := start) (nd := nodes) (d := deg) (orig := origin)
    (l1 := len 1) (l2 := len 2) (l3 := len 3) (l4 := len 4) (l5 := len 5) (l6 := len 6) (l7 := len 7)
    (L := (len 2 + 3) / 4) (biasLo := biasLoPack.1) (biasHi := biasHiPack.1)
    (Nat.zero_le _) hM96 hmLow hwinMask hm96 hones96 hfMasks hramp96
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m96D : { x : ℕ // x = O08DW96.mask96 (nodes + 1) 24 } := by refine ⟨?v, haveI _x : ?v = O08DW96.mask96 (nodes + 1) 24 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ones96D : { x : ℕ // x = ones 96 nodes } := by refine ⟨?v, haveI _x : ?v = ones 96 nodes := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def fMasksD : { xs : List ℕ // xs = fastMasksAux 96 deg 1 } := by refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ramp96D : { x : ℕ // x = fastLetChunks 14 3 0 ones96D.1 } := by refine ⟨?v, haveI _x : ?v = fastLetChunks 14 3 0 ones96D.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

theorem ramp96D_eq : ramp96D.1 = fastApply ones96D.1 fMasksD.1 0 := by
  rw [ramp96D.2, ones96D.2, fMasksD.2]
  exact rampChunks_eq (by decide) (by decide)

theorem sum_count_le_sp {q sz k t : ℕ} (res : ℕ → ℕ)
    (hres_inj : ∀ a < sz, ∀ b < sz, res a = res b → a = b)
    (hres_lt : ∀ c < sz, res c < q) :
    ∑ c ∈ range sz, count q B0 logBin k (res c) (k * origin + t) ≤ (sp B0 (fun m => logBin m - origin) k).coeff t := by
  have h1 : ∑ c ∈ range sz, count q B0 logBin k (res c) (k * origin + t) =
      ∑ c ∈ range sz, count q B0 (fun m => logBin m - origin) k (res c) t :=
    Finset.sum_congr rfl fun c _ => (count_shift logBin atom_ge_origin).symm
  rw [h1, sp_coeff, count_tuples]; simp_rw [count_tuples]; rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro tup _
  by_cases hi : O08DAtomTuples.index (fun m => logBin m - origin) tup = t
  · simp only [hi, Nat.mod_one, true_and, ite_true]
    by_cases hex : ∃ c ∈ range sz, O08DAtomTuples.product tup % q = res c % q
    · obtain ⟨c0, hc0, heq⟩ := hex
      rw [Finset.sum_eq_single c0]
      · simp [heq]
      · intro c hc hne
        have hneq : O08DAtomTuples.product tup % q ≠ res c % q := by
          intro h2; have := heq.symm.trans h2
          rw [Nat.mod_eq_of_lt (hres_lt c0 (mem_range.mp hc0)), Nat.mod_eq_of_lt (hres_lt c (mem_range.mp hc))] at this
          exact hne (hres_inj c0 (mem_range.mp hc0) c (mem_range.mp hc) this).symm
        simp [hneq]
      · intro h; exact absurd hc0 h
    · push Not at hex; rw [Finset.sum_eq_zero fun c hc => by simp [hex c hc]]; exact Nat.zero_le 1
  · simp [hi]

theorem signed_sum_lt {q sz k t : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (ht : t < len k)
    (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hsgn : ∀ c < sz, |sgn c| ≤ 1)
    (hres_inj : ∀ a < sz, ∀ b < sz, res a = res b → a = b)
    (hres_lt : ∀ c < sz, res c < q) :
    |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| < (2 ^ 23 : ℤ) := by
  have h1 : |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| ≤
      ∑ c ∈ range sz, (count q B0 logBin k (res c) (k * origin + t) : ℤ) := by
    calc |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)|
        ≤ ∑ c ∈ range sz, |sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ range sz, (count q B0 logBin k (res c) (k * origin + t) : ℤ) := by
          apply Finset.sum_le_sum; intro c hc
          have habs : |(count q B0 logBin k (res c) (k * origin + t) : ℤ)| = (count q B0 logBin k (res c) (k * origin + t) : ℤ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, habs]
          have hsc := hsgn c (mem_range.mp hc)
          nlinarith [Nat.cast_nonneg (α := ℤ) (count q B0 logBin k (res c) (k * origin + t))]
  have h2 : ∑ c ∈ range sz, count q B0 logBin k (res c) (k * origin + t) < 2 ^ 23 :=
    (sum_count_le_sp res hres_inj hres_lt).trans_lt ((scalar_cap k hk1 hk7 t ht).trans (by decide))
  have h2z : (∑ c ∈ range sz, (count q B0 logBin k (res c) (k * origin + t) : ℤ)) < (2 ^ 23 : ℤ) := by exact_mod_cast h2
  linarith

theorem eval_sum_cast {q : ℕ} (G : GroupSpec q) (sgn : ℕ → ℤ) (k : ℕ) {M : ℕ} (hM : M = 2 ^ lenBits k) :
    ∑ c ∈ range G.size, (sgn c : ZMod M) *
      (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M) =
    ∑ t ∈ range (len k),
      ((∑ c ∈ range G.size, sgn c * (count q B0 logBin k (G.res c) (k * origin + t) : ℤ)) : ZMod M) *
        ((2 ^ 24 : ℕ) : ZMod M) ^ t := by
  have hM' : M = 2 ^ (24 * len k) := hM; subst hM'
  have h1 : ∀ c ∈ range G.size,
      (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod (2 ^ (24 * len k))) =
      ∑ t ∈ range (len k), ((count q B0 logBin k (G.res c) (k * origin + t) : ℕ) : ZMod (2 ^ (24 * len k))) *
        ((2 ^ 24 : ℕ) : ZMod (2 ^ (24 * len k))) ^ t := fun c hc => by
    rw [eval_mod_pow_eq_sum]; apply Finset.sum_congr rfl; intro t _
    rw [tp_coeff G B0 _ k c t (mem_range.mp hc), count_shift logBin atom_ge_origin]
  rw [Finset.sum_congr rfl fun c hc => by rw [h1 c hc]]
  simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro c _
  simp only [Int.cast_natCast]; ring

theorem hcov_k (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (i : ℕ) (hi : i < nodes) :
    4 * (start + i) + 1 - k * origin ≤ len k ∨ k * (topBin - origin) < len k := by
  interval_cases k
  · exact Or.inr (by decide)
  all_goals exact Or.inl (by simp only [start, nodes, origin, len] at hi ⊢; omega)

theorem stride_step_M {q sz k m n nd M1 M96 z : ℕ}
    (hk : 1 ≤ k) (hb : blocks ≤ 7000000) (hrange : start + nd ≤ blocks)
    (hnodes : nd + 1 ≤ 7000000) (hdeg : nd ≤ 2 ^ deg)
    (hs : k ≤ 4 * start) (hn : n ≤ 25000000)
    (hM1 : M1 = 2 ^ m) (hm : m = 24 * n) (hM96 : M96 = 2 ^ (96 * nd))
    (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hcov : ∀ i < nd, 4 * (start + i) + 1 - k * origin ≤ n ∨ k * (topBin - origin) < n)
    (hbd : ∀ t < n, |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| < (2 ^ 23 : ℤ))
    (hz : ((z : ℕ) : ZMod M1) =
      ∑ t ∈ range n, ((∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)) : ZMod M1) *
        ((2 ^ 24 : ℕ) : ZMod M1) ^ t) :
    ((O08DStride4Fast.stride4Let start nd deg (k * origin) k 0 n (md (24 * n) (Nat.add z (ones 24 n * 2 ^ 23))) : ℕ) : ZMod M96) -
        ((stride4 start nd blocks deg (k * origin) k 0 (ones 24 n * 2 ^ 23) : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) *
        (∑ i ∈ range nd, ((rowLoGen q B0 logBin k (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) ∧
    ((O08DStride4Fast.stride4Let start nd deg (k * origin) 0 k n (md (24 * n) (Nat.add z (ones 24 n * 2 ^ 23))) : ℕ) : ZMod M96) -
        ((stride4 start nd blocks deg (k * origin) 0 k (ones 24 n * 2 ^ 23) : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) *
        (∑ i ∈ range nd, ((rowHiGen q B0 logBin k (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) := by
  subst hm; subst hM1; subst hM96
  exact O08DStride4Fast.stride4Let_unbias_sub_cast (blocks := blocks) hk hb hrange hnodes hdeg hs hn
    logBin res sgn atom_ge_origin atom_le_topBin hcov hbd hz

theorem combine_M {q sz nd M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nd))
    (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    {biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
      bL1 bU1 bL2 bU2 bL3 bU3 bL4 bU4 bL5 bU5 bL6 bU6 bL7 bU7 : ℕ}
    (hbiasLo : ((biasLo : ℕ) : ZMod M96) =
      420 * bL1 - 210 * bU2 + 140 * bL3 - 105 * bU4 + 84 * bL5 - 70 * bU6 + 60 * bL7)
    (hbiasHi : ((biasHi : ℕ) : ZMod M96) =
      420 * bU1 - 210 * bL2 + 140 * bU3 - 105 * bL4 + 84 * bU5 - 70 * bL6 + 60 * bU7)
    (h1 : ((L1 : ℕ) : ZMod M96) - bL1 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 1 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U1 : ℕ) : ZMod M96) - bU1 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 1 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h2 : ((L2 : ℕ) : ZMod M96) - bL2 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 2 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U2 : ℕ) : ZMod M96) - bU2 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 2 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h3 : ((L3 : ℕ) : ZMod M96) - bL3 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 3 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U3 : ℕ) : ZMod M96) - bU3 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 3 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h4 : ((L4 : ℕ) : ZMod M96) - bL4 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 4 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U4 : ℕ) : ZMod M96) - bU4 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 4 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h5 : ((L5 : ℕ) : ZMod M96) - bL5 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 5 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U5 : ℕ) : ZMod M96) - bU5 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 5 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h6 : ((L6 : ℕ) : ZMod M96) - bL6 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 6 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U6 : ℕ) : ZMod M96) - bU6 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 6 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h7 : ((L7 : ℕ) : ZMod M96) - bL7 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 7 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U7 : ℕ) : ZMod M96) - bU7 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 7 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) :
    let p := combineNode nd biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
    ((p.1 : ℕ) : ZMod M96) = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((shortLoGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
    ((p.2 : ℕ) : ZMod M96) = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((shortHiGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  subst hM96; exact coord_combine_cast logBin res sgn hbiasLo hbiasHi h1 h2 h3 h4 h5 h6 h7

set_option maxHeartbeats 4000000 in
theorem coordStep_cast {q sz M1 M2 M3 M4 M5 M6 M7 M96 : ℕ} (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hsgn : ∀ c < sz, |sgn c| ≤ 1)
    (hres_inj : ∀ a < sz, ∀ b < sz, res a = res b → a = b)
    (hres_lt : ∀ c < sz, res c < q)
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6)
    (hM7 : M7 = 2 ^ lenBits 7) (hM96 : M96 = 2 ^ (96 * nodes))
    {b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (hb1 : b1 = ones 24 (len 1) * 2 ^ 23) (hb2 : b2 = ones 24 (len 2) * 2 ^ 23)
    (hb3 : b3 = ones 24 (len 3) * 2 ^ 23) (hb4 : b4 = ones 24 (len 4) * 2 ^ 23)
    (hb5 : b5 = ones 24 (len 5) * 2 ^ 23) (hb6 : b6 = ones 24 (len 6) * 2 ^ 23)
    (hb7 : b7 = ones 24 (len 7) * 2 ^ 23)
    {z1 z2 z3 z4 z5 z6 z7 : ℕ}
    (hz1 : ((z1 : ℕ) : ZMod M1) = ∑ t ∈ range (len 1), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 1 (res c) (1 * origin + t) : ℤ)) : ZMod M1) * ((2 ^ 24 : ℕ) : ZMod M1) ^ t)
    (hz2 : ((z2 : ℕ) : ZMod M2) = ∑ t ∈ range (len 2), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 2 (res c) (2 * origin + t) : ℤ)) : ZMod M2) * ((2 ^ 24 : ℕ) : ZMod M2) ^ t)
    (hz3 : ((z3 : ℕ) : ZMod M3) = ∑ t ∈ range (len 3), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 3 (res c) (3 * origin + t) : ℤ)) : ZMod M3) * ((2 ^ 24 : ℕ) : ZMod M3) ^ t)
    (hz4 : ((z4 : ℕ) : ZMod M4) = ∑ t ∈ range (len 4), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 4 (res c) (4 * origin + t) : ℤ)) : ZMod M4) * ((2 ^ 24 : ℕ) : ZMod M4) ^ t)
    (hz5 : ((z5 : ℕ) : ZMod M5) = ∑ t ∈ range (len 5), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 5 (res c) (5 * origin + t) : ℤ)) : ZMod M5) * ((2 ^ 24 : ℕ) : ZMod M5) ^ t)
    (hz6 : ((z6 : ℕ) : ZMod M6) = ∑ t ∈ range (len 6), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 6 (res c) (6 * origin + t) : ℤ)) : ZMod M6) * ((2 ^ 24 : ℕ) : ZMod M6) ^ t)
    (hz7 : ((z7 : ℕ) : ZMod M7) = ∑ t ∈ range (len 7), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 7 (res c) (7 * origin + t) : ℤ)) : ZMod M7) * ((2 ^ 24 : ℕ) : ZMod M7) ^ t) :
    let p := coordStep b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7
    ((p.1 : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nodes, ((shortLoGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
    ((p.2 : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nodes, ((shortHiGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  subst hb1; subst hb2; subst hb3; subst hb4; subst hb5; subst hb6; subst hb7
  unfold coordStep coordStepG coordStepPhaseG stride4PhaseLet; simp only [bindN_eq, Nat.sub_zero, Nat.add_zero]
  have s1 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM1 rfl hM96 res sgn (hcov_k 1 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz1
  have s2 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM2 rfl hM96 res sgn (hcov_k 2 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz2
  have s3 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM3 rfl hM96 res sgn (hcov_k 3 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz3
  have s4 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM4 rfl hM96 res sgn (hcov_k 4 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz4
  have s5 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM5 rfl hM96 res sgn (hcov_k 5 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz5
  have s6 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM6 rfl hM96 res sgn (hcov_k 6 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz6
  have s7 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM7 rfl hM96 res sgn (hcov_k 7 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz7
  exact combine_M hM96 res sgn (biasLo_cast hM96.dvd) (biasHi_cast hM96.dvd) s1 s2 s3 s4 s5 s6 s7

def stepL (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : ℕ × ℕ :=
  bindLW (extractLeafWin mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7)
    (finishLeafWin m96 ones96 ramp96 fMasks)

private theorem withCtx {P : Prop}
    (h : ∀ M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7,
      M1 = 2 ^ lenBits 1 → M2 = 2 ^ lenBits 2 → M3 = 2 ^ lenBits 3 → M4 = 2 ^ lenBits 4 →
      M5 = 2 ^ lenBits 5 → M6 = 2 ^ lenBits 6 → M7 = 2 ^ lenBits 7 →
      mLow = mW_ext → winMask = mR_ext →
      bb1 = bV 1 → bb2 = bV 2 → bb3 = bV 3 → bb4 = bV 4 → bb5 = bV 5 → bb6 = bV 6 → bb7 = bV 7 → P) : P :=
  h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

abbrev sumK {q : ℕ} (G : GroupSpec q) (k M : ℕ) (sgnF : ℕ → ℤ) : ZMod M :=
  ∑ c ∈ range G.size, (sgnF c : ZMod M) *
    (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)

abbrev tPair {q : ℕ} (G : GroupSpec q) (M96 : ℕ) (sgnF : ℕ → ℤ) (lo hi : ℕ) : Prop :=
  ((lo : ℕ) : ZMod M96) = ∑ c ∈ range G.size, (sgnF c : ZMod M96) * ∑ i ∈ range nodes, ((shortLoGen q B0 logBin (G.res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
  ((hi : ℕ) : ZMod M96) = ∑ c ∈ range G.size, (sgnF c : ZMod M96) * ∑ i ∈ range nodes, ((shortHiGen q B0 logBin (G.res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i

theorem mkLaneS {q M96 M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7 blkV : ℕ}
    {L : List (ℕ × ℕ)} (G : GroupSpec q)
    (hM96 : M96 = 2 ^ (96 * nodes))
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (hmLow : mLow = mW_ext) (hwinMask : winMask = mR_ext)
    (hbV1 : bb1 = bV 1) (hbV2 : bb2 = bV 2) (hbV3 : bb3 = bV 3) (hbV4 : bb4 = bV 4)
    (hbV5 : bb5 = bV 5) (hbV6 : bb6 = bV 6) (hbV7 : bb7 = bV 7)
    (hblk : blkV = packPairs (96 * nodes) L) (i : ℕ) (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1)
    {z1 z2 z3 z4 z5 z6 z7 : ℕ}
    (hz1 : ((z1 : ℕ) : ZMod M1) = sumK G 1 M1 sgnF)
    (hz2 : ((z2 : ℕ) : ZMod M2) = sumK G 2 M2 sgnF)
    (hz3 : ((z3 : ℕ) : ZMod M3) = sumK G 3 M3 sgnF)
    (hz4 : ((z4 : ℕ) : ZMod M4) = sumK G 4 M4 sgnF)
    (hz5 : ((z5 : ℕ) : ZMod M5) = sumK G 5 M5 sgnF)
    (hz6 : ((z6 : ℕ) : ZMod M6) = sumK G 6 M6 sgnF)
    (hz7 : ((z7 : ℕ) : ZMod M7) = sumK G 7 M7 sgnF)
    (hi : i < L.length)
    (hp : getP L i = stepL m96D.1 ones96D.1 ramp96D.1 fMasksD.1 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7 z1 z2 z3 z4 z5 z6 z7) :
    tPair G M96 sgnF (blkL blkV i) (blkH blkV i) := by
  have hbp := blkP_cast hM96 hblk hi
  rw [hp] at hbp; unfold stepL at hbp; simp only [bindLW_eq] at hbp
  have hfe := finishLeafWin_extract_cast hM96 hmLow hwinMask m96D.2 ones96D.2 fMasksD.2 ramp96D_eq bb1 bb2 bb3 bb4 bb5 bb6 bb7 z1 z2 z3 z4 z5 z6 z7
  have hcs := coordStep_cast G.res sgnF hsgn G.res_inj G.res_lt hM1 hM2 hM3 hM4 hM5 hM6 hM7 hM96 hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7
    (hz1.trans (eval_sum_cast G sgnF 1 hM1)) (hz2.trans (eval_sum_cast G sgnF 2 hM2))
    (hz3.trans (eval_sum_cast G sgnF 3 hM3)) (hz4.trans (eval_sum_cast G sgnF 4 hM4))
    (hz5.trans (eval_sum_cast G sgnF 5 hM5)) (hz6.trans (eval_sum_cast G sgnF 6 hM6))
    (hz7.trans (eval_sum_cast G sgnF 7 hM7))
  exact ⟨hbp.1.trans (hfe.1.trans hcs.1), hbp.2.trans (hfe.2.trans hcs.2)⟩

theorem shortBox_abs_q (q phi : ℕ) (hphi : q.totient = phi)
    (hfit : (phi : ℤ) * (1089 * (((4 * (start + nodes) + 1) * (4 * (start + nodes) + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ))
    (k : ℕ) (hk : k < nodes) (a : ℕ) :
    |(q.totient : ℤ) * shortLoGen q B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
    |(q.totient : ℤ) * shortHiGen q B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := by
  rw [hphi]
  have hfit_k : (phi : ℤ) * (1089 * (((4 * (start + k) + 1) * (4 * (start + k) + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ) := by
    have hm : (4 * (start + k) + 1) * (4 * (start + k) + 7) * capVal ≤ (4 * (start + nodes) + 1) * (4 * (start + nodes) + 7) * capVal :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have hmz : (((4 * (start + k) + 1) * (4 * (start + k) + 7) * capVal : ℕ) : ℤ) ≤ (((4 * (start + nodes) + 1) * (4 * (start + nodes) + 7) * capVal : ℕ) : ℤ) := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℤ) phi]
  apply shortBox_abs_of_scalar logBin hfit_k atom_ge_origin
  intro m hm1 hm7 t ht
  by_cases h1 : m = 1
  · subst h1
    by_cases hlt : t < len 1
    · exact scalar_cap 1 (by decide) (by decide) t hlt
    · rw [sp_coeff, count_shift logBin atom_ge_origin, Nat.one_mul,
          count_zero_of_gt logBin atom_le_topBin (by simp only [len, origin, topBin] at hlt ⊢; omega)]
      decide
  · have hlt : t < len m := by
      interval_cases m
      · exact absurd rfl h1
      all_goals (simp only [len, start, nodes, origin] at hk ht ⊢; omega)
    exact scalar_cap m hm1 hm7 t hlt

def runSDirect (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (x : ℕ) : List (ℕ × ℕ) :=
  bindN mW_ext fun mLow =>
  bindN mR_ext fun winMask =>
  bindN (bV 1) fun b1 => bindN (bV 2) fun b2 => bindN (bV 3) fun b3 =>
  bindN (bV 4) fun b4 => bindN (bV 5) fun b5 => bindN (bV 6) fun b6 => bindN (bV 7) fun b7 =>
  chain7 (fun N => natOps N) lenBits x fun v1 v2 v3 v4 v5 v6 v7 =>
  let lp := stepL m96 ones96 ramp96 fMasks mLow winMask b1 b2 b3 b4 b5 b6 b7
  bindP (lp v1 v2 v3 v4 v5 v6 v7) fun p0 => [p0]

def runQiDirect (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  bindN mW_ext fun mLow =>
  bindN mR_ext fun winMask =>
  bindN (bV 1) fun b1 => bindN (bV 2) fun b2 => bindN (bV 3) fun b3 =>
  bindN (bV 4) fun b4 => bindN (bV 5) fun b5 => bindN (bV 6) fun b6 => bindN (bV 7) fun b7 =>
  chain7 (fun N => qiOps (natOps N)) lenBits x fun v1 v2 v3 v4 v5 v6 v7 =>
  let lp := stepL m96 ones96 ramp96 fMasks mLow winMask b1 b2 b3 b4 b5 b6 b7
  bindP (lp v1.1 v2.1 v3.1 v4.1 v5.1 v6.1 v7.1) fun p0 =>
  bindP (lp v1.2 v2.2 v3.2 v4.2 v5.2 v6.2 v7.2) fun p1 => [p0, p1]

def runQwDirect (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  bindN mW_ext fun mLow =>
  bindN mR_ext fun winMask =>
  bindN (bV 1) fun b1 => bindN (bV 2) fun b2 => bindN (bV 3) fun b3 =>
  bindN (bV 4) fun b4 => bindN (bV 5) fun b5 => bindN (bV 6) fun b6 => bindN (bV 7) fun b7 =>
  chain7 (fun N => qwOps (natOps N)) lenBits x fun v1 v2 v3 v4 v5 v6 v7 =>
  let lp := stepL m96 ones96 ramp96 fMasks mLow winMask b1 b2 b3 b4 b5 b6 b7
  bindP (lp v1.1 v2.1 v3.1 v4.1 v5.1 v6.1 v7.1) fun p0 =>
  bindP (lp v1.2 v2.2 v3.2 v4.2 v5.2 v6.2 v7.2) fun p1 => [p0, p1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem sound_S {q M96 : ℕ} (G : GroupSpec q) (hM96 : M96 = 2 ^ (96 * nodes))
    (sgn0 : ℕ → ℤ) (hsgn0 : ∀ c < G.size, |sgn0 c| ≤ 1)
    (x : ℕ) (blkW : ℕ) (hblk : blkW = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 x))
    (hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : ZMod M), z = (x : ZMod M) ^ k → z = sumK G k M sgn0) :
    tPair G M96 sgn0 (blkL blkW 0) (blkH blkW 0) := by
  apply withCtx; intro M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7
  unfold runSDirect at hblk; simp only [bindN_eq] at hblk
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hch1, hch2, hch3, hch4, hch5, hch6, hch7, heq⟩ :=
    chain7_ex (Y := fun M => ZMod M) (fun N => natOps N) (fun M => fun z : ℕ => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGood hM) x hM1 hM2 hM3 hM4 hM5 hM6 hM7 _
  rw [heq] at hblk; simp only [bindP_eq] at hblk
  rw [← hmLow, ← hwinMask, ← hbV1, ← hbV2, ← hbV3, ← hbV4, ← hbV5, ← hbV6, ← hbV7] at hblk
  have hvk1 := hx 1 M1 (by decide) (by decide) hM1 _ hch1
  have hvk2 := hx 2 M2 (by decide) (by decide) hM2 _ hch2
  have hvk3 := hx 3 M3 (by decide) (by decide) hM3 _ hch3
  have hvk4 := hx 4 M4 (by decide) (by decide) hM4 _ hch4
  have hvk5 := hx 5 M5 (by decide) (by decide) hM5 _ hch5
  have hvk6 := hx 6 M6 (by decide) (by decide) hM6 _ hch6
  have hvk7 := hx 7 M7 (by decide) (by decide) hM7 _ hch7
  have mL := mkLaneS G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7 hblk
  exact mL 0 sgn0 hsgn0 hvk1 hvk2 hvk3 hvk4 hvk5 hvk6 hvk7 (by change 0 < 1; decide) rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem sound_Qi {q M96 : ℕ} (G : GroupSpec q) (hM96 : M96 = 2 ^ (96 * nodes))
    (sgn0 sgn1 : ℕ → ℤ) (hsgn0 : ∀ c < G.size, |sgn0 c| ≤ 1) (hsgn1 : ∀ c < G.size, |sgn1 c| ≤ 1)
    (x : ℕ × ℕ) (blkW : ℕ) (hblk : blkW = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 x))
    (hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (ZMod M)), z = castI (fun z : ℕ => (z : ZMod M)) x ^ k → z.re = sumK G k M sgn0 ∧ z.im = sumK G k M sgn1) :
    tPair G M96 sgn0 (blkL blkW 0) (blkH blkW 0) ∧ tPair G M96 sgn1 (blkL blkW 1) (blkH blkW 1) := by
  apply withCtx; intro M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7
  unfold runQiDirect at hblk; simp only [bindN_eq] at hblk
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hch1, hch2, hch3, hch4, hch5, hch6, hch7, heq⟩ :=
    chain7_ex (Y := fun M => Qi (ZMod M)) (fun N => qiOps (natOps N)) (fun M => castI (fun z : ℕ => (z : ZMod M))) lenBits dec7_lenBits (fun N M hM => qiGood (natGood hM)) x hM1 hM2 hM3 hM4 hM5 hM6 hM7 _
  rw [heq] at hblk; simp only [bindP_eq] at hblk
  rw [← hmLow, ← hwinMask, ← hbV1, ← hbV2, ← hbV3, ← hbV4, ← hbV5, ← hbV6, ← hbV7] at hblk
  have hvk1 := hx 1 M1 (by decide) (by decide) hM1 _ hch1
  have hvk2 := hx 2 M2 (by decide) (by decide) hM2 _ hch2
  have hvk3 := hx 3 M3 (by decide) (by decide) hM3 _ hch3
  have hvk4 := hx 4 M4 (by decide) (by decide) hM4 _ hch4
  have hvk5 := hx 5 M5 (by decide) (by decide) hM5 _ hch5
  have hvk6 := hx 6 M6 (by decide) (by decide) hM6 _ hch6
  have hvk7 := hx 7 M7 (by decide) (by decide) hM7 _ hch7
  have mL := mkLaneS G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7 hblk
  exact ⟨mL 0 sgn0 hsgn0 hvk1.1 hvk2.1 hvk3.1 hvk4.1 hvk5.1 hvk6.1 hvk7.1 (by change 0 < 2; decide) rfl,
    mL 1 sgn1 hsgn1 hvk1.2 hvk2.2 hvk3.2 hvk4.2 hvk5.2 hvk6.2 hvk7.2 (by change 1 < 2; decide) rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem sound_Qw {q M96 : ℕ} (G : GroupSpec q) (hM96 : M96 = 2 ^ (96 * nodes))
    (sgn0 sgn1 : ℕ → ℤ) (hsgn0 : ∀ c < G.size, |sgn0 c| ≤ 1) (hsgn1 : ∀ c < G.size, |sgn1 c| ≤ 1)
    (x : ℕ × ℕ) (blkW : ℕ) (hblk : blkW = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 x))
    (hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qw (ZMod M)), z = castW (fun z : ℕ => (z : ZMod M)) x ^ k → z.re = sumK G k M sgn0 ∧ z.im = sumK G k M sgn1) :
    tPair G M96 sgn0 (blkL blkW 0) (blkH blkW 0) ∧ tPair G M96 sgn1 (blkL blkW 1) (blkH blkW 1) := by
  apply withCtx; intro M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7
  unfold runQwDirect at hblk; simp only [bindN_eq] at hblk
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hch1, hch2, hch3, hch4, hch5, hch6, hch7, heq⟩ :=
    chain7_ex (Y := fun M => Qw (ZMod M)) (fun N => qwOps (natOps N)) (fun M => castW (fun z : ℕ => (z : ZMod M))) lenBits dec7_lenBits (fun N M hM => qwGood (natGood hM)) x hM1 hM2 hM3 hM4 hM5 hM6 hM7 _
  rw [heq] at hblk; simp only [bindP_eq] at hblk
  rw [← hmLow, ← hwinMask, ← hbV1, ← hbV2, ← hbV3, ← hbV4, ← hbV5, ← hbV6, ← hbV7] at hblk
  have hvk1 := hx 1 M1 (by decide) (by decide) hM1 _ hch1
  have hvk2 := hx 2 M2 (by decide) (by decide) hM2 _ hch2
  have hvk3 := hx 3 M3 (by decide) (by decide) hM3 _ hch3
  have hvk4 := hx 4 M4 (by decide) (by decide) hM4 _ hch4
  have hvk5 := hx 5 M5 (by decide) (by decide) hM5 _ hch5
  have hvk6 := hx 6 M6 (by decide) (by decide) hM6 _ hch6
  have hvk7 := hx 7 M7 (by decide) (by decide) hM7 _ hch7
  have mL := mkLaneS G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7 hblk
  exact ⟨mL 0 sgn0 hsgn0 hvk1.1 hvk2.1 hvk3.1 hvk4.1 hvk5.1 hvk6.1 hvk7.1 (by change 0 < 2; decide) rfl,
    mL 1 sgn1 hsgn1 hvk1.2 hvk2.2 hvk3.2 hvk4.2 hvk5.2 hvk6.2 hvk7.2 (by change 1 < 2; decide) rfl⟩

abbrev t0Q2 : ℕ := 1213620384194389502722119

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem table0_d2_ok : allRange 8 254 0 (fun i =>
    Nat.ble (Nat.mul 2 (table0 (Nat.add i 1)).1) (Nat.add (table0 i).1 (table0 (Nat.add i 2)).1) &&
    Nat.ble (Nat.add (table0 i).1 (table0 (Nat.add i 2)).1) (Nat.add (Nat.mul 2 (table0 (Nat.add i 1)).1) t0Q2)) = true := by decide +kernel

theorem table0_conv (i : ℕ) (hi : i < 254) :
    2 * (table0 (i + 1)).1 ≤ (table0 i).1 + (table0 (i + 2)).1 := by
  have h := (allRange_eq 8 254 0 _ (by decide)).mp table0_d2_ok i hi
  rw [Nat.zero_add, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h; exact h.1

theorem table0_quad (i : ℕ) (hi : i < 254) :
    (table0 i).1 + (table0 (i + 2)).1 ≤ 2 * (table0 (i + 1)).1 + t0Q2 := by
  have h := (allRange_eq 8 254 0 _ (by decide)).mp table0_d2_ok i hi
  rw [Nat.zero_add, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h; exact h.2

abbrev linL : ℕ := 128
abbrev nLin : ℕ := 37726
abbrev nBlks : ℕ := 295
abbrev dBlks : ℕ := 9
abbrev rampD : ℕ := 7
abbrev linAtS (linW lastV k : ℕ) : ℕ := linAt linL nLin linW lastV k
abbrev blkFitS (linW b : ℕ) : Bool := blkFit linL nLin linW b
abbrev buildLinTabS (linW lastV : ℕ) : ℕ := buildLinTab linL nLin nBlks dBlks rampD linW lastV

abbrev chkBlkS (qMulV cMulV E E0 phi regW loLineW hiLineW b : ℕ) : Bool :=
  let fwq := Nat.mul FW qMulV
  let D := Nat.mul fwq 2
  let c1 := Nat.mul (420 * 1 * R0) fwq
  let c4c1p := Nat.mul (4 * c1) phi
  let c3 := Nat.mul (420 * 1 * phiWheel) cMulV
  let c420fp := Nat.mul (Nat.mul 420 fwq) phi
  let c420sfp := Nat.mul (Nat.mul (420 * 1) fwq) phi
  chkBlkG 1 2 4 1 8 t0Q2 15 start linL nLin (fun q => (anchor q).1) (fun i => (table0 i).1)
    c1 c4c1p c3 c420fp c420sfp (Nat.mul 2 E) (Nat.sub E E0) (Nat.mul D B86) D regW loLineW hiLineW b

def chkChunkS (d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ) : Bool :=
  chkChunkG 1 2 4 1 8 t0Q2 15 start linL nLin (fun q => (anchor q).1) (fun i => (table0 i).1)
    d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW

theorem chkChunkS_elim {d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ}
    (hcnt : cnt ≤ 2 ^ d) (h : chkChunkS d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW = true) :
    ∀ b, st ≤ b → b < st + cnt → chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true :=
  chkChunkG_elim hcnt h

def chkLastS (qMulV cMulV E E0 phi regW lastLoV lastHiV : ℕ) : Bool :=
  bindN (nodeX nLin) fun l =>
  bindN (nodeX (Nat.add nLin 1)) fun u =>
  let dL := Nat.div l B0
  let dU := Nat.div u B0
  if Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU then false else
  let w := if Nat.ble (10 ^ 10) l then l else 10 ^ 10
  let v := if Nat.ble u (10 ^ 11) then u else 10 ^ 11
  bindN (sqrtInit w) fun sq =>
  if !(Nat.ble (Nat.mul sq sq) w && Nat.blt w (Nat.mul (sq + 1) (sq + 1))) then false else
  let jL := Nat.mul 4 (Nat.add start nLin)
  let jU := Nat.add jL 4
  let jS := Nat.mul 2 (Nat.div jL 1)
  let jUS := Nat.mul 2 (Nat.div jU 1)
  let rL := unpackRegFrom regW dL
  let rU := unpackRegFrom regW dU
  let cLo := Nat.add (Nat.mul l (Nat.mul (Nat.sub jS R0) rL.il)) rL.oHiNeg
  let cHi := Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add jUS 1) R0) rU.iu)) rU.oLoNeg
  Nat.blt lastLoV O08DCompare.half && Nat.blt lastHiV O08DCompare.half &&
  okLoOne 1 2 qMulV cMulV E E0 phi v sq cLo rL.nz rL.sumLogNz jL lastLoV &&
  okHiOne 1 2 qMulV cMulV E E0 phi w sq cHi rU.nz rU.sumLogNz jU lastHiV

theorem okLoS_sound {q qMulV cMulV E E0 phi regW k linL : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : O08DIntegerNode.qMul q = qMulV) (hcM : O08DIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hk : k < nodes - 1) (_hd1 : 39 ≤ nodeX k / B0) (_hd2 : nodeX k / B0 ≤ 405)
    (hce : ∀ j, R0 ≤ j → O08DScale17Edges.logBin (nodeX k) = j →
      ceLoF k = ((Nat.add (Nat.mul (nodeX k) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX k / B0)).il)) (unpackRegFrom regW (nodeX k / B0)).oHiNeg : ℕ) : ℤ))
    (hnz : nzF k = (unpackRegFrom regW (nodeX k / B0)).nz)
    (hsl : slF k = (unpackRegFrom regW (nodeX k / B0)).sumLogNz)
    (hok : okLoOne 1 2 qMulV cMulV E E0 phi (min (nodeX (k + 1)) (10 ^ 11)) (Nat.sqrt (max (nodeX k) (10 ^ 10)))
      (Nat.add (Nat.mul (nodeX k) (Nat.mul (Nat.sub (2 * ((4 * (start + k)) / 1)) R0) (unpackRegFrom regW (nodeX k / B0)).il)) (unpackRegFrom regW (nodeX k / B0)).oHiNeg)
      (unpackRegFrom regW (nodeX k / B0)).nz (unpackRegFrom regW (nodeX k / B0)).sumLogNz (4 * (start + k)) linL = true) :
    targetLo 1 2 q E E0 (4 * (start + k)) (nzF k) (slF k) (nodeX (k + 1)) (nodeX k) (ceLoF k) ≤ (linL : ℤ) - (2 ^ 86 : ℤ) := by
  have hk' : k < nodes := by omega
  have hjS_eq : 2 * ((4 * (start + k)) / 1) = 8 * (start + k) := by omega
  have hjS : R0 ≤ 8 * (start + k) := by dsimp only [R0, start]; omega
  have hlog : O08DScale17Edges.logBin (nodeX k) = 8 * (start + k) := logBin17_nodeX hk'
  rw [hjS_eq] at hok
  rw [hce _ hjS hlog, hnz, hsl]
  exact okLoOne_arith (by decide) hphi hqM hcM hqMp hok

theorem okHiS_sound {q qMulV cMulV E E0 phi regW k linH : ℕ}
    {nzF slF : ℕ → ℕ} {ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : O08DIntegerNode.qMul q = qMulV) (hcM : O08DIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hk : k < nodes - 1) (_hd1 : 39 ≤ nodeX (k + 1) / B0) (_hd2 : nodeX (k + 1) / B0 ≤ 405)
    (hce : ∀ j, R0 ≤ j → O08DScale17Edges.logBin (nodeX (k + 1)) = j →
      ceHiF (k + 1) = ((Nat.add (Nat.mul (nodeX (k + 1)) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX (k + 1) / B0)).iu)) (unpackRegFrom regW (nodeX (k + 1) / B0)).oLoNeg : ℕ) : ℤ))
    (hnz : nzF (k + 1) = (unpackRegFrom regW (nodeX (k + 1) / B0)).nz)
    (hsl : slF (k + 1) = (unpackRegFrom regW (nodeX (k + 1) / B0)).sumLogNz)
    (hok : okHiOne 1 2 qMulV cMulV E E0 phi (max (nodeX k) (10 ^ 10)) (Nat.sqrt (max (nodeX k) (10 ^ 10)))
      (Nat.add (Nat.mul (nodeX (k + 1)) (Nat.mul (Nat.sub (Nat.add (2 * ((4 * (start + (k + 1))) / 1)) 1) R0) (unpackRegFrom regW (nodeX (k + 1) / B0)).iu)) (unpackRegFrom regW (nodeX (k + 1) / B0)).oLoNeg)
      (unpackRegFrom regW (nodeX (k + 1) / B0)).nz (unpackRegFrom regW (nodeX (k + 1) / B0)).sumLogNz (4 * (start + (k + 1))) linH = true) :
    (linH : ℤ) - (2 ^ 86 : ℤ) ≤ targetHi 1 2 q E E0 (4 * (start + (k + 1))) (nzF (k + 1)) (slF (k + 1)) (nodeX k) (ceHiF (k + 1)) := by
  have hk' : k + 1 < nodes := by omega
  have hjS_eq : 2 * ((4 * (start + (k + 1))) / 1) = 8 * (start + (k + 1)) := by omega
  have hjS : R0 ≤ 8 * (start + (k + 1)) := by dsimp only [R0, start]; omega
  have hlog : O08DScale17Edges.logBin (nodeX (k + 1)) = 8 * (start + (k + 1)) := logBin17_nodeX hk'
  rw [hjS_eq] at hok
  rw [hce _ hjS hlog, hnz, hsl]
  exact okHiOne_arith (by decide) hphi hqM hcM hqMp hok

theorem chkBlkS_sound {q qMulV cMulV E E0 phi regW loLineW hiLineW b : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : O08DIntegerNode.qMul q = qMulV) (hcM : O08DIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX i / B0 → nodeX i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → O08DScale17Edges.logBin (nodeX i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX i / B0)).il)) (unpackRegFrom regW (nodeX i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → O08DScale17Edges.logBin (nodeX i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX i / B0)).iu)) (unpackRegFrom regW (nodeX i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX i / B0)).sumLogNz)
    (_hb : b < nBlks) (hok : chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true) :
    blkFitS loLineW b = true ∧ blkFitS hiLineW b = true ∧
    ∀ r < min linL (nLin - b * linL),
      targetLo 1 2 q E E0 (4 * (start + (b * linL + r))) (nzF (b * linL + r)) (slF (b * linL + r)) (nodeX (b * linL + r + 1)) (nodeX (b * linL + r)) (ceLoF (b * linL + r))
        ≤ (linBlk loLineW b r : ℤ) - (2 ^ 86 : ℤ) ∧
      (linBlk hiLineW b r : ℤ) - (2 ^ 86 : ℤ)
        ≤ targetHi 1 2 q E E0 (4 * (start + (b * linL + r + 1))) (nzF (b * linL + r + 1)) (slF (b * linL + r + 1)) (nodeX (b * linL + r)) (ceHiF (b * linL + r + 1)) := by
  have hg := chkBlkG_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) table0_conv table0_quad hok
  refine ⟨hg.1, hg.2.1, fun r hr => ?_⟩
  obtain ⟨hdL1, hdL2, hdU1, hdU2, hLo, hHi⟩ := hg.2.2 r hr
  set k := b * linL + r
  have hk_lt : k < nodes - 1 := by
    have hlt_sub : r < nLin - b * linL := lt_of_lt_of_le hr (Nat.min_le_right _ _)
    have h1 : k < nLin := Nat.add_lt_of_lt_sub' hlt_sub
    exact h1.trans (by decide : nLin < nodes - 1)
  have hl_eq : O08DEdgeTable.ceilProd (anchor (4 * (start + k) / 256)).1 (table0 (4 * (start + k) % 256)).1 = nodeX k := by rfl
  have hjU_eq : 4 * (start + k) + 4 = 4 * (start + (k + 1)) := by ring
  have hu_eq : O08DEdgeTable.ceilProd (anchor ((4 * (start + k) + 4) / 256)).1 (table0 ((4 * (start + k) + 4) % 256)).1 = nodeX (k + 1) := by
    rw [hjU_eq]; rfl
  rw [hl_eq] at hdL1 hdL2 hLo hHi
  rw [hu_eq] at hdU1 hdU2 hLo hHi
  have hrk := hreg k hdL1 hdL2
  have hrk1 := hreg (k + 1) hdU1 hdU2
  refine ⟨okLoS_sound hphi hqM hcM hqMp hk_lt hdL1 hdL2 hrk.1 hrk.2.2.1 hrk.2.2.2 ?_,
          okHiS_sound hphi hqM hcM hqMp hk_lt hdU1 hdU2 hrk1.2.1 hrk1.2.2.1 hrk1.2.2.2 ?_⟩
  · exact hLo
  · rw [hjU_eq] at hHi; exact hHi

theorem chkLastS_sound {q qMulV cMulV E E0 phi regW lastLoV lastHiV : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : O08DIntegerNode.qMul q = qMulV) (hcM : O08DIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX i / B0 → nodeX i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → O08DScale17Edges.logBin (nodeX i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX i / B0)).il)) (unpackRegFrom regW (nodeX i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → O08DScale17Edges.logBin (nodeX i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX i / B0)).iu)) (unpackRegFrom regW (nodeX i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX i / B0)).sumLogNz)
    (hok : chkLastS qMulV cMulV E E0 phi regW lastLoV lastHiV = true) :
    lastLoV < O08DCompare.half ∧ lastHiV < O08DCompare.half ∧
    targetLo 1 2 q E E0 (4 * (start + nLin)) (nzF nLin) (slF nLin) (nodeX (nLin + 1)) (nodeX nLin) (ceLoF nLin)
      ≤ (lastLoV : ℤ) - (2 ^ 86 : ℤ) ∧
    (lastHiV : ℤ) - (2 ^ 86 : ℤ)
      ≤ targetHi 1 2 q E E0 (4 * (start + (nLin + 1))) (nzF (nLin + 1)) (slF (nLin + 1)) (nodeX nLin) (ceHiF (nLin + 1)) := by
  unfold chkLastS at hok; simp only [bindN_eq] at hok
  set l := nodeX nLin; set u := nodeX (Nat.add nLin 1)
  set dL := Nat.div l B0; set dU := Nat.div u B0
  have hd_ok : (Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU) = false := by
    cases hc : (Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU); rfl; simp [hc] at hok
  rw [hd_ok] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hdL1 : 39 ≤ dL := by by_contra hc; have : Nat.blt dL 39 = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdL2 : dL ≤ 405 := by by_contra hc; have : Nat.blt 405 dL = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdU1 : 39 ≤ dU := by by_contra hc; have : Nat.blt dU 39 = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdU2 : dU ≤ 405 := by by_contra hc; have : Nat.blt 405 dU = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  set w := if Nat.ble (10 ^ 10) l then l else 10 ^ 10
  set v := if Nat.ble u (10 ^ 11) then u else 10 ^ 11
  have hw_eq : w = max (nodeX nLin) (10 ^ 10) := by
    dsimp only [w, l]; by_cases h : 10 ^ 10 ≤ nodeX nLin
    · rw [ite_eq_left (Nat.ble_eq.mpr h), max_eq_left h]
    · have hbf : Nat.ble (10 ^ 10) (nodeX nLin) = false := by cases hc : Nat.ble (10 ^ 10) (nodeX nLin); rfl; exact absurd (Nat.ble_eq.mp hc) h
      rw [ite_eq_right (by rw [hbf]; decide), max_eq_right (Nat.le_of_not_ge h)]
  have hv_eq : v = min (nodeX (nLin + 1)) (10 ^ 11) := by
    dsimp only [v, u]; by_cases h : nodeX (nLin + 1) ≤ 10 ^ 11
    · rw [ite_eq_left (Nat.ble_eq.mpr h), min_eq_left h]
    · have hbf : Nat.ble (nodeX (nLin + 1)) (10 ^ 11) = false := by cases hc : Nat.ble (nodeX (nLin + 1)) (10 ^ 11); rfl; exact absurd (Nat.ble_eq.mp hc) h
      rw [ite_eq_right (by rw [hbf]; decide), min_eq_right (Nat.le_of_not_ge h)]
  set sq := sqrtInit w
  have hsq_chk : Nat.ble (Nat.mul sq sq) w = true ∧ Nat.blt w (Nat.mul (sq + 1) (sq + 1)) = true := by
    cases hc : (Nat.ble (Nat.mul sq sq) w && Nat.blt w (Nat.mul (sq + 1) (sq + 1)))
    · rw [hc] at hok; simp at hok
    · exact Bool.and_eq_true_iff.mp hc
  rw [Bool.and_eq_true_iff.mpr hsq_chk] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  have hsq_eq : sq = Nat.sqrt (max (nodeX nLin) (10 ^ 10)) := by
    rw [← hw_eq]; exact Nat.eq_sqrt.mpr ⟨Nat.ble_eq.mp hsq_chk.1, Nat.blt_eq.mp hsq_chk.2⟩
  have hjU_eq : Nat.add (Nat.mul 4 (Nat.add start nLin)) 4 = 4 * (start + (nLin + 1)) := by change 4 * (start + nLin) + 4 = _; ring
  have hk_lt : nLin < nodes - 1 := by decide
  obtain ⟨⟨⟨hl, hh⟩, hL⟩, hH⟩ := hok
  have hrL := hreg nLin hdL1 hdL2
  have hrU := hreg (nLin + 1) hdU1 hdU2
  exact ⟨Nat.blt_eq.mp hl, Nat.blt_eq.mp hh,
    okLoS_sound hphi hqM hcM hqMp hk_lt hdL1 hdL2 hrL.1 hrL.2.2.1 hrL.2.2.2 (by rw [← hsq_eq, ← hv_eq]; exact hL),
    okHiS_sound hphi hqM hcM hqMp hk_lt hdU1 hdU2 hrU.2.1 hrU.2.2.1 hrU.2.2.2 (by rw [← hsq_eq, ← hw_eq, ← hjU_eq]; exact hH)⟩

abbrev LinSpec (q E E0 loLineW hiLineW lastLoV lastHiV : ℕ) (nzF slF : ℕ → ℕ) (ceLoF ceHiF : ℕ → ℤ) : Prop :=
  (buildLinTab linL nLin nBlks dBlks rampD loLineW lastLoV = packed 96 (nodes - 1) (linAtS loLineW lastLoV)) ∧
  (buildLinTab linL nLin nBlks dBlks rampD hiLineW lastHiV = packed 96 (nodes - 1) (linAtS hiLineW lastHiV)) ∧
  (∀ k < nodes - 1, linAtS loLineW lastLoV k < O08DCompare.half) ∧
  (∀ k < nodes - 1, linAtS hiLineW lastHiV k < O08DCompare.half) ∧
  (∀ k < nodes - 1, targetLo 1 2 q E E0 (4 * (start + k)) (nzF k) (slF k) (nodeX (k + 1)) (nodeX k) (ceLoF k) ≤ (linAtS loLineW lastLoV k : ℤ) - (2 ^ 86 : ℤ)) ∧
  (∀ k < nodes - 1, (linAtS hiLineW lastHiV k : ℤ) - (2 ^ 86 : ℤ) ≤ targetHi 1 2 q E E0 (4 * (start + (k + 1))) (nzF (k + 1)) (slF (k + 1)) (nodeX k) (ceHiF (k + 1)))

theorem linSpecS {q qMulV cMulV E E0 phi regW loLineW hiLineW lastLoV lastHiV : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : O08DIntegerNode.qMul q = qMulV) (hcM : O08DIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX i / B0 → nodeX i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → O08DScale17Edges.logBin (nodeX i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX i / B0)).il)) (unpackRegFrom regW (nodeX i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → O08DScale17Edges.logBin (nodeX i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX i / B0)).iu)) (unpackRegFrom regW (nodeX i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX i / B0)).sumLogNz)
    (hblks : ∀ b < nBlks, chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true)
    (hlast_ok : chkLastS qMulV cMulV E E0 phi regW lastLoV lastHiV = true) :
    LinSpec q E E0 loLineW hiLineW lastLoV lastHiV nzF slF ceLoF ceHiF := by
  have hbs : ∀ b < nBlks, _ := fun b hb => chkBlkS_sound hphi hqM hcM hqMp hreg hb (hblks b hb)
  have hfitL : ∀ b < nBlks, blkFitS loLineW b = true := fun b hb => (hbs b hb).1
  have hfitH : ∀ b < nBlks, blkFitS hiLineW b = true := fun b hb => (hbs b hb).2.1
  have hlast := chkLastS_sound hphi hqM hcM hqMp hreg hlast_ok
  refine ⟨buildLinTab_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfitL,
    buildLinTab_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfitH,
    fun k hk => linAt_lt_half (by decide) (by decide) hfitL hlast.1 hk,
    fun k hk => linAt_lt_half (by decide) (by decide) hfitH hlast.2.1 hk,
    fun k hk => ?_, fun k hk => ?_⟩
  · unfold linAtS linAt
    by_cases hkl : k < nLin
    · rw [ite_eq_left hkl]
      have hb : k / linL < nBlks := by dsimp only [nBlks, linL, nLin] at hkl ⊢; omega
      have hdm : (k / linL) * linL + k % linL = k := by
        have := Nat.div_add_mod k linL; rw [Nat.mul_comm] at this; exact this
      have hr : k % linL < min linL (nLin - (k / linL) * linL) := by
        have h1 : k % linL < linL := Nat.mod_lt k (by decide); omega
      have h := ((hbs (k / linL) hb).2.2 (k % linL) hr).1
      rwa [hdm] at h
    · rw [ite_eq_right hkl]
      have heq : k = nLin := by dsimp only [nLin, nodes] at hkl hk ⊢; omega
      subst heq; exact hlast.2.2.1
  · unfold linAtS linAt
    by_cases hkl : k < nLin
    · rw [ite_eq_left hkl]
      have hb : k / linL < nBlks := by dsimp only [nBlks, linL, nLin] at hkl ⊢; omega
      have hdm : (k / linL) * linL + k % linL = k := by
        have := Nat.div_add_mod k linL; rw [Nat.mul_comm] at this; exact this
      have hr : k % linL < min linL (nLin - (k / linL) * linL) := by
        have h1 : k % linL < linL := Nat.mod_lt k (by decide); omega
      have h := ((hbs (k / linL) hb).2.2 (k % linL) hr).2
      rwa [hdm] at h
    · rw [ite_eq_right hkl]
      have heq : k = nLin := by dsimp only [nLin, nodes] at hkl hk ⊢; omega
      subst heq; exact hlast.2.2.2




/-! ### Shared Mod* evaluation & soundness helpers -/

def ex1 (m b v : ℕ) : ℕ × ℕ := extractK1G (4 * start) origin (len 1) m b v
def exK (m w b k v : ℕ) : LevelWin := extractKG (4 * start) origin m w b k (len k) v

def finLo (lw : LeafWin) : ℕ := finishLeafWinLoG nodes (4 * start) origin (len 2) (len 4) (len 6) biasLoPack.1 m96D.1 ones96D.1 ramp96D.1 (fastLetChunks 14 3 0) lw
def finHi (lw : LeafWin) : ℕ := finishLeafWinHiG nodes (4 * start) origin (len 3) (len 5) (len 7) biasHiPack.1 m96D.1 ones96D.1 ramp96D.1 (fastLetChunks 14 3 0) lw

def finChunk (g : ℕ → LeafWin) (a m : ℕ) : List (ℕ × ℕ) := mkList a m fun i => let lw := g i; (finLo lw, finHi lw)

theorem fLo {l : List (ℕ × ℕ)} {g : ℕ → LeafWin} {a m : ℕ} (j : ℕ) (hl : l = finChunk g a m) (hj : j < m := by decide) :
    g1 l j = finLo (g (a + j)) := by dsimp only [g1]; rw [hl, finChunk, mkList_getD _ a m _ j hj]

theorem fHi {l : List (ℕ × ℕ)} {g : ℕ → LeafWin} {a m : ℕ} (j : ℕ) (hl : l = finChunk g a m) (hj : j < m := by decide) :
    g2 l j = finHi (g (a + j)) := by dsimp only [g2]; rw [hl, finChunk, mkList_getD _ a m _ j hj]

def runLW {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x : α) : List LeafWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 =>
  step1 o lenBits x fun v1 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 1))) fun b1 =>
  bindList bindPZ (mkList 0 d fun i => ex1 mL b1 (get v1 i)) fun c1 =>
  step2 o lenBits x fun v2 t2_3 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b2 2 (get v2 i)) fun l2 =>
  step3 o lenBits x t2_3 fun v3 t3_5 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 3))) fun b3 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b3 3 (get v3 i)) fun l3 =>
  step4 o lenBits t2_3 fun v4 t4_7 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 4))) fun b4 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b4 4 (get v4 i)) fun l4 =>
  step5 o lenBits t2_3 t3_5 fun v5 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 5))) fun b5 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b5 5 (get v5 i)) fun l5 =>
  step67 o lenBits t3_5 t4_7 fun v6 v7 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 6))) fun b6 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b6 6 (get v6 i)) fun l6 =>
  bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 7))) fun b7 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b7 7 (get v7 i)) fun l7 =>
  mkList 0 d fun i => mergeLevels (c1.getD i (0, 0)) (l2.getD i zeroL1) (l3.getD i zeroL1) (l4.getD i zeroL1) (l5.getD i zeroL1) (l6.getD i zeroL1) (l7.getD i zeroL1)

theorem runLW_ex {α : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops α) (c : ∀ M, α → Y M) (hg : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M))
    (d : ℕ) (get : α → ℕ → ℕ) (x : α) {M1 M2 M3 M4 M5 M6 M7 : ℕ}
    (h1 : M1 = 2 ^ lenBits 1) (h2 : M2 = 2 ^ lenBits 2) (h3 : M3 = 2 ^ lenBits 3)
    (h4 : M4 = 2 ^ lenBits 4) (h5 : M5 = 2 ^ lenBits 5) (h6 : M6 = 2 ^ lenBits 6) (h7 : M7 = 2 ^ lenBits 7) :
    ∃ v1 v2 v3 v4 v5 v6 v7 : α,
      c M1 v1 = c M1 x ^ 1 ∧ c M2 v2 = c M2 x ^ 2 ∧ c M3 v3 = c M3 x ^ 3 ∧ c M4 v4 = c M4 x ^ 4 ∧
      c M5 v5 = c M5 x ^ 5 ∧ c M6 v6 = c M6 x ^ 6 ∧ c M7 v7 = c M7 x ^ 7 ∧
      ∀ i < d, (runLW o d get x).getD i dLW =
        extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7)
          (get v1 i) (get v2 i) (get v3 i) (get v4 i) (get v5 i) (get v6 i) (get v7 i) := by
  generalize hr0 : runLW o d get x = r0
  have hr : r0 = runLW o d get x := hr0.symm
  unfold runLW at hr; simp only [bindZ_eq] at hr
  obtain ⟨v1, hc1, he1⟩ := step1_ex (Y := Y) o c lenBits hg x h1 _
  rw [he1] at hr; simp only [bindList_eq _ bindPZ_eq, bindList_eq _ bindL1_eq] at hr
  obtain ⟨v2, t2_3, hc2, ht2, he2⟩ := step2_ex (Y := Y) o c lenBits dec7_lenBits hg x h2 _
  rw [he2] at hr
  obtain ⟨v3, t3_5, hc3, ht3, he3⟩ := step3_ex (Y := Y) o c lenBits dec7_lenBits hg x t2_3 ht2 h3 _
  rw [he3] at hr
  obtain ⟨v4, t4_7, hc4, ht4, he4⟩ := step4_ex (Y := Y) o c lenBits dec7_lenBits hg x t2_3 ht2 h4 _
  rw [he4] at hr
  obtain ⟨v5, hc5, he5⟩ := step5_ex (Y := Y) o c lenBits dec7_lenBits hg x t2_3 t3_5 ht2 ht3 h5 _
  rw [he5] at hr
  obtain ⟨v6, v7, hc6, hc7, he67⟩ := step67_ex_poly (Y := Y) o c lenBits dec7_lenBits hg x t3_5 t4_7 ht3 ht4 h6 h7
  rw [he67] at hr
  rw [ones_shiftRight (by decide : len 1 ≤ len 2), ones_shiftRight (by decide : len 3 ≤ len 2),
      ones_shiftRight (by decide : len 4 ≤ len 2), ones_shiftRight (by decide : len 5 ≤ len 2),
      ones_shiftRight (by decide : len 6 ≤ len 2), ones_shiftRight (by decide : len 7 ≤ len 2), shl23_eq] at hr
  refine ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, fun i hi => ?_⟩
  rw [hr]; simp only [mkList_getD _ 0 d _ i hi, Nat.zero_add]
  dsimp only [ex1, exK, extractLeafWin]; exact mergeLevels_extract_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

def runS1 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x : α) : List (ℕ × ℕ) :=
  bindZ mW_ext fun mL => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 =>
  step1 o lenBits x fun v1 => mkList 0 d fun i => ex1 mL b1 (get v1 i)

def runS2 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x : α) : α × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 =>
  step2 o lenBits x fun v2 t2_3 => (t2_3, mkList 0 d fun i => exK mL wM b2 2 (get v2 i))

def runS3 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x t2_3 : α) : α × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 =>
  step3 o lenBits x t2_3 fun v3 t3_5 => (t3_5, mkList 0 d fun i => exK mL wM b3 3 (get v3 i))

def runS2Half {β : Type} (so : ℕ → Ops β) (d : ℕ) (sget : β → ℕ → ℕ) (sqVal : β) : β × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 =>
  (so (lenBits 2)).bind sqVal fun v => ((so (lenBits 3)).red v, mkList 0 d fun i => exK mL wM b2 2 (sget v i))

def runS3Half {α β : Type} (o : ℕ → Ops α) (so : ℕ → Ops β) (d : ℕ) (sget : β → ℕ → ℕ) (x : α) (mVal : α → β) : β × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 =>
  (o (lenBits 3)).bind ((o (lenBits 3)).red x) fun x1_3 =>
  (so (lenBits 3)).bind (mVal x1_3) fun v => ((so (lenBits 5)).red v, mkList 0 d fun i => exK mL wM b3 3 (sget v i))

def runS47 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (t2_3 t3_5 : α) : List LeafWinB :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 4)) 23) fun b4 =>
  bindZ (Nat.shiftRight b4 (Nat.mul 24 (len 4 - len 5))) fun b5 =>
  bindZ (Nat.shiftRight b4 (Nat.mul 24 (len 4 - len 6))) fun b6 =>
  bindZ (Nat.shiftRight b4 (Nat.mul 24 (len 4 - len 7))) fun b7 =>
  chain7B3 o lenBits t2_3 t3_5 fun v4 v5 v6 v7 =>
  mkList 0 d fun i => extractLeafWinBG (4 * start) origin (len 4) (len 5) (len 6) (len 7) mL wM b4 b5 b6 b7 (get v4 i) (get v5 i) (get v6 i) (get v7 i)

theorem mkTPair {q M96 M1 M2 M3 M4 M5 M6 M7 lo hi : ℕ} (G : GroupSpec q)
    (hM96 : M96 = 2 ^ (96 * nodes))
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1)
    (lw : LeafWin) {z1 z2 z3 z4 z5 z6 z7 : ℕ}
    (hz1 : ((z1 : ℕ) : ZMod M1) = sumK G 1 M1 sgnF) (hz2 : ((z2 : ℕ) : ZMod M2) = sumK G 2 M2 sgnF)
    (hz3 : ((z3 : ℕ) : ZMod M3) = sumK G 3 M3 sgnF) (hz4 : ((z4 : ℕ) : ZMod M4) = sumK G 4 M4 sgnF)
    (hz5 : ((z5 : ℕ) : ZMod M5) = sumK G 5 M5 sgnF) (hz6 : ((z6 : ℕ) : ZMod M6) = sumK G 6 M6 sgnF)
    (hz7 : ((z7 : ℕ) : ZMod M7) = sumK G 7 M7 sgnF)
    (hlw : lw = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) z1 z2 z3 z4 z5 z6 z7)
    (hlo : lo = finLo lw) (hhi : hi = finHi lw) :
    tPair G M96 sgnF lo hi := by
  have hfl : ∀ z < 2 ^ (96 * (3 * 2 ^ 14)), fastLetChunks 14 3 0 z = O08DStride4Fast.fastLet 96 z deg 1 0 :=
    fun z hz => fastLetChunks_eq (by decide) hz
  have hlo' : lo = (finishLeafWin m96D.1 ones96D.1 ramp96D.1 (fastMasksAux 96 deg 1) lw).1 :=
    hlo.trans (finishLeafWinLoG_eq (by decide) ones96D.2 hfl lw)
  have hhi' : hi = (finishLeafWin m96D.1 ones96D.1 ramp96D.1 (fastMasksAux 96 deg 1) lw).2 :=
    hhi.trans (finishLeafWinHiG_eq (by decide) ones96D.2 hfl lw)
  rw [hlw] at hlo' hhi'
  have hfe := finishLeafWin_extract_cast hM96 rfl rfl m96D.2 ones96D.2 rfl (ramp96D_eq.trans (by rw [fMasksD.2])) (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) z1 z2 z3 z4 z5 z6 z7
  have hcs := coordStep_cast G.res sgnF hsgn G.res_inj G.res_lt hM1 hM2 hM3 hM4 hM5 hM6 hM7 hM96 rfl rfl rfl rfl rfl rfl rfl
    (hz1.trans (eval_sum_cast G sgnF 1 hM1)) (hz2.trans (eval_sum_cast G sgnF 2 hM2))
    (hz3.trans (eval_sum_cast G sgnF 3 hM3)) (hz4.trans (eval_sum_cast G sgnF 4 hM4))
    (hz5.trans (eval_sum_cast G sgnF 5 hM5)) (hz6.trans (eval_sum_cast G sgnF 6 hM6))
    (hz7.trans (eval_sum_cast G sgnF 7 hM7))
  exact ⟨by rw [hlo']; exact hfe.1.trans hcs.1, by rw [hhi']; exact hfe.2.trans hcs.2⟩

/-! ### CP10 helpers for q=92 -/

abbrev CP (M : ℕ) (x : X10T ℕ) : CycP 10 (ZMod M) := cast11 (fun z : ℕ => (z : ZMod M)) x

def cpS1 (x : X10T ℕ) : List (ℕ × ℕ) :=
  bindZ mW_ext fun mL => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 => mkList 0 10 fun r => ex1 mL b1 (md (lenBits 1) (get10 x r))

def cpSqT (k kr : ℕ) (f : ℕ → ℕ) (a m : ℕ) : List (ℕ × LevelWin) :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len k)) 23) fun bk =>
  bindZ (md (lenBits k) (polySqNat 10 f 10)) fun p =>
  mkList a m fun r => bindZ (cycPSqCoord (lenBits k) 10 f p r) fun v => (md (lenBits kr) v, exK mL wM bk k v)

def cpMlT (k kr : ℕ) (f g : ℕ → ℕ) (a m : ℕ) : List (ℕ × LevelWin) :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len k)) 23) fun bk =>
  bindZ (md (lenBits k) (polyMulNat 10 f g 10)) fun p =>
  mkList a m fun r => bindZ (cycPMulCoord (lenBits k) 10 f g p r) fun v => (md (lenBits kr) v, exK mL wM bk k v)

def cpMlL (k : ℕ) (f g : ℕ → ℕ) (a m : ℕ) : List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len k)) 23) fun bk =>
  bindZ (md (lenBits k) (polyMulNat 10 f g 10)) fun p =>
  mkList a m fun r => exK mL wM bk k (cycPMulCoord (lenBits k) 10 f g p r)

def cpSqL (k : ℕ) (f : ℕ → ℕ) (a m : ℕ) : List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len k)) 23) fun bk =>
  bindZ (md (lenBits k) (polySqNat 10 f 10)) fun p =>
  mkList a m fun r => exK mL wM bk k (cycPSqCoord (lenBits k) 10 f p r)

def cpS7 (t35 t47 : ℕ → ℕ) : List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 7)) 23) fun b7 =>
  bindZ (md (lenBits 7) (polyMulNat 10 (fun i => md (lenBits 7) (t35 i)) t47 10)) fun p7 =>
  mkList 0 10 fun r => exK mL wM b7 7 (cycPMulCoord (lenBits 7) 10 (fun i => md (lenBits 7) (t35 i)) t47 p7 r)

theorem cpSqT_getD {l : List (ℕ × LevelWin)} {k kr : ℕ} {f : ℕ → ℕ} {a m j : ℕ} (hl : l = cpSqT k kr f a m) (hj : j < m) :
    (l.getD j (0, zeroL1)).1 = md (lenBits kr) (cycPSqCoord (lenBits k) 10 f (md (lenBits k) (polySqNat 10 f 10)) (a + j)) ∧
    (l.getD j (0, zeroL1)).2 = exK mW_ext mR_ext (bV k) k (cycPSqCoord (lenBits k) 10 f (md (lenBits k) (polySqNat 10 f 10)) (a + j)) := by
  have h : l.getD j (0, zeroL1) = (md (lenBits kr) (cycPSqCoord (lenBits k) 10 f (md (lenBits k) (polySqNat 10 f 10)) (a + j)), exK mW_ext mR_ext (bV k) k (cycPSqCoord (lenBits k) 10 f (md (lenBits k) (polySqNat 10 f 10)) (a + j))) := by
    rw [hl]; unfold cpSqT; simp only [bindZ_eq]; rw [shl23_eq, mkList_getD _ a m _ j hj]
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem cpMlT_getD {l : List (ℕ × LevelWin)} {k kr : ℕ} {f g : ℕ → ℕ} {a m j : ℕ} (hl : l = cpMlT k kr f g a m) (hj : j < m) :
    (l.getD j (0, zeroL1)).1 = md (lenBits kr) (cycPMulCoord (lenBits k) 10 f g (md (lenBits k) (polyMulNat 10 f g 10)) (a + j)) ∧
    (l.getD j (0, zeroL1)).2 = exK mW_ext mR_ext (bV k) k (cycPMulCoord (lenBits k) 10 f g (md (lenBits k) (polyMulNat 10 f g 10)) (a + j)) := by
  have h : l.getD j (0, zeroL1) = (md (lenBits kr) (cycPMulCoord (lenBits k) 10 f g (md (lenBits k) (polyMulNat 10 f g 10)) (a + j)), exK mW_ext mR_ext (bV k) k (cycPMulCoord (lenBits k) 10 f g (md (lenBits k) (polyMulNat 10 f g 10)) (a + j))) := by
    rw [hl]; unfold cpMlT; simp only [bindZ_eq]; rw [shl23_eq, mkList_getD _ a m _ j hj]
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem cpMlL_getD {l : List LevelWin} {k : ℕ} {f g : ℕ → ℕ} {a m j : ℕ} (hl : l = cpMlL k f g a m) (hj : j < m) :
    l.getD j zeroL1 = exK mW_ext mR_ext (bV k) k (cycPMulCoord (lenBits k) 10 f g (md (lenBits k) (polyMulNat 10 f g 10)) (a + j)) := by
  rw [hl]; unfold cpMlL; simp only [bindZ_eq]; rw [shl23_eq, mkList_getD _ a m _ j hj]

theorem cpSqL_getD {l : List LevelWin} {k : ℕ} {f : ℕ → ℕ} {a m j : ℕ} (hl : l = cpSqL k f a m) (hj : j < m) :
    l.getD j zeroL1 = exK mW_ext mR_ext (bV k) k (cycPSqCoord (lenBits k) 10 f (md (lenBits k) (polySqNat 10 f 10)) (a + j)) := by
  rw [hl]; unfold cpSqL; simp only [bindZ_eq]; rw [shl23_eq, mkList_getD _ a m _ j hj]

theorem cp_chain_ex (x : X10T ℕ) (s1 : List (ℕ × ℕ)) (s7 : List LevelWin)
    (t23 t35 t47 : ℕ → ℕ) (l2 l3 l4 l5 l6 : ℕ → LevelWin) {M1 M2 M3 M4 M5 M6 M7 : ℕ}
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (hs1 : s1 = cpS1 x)
    (h2 : ∀ r < 10, t23 r = md (lenBits 3) (cycPSqCoord (lenBits 2) 10 (get10 x) (md (lenBits 2) (polySqNat 10 (get10 x) 10)) r) ∧ l2 r = exK mW_ext mR_ext (bV 2) 2 (cycPSqCoord (lenBits 2) 10 (get10 x) (md (lenBits 2) (polySqNat 10 (get10 x) 10)) r))
    (h3 : ∀ r < 10, t35 r = md (lenBits 5) (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 x i)) t23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 x i)) t23 10)) r) ∧ l3 r = exK mW_ext mR_ext (bV 3) 3 (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 x i)) t23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 x i)) t23 10)) r))
    (h4 : ∀ r < 10, t47 r = md (lenBits 7) (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (t23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (t23 i)) 10)) r) ∧ l4 r = exK mW_ext mR_ext (bV 4) 4 (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (t23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (t23 i)) 10)) r))
    (h5 : ∀ r < 10, l5 r = exK mW_ext mR_ext (bV 5) 5 (cycPMulCoord (lenBits 5) 10 (fun i => md (lenBits 5) (t23 i)) t35 (md (lenBits 5) (polyMulNat 10 (fun i => md (lenBits 5) (t23 i)) t35 10)) r))
    (h6 : ∀ r < 10, l6 r = exK mW_ext mR_ext (bV 6) 6 (cycPSqCoord (lenBits 6) 10 (fun i => md (lenBits 6) (t35 i)) (md (lenBits 6) (polySqNat 10 (fun i => md (lenBits 6) (t35 i)) 10)) r))
    (hs7 : s7 = cpS7 t35 t47) :
    ∃ v1 v2 v3 v4 v5 v6 v7 : ℕ → ℕ,
      (∀ r (hr : r < 10), ((v1 r : ℕ) : ZMod M1) = (CP M1 x ^ 1).val ⟨r, hr⟩) ∧
      (∀ r (hr : r < 10), ((v2 r : ℕ) : ZMod M2) = (CP M2 x ^ 2).val ⟨r, hr⟩) ∧
      (∀ r (hr : r < 10), ((v3 r : ℕ) : ZMod M3) = (CP M3 x ^ 3).val ⟨r, hr⟩) ∧
      (∀ r (hr : r < 10), ((v4 r : ℕ) : ZMod M4) = (CP M4 x ^ 4).val ⟨r, hr⟩) ∧
      (∀ r (hr : r < 10), ((v5 r : ℕ) : ZMod M5) = (CP M5 x ^ 5).val ⟨r, hr⟩) ∧
      (∀ r (hr : r < 10), ((v6 r : ℕ) : ZMod M6) = (CP M6 x ^ 6).val ⟨r, hr⟩) ∧
      (∀ r (hr : r < 10), ((v7 r : ℕ) : ZMod M7) = (CP M7 x ^ 7).val ⟨r, hr⟩) ∧
      (∀ r < 10, mergeLevels (s1.getD r (0, 0)) (l2 r) (l3 r) (l4 r) (l5 r) (l6 r) (s7.getD r zeroL1) =
        extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (v1 r) (v2 r) (v3 r) (v4 r) (v5 r) (v6 r) (v7 r)) := by
  let v1 r := md (lenBits 1) (get10 x r)
  let v2 r := cycPSqCoord (lenBits 2) 10 (get10 x) (md (lenBits 2) (polySqNat 10 (get10 x) 10)) r
  let v3 r := cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 x i)) t23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 x i)) t23 10)) r
  let v4 r := cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (t23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (t23 i)) 10)) r
  let v5 r := cycPMulCoord (lenBits 5) 10 (fun i => md (lenBits 5) (t23 i)) t35 (md (lenBits 5) (polyMulNat 10 (fun i => md (lenBits 5) (t23 i)) t35 10)) r
  let v6 r := cycPSqCoord (lenBits 6) 10 (fun i => md (lenBits 6) (t35 i)) (md (lenBits 6) (polySqNat 10 (fun i => md (lenBits 6) (t35 i)) 10)) r
  let v7 r := cycPMulCoord (lenBits 7) 10 (fun i => md (lenBits 7) (t35 i)) t47 (md (lenBits 7) (polyMulNat 10 (fun i => md (lenBits 7) (t35 i)) t47 10)) r
  have hv1 : ∀ r (hr : r < 10), ((v1 r : ℕ) : ZMod M1) = (CP M1 x ^ 1).val ⟨r, hr⟩ := fun r hr => by
    rw [pow_one]; exact (md_cast hM1.dvd _).trans (get10_cast x r hr)
  have hv2 : ∀ M, M ∣ 2 ^ lenBits 2 → ∀ r (hr : r < 10), ((v2 r : ℕ) : ZMod M) = (CP M x ^ 2).val ⟨r, hr⟩ := fun M hM r hr => by
    exact cycPSqCoord_cast hM (get10 x) (CP M x) (fun i hi => get10_cast x i hi) ⟨r, hr⟩
  have ht2 : ∀ M, M ∣ 2 ^ lenBits 3 → ∀ r (hr : r < 10), ((t23 r : ℕ) : ZMod M) = (CP M x ^ 2).val ⟨r, hr⟩ := fun M hM r hr => by
    rw [(h2 r hr).1, md_cast hM]; exact hv2 M (dvd_pow_of_le hM dec7_lenBits.2.1) r hr
  have hv3 : ∀ M, M ∣ 2 ^ lenBits 3 → ∀ r (hr : r < 10), ((v3 r : ℕ) : ZMod M) = (CP M x ^ 3).val ⟨r, hr⟩ := fun M hM r hr => by
    rw [show CP M x ^ 3 = CP M x * CP M x ^ 2 by ring]
    exact cycPMulCoord_cast hM _ t23 _ _ (fun i hi => by rw [md_cast hM]; exact get10_cast x i hi) (ht2 M hM) ⟨r, hr⟩
  have ht3 : ∀ M, M ∣ 2 ^ lenBits 5 → ∀ r (hr : r < 10), ((t35 r : ℕ) : ZMod M) = (CP M x ^ 3).val ⟨r, hr⟩ := fun M hM r hr => by
    rw [(h3 r hr).1, md_cast hM]; exact hv3 M (dvd_pow_of_le hM (dec7_lenBits.2.2.2.1.trans dec7_lenBits.2.2.1)) r hr
  have hv4 : ∀ M, M ∣ 2 ^ lenBits 4 → ∀ r (hr : r < 10), ((v4 r : ℕ) : ZMod M) = (CP M x ^ 4).val ⟨r, hr⟩ := fun M hM r hr => by
    rw [show CP M x ^ 4 = (CP M x ^ 2) ^ 2 by ring]
    exact cycPSqCoord_cast hM _ _ (fun i hi => by rw [md_cast hM]; exact ht2 M (dvd_pow_of_le hM dec7_lenBits.2.2.1) i hi) ⟨r, hr⟩
  have ht4 : ∀ M, M ∣ 2 ^ lenBits 7 → ∀ r (hr : r < 10), ((t47 r : ℕ) : ZMod M) = (CP M x ^ 4).val ⟨r, hr⟩ := fun M hM r hr => by
    rw [(h4 r hr).1, md_cast hM]; exact hv4 M (dvd_pow_of_le hM (dec7_lenBits.2.2.2.2.2.trans (dec7_lenBits.2.2.2.2.1.trans dec7_lenBits.2.2.2.1))) r hr
  have hv5 : ∀ r (hr : r < 10), ((v5 r : ℕ) : ZMod M5) = (CP M5 x ^ 5).val ⟨r, hr⟩ := fun r hr => by
    rw [show CP M5 x ^ 5 = CP M5 x ^ 2 * CP M5 x ^ 3 by ring]
    exact cycPMulCoord_cast hM5.dvd _ t35 _ _ (fun i hi => by rw [md_cast hM5.dvd]; exact ht2 M5 (dvd_pow_of_le hM5.dvd (dec7_lenBits.2.2.2.1.trans dec7_lenBits.2.2.1)) i hi) (ht3 M5 hM5.dvd) ⟨r, hr⟩
  have hv6 : ∀ r (hr : r < 10), ((v6 r : ℕ) : ZMod M6) = (CP M6 x ^ 6).val ⟨r, hr⟩ := fun r hr => by
    rw [show CP M6 x ^ 6 = (CP M6 x ^ 3) ^ 2 by ring]
    exact cycPSqCoord_cast hM6.dvd _ _ (fun i hi => by rw [md_cast hM6.dvd]; exact ht3 M6 (dvd_pow_of_le hM6.dvd dec7_lenBits.2.2.2.2.1) i hi) ⟨r, hr⟩
  have hv7 : ∀ r (hr : r < 10), ((v7 r : ℕ) : ZMod M7) = (CP M7 x ^ 7).val ⟨r, hr⟩ := fun r hr => by
    rw [show CP M7 x ^ 7 = CP M7 x ^ 3 * CP M7 x ^ 4 by ring]
    exact cycPMulCoord_cast hM7.dvd _ t47 _ _ (fun i hi => by rw [md_cast hM7.dvd]; exact ht3 M7 (dvd_pow_of_le hM7.dvd (dec7_lenBits.2.2.2.2.2.trans dec7_lenBits.2.2.2.2.1)) i hi) (ht4 M7 hM7.dvd) ⟨r, hr⟩
  refine ⟨v1, v2, v3, v4, v5, v6, v7, hv1, hv2 M2 hM2.dvd, hv3 M3 hM3.dvd, hv4 M4 hM4.dvd, hv5, hv6, hv7, fun r hr => ?_⟩
  rw [hs1, hs7, (h2 r hr).2, (h3 r hr).2, (h4 r hr).2, h5 r hr, h6 r hr]
  unfold cpS1 cpS7 ex1 exK extractLeafWin; simp only [bindZ_eq]; rw [shl23_eq, shl23_eq, mkList_getD _ 0 10 _ r hr, mkList_getD _ 0 10 _ r hr, Nat.zero_add]
  exact mergeLevels_extract_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end
end O08DHist16
