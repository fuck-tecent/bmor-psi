import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseA2Core2

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer
open Task4791Edges Task4791Bridge
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt transpose_eq)
theorem low_packed_eq2 (w n : ℕ) (f : ℕ → ℕ) :
    Low43.HistLanes.packed w n f = packed w n f := rfl
private theorem low_ones_eq2 (w n : ℕ) :
    Low43.HistLanes.ones w n = ones w n := rfl
theorem packed_concat_eq2 (w n1 n2 N : ℕ) (hN : n1 + n2 = N) (f : ℕ → ℕ) :
    packed w n1 f + (packed w n2 (fun i => f (n1 + i)) <<< (w * n1)) = packed w N f := by
  subst hN
  rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ n1)]
  exact (Cyclo43.Words.split (2 ^ w) n1 n2 f).symm
theorem packed_extract_lane {w n i : ℕ} (f : ℕ → ℕ) (hf : Fits w n f) (hi : i < n) :
    ((packed w n f >>> (w * i)) &&& ((1 <<< w) - 1)) = f i := by
  have hl := lane_word w n f hf hi
  rw [lane, ← Nat.and_two_pow_sub_one_eq_mod] at hl
  rw [Nat.one_shiftLeft]
  exact hl
def projR2MainGo (f b K k3 m3 k2 m2 k1 m1 k0 m0 hitsM outM x' : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc =>
    force acc fun acc =>
    force (groupGMP f b hitsM outM x' r) fun c =>
    force (scatter8Pre K k3 m3 k2 m2 k1 m1 k0 m0 c) fun s =>
      projR2MainGo f b K k3 m3 k2 m2 k1 m1 k0 m0 hitsM outM x' r (acc + (s <<< (8 * r)))
def projR2TailGo (f b baseR pat outT x' : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | t + 1, acc =>
    force acc fun acc =>
    force (groupGMP f b pat outT x' (baseR + t)) fun c =>
      projR2TailGo f b baseR pat outT x' t (acc + (c <<< (8 * (baseR + t))))
def projR2SBPre (W W' f b K k3 m3 k2 m2 k1 m1 k0 m0 pat hitsM outM outT : ℕ)
    (smWtoW' : List (ℕ × ℕ)) (cmW'to8f : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ :=
  force (if W = W' then x else applySpreadMasks smWtoW' x) fun x' =>
  force (projR2MainGo f b K k3 m3 k2 m2 k1 m1 k0 m0 hitsM outM x' 8 0) fun mAcc =>
  force (projR2TailGo f b (8 * K) pat outT x' (f - 8 * K) mAcc) fun tot =>
    if W' = 8 * f then tot else applyCompactMasks cmW'to8f tot
private theorem shl_packed_eq {w n s : ℕ} (f : ℕ → ℕ) :
    packed w n f <<< s = packed w n (fun i => f i <<< s) := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm, scale_pack]
  exact pack_congr w n fun _ _ => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
private theorem projR2MainGo_eq {W' f b K g : ℕ} (hf : 9 ≤ f) (hodd : f % 2 = 1) (hb : 0 < b)
    (hb128 : b < 128) (hKeq : K = f / 8) (hKle : K ≤ 13)
    (hWfb : f * b ≤ W') (hW8f : 8 * f ≤ W')
    (u len : ℕ → ℕ) (hlen : ∀ i < 2 ^ g, len i ≤ f * b) :
    let opW' := ones W' (2 ^ g)
    let trunc := (1 <<< W') - 1
    let pat := repeatBits f b opW'
    let hitsM := pat * ones 8 K
    let outM := opW' * ((1 <<< (8 * K)) - 1)
    let x' := packed W' (2 ^ g) (fun i => oddPayload (u i) (len i))
    ∀ R ≤ 8, ∀ acc : ℕ → ℕ,
      projR2MainGo f b K (opW' * (sKeep3 &&& trunc)) (opW' * (sMove3 &&& trunc))
        (opW' * (sKeep2 &&& trunc)) (opW' * (sMove2 &&& trunc))
        (opW' * (sKeep1 &&& trunc)) (opW' * (sMove1 &&& trunc))
        (opW' * (sKeep0 &&& trunc)) (opW' * (sMove0 &&& trunc))
        hitsM outM x' R (packed W' (2 ^ g) acc) =
      packed W' (2 ^ g) (fun i => acc i +
        ∑ r ∈ range R, packed 64 K (fun m => localCount f (u i) (len i) (8 * m + r)) * 2 ^ (8 * r)) := by
  dsimp only
  have hKpos : 0 < K := by omega
  have h8K : 8 * K < f := by omega
  have hWpos : 0 < W' := by omega
  have h64K : 64 * K ≤ W' := by omega
  intro R
  induction R with
  | zero => intro _ acc; simp [projR2MainGo]
  | succ R ih =>
    intro hR acc
    unfold projR2MainGo
    rw [force_eq, force_eq, force_eq]
    have hlast : 8 * (K - 1) + R < f := by omega
    rw [groupGMP_eq (by omega) hb hKpos h8K hlast hWfb hb128 u len hlen]
    have hcnt_fit : ∀ i < 2 ^ g, Fits 8 K (fun m => localCount f (u i) (len i) (8 * m + R)) := fun i hi m _ => by
      have hle := localCount_le (f := f) (u := u i) (len := len i) (r := 8 * m + R) (by omega)
      have hdiv : (len i + f - 1) / f ≤ b := by
        have hli := hlen i hi
        have hmul : b * f = f * b := Nat.mul_comm b f
        exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by omega)
      calc localCount f (u i) (len i) (8 * m + R) ≤ (len i + f - 1) / f := hle
        _ ≤ b := hdiv
        _ < 2 ^ 8 := by omega
    rw [scatter8Pre_eq hWpos hKle h64K _ hcnt_fit, shl_packed_eq, pack_add, ih (by omega)]
    refine pack_congr W' (2 ^ g) fun i _ => ?_
    rw [Finset.sum_range_succ, Nat.shiftLeft_eq]
    ring
private theorem sum_scatter8_eq (K : ℕ) (v : ℕ → ℕ) :
    (∑ r ∈ range 8, packed 64 K (fun m => v (8 * m + r)) * 2 ^ (8 * r)) =
      packed 8 (8 * K) v := by
  induction K with
  | zero => simp [packed, word]
  | succ K ih =>
    have hstep : ∀ r ∈ range 8,
        packed 64 (K + 1) (fun m => v (8 * m + r)) * 2 ^ (8 * r) =
        packed 64 K (fun m => v (8 * m + r)) * 2 ^ (8 * r) +
        v (8 * K + r) * (2 ^ 8) ^ (8 * K + r) := fun r _ => by
      unfold packed word
      rw [Finset.sum_range_succ, Nat.add_mul, Nat.mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; congr 1; congr 1; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih]
    rw [show 8 * (K + 1) = 8 * K + 8 by ring]
    unfold packed word
    rw [Finset.sum_range_add]
private theorem projR2TailGo_eq {W' f b K g : ℕ} (hf : 9 ≤ f) (hb : 0 < b) (hb128 : b < 128)
    (h8K : 8 * K < f) (hWfb : f * b ≤ W')
    (u len : ℕ → ℕ) (hlen : ∀ i < 2 ^ g, len i ≤ f * b) :
    let opW' := ones W' (2 ^ g)
    let pat := repeatBits f b opW'
    let outT := opW' * 255
    let x' := packed W' (2 ^ g) (fun i => oddPayload (u i) (len i))
    ∀ T, 8 * K + T ≤ f → ∀ acc : ℕ → ℕ,
      projR2TailGo f b (8 * K) pat outT x' T (packed W' (2 ^ g) acc) =
      packed W' (2 ^ g) (fun i => acc i +
        ∑ t ∈ range T, localCount f (u i) (len i) (8 * K + t) * (2 ^ 8) ^ (8 * K + t)) := by
  dsimp only
  intro T
  induction T with
  | zero => intro _ acc; simp [projR2TailGo]
  | succ T ih =>
    intro hT acc
    unfold projR2TailGo
    rw [force_eq, force_eq]
    have hpat1 : repeatBits f b (ones W' (2 ^ g)) = repeatBits f b (ones W' (2 ^ g)) * ones 8 1 := by
      have : ones 8 1 = 1 := by simp [ones_eq 8 1 (by decide), packed, word]
      rw [this, Nat.mul_one]
    have hout1 : ones W' (2 ^ g) * 255 = ones W' (2 ^ g) * ((1 <<< (8 * 1)) - 1) := by rfl
    have hgrp := groupGMP_eq (W := W') (f := f) (b := b) (K := 1) (n := 2 ^ g) (r := 8 * K + T)
      (by omega) hb (by decide : 0 < 1) (by omega : 8 * 1 < f)
      (by omega : 8 * (1 - 1) + (8 * K + T) < f) hWfb hb128 u len hlen
    dsimp only at hgrp
    rw [← hpat1, ← hout1] at hgrp
    rw [hgrp]
    have h1 : ∀ i, packed 8 1 (fun m => localCount f (u i) (len i) (8 * m + (8 * K + T))) =
        localCount f (u i) (len i) (8 * K + T) := fun i => by simp [packed, word]
    simp_rw [h1]
    rw [shl_packed_eq, pack_add, ih (by omega)]
    refine pack_congr W' (2 ^ g) fun i _ => ?_
    rw [Finset.sum_range_succ, Nat.shiftLeft_eq, ← pow_mul]
    ring
theorem projR2SBPre_eq {W W' f b g : ℕ} (hW : 0 < W) (hWW' : W ≤ W')
    (hf : 9 ≤ f) (hodd : f % 2 = 1) (hf105 : f ≤ 105)
    (hb : 0 < b) (hb128 : b < 128) (hWfb : f * b ≤ W') (hW8f : 8 * f ≤ W')
    (u len : ℕ → ℕ) (hlenW : ∀ i < 2 ^ g, len i ≤ W) (hlenFB : ∀ i < 2 ^ g, len i ≤ f * b) :
    let K := f / 8
    let opW' := pat1 W' g
    let trunc := (1 <<< W') - 1
    let pat := repeatBits f b opW'
    let hitsM := pat * repeatBitsBin 4 8 K 1
    let outM := opW' * ((1 <<< (8 * K)) - 1)
    let outT := opW' * 255
    projR2SBPre W W' f b K
      (opW' * (sKeep3 &&& trunc)) (opW' * (sMove3 &&& trunc))
      (opW' * (sKeep2 &&& trunc)) (opW' * (sMove2 &&& trunc))
      (opW' * (sKeep1 &&& trunc)) (opW' * (sMove1 &&& trunc))
      (opW' * (sKeep0 &&& trunc)) (opW' * (sMove0 &&& trunc))
      pat hitsM outM outT (mkSpreadMasks g W W') (mkCompactMasks g W' (8 * f))
      (packed W (2 ^ g) (fun i => oddPayload (u i) (len i))) =
      packed (8 * f) (2 ^ g) (fun i => packed 8 f (fun r => localCount f (u i) (len i) r)) := by
  dsimp only
  unfold projR2SBPre
  rw [force_eq, force_eq, force_eq]
  have hW'pos : 0 < W' := by omega
  have h8fpos : 0 < 8 * f := by omega
  have hKle : f / 8 ≤ 13 := by omega
  have h8K : 8 * (f / 8) < f := by omega
  rw [pat1_eq W' g hW'pos]
  have hones8K : repeatBitsBin 4 8 (f / 8) 1 = ones 8 (f / 8) := by
    rw [repeatBitsBin_eq 4 8 (f / 8) 1 (by decide) (by decide) (by omega), ones_eq 8 (f / 8) (by decide)]
  rw [hones8K]
  have hpay_fit : Fits W (2 ^ g) (fun i => oddPayload (u i) (len i)) := fun i hi =>
    (oddPayload_lt (u i) (len i)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (hlenW i hi))
  have hx' : (if W = W' then packed W (2 ^ g) (fun i => oddPayload (u i) (len i))
      else applySpreadMasks (mkSpreadMasks g W W') (packed W (2 ^ g) (fun i => oddPayload (u i) (len i)))) =
      packed W' (2 ^ g) (fun i => oddPayload (u i) (len i)) := by
    by_cases h : W = W'
    · subst h; simp
    · rw [ite_eq_right h]; exact applySpreadMasks_eq g W W' hW hWW' _ hpay_fit
  rw [hx']
  have h0 : (0 : ℕ) = packed W' (2 ^ g) (fun _ => 0) := by simp [packed, word]
  rw [h0, projR2MainGo_eq hf hodd hb hb128 rfl hKle hWfb hW8f u len hlenFB 8 le_rfl _]
  simp only [Nat.zero_add, sum_scatter8_eq]
  rw [projR2TailGo_eq hf hb hb128 h8K hWfb u len hlenFB (f - 8 * (f / 8)) (by omega) _]
  have hcomb : ∀ i, packed 8 (8 * (f / 8)) (fun r => localCount f (u i) (len i) r) +
      ∑ t ∈ range (f - 8 * (f / 8)), localCount f (u i) (len i) (8 * (f / 8) + t) * (2 ^ 8) ^ (8 * (f / 8) + t) =
      packed 8 f (fun r => localCount f (u i) (len i) r) := fun i => by
    unfold packed word
    have hf_eq : f = 8 * (f / 8) + (f - 8 * (f / 8)) := by omega
    conv_rhs => arg 1; rw [hf_eq]
    rw [Finset.sum_range_add]
  simp_rw [hcomb]
  have hfit8f : Fits (8 * f) (2 ^ g) (fun i => packed 8 f (fun r => localCount f (u i) (len i) r)) := fun i hi => by
    apply packed_lt 8 f _
    intro r _
    have hle := localCount_le (f := f) (u := u i) (len := len i) (r := r) (by omega)
    have hdiv : (len i + f - 1) / f ≤ b := by
      have hli := hlenFB i hi
      have hmul : b * f = f * b := Nat.mul_comm b f
      exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < f)).mpr (by omega)
    calc localCount f (u i) (len i) r ≤ (len i + f - 1) / f := hle
      _ ≤ b := hdiv
      _ < 2 ^ 8 := by omega
  by_cases h : W' = 8 * f
  · subst h; simp
  · rw [ite_eq_right h]; exact applyCompactMasks_eq g W' (8 * f) h8fpos hW8f _ hfit8f
def muOf (f : ℕ) : ℕ := ((1 <<< 40) + f - 1) / f
theorem muOf_valid {f : ℕ} (hf : 3 ≤ f) (hf105 : f ≤ 105) :
    2 ^ 40 ≤ f * muOf f ∧ f * muOf f ≤ 2 ^ 40 + f ∧ muOf f ≤ 2 ^ 40 ∧ 1000000000 * f < 2 ^ 40 := by
  have hfpos : 0 < f := by omega
  unfold muOf
  rw [Nat.one_shiftLeft]
  have hdm := Nat.div_add_mod (2 ^ 40 + f - 1) f
  have hlt := Nat.mod_lt (2 ^ 40 + f - 1) hfpos
  refine ⟨by omega, by omega, ?_, by omega⟩
  have : (2 ^ 40 + f - 1) / f ≤ 2 ^ 40 :=
    (Nat.div_le_iff_le_mul_add_pred hfpos).mpr (by
      have hmul : 2 ^ 40 ≤ f * 2 ^ 40 := Nat.le_mul_of_pos_left _ hfpos
      omega)
  exact this
def remEdgesPre (f op96 : ℕ) (sm32to96 sm96to8f : List (ℕ × ℕ)) (cm96to8f : List (ℕ × ℕ × ℕ))
    (e32 : ℕ) : ℕ :=
  force (applySpreadMasks sm32to96 e32) fun e96 =>
  force (remainder f (muOf f) op96 e96) fun r96 =>
    if 96 ≤ 8 * f then applySpreadMasks sm96to8f r96 else applyCompactMasks cm96to8f r96
theorem remEdgesPre_eq {f g : ℕ} (hf : 3 ≤ f) (hf105 : f ≤ 105)
    (u : ℕ → ℕ) (hu : ∀ i < 2 ^ g, u i ≤ 1000000000) :
    remEdgesPre f (pat1 96 g) (mkSpreadMasks g 32 96) (mkSpreadMasks g 96 (8 * f))
      (mkCompactMasks g 96 (8 * f)) (packed 32 (2 ^ g) u) =
      packed (8 * f) (2 ^ g) (fun i => u i % f) := by
  unfold remEdgesPre
  rw [force_eq, force_eq, pat1_eq 96 g (by decide)]
  have hfit32 : Fits 32 (2 ^ g) u := fun i hi => (hu i hi).trans_lt (by decide)
  rw [applySpreadMasks_eq g 32 96 (by decide) (by decide) u hfit32]
  obtain ⟨h1, h2, h3, h4⟩ := muOf_valid hf hf105
  rw [← low_ones_eq2, ← low_packed_eq2, Low43.HistLanes.remainder_eq (by omega) h1 h2 h4 h3 u hu, low_packed_eq2]
  have hfit96 : Fits 96 (2 ^ g) (fun i => u i % f) := fun i _ =>
    (Nat.mod_lt (u i) (by omega)).trans (by omega)
  have hfit8f : Fits (8 * f) (2 ^ g) (fun i => u i % f) := fun i _ =>
    (Nat.mod_lt (u i) (by omega)).trans (Nat.lt_pow_self (by decide : 1 < 2) |>.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  by_cases h : 96 ≤ 8 * f
  · rw [ite_eq_left h]
    exact applySpreadMasks_eq g 96 (8 * f) (by decide) h _ hfit96
  · rw [ite_eq_right h]
    exact applyCompactMasks_eq g 96 (8 * f) (by omega) (by omega) _ hfit8f
def rBitsOf (f : ℕ) : ℕ :=
  if f ≤ 16 then 4 else if f ≤ 32 then 5 else if f ≤ 64 then 6 else 7
theorem rBitsOf_spec {f : ℕ} (hf : 9 ≤ f) (hf105 : f ≤ 105) :
    f ≤ 2 ^ rBitsOf f ∧ 4 ≤ rBitsOf f ∧ rBitsOf f ≤ 7 := by
  unfold rBitsOf
  split_ifs <;> omega
def swapsOf (rBits bBits : ℕ) : List (ℕ × ℕ) :=
  match rBits, bBits with
  | 4, 14 => swaps_4_14
  | 5, 13 => swaps_5_13
  | 6, 13 => swaps_6_13
  | 7, 13 => swaps_7_13
  | 6, 12 => swaps_6_12
  | 7, 12 => swaps_7_12
  | 7, 11 => swaps_7_11
  | _, _ => []
private def checkSwapSpec (rBits bBits : ℕ) : Bool :=
  let n := 3 + rBits + bBits
  let L := swapsOf rBits bBits
  L.all (fun p => decide (p.2 < p.1 ∧ p.1 < n)) &&
  (List.range n).all (fun i => decide (rho L i = tgt rBits bBits i))
private theorem all_swaps_ok :
    [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)].all
      (fun p => checkSwapSpec p.1 p.2) = true := by decide +kernel
theorem swapsOf_valid {rBits bBits : ℕ}
    (hmem : (rBits, bBits) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)]) :
    ValidL (3 + rBits + bBits) (swapsOf rBits bBits) ∧
    ∀ i < 3 + rBits + bBits, rho (swapsOf rBits bBits) i = tgt rBits bBits i := by
  have h := List.all_eq_true.mp all_swaps_ok (rBits, bBits) hmem
  unfold checkSwapSpec at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_⟩
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h.1 p hp)
  · intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi))
def copRes (f : ℕ) : List ℕ :=
  (List.range f).filter (fun c => decide (c.Coprime f))
theorem copRes_mem {f c : ℕ} : c ∈ copRes f ↔ c < f ∧ c.Coprime f := by
  simp [copRes]
def extractCopRows (f rowBits rowMask trans : ℕ) : List ℕ :=
  (copRes f).map fun c => (trans >>> (rowBits * oddIdx f c)) &&& rowMask
private theorem extractCopRows_getD {f rBits bBits : ℕ} (hf : 0 < f) (hrBits : f ≤ 2 ^ rBits)
    (cnt : ℕ → ℕ → ℕ) (hcnt : ∀ i r, cnt i r < 256) :
    let rowBits := 2 ^ (3 + bBits)
    let trans := packed rowBits (2 ^ rBits) (fun r => packed 8 (2 ^ bBits) (fun i => if r < f then cnt i r else 0))
    ∀ j < (copRes f).length,
      (extractCopRows f rowBits ((1 <<< rowBits) - 1) trans).getD j 0 =
        packed 8 (2 ^ bBits) (fun i => cnt i (oddIdx f ((copRes f).getD j 0))) := by
  dsimp only
  intro j hj
  unfold extractCopRows
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getD_eq_getElem _ _ hj]
  set c := (copRes f)[j]
  have hidx_lt : oddIdx f c < f := oddIdx_lt hf c
  have hidx_r : oddIdx f c < 2 ^ rBits := hidx_lt.trans_le hrBits
  have hfit_trans : Fits (2 ^ (3 + bBits)) (2 ^ rBits)
      (fun r => packed 8 (2 ^ bBits) (fun i => if r < f then cnt i r else 0)) := fun r _ => by
    rw [show 2 ^ (3 + bBits) = 8 * 2 ^ bBits by rw [pow_add]; rfl]
    exact packed_lt 8 (2 ^ bBits) _ (fun i _ => by split_ifs <;> [exact hcnt i r; decide])
  rw [packed_extract_lane _ hfit_trans hidx_r]
  refine pack_congr 8 (2 ^ bBits) fun i _ => by simp [hidx_lt]
def finishSBToRows (f rBits bBits op8f rowMask : ℕ) (topMasks : List (ℕ × ℕ))
    (sm8ftoR : List (ℕ × ℕ)) (pSwaps : List (ℕ × ℕ)) (rem8f loc8f : ℕ) : List ℕ :=
  force (orbitReadyGo (8 * f) op8f rem8f topMasks (Nat.log2 f + 1) loc8f) fun rot =>
  force (if 8 * f = (1 <<< (3 + rBits)) then rot else applySpreadMasks sm8ftoR rot) fun wide =>
  force (applyPreSwaps pSwaps wide) fun trans =>
    extractCopRows f (1 <<< (3 + bBits)) rowMask trans
theorem finishSBToRows_getD {f rBits bBits : ℕ} (hf : 0 < f) (hrBits : f ≤ 2 ^ rBits)
    (hswap : (rBits, bBits) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)])
    (u len : ℕ → ℕ) (hcnt : ∀ i < 2 ^ bBits, ∀ r < f, localCount f (u i) (len i) r < 256) :
    let g := bBits
    let op8f := pat1 (8 * f) g
    let topMasks := mkOrbitTopMasks (8 * f) op8f (Nat.log2 f + 1)
    let sm8ftoR := mkSpreadMasks g (8 * f) (1 <<< (3 + rBits))
    let pSwaps := preSwaps (3 + rBits + bBits) (swapsOf rBits bBits)
    let rowMask := (1 <<< (1 <<< (3 + bBits))) - 1
    let rem8f := packed (8 * f) (2 ^ g) (fun i => u i % f)
    let loc8f := packed (8 * f) (2 ^ g) (fun i => packed 8 f (fun r => localCount f (u i) (len i) r))
    (finishSBToRows f rBits bBits op8f rowMask topMasks sm8ftoR pSwaps rem8f loc8f).length = (copRes f).length ∧
    ∀ j < (copRes f).length,
      (finishSBToRows f rBits bBits op8f rowMask topMasks sm8ftoR pSwaps rem8f loc8f).getD j 0 =
        packed 8 (2 ^ g) (fun i => oddCellCount f (u i) (len i) (oddIdx f ((copRes f).getD j 0))) := by
  dsimp only
  unfold finishSBToRows
  rw [force_eq, force_eq, force_eq, pat1_eq (8 * f) bBits (by omega)]
  have hrot := orbitReady_eq hf (fun i => u i % f) (fun i _ => Nat.mod_lt (u i) hf)
    (fun i r => localCount f (u i) (len i) r) (fun i hi r hr => hcnt i hi r hr)
  rw [hrot]
  have hrot_eq : packed (8 * f) (2 ^ bBits)
      (fun i => packed 8 f (fun r => localCount f (u i) (len i) ((r + f - u i % f) % f))) =
      packed (8 * f) (2 ^ bBits) (fun i => packed 8 f (fun r => oddCellCount f (u i) (len i) r)) :=
    pack_congr (8 * f) (2 ^ bBits) fun i _ =>
      pack_congr 8 f fun r hr => localCount_rot_eq hf hr
  rw [hrot_eq]
  have h8f_le : 8 * f ≤ 2 ^ (3 + rBits) := by
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]; exact Nat.mul_le_mul_left 8 hrBits
  have hocc_lt : ∀ i < 2 ^ bBits, ∀ r < f, oddCellCount f (u i) (len i) r < 256 := fun i hi r hr => by
    rw [← localCount_rot_eq hf hr]
    exact hcnt i hi _ (Nat.mod_lt _ hf)
  have hfit8f : Fits (8 * f) (2 ^ bBits) (fun i => packed 8 f (fun r => oddCellCount f (u i) (len i) r)) :=
    fun i hi => packed_lt 8 f _ (fun r hr => hocc_lt i hi r hr)
  have hwide : (if 8 * f = 1 <<< (3 + rBits) then
        packed (8 * f) (2 ^ bBits) (fun i => packed 8 f (fun r => oddCellCount f (u i) (len i) r))
      else applySpreadMasks (mkSpreadMasks bBits (8 * f) (1 <<< (3 + rBits)))
        (packed (8 * f) (2 ^ bBits) (fun i => packed 8 f (fun r => oddCellCount f (u i) (len i) r)))) =
      packed (2 ^ (3 + rBits)) (2 ^ bBits)
        (fun i => packed 8 (2 ^ rBits) (fun r => if r < f then oddCellCount f (u i) (len i) r else 0)) := by
    have hsp : (if 8 * f = 1 <<< (3 + rBits) then
          packed (8 * f) (2 ^ bBits) (fun i => packed 8 f (fun r => oddCellCount f (u i) (len i) r))
        else applySpreadMasks (mkSpreadMasks bBits (8 * f) (1 <<< (3 + rBits)))
          (packed (8 * f) (2 ^ bBits) (fun i => packed 8 f (fun r => oddCellCount f (u i) (len i) r)))) =
        packed (2 ^ (3 + rBits)) (2 ^ bBits) (fun i => packed 8 f (fun r => oddCellCount f (u i) (len i) r)) := by
      rw [Nat.one_shiftLeft]
      by_cases h : 8 * f = 2 ^ (3 + rBits)
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h]; exact applySpreadMasks_eq bBits (8 * f) (2 ^ (3 + rBits)) (by omega) h8f_le _ hfit8f
    rw [hsp]
    refine pack_congr (2 ^ (3 + rBits)) (2 ^ bBits) fun i _ => ?_
    unfold packed word
    have hpad : 2 ^ rBits = f + (2 ^ rBits - f) := by omega
    conv_rhs => rw [hpad, Finset.sum_range_add]
    have hz : ∑ x ∈ range (2 ^ rBits - f), (if f + x < f then oddCellCount f (u i) (len i) (f + x) else 0) * (2 ^ 8) ^ (f + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [show ¬ f + x < f by omega]
    rw [hz, Nat.add_zero]
    exact sum_congr rfl fun r hr => by simp [mem_range.mp hr]
  rw [hwide, applyPreSwaps_eq]
  obtain ⟨hval, htgt⟩ := swapsOf_valid hswap
  let F : ℕ → ℕ → ℕ := fun i r => if i < 2 ^ bBits ∧ r < f then oddCellCount f (u i) (len i) r else 0
  have hF_eq : packed (2 ^ (3 + rBits)) (2 ^ bBits)
      (fun i => packed 8 (2 ^ rBits) (fun r => if r < f then oddCellCount f (u i) (len i) r else 0)) =
      packed (2 ^ (3 + rBits)) (2 ^ bBits) (fun i => packed 8 (2 ^ rBits) (F i)) :=
    pack_congr _ _ fun i hi => pack_congr 8 (2 ^ rBits) fun r _ => by simp [F, hi]
  rw [hF_eq]
  have hF_lt : ∀ i r, F i r < 256 := fun i r => by
    dsimp only [F]; split_ifs with h
    · exact hocc_lt i h.1 r h.2
    · decide
  have htr := transpose_eq rBits bBits (swapsOf rBits bBits) hval htgt F hF_lt
  simp only [low_packed_eq2] at htr
  rw [htr]
  have htr2 : packed (2 ^ (3 + bBits)) (2 ^ rBits) (fun r => packed 8 (2 ^ bBits) (fun i => F i r)) =
      packed (2 ^ (3 + bBits)) (2 ^ rBits)
        (fun r => packed 8 (2 ^ bBits) (fun i => if r < f then (if i < 2 ^ bBits then oddCellCount f (u i) (len i) r else 0) else 0)) :=
    pack_congr _ _ fun r _ => pack_congr 8 (2 ^ bBits) fun i hi => by simp [F, hi]
  rw [htr2, Nat.one_shiftLeft]
  refine ⟨by simp [extractCopRows], fun j hj => ?_⟩
  have hex := extractCopRows_getD (bBits := bBits) hf hrBits
    (fun i r => if i < 2 ^ bBits ∧ r < f then oddCellCount f (u i) (len i) r else 0) hF_lt j hj
  have htr3 : packed (2 ^ (3 + bBits)) (2 ^ rBits)
      (fun r => packed 8 (2 ^ bBits) (fun i => if r < f then (if i < 2 ^ bBits then oddCellCount f (u i) (len i) r else 0) else 0)) =
      packed (2 ^ (3 + bBits)) (2 ^ rBits)
        (fun r => packed 8 (2 ^ bBits) (fun i => if r < f then (if i < 2 ^ bBits ∧ r < f then oddCellCount f (u i) (len i) r else 0) else 0)) :=
    pack_congr _ _ fun r _ => pack_congr 8 (2 ^ bBits) fun i hi => by by_cases hr : r < f <;> simp [hi, hr]
  rw [htr3, hex]
  refine pack_congr 8 (2 ^ bBits) fun i hi => ?_
  have hidx_lt : oddIdx f ((copRes f).getD j 0) < f := oddIdx_lt hf _
  simp only [hi, hidx_lt, and_self, ite_true]
def sbWord (tk W idx : ℕ) : ℕ :=
  packed W (2 ^ (14 - tk)) (fun i =>
    oddPayload (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i))
      (oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (i + 1)) -
       oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i)))
noncomputable def buildR1Tree (op96 hi7 : ℕ) (sm32to96 : List (ℕ × ℕ)) (cm96to1 : List (ℕ × ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, start, cnt =>
    if cnt = 0 then 0
    else if cnt = 1 then r1SieveSBPre op96 hi7 sm32to96 cm96to1 (sbEdgesC start) (sbEndC start)
    else
      let mid := cnt / 2
      force (buildR1Tree op96 hi7 sm32to96 cm96to1 fuel start mid) fun lo =>
      force (buildR1Tree op96 hi7 sm32to96 cm96to1 fuel (start + mid) (cnt - mid)) fun hi =>
        lo + (hi <<< (16384 * mid))
theorem buildR1Tree_eq : ∀ fuel start cnt, cnt ≤ fuel → start + cnt ≤ 320 →
    buildR1Tree (pat1 96 14) (pat1 96 14 <<< 7) (mkSpreadMasks 14 32 96) (mkCompactMasks 14 96 1)
      fuel start cnt = packed 16384 cnt (fun k => sbWord 0 1 (start + k))
  | 0, _, cnt, hcf, _ => by
    have h0 : cnt = 0 := by omega
    subst h0; simp [buildR1Tree, packed, word]
  | fuel + 1, start, cnt, hcf, hbd => by
    unfold buildR1Tree
    by_cases h0 : cnt = 0
    · subst h0; simp [packed, word]
    · rw [ite_eq_right h0]
      by_cases h1 : cnt = 1
      · subst h1
        rw [ite_eq_left rfl, r1SieveSBPre_eq (by omega)]
        simp only [packed, word, Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero]
        unfold sbWord; simp only [Nat.sub_zero, pow_zero, Nat.one_mul]
        exact pack_congr 1 16384 fun i _ => rfl
      · rw [ite_eq_right h1, force_eq, force_eq]
        set mid := cnt / 2
        have hmlt : mid < cnt := Nat.div_lt_self (by omega) (by decide)
        have hrmlt : cnt - mid < cnt := by
          have : 0 < mid := Nat.div_pos (by omega) (by decide)
          omega
        rw [buildR1Tree_eq fuel start mid (by omega) (by omega),
          buildR1Tree_eq fuel (start + mid) (cnt - mid) (by omega) (by omega)]
        have heq : packed 16384 (cnt - mid) (fun k => sbWord 0 1 (start + mid + k)) =
            packed 16384 (cnt - mid) (fun k => sbWord 0 1 (start + (mid + k))) :=
          pack_congr 16384 _ fun k _ => by congr 1; omega
        rw [heq]
        exact packed_concat_eq2 16384 mid (cnt - mid) cnt (by omega) (fun k => sbWord 0 1 (start + k))
noncomputable def buildR2Tree (W0 op96 opW0 : ℕ) (sm32to96 sm96toW0 : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, start, cnt =>
    if cnt = 0 then 0
    else if cnt = 1 then buildSBR2Pre W0 op96 opW0 sm32to96 sm96toW0 (sbEdgesC start) (sbEndC start)
    else
      let mid := cnt / 2
      force (buildR2Tree W0 op96 opW0 sm32to96 sm96toW0 fuel start mid) fun lo =>
      force (buildR2Tree W0 op96 opW0 sm32to96 sm96toW0 fuel (start + mid) (cnt - mid)) fun hi =>
        lo + (hi <<< (16384 * W0 * mid))
theorem buildR2Tree_eq (W0 : ℕ) (hW : 96 ≤ W0) (hWcap : W0 ≤ 2000) :
    ∀ fuel start cnt, cnt ≤ fuel → start + cnt ≤ 541 →
      (∀ k < cnt, sbMaxGap 0 (start + k) + 43 ≤ W0) →
      buildR2Tree W0 (pat1 96 14) (pat1 W0 14) (mkSpreadMasks 14 32 96) (mkSpreadMasks 14 96 W0)
        fuel start cnt = packed (16384 * W0) cnt (fun k => sbWord 0 W0 (start + k))
  | 0, _, cnt, hcf, _, _ => by
    have h0 : cnt = 0 := by omega
    subst h0; simp [buildR2Tree, packed, word]
  | fuel + 1, start, cnt, hcf, hbd, hgap => by
    unfold buildR2Tree
    by_cases h0 : cnt = 0
    · subst h0; simp [packed, word]
    · rw [ite_eq_right h0]
      by_cases h1 : cnt = 1
      · subst h1
        rw [ite_eq_left rfl, buildSBR2Pre_eq hW hWcap (by omega) (by simpa using hgap 0 (by omega))]
        simp only [packed, word, Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero]
        unfold sbWord; simp only [Nat.sub_zero, pow_zero, Nat.one_mul]
        exact pack_congr W0 16384 fun i _ => rfl
      · rw [ite_eq_right h1, force_eq, force_eq]
        set mid := cnt / 2
        have hmlt : mid < cnt := Nat.div_lt_self (by omega) (by decide)
        have hrmlt : cnt - mid < cnt := by
          have : 0 < mid := Nat.div_pos (by omega) (by decide)
          omega
        rw [buildR2Tree_eq W0 hW hWcap fuel start mid (by omega) (by omega) (fun k hk => hgap k (by omega)),
          buildR2Tree_eq W0 hW hWcap fuel (start + mid) (cnt - mid) (by omega) (by omega)
            (fun k hk => by rw [Nat.add_assoc]; exact hgap (mid + k) (by omega))]
        have heq : packed (16384 * W0) (cnt - mid) (fun k => sbWord 0 W0 (start + mid + k)) =
            packed (16384 * W0) (cnt - mid) (fun k => sbWord 0 W0 (start + (mid + k))) :=
          pack_congr (16384 * W0) _ fun k _ => by congr 1; omega
        rw [heq]
        exact packed_concat_eq2 (16384 * W0) mid (cnt - mid) cnt (by omega) (fun k => sbWord 0 W0 (start + k))
noncomputable def coarsenBandTree (tk Wprev W0 op2W mLo m32 m13 m12 m11 : ℕ)
    (cm64to2W cm13 cm12 cm11 : List (ℕ × ℕ × ℕ)) (sm64to2W : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, start, cnt, x =>
    if cnt = 0 then 0
    else if cnt = 1 then
      force (subEdgesTier m13 m12 m11 cm13 cm12 cm11 (tk - 1) (sbEdgesC start)) fun ePrev =>
        coarsenSBPre (14 - tk) Wprev op2W mLo m32 cm64to2W sm64to2W ePrev x
    else
      let mid := cnt / 2
      let sbBits := 16384 * W0
      force (x &&& ((1 <<< (sbBits * mid)) - 1)) fun xL =>
      force (x >>> (sbBits * mid)) fun xR =>
      force (coarsenBandTree tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64to2W cm13 cm12 cm11 sm64to2W
        fuel start mid xL) fun yL =>
      force (coarsenBandTree tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64to2W cm13 cm12 cm11 sm64to2W
        fuel (start + mid) (cnt - mid) xR) fun yR =>
        yL + (yR <<< (sbBits * mid))
theorem coarsenBandTree_eq {tk W0 : ℕ} (htk1 : 1 ≤ tk) (htk : tk < 4) (hW0 : 0 < W0) :
    let Wprev := W0 * 2 ^ (tk - 1)
    let g := 14 - tk
    ∀ fuel start cnt, cnt ≤ fuel → start + cnt ≤ 541 →
      (∀ k < cnt, ∀ i < 2 ^ (g + 1),
        oddEdgeC (16384 * (123 + (start + k)) + 2 ^ (tk - 1) * (i + 1)) -
        oddEdgeC (16384 * (123 + (start + k)) + 2 ^ (tk - 1) * i) ≤ Wprev) →
      (Nat.log2 Wprev + 1 ≤ 2 * Wprev) → (Wprev < 2 ^ (2 * Wprev)) →
      coarsenBandTree tk Wprev W0
        (pat1 (2 * Wprev) g) (pat1 (2 * Wprev) g * ((1 <<< Wprev) - 1))
        (pat1 64 g * ((1 <<< 32) - 1))
        (pat1 64 13 * ((1 <<< 32) - 1)) (pat1 64 12 * ((1 <<< 32) - 1)) (pat1 64 11 * ((1 <<< 32) - 1))
        (mkCompactMasks g 64 (2 * Wprev))
        (mkCompactMasks 13 64 32) (mkCompactMasks 12 64 32) (mkCompactMasks 11 64 32)
        (mkSpreadMasks g 64 (2 * Wprev))
        fuel start cnt (packed (16384 * W0) cnt (fun k => sbWord (tk - 1) Wprev (start + k))) =
      packed (16384 * W0) cnt (fun k => sbWord tk (2 * Wprev) (start + k)) := by
  dsimp only
  set Wprev := W0 * 2 ^ (tk - 1)
  set g := 14 - tk
  have hWprev_pos : 0 < Wprev := Nat.mul_pos hW0 (Nat.two_pow_pos _)
  have hbits_eq : Wprev * 2 ^ (14 - (tk - 1)) = 16384 * W0 := by
    dsimp only [Wprev]
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (tk - 1)), ← pow_add, show 14 - (tk - 1) + (tk - 1) = 14 by omega]
    have : (2 : ℕ) ^ 14 = 16384 := by decide
    rw [this, Nat.mul_comm]
  have hg1 : g + 1 = 14 - (tk - 1) := by dsimp only [g]; omega
  have h2W : 2 * Wprev = W0 * 2 ^ tk := by
    dsimp only [Wprev]
    have : 2 ^ tk = 2 * 2 ^ (tk - 1) := by rw [← pow_succ', Nat.sub_add_cancel htk1]
    rw [this]; ring
  have hsb_fit : ∀ start cnt, start + cnt ≤ 541 →
      (∀ k < cnt, ∀ i < 2 ^ (g + 1),
        oddEdgeC (16384 * (123 + (start + k)) + 2 ^ (tk - 1) * (i + 1)) -
        oddEdgeC (16384 * (123 + (start + k)) + 2 ^ (tk - 1) * i) ≤ Wprev) →
      Fits (16384 * W0) cnt (fun k => sbWord (tk - 1) Wprev (start + k)) := fun start cnt _ hsp k hk => by
    unfold sbWord
    rw [← hbits_eq]
    exact packed_lt Wprev _ _ (fun i hi =>
      (oddPayload_lt _ _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (hsp k hk i (hg1.symm ▸ hi))))
  intro fuel
  induction fuel with
  | zero =>
    intro start cnt hcf _ _ _ _
    have h0 : cnt = 0 := by omega
    subst h0; simp [coarsenBandTree, packed, word]
  | succ fuel ih =>
    intro start cnt hcf hbd hsp hlog hdiff
    unfold coarsenBandTree
    by_cases h0 : cnt = 0
    · subst h0; simp [packed, word]
    · rw [ite_eq_right h0]
      by_cases h1 : cnt = 1
      · subst h1
        rw [ite_eq_left rfl, force_eq]
        simp only [packed, word, Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero]
        rw [subEdgesTier_eq (by omega) (by omega), ← hg1]
        have hsb_eq : sbWord (tk - 1) Wprev start =
            packed Wprev (2 ^ (g + 1)) (fun i =>
              oddPayload (oddEdgeC (16384 * (123 + start) + 2 ^ (tk - 1) * i))
                (oddEdgeC (16384 * (123 + start) + 2 ^ (tk - 1) * (i + 1)) -
                 oddEdgeC (16384 * (123 + start) + 2 ^ (tk - 1) * i))) := by
          unfold sbWord; rw [hg1]
        rw [hsb_eq]
        have hco := coarsenSBPre_eq hWprev_pos
          (fun i => oddEdgeC (16384 * (123 + start) + 2 ^ (tk - 1) * i))
          (fun i _ => (oddEdgeC_le_500M _).trans_lt (by decide))
          (fun i hi => oddEdgeC_mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ i)) _) (by
            have : 2 ^ (tk - 1) * 2 ^ (g + 1) = 16384 := by rw [← pow_add, show tk - 1 + (g + 1) = 14 by omega]; decide
            have : 2 ^ (tk - 1) * (i + 1) ≤ 16384 := by nlinarith
            omega))
          (fun i hi => by simpa using hsp 0 (by omega) i hi)
          hlog hdiff
        rw [hco]
        unfold sbWord
        have hpow_tk : ∀ i, 2 ^ (tk - 1) * (2 * i) = 2 ^ tk * i := fun i => by
          have : 2 ^ tk = 2 ^ (tk - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel htk1]
          rw [this]; ring
        refine pack_congr (2 * Wprev) (2 ^ g) fun i _ => by
          simp only [hpow_tk]
      · rw [ite_eq_right h1, force_eq, force_eq, force_eq, force_eq]
        set mid := cnt / 2
        have hfit := hsb_fit start cnt hbd hsp
        have hlo : packed (16384 * W0) cnt (fun k => sbWord (tk - 1) Wprev (start + k)) &&&
            ((1 <<< (16384 * W0 * mid)) - 1) =
            packed (16384 * W0) mid (fun k => sbWord (tk - 1) Wprev (start + k)) := by
          have hs := packed_slice_range (w := 16384 * W0) (N := cnt) (off := 0) (len := mid)
            (by omega) (by omega) _ hfit
          simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using hs
        have hhi : packed (16384 * W0) cnt (fun k => sbWord (tk - 1) Wprev (start + k)) >>>
            (16384 * W0 * mid) =
            packed (16384 * W0) (cnt - mid) (fun k => sbWord (tk - 1) Wprev (start + mid + k)) := by
          have hs := packed_slice_range (w := 16384 * W0) (N := cnt) (off := mid) (len := cnt - mid)
            (by omega) (by omega) _ hfit
          have hlt : packed (16384 * W0) cnt (fun k => sbWord (tk - 1) Wprev (start + k)) >>> (16384 * W0 * mid) <
              2 ^ (16384 * W0 * (cnt - mid)) := by
            rw [Nat.shiftRight_eq_div_pow]
            apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
            rw [← pow_add, show 16384 * W0 * (cnt - mid) + 16384 * W0 * mid = 16384 * W0 * cnt by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]]
            exact packed_lt _ _ _ hfit
          rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft, hs]
          exact pack_congr _ _ fun k _ => by congr 1; omega
        rw [hlo, hhi]
        have hmlt : mid ≤ fuel := by
          have : cnt / 2 < cnt := Nat.div_lt_self (by omega) (by decide)
          omega
        have hrmlt : cnt - mid ≤ fuel := by
          have : 0 < mid := Nat.div_pos (by omega) (by decide)
          omega
        rw [ih start mid hmlt (by omega) (fun k hk => hsp k (by omega)) hlog hdiff,
          ih (start + mid) (cnt - mid) hrmlt (by omega)
            (fun k hk => by rw [Nat.add_assoc]; exact hsp (mid + k) (by omega)) hlog hdiff]
        have heq : packed (16384 * W0) (cnt - mid) (fun k => sbWord tk (2 * Wprev) (start + mid + k)) =
            packed (16384 * W0) (cnt - mid) (fun k => sbWord tk (2 * Wprev) (start + (mid + k))) :=
          pack_congr _ _ fun k _ => by congr 1; omega
        rw [heq]
        exact packed_concat_eq2 (16384 * W0) mid (cnt - mid) cnt (by omega) (fun k => sbWord tk (2 * Wprev) (start + k))
def concatRowLists (shiftBits : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + (b <<< shiftBits)) :: concatRowLists shiftBits as bs
theorem concatRowLists_length (s : ℕ) : ∀ (L R : List ℕ), L.length = R.length →
    (concatRowLists s L R).length = L.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by simp [concatRowLists, concatRowLists_length s as bs (by simpa using h)]
theorem concatRowLists_getD (s : ℕ) : ∀ (L R : List ℕ) (j : ℕ), L.length = R.length → j < L.length →
    (concatRowLists s L R).getD j 0 = L.getD j 0 + (R.getD j 0 <<< s)
  | [], [], _, _, hj => by simp at hj
  | a :: as, b :: bs, 0, _, _ => by simp [concatRowLists, List.getD]
  | a :: as, b :: bs, j + 1, h, hj => by
    simp only [concatRowLists, List.getD, List.getElem?_cons_succ]
    exact concatRowLists_getD s as bs j (by simpa using h) (by simpa using hj)
def projBandTree (sbBits rowSB : ℕ) (leaf : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | fuel + 1, start, cnt, x =>
    if cnt = 0 then []
    else if cnt = 1 then leaf start x
    else
      let mid := cnt / 2
      force (x &&& ((1 <<< (sbBits * mid)) - 1)) fun xL =>
      force (x >>> (sbBits * mid)) fun xR =>
      forceNatList (projBandTree sbBits rowSB leaf fuel start mid xL) fun rL =>
      forceNatList (projBandTree sbBits rowSB leaf fuel (start + mid) (cnt - mid) xR) fun rR =>
        concatRowLists (rowSB * mid) rL rR
theorem projBandTree_spec (sbBits g nRows : ℕ) (hsb : 0 < sbBits) (leaf : ℕ → ℕ → List ℕ)
    (sbFn : ℕ → ℕ) (rowFn : ℕ → ℕ → ℕ) :
    ∀ fuel start cnt, 0 < cnt → cnt ≤ fuel →
      (∀ k < cnt, sbFn (start + k) < 2 ^ sbBits) →
      (∀ k < cnt, (leaf (start + k) (sbFn (start + k))).length = nRows ∧
        ∀ j < nRows, (leaf (start + k) (sbFn (start + k))).getD j 0 =
          packed 8 (2 ^ g) (fun i => rowFn j (2 ^ g * (start + k) + i))) →
      let res := projBandTree sbBits (8 * 2 ^ g) leaf fuel start cnt
        (packed sbBits cnt (fun k => sbFn (start + k)))
      res.length = nRows ∧
      ∀ j < nRows, res.getD j 0 =
        packed 8 (2 ^ g * cnt) (fun i => rowFn j (2 ^ g * start + i)) := by
  intro fuel
  induction fuel with
  | zero => intro _ cnt hpos hle _ _; omega
  | succ fuel ih =>
    intro start cnt hpos hle hfit hleaf
    dsimp only
    unfold projBandTree
    rw [ite_eq_right (by omega : cnt ≠ 0)]
    by_cases h1 : cnt = 1
    · subst h1
      rw [ite_eq_left rfl]
      have h1w : packed sbBits 1 (fun k => sbFn (start + k)) = sbFn start := by simp [packed, word]
      rw [h1w, Nat.mul_one]
      simpa only [Nat.add_zero] using hleaf 0 hpos
    · rw [ite_eq_right h1, force_eq, force_eq, forceNatList_eq, forceNatList_eq]
      set mid := cnt / 2
      have hmpos : 0 < mid := Nat.div_pos (by omega) (by decide)
      have hrmpos : 0 < cnt - mid := by
        have : mid < cnt := Nat.div_lt_self hpos (by decide)
        omega
      have hfitC : Fits sbBits cnt (fun k => sbFn (start + k)) := fun k hk => hfit k hk
      have hlo : packed sbBits cnt (fun k => sbFn (start + k)) &&& ((1 <<< (sbBits * mid)) - 1) =
          packed sbBits mid (fun k => sbFn (start + k)) := by
        have hs := packed_slice_range (w := sbBits) (N := cnt) (off := 0) (len := mid) hsb (by omega) _ hfitC
        simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using hs
      have hhi : packed sbBits cnt (fun k => sbFn (start + k)) >>> (sbBits * mid) =
          packed sbBits (cnt - mid) (fun k => sbFn (start + mid + k)) := by
        have hs := packed_slice_range (w := sbBits) (N := cnt) (off := mid) (len := cnt - mid) hsb (by omega) _ hfitC
        have hlt : packed sbBits cnt (fun k => sbFn (start + k)) >>> (sbBits * mid) <
            2 ^ (sbBits * (cnt - mid)) := by
          rw [Nat.shiftRight_eq_div_pow]
          apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
          rw [← pow_add, show sbBits * (cnt - mid) + sbBits * mid = sbBits * cnt by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]]
          exact packed_lt _ _ _ hfitC
        rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft, hs]
        exact pack_congr _ _ fun k _ => by congr 1; omega
      rw [hlo, hhi]
      obtain ⟨hLlen, hLget⟩ := ih start mid hmpos (by omega) (fun k hk => hfit k (by omega))
        (fun k hk => hleaf k (by omega))
      obtain ⟨hRlen, hRget⟩ := ih (start + mid) (cnt - mid) hrmpos (by omega)
        (fun k hk => by rw [Nat.add_assoc]; exact hfit (mid + k) (by omega))
        (fun k hk => by rw [Nat.add_assoc]; exact hleaf (mid + k) (by omega))
      refine ⟨by rw [concatRowLists_length _ _ _ (hLlen.trans hRlen.symm), hLlen], fun j hj => ?_⟩
      rw [concatRowLists_getD _ _ _ j (hLlen.trans hRlen.symm) (hLlen.symm ▸ hj),
        hLget j hj, hRget j hj]
      have hR' : packed 8 (2 ^ g * (cnt - mid)) (fun i => rowFn j (2 ^ g * (start + mid) + i)) =
          packed 8 (2 ^ g * (cnt - mid)) (fun i => rowFn j (2 ^ g * start + (2 ^ g * mid + i))) :=
        pack_congr 8 _ fun i _ => by congr 1; ring
      rw [hR', show 8 * 2 ^ g * mid = 8 * (2 ^ g * mid) by ring]
      exact packed_concat_eq2 8 (2 ^ g * mid) (2 ^ g * (cnt - mid)) (2 ^ g * cnt)
        (by rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)])
        (fun i => rowFn j (2 ^ g * start + i))
def bandW0 (bIdx : ℕ) : ℕ :=
  match bIdx with
  | 0 => 96 | 1 => 160 | 2 => 256 | 3 => 384 | 4 => 576 | 5 => 800 | _ => 1088
structure TierBands (tk : ℕ) where
  htk : tk < 4
  bR1 : ℕ
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  b4 : ℕ
  b5 : ℕ
  b6 : ℕ
  hR1 : bR1 = packed 16384 320 (fun k => sbWord tk (1 * 2 ^ tk) k)
  h0 : b0 = packed (16384 * bandW0 0) 126 (fun k => sbWord tk (bandW0 0 * 2 ^ tk) (320 + k))
  h1 : b1 = packed (16384 * bandW0 1) 26 (fun k => sbWord tk (bandW0 1 * 2 ^ tk) (446 + k))
  h2 : b2 = packed (16384 * bandW0 2) 19 (fun k => sbWord tk (bandW0 2 * 2 ^ tk) (472 + k))
  h3 : b3 = packed (16384 * bandW0 3) 16 (fun k => sbWord tk (bandW0 3 * 2 ^ tk) (491 + k))
  h4 : b4 = packed (16384 * bandW0 4) 14 (fun k => sbWord tk (bandW0 4 * 2 ^ tk) (507 + k))
  h5 : b5 = packed (16384 * bandW0 5) 11 (fun k => sbWord tk (bandW0 5 * 2 ^ tk) (521 + k))
  h6 : b6 = packed (16384 * bandW0 6) 9 (fun k => sbWord tk (bandW0 6 * 2 ^ tk) (532 + k))
def bandMaxGap (tk bIdx : ℕ) : ℕ :=
  let (a, b) := match bIdx with
    | 0 => (320, 446) | 1 => (446, 472) | 2 => (472, 491) | 3 => (491, 507)
    | 4 => (507, 521) | 5 => (521, 532) | _ => (532, 541)
  (List.range (b - a)).foldl (fun acc k => max acc (sbMaxGap tk (a + k))) 0
private def checkBandsValid : Bool :=
  (List.range 7).all fun bi =>
    let (a, b) := match bi with
      | 0 => (320, 446) | 1 => (446, 472) | 2 => (472, 491) | 3 => (491, 507)
      | 4 => (507, 521) | 5 => (521, 532) | _ => (532, 541)
    let W0 := bandW0 bi
    (List.range (b - a)).all fun k =>
      decide (sbMaxGap 0 (a + k) + 43 ≤ W0) &&
      (List.range 4).all fun tk =>
        decide (1 ≤ bandMaxGap tk bi ∧ sbMaxGap tk (a + k) ≤ bandMaxGap tk bi ∧ bandMaxGap tk bi ≤ W0 * 2 ^ tk)
private theorem bands_valid_ok : checkBandsValid = true := by decide +kernel
theorem band_gap0_le {bi k : ℕ} (hbi : bi < 7)
    (hk : k < match bi with | 0 => 126 | 1 => 26 | 2 => 19 | 3 => 16 | 4 => 14 | 5 => 11 | _ => 9) :
    let a := match bi with | 0 => 320 | 1 => 446 | 2 => 472 | 3 => 491 | 4 => 507 | 5 => 521 | _ => 532
    sbMaxGap 0 (a + k) + 43 ≤ bandW0 bi := by
  have h1 := List.all_eq_true.mp bands_valid_ok bi (List.mem_range.mpr hbi)
  interval_cases bi <;> exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp h1 k (List.mem_range.mpr hk))).1
theorem band_gapTk_le {tk bi k : ℕ} (htk : tk < 4) (hbi : bi < 7)
    (hk : k < match bi with | 0 => 126 | 1 => 26 | 2 => 19 | 3 => 16 | 4 => 14 | 5 => 11 | _ => 9) :
    let a := match bi with | 0 => 320 | 1 => 446 | 2 => 472 | 3 => 491 | 4 => 507 | 5 => 521 | _ => 532
    1 ≤ bandMaxGap tk bi ∧ sbMaxGap tk (a + k) ≤ bandMaxGap tk bi ∧ bandMaxGap tk bi ≤ bandW0 bi * 2 ^ tk := by
  have h1 := List.all_eq_true.mp bands_valid_ok bi (List.mem_range.mpr hbi)
  interval_cases bi
  · exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp h1 k (List.mem_range.mpr hk))).2 tk (List.mem_range.mpr htk))
  · exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp h1 k (List.mem_range.mpr hk))).2 tk (List.mem_range.mpr htk))
  · exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp h1 k (List.mem_range.mpr hk))).2 tk (List.mem_range.mpr htk))
  · exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp h1 k (List.mem_range.mpr hk))).2 tk (List.mem_range.mpr htk))
  · exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp h1 k (List.mem_range.mpr hk))).2 tk (List.mem_range.mpr htk))
  · exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp h1 k (List.mem_range.mpr hk))).2 tk (List.mem_range.mpr htk))
  · exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp h1 k (List.mem_range.mpr hk))).2 tk (List.mem_range.mpr htk))
theorem sbMaxGap_le_bandMaxGap {tk idx : ℕ} (htk : tk < 4) (hlo : 320 ≤ idx) (hhi : idx < 541) :
    ∃ bi < 7, sbMaxGap tk idx ≤ bandMaxGap tk bi := by
  by_cases c0 : idx < 446
  · have h : sbMaxGap tk (320 + (idx - 320)) ≤ bandMaxGap tk 0 :=
      (band_gapTk_le htk (bi := 0) (k := idx - 320) (by decide) (show idx - 320 < 126 by omega)).2.1
    rw [show 320 + (idx - 320) = idx by omega] at h; exact ⟨0, by decide, h⟩
  · by_cases c1 : idx < 472
    · have h : sbMaxGap tk (446 + (idx - 446)) ≤ bandMaxGap tk 1 :=
        (band_gapTk_le htk (bi := 1) (k := idx - 446) (by decide) (show idx - 446 < 26 by omega)).2.1
      rw [show 446 + (idx - 446) = idx by omega] at h; exact ⟨1, by decide, h⟩
    · by_cases c2 : idx < 491
      · have h : sbMaxGap tk (472 + (idx - 472)) ≤ bandMaxGap tk 2 :=
          (band_gapTk_le htk (bi := 2) (k := idx - 472) (by decide) (show idx - 472 < 19 by omega)).2.1
        rw [show 472 + (idx - 472) = idx by omega] at h; exact ⟨2, by decide, h⟩
      · by_cases c3 : idx < 507
        · have h : sbMaxGap tk (491 + (idx - 491)) ≤ bandMaxGap tk 3 :=
            (band_gapTk_le htk (bi := 3) (k := idx - 491) (by decide) (show idx - 491 < 16 by omega)).2.1
          rw [show 491 + (idx - 491) = idx by omega] at h; exact ⟨3, by decide, h⟩
        · by_cases c4 : idx < 521
          · have h : sbMaxGap tk (507 + (idx - 507)) ≤ bandMaxGap tk 4 :=
              (band_gapTk_le htk (bi := 4) (k := idx - 507) (by decide) (show idx - 507 < 14 by omega)).2.1
            rw [show 507 + (idx - 507) = idx by omega] at h; exact ⟨4, by decide, h⟩
          · by_cases c5 : idx < 532
            · have h : sbMaxGap tk (521 + (idx - 521)) ≤ bandMaxGap tk 5 :=
                (band_gapTk_le htk (bi := 5) (k := idx - 521) (by decide) (show idx - 521 < 11 by omega)).2.1
              rw [show 521 + (idx - 521) = idx by omega] at h; exact ⟨5, by decide, h⟩
            · have h : sbMaxGap tk (532 + (idx - 532)) ≤ bandMaxGap tk 6 :=
                (band_gapTk_le htk (bi := 6) (k := idx - 532) (by decide) (show idx - 532 < 9 by omega)).2.1
              rw [show 532 + (idx - 532) = idx by omega] at h; exact ⟨6, by decide, h⟩
theorem r1_gap_le_pow {tk idx i : ℕ} (htk : tk < 4) (hidx : idx < 320) (hi : i < 2 ^ (14 - tk)) :
    oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (i + 1)) -
      oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i) ≤ 2 ^ tk := by
  have step : ∀ s, 2 ^ tk * i + s < 16384 →
      oddEdgeC (16384 * (123 + idx) + (2 ^ tk * i + s)) ≤
      oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i) + s := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have h1 := baseGapC_le (tk := 0) (idx := idx) (i := 2 ^ tk * i + s) (by decide) (by omega) (by omega)
      have hr1 : sbMaxGap 0 idx = 1 := by unfold sbMaxGap tierR1Count; simp [hidx]
      simp only [hr1, pow_zero, Nat.one_mul] at h1
      have hih := ih (by omega)
      have heq : 16384 * (123 + idx) + (2 ^ tk * i + (s + 1)) =
          16384 * (123 + idx) + (2 ^ tk * i + s + 1) := by omega
      rw [heq]; omega
  have h16k : 2 ^ tk * 2 ^ (14 - tk) = 16384 := by
    rw [← pow_add, show tk + (14 - tk) = 14 by omega]; decide
  have hmul : 2 ^ tk * (i + 1) = 2 ^ tk * i + 2 ^ tk := by ring
  have hle16k : 2 ^ tk * i + 2 ^ tk ≤ 16384 := by nlinarith
  have hlast : oddEdgeC (16384 * (123 + idx) + (2 ^ tk * i + 2 ^ tk)) ≤
      oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i) + 2 ^ tk := by
    have hpos : 0 < 2 ^ tk := Nat.two_pow_pos tk
    have hprev := step (2 ^ tk - 1) (by omega)
    have h1 := baseGapC_le (tk := 0) (idx := idx) (i := 2 ^ tk * i + (2 ^ tk - 1)) (by decide) (by omega) (by omega)
    have hr1 : sbMaxGap 0 idx = 1 := by unfold sbMaxGap tierR1Count; simp [hidx]
    simp only [hr1, pow_zero, Nat.one_mul] at h1
    have heq : 16384 * (123 + idx) + (2 ^ tk * i + (2 ^ tk - 1) + 1) =
        16384 * (123 + idx) + (2 ^ tk * i + 2 ^ tk) := by omega
    rw [heq] at h1; omega
  rw [hmul]
  exact Nat.sub_le_iff_le_add'.mpr hlast
noncomputable def computeBand0R1 : ℕ :=
  force (pat1 96 14) fun op96 =>
  force (op96 <<< 7) fun hi7 =>
  forcePairList (mkSpreadMasks 14 32 96) fun sm32to96 =>
  forceTripleList (mkCompactMasks 14 96 1) fun cm96to1 =>
    buildR1Tree op96 hi7 sm32to96 cm96to1 320 0 320
noncomputable def computeBand0R2 (start cnt W0 : ℕ) : ℕ :=
  force (pat1 96 14) fun op96 =>
  force (pat1 W0 14) fun opW0 =>
  forcePairList (mkSpreadMasks 14 32 96) fun sm32to96 =>
  forcePairList (mkSpreadMasks 14 96 W0) fun sm96toW0 =>
    buildR2Tree W0 op96 opW0 sm32to96 sm96toW0 cnt start cnt
noncomputable def computeCoarsenBand (tk start cnt W0 bandPrev : ℕ) : ℕ :=
  let g := 14 - tk
  let Wprev := W0 * (1 <<< (tk - 1))
  force (pat1 (2 * Wprev) g) fun op2W =>
  force (op2W * ((1 <<< Wprev) - 1)) fun mLo =>
  force (pat1 64 g * ((1 <<< 32) - 1)) fun m32 =>
  force (pat1 64 13 * ((1 <<< 32) - 1)) fun m13 =>
  force (pat1 64 12 * ((1 <<< 32) - 1)) fun m12 =>
  force (pat1 64 11 * ((1 <<< 32) - 1)) fun m11 =>
  forceTripleList (if 2 * Wprev < 64 then mkCompactMasks g 64 (2 * Wprev) else []) fun cm64to2W =>
  forceTripleList (if 1 < tk then mkCompactMasks 13 64 32 else []) fun cm13 =>
  forceTripleList (if 2 < tk then mkCompactMasks 12 64 32 else []) fun cm12 =>
  forceTripleList (if 3 < tk then mkCompactMasks 11 64 32 else []) fun cm11 =>
  forcePairList (if 64 < 2 * Wprev then mkSpreadMasks g 64 (2 * Wprev) else []) fun sm64to2W =>
    coarsenBandTree tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64to2W cm13 cm12 cm11 sm64to2W cnt start cnt bandPrev
theorem computeBand0R1_eq :
    computeBand0R1 = packed 16384 320 (fun k => sbWord 0 (1 * 2 ^ 0) k) := by
  unfold computeBand0R1
  rw [force_eq, force_eq, forcePairList_eq, forceTripleList_eq]
  simpa using buildR1Tree_eq 320 0 320 le_rfl (by decide)
theorem computeBand0R2_eq {start cnt W0 : ℕ} (hW : 96 ≤ W0) (hWcap : W0 ≤ 2000)
    (hbd : start + cnt ≤ 541) (hgap : ∀ k < cnt, sbMaxGap 0 (start + k) + 43 ≤ W0) :
    computeBand0R2 start cnt W0 = packed (16384 * W0) cnt (fun k => sbWord 0 (W0 * 2 ^ 0) (start + k)) := by
  unfold computeBand0R2
  rw [force_eq, force_eq, forcePairList_eq, forcePairList_eq]
  simpa using buildR2Tree_eq W0 hW hWcap cnt start cnt le_rfl hbd hgap
theorem subEdgesTier_unused (m13 m12 m11 : ℕ) (cm13 cm12 cm11 cm13' cm12' cm11' : List (ℕ × ℕ × ℕ))
    (tk e14 : ℕ) (h1 : 1 ≤ tk → cm13 = cm13') (h2 : 2 ≤ tk → cm12 = cm12') (h3 : 3 ≤ tk → cm11 = cm11') :
    subEdgesTier m13 m12 m11 cm13 cm12 cm11 tk e14 =
    subEdgesTier m13 m12 m11 cm13' cm12' cm11' tk e14 := by
  cases tk with
  | zero => rfl
  | succ tk =>
    cases tk with
    | zero => simp [subEdgesTier, h1 (by omega)]
    | succ tk =>
      cases tk with
      | zero => simp [subEdgesTier, h1 (by omega), h2 (by omega)]
      | succ tk => simp [subEdgesTier, h1 (by omega), h2 (by omega), h3 (by omega)]
private theorem coarsenBandTree_unused (tk Wprev W0 op2W mLo m32 m13 m12 m11 : ℕ)
    (cm64 cm64' cm13 cm13' cm12 cm12' cm11 cm11' : List (ℕ × ℕ × ℕ))
    (sm64 sm64' : List (ℕ × ℕ))
    (hc64 : 2 * Wprev < 64 → cm64 = cm64')
    (hs64 : 64 < 2 * Wprev → sm64 = sm64')
    (h13 : 1 < tk → cm13 = cm13') (h12 : 2 < tk → cm12 = cm12') (h11 : 3 < tk → cm11 = cm11') :
    ∀ fuel start cnt x,
      coarsenBandTree tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64 cm13 cm12 cm11 sm64 fuel start cnt x =
      coarsenBandTree tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64' cm13' cm12' cm11' sm64' fuel start cnt x
  | 0, _, _, _ => rfl
  | fuel + 1, start, cnt, x => by
    unfold coarsenBandTree
    split_ifs
    · rfl
    · rw [force_eq, force_eq, subEdgesTier_unused m13 m12 m11 cm13 cm12 cm11 cm13' cm12' cm11' (tk - 1) _
        (fun h => h13 (by omega)) (fun h => h12 (by omega)) (fun h => h11 (by omega))]
      unfold coarsenSBPre
      rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq,
        force_eq, force_eq, force_eq, force_eq, force_eq, force_eq]
      by_cases hlt : 2 * Wprev < 64
      · simp [hlt, hc64 hlt]
      · by_cases heq : 2 * Wprev = 64
        · simp [hlt, heq]
        · simp [hlt, heq, hs64 (by omega)]
    · rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq,
        coarsenBandTree_unused tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64 cm64' cm13 cm13' cm12 cm12' cm11 cm11'
          sm64 sm64' hc64 hs64 h13 h12 h11 fuel start (cnt / 2),
        coarsenBandTree_unused tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64 cm64' cm13 cm13' cm12 cm12' cm11 cm11'
          sm64 sm64' hc64 hs64 h13 h12 h11 fuel (start + cnt / 2) (cnt - cnt / 2)]
theorem computeCoarsenBand_eq {tk start cnt W0 bandPrev : ℕ} (htk1 : 1 ≤ tk) (htk : tk < 4)
    (hW0 : 0 < W0) (hbd : start + cnt ≤ 541)
    (hprev : bandPrev = packed (16384 * W0) cnt (fun k => sbWord (tk - 1) (W0 * 2 ^ (tk - 1)) (start + k)))
    (hsp : ∀ k < cnt, ∀ i < 2 ^ (14 - tk + 1),
      oddEdgeC (16384 * (123 + (start + k)) + 2 ^ (tk - 1) * (i + 1)) -
      oddEdgeC (16384 * (123 + (start + k)) + 2 ^ (tk - 1) * i) ≤ W0 * 2 ^ (tk - 1))
    (hlog : Nat.log2 (W0 * 2 ^ (tk - 1)) + 1 ≤ 2 * (W0 * 2 ^ (tk - 1)))
    (hdiff : W0 * 2 ^ (tk - 1) < 2 ^ (2 * (W0 * 2 ^ (tk - 1)))) :
    computeCoarsenBand tk start cnt W0 bandPrev =
      packed (16384 * W0) cnt (fun k => sbWord tk (W0 * 2 ^ tk) (start + k)) := by
  unfold computeCoarsenBand
  dsimp only
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq,
    forceTripleList_eq, forceTripleList_eq, forceTripleList_eq, forceTripleList_eq, forcePairList_eq,
    Nat.one_shiftLeft, hprev]
  rw [coarsenBandTree_unused tk (W0 * 2 ^ (tk - 1)) W0 _ _ _ _ _ _
    _ (mkCompactMasks (14 - tk) 64 (2 * (W0 * 2 ^ (tk - 1))))
    _ (mkCompactMasks 13 64 32) _ (mkCompactMasks 12 64 32) _ (mkCompactMasks 11 64 32)
    _ (mkSpreadMasks (14 - tk) 64 (2 * (W0 * 2 ^ (tk - 1))))
    (fun h => by simp [h]) (fun h => by simp [h])
    (fun h => by simp [h]) (fun h => by simp [h]) (fun h => by simp [h])]
  rw [coarsenBandTree_eq htk1 htk hW0 cnt start cnt le_rfl hbd hsp hlog hdiff]
  have h2W : 2 * (W0 * 2 ^ (tk - 1)) = W0 * 2 ^ tk := by
    have : 2 ^ tk = 2 * 2 ^ (tk - 1) := by rw [← pow_succ', Nat.sub_add_cancel htk1]
    rw [this]; ring
  rw [h2W]
def tierSkip : ℕ → ℕ
  | 0 => 3354
  | 1 => 1677
  | 2 => 838
  | _ => 419
theorem tierSkip_spec {tk : ℕ} (htk : tk < 4) :
    123 * 2 ^ (14 - tk) + tierSkip tk = tierO tk ∧
    tierSkip tk + tierN1 tk ≤ 541 * 2 ^ (14 - tk) := by
  interval_cases tk <;> decide
def packRowWords (rowW : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: rest => w + (packRowWords rowW rest <<< rowW)
theorem packRowWords_eq (rowW : ℕ) : ∀ (L : List ℕ),
    packRowWords rowW L = packed rowW L.length (fun j => L.getD j 0)
  | [] => by simp [packRowWords, packed, word]
  | w :: rest => by
    rw [packRowWords, packRowWords_eq rowW rest, List.length_cons, Nat.add_comm rest.length 1]
    have h1 : w = packed rowW 1 (fun j => (w :: rest).getD j 0) := by simp [packed, word, List.getD]
    have h2 : packed rowW rest.length (fun j => rest.getD j 0) =
        packed rowW rest.length (fun j => (w :: rest).getD (1 + j) 0) :=
      pack_congr rowW rest.length fun j _ => by simp [List.getD, Nat.add_comm]
    have hc := packed_concat_eq2 rowW 1 rest.length (1 + rest.length) rfl (fun j => (w :: rest).getD j 0)
    rw [Nat.mul_one] at hc
    conv_lhs => rw [h1, h2]
    exact hc
def trimAndPackRows (tk : ℕ) (rows : List ℕ) : ℕ :=
  let skipBits := 8 * tierSkip tk
  let n1Bits := 8 * tierN1 tk
  force ((1 <<< n1Bits) - 1) fun maskN1 =>
    packRowWords n1Bits (rows.map fun r => (r >>> skipBits) &&& maskN1)
theorem trimAndPackRows_extract {tk nRows : ℕ} (htk : tk < 4)
    (rows : List ℕ) (f : ℕ → ℕ → ℕ)
    (hlen : rows.length = nRows)
    (hrows : ∀ j < nRows, rows.getD j 0 = packed 8 (2 ^ (14 - tk) * 541) (f j))
    (hfit : ∀ j < nRows, Fits 8 (2 ^ (14 - tk) * 541) (f j))
    {j : ℕ} (hj : j < nRows) :
    ((trimAndPackRows tk rows >>> (8 * tierN1 tk * j)) &&& ((1 <<< (8 * tierN1 tk)) - 1)) =
      packed 8 (tierN1 tk) (fun i => f j (tierSkip tk + i)) := by
  unfold trimAndPackRows
  dsimp only
  rw [force_eq, packRowWords_eq]
  set mapped := rows.map fun r => (r >>> (8 * tierSkip tk)) &&& ((1 <<< (8 * tierN1 tk)) - 1)
  have hml : mapped.length = nRows := by simp [mapped, hlen]
  have hfm : Fits (8 * tierN1 tk) mapped.length (fun k => mapped.getD k 0) := fun k _ => by
    dsimp only
    by_cases hkl : k < mapped.length
    · rw [List.getD_eq_getElem _ _ hkl]
      dsimp only [mapped]; rw [List.getElem_map]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [Nat.one_shiftLeft]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)]; exact Nat.two_pow_pos _
  rw [packed_extract_lane _ hfm (hml.symm ▸ hj),
    List.getD_eq_getElem _ _ (hml.symm ▸ hj)]
  dsimp only [mapped]
  rw [List.getElem_map, ← List.getD_eq_getElem _ 0 (hlen.symm ▸ hj), hrows j hj]
  have hskip2 := (tierSkip_spec htk).2
  exact packed_slice_range (w := 8) (N := 2 ^ (14 - tk) * 541) (off := tierSkip tk) (len := tierN1 tk)
    (by decide) (by rw [Nat.mul_comm]; exact hskip2) (f j) (hfit j hj)
noncomputable def projectRootFromBands (tk f : ℕ) (B : TierBands tk) : ℕ :=
  let g := 14 - tk
  let rBits := rBitsOf f
  let rowBits := 1 <<< (3 + g)
  let rWidth := 1 <<< (3 + rBits)
  let wR1 := 1 <<< tk
  force (pat1 96 g) fun op96 =>
  force (pat1 (8 * f) g) fun op8f =>
  force ((1 <<< rowBits) - 1) fun rowMask =>
  force (pat1 64 13 * ((1 <<< 32) - 1)) fun m13 =>
  force (pat1 64 12 * ((1 <<< 32) - 1)) fun m12 =>
  force (pat1 64 11 * ((1 <<< 32) - 1)) fun m11 =>
  forceTripleList (if 0 < tk then mkCompactMasks 13 64 32 else []) fun cm13 =>
  forceTripleList (if 1 < tk then mkCompactMasks 12 64 32 else []) fun cm12 =>
  forceTripleList (if 2 < tk then mkCompactMasks 11 64 32 else []) fun cm11 =>
  forcePairList (mkSpreadMasks g 32 96) fun sm32to96 =>
  forcePairList (if 96 ≤ 8 * f then mkSpreadMasks g 96 (8 * f) else []) fun sm96to8f =>
  forceTripleList (if 96 ≤ 8 * f then [] else mkCompactMasks g 96 (8 * f)) fun cm96to8f =>
  forcePairList (mkOrbitTopMasks (8 * f) op8f (Nat.log2 f + 1)) fun topMasks =>
  forcePairList (if 8 * f = rWidth then [] else mkSpreadMasks g (8 * f) rWidth) fun sm8ftoR =>
  forcePairList (preSwaps (3 + rBits + g) (swapsOf rBits g)) fun pSwaps =>
  forcePairList (mkSpreadMasks g wR1 (8 * f)) fun smR1to8f =>
  let remOf (idx : ℕ) : ℕ :=
    force (subEdgesTier m13 m12 m11 cm13 cm12 cm11 tk (sbEdgesC idx)) fun e32 =>
      remEdgesPre f op96 sm32to96 sm96to8f cm96to8f e32
  let leafR1 (idx x : ℕ) : List ℕ :=
    force (applySpreadMasks smR1to8f x) fun xF =>
    force (expandBits1to8 tk op8f xF) fun loc =>
    force (remOf idx) fun rem8f =>
      finishSBToRows f rBits g op8f rowMask topMasks sm8ftoR pSwaps rem8f loc
  let projR2Band (bi start cnt bandW : ℕ) : List ℕ :=
    let W0 := bandW0 bi
    let W := W0 * (1 <<< tk)
    let mg := bandMaxGap tk bi
    let b := (mg + f - 1) / f
    let W' := max W (max (f * b) (8 * f))
    let K := f / 8
    force (pat1 W' g) fun opW' =>
    force ((1 <<< W') - 1) fun trunc =>
    force (repeatBits f b opW') fun pat =>
    force (pat * repeatBitsBin 4 8 K 1) fun hitsM =>
    force (opW' * ((1 <<< (8 * K)) - 1)) fun outM =>
    force (opW' * 255) fun outT =>
    force (opW' * (sKeep3 &&& trunc)) fun k3 =>
    force (opW' * (sMove3 &&& trunc)) fun m3 =>
    force (opW' * (sKeep2 &&& trunc)) fun k2 =>
    force (opW' * (sMove2 &&& trunc)) fun m2 =>
    force (opW' * (sKeep1 &&& trunc)) fun k1 =>
    force (opW' * (sMove1 &&& trunc)) fun m1 =>
    force (opW' * (sKeep0 &&& trunc)) fun k0 =>
    force (opW' * (sMove0 &&& trunc)) fun m0 =>
    forcePairList (if W = W' then [] else mkSpreadMasks g W W') fun smWtoW' =>
    forceTripleList (if W' = 8 * f then [] else mkCompactMasks g W' (8 * f)) fun cmW'to8f =>
    let leafR2 (idx x : ℕ) : List ℕ :=
      force (projR2SBPre W W' f b K k3 m3 k2 m2 k1 m1 k0 m0 pat hitsM outM outT smWtoW' cmW'to8f x) fun loc =>
      force (remOf idx) fun rem8f =>
        finishSBToRows f rBits g op8f rowMask topMasks sm8ftoR pSwaps rem8f loc
    projBandTree (16384 * W0) rowBits leafR2 cnt start cnt bandW
  forceNatList (projBandTree 16384 rowBits leafR1 320 0 320 B.bR1) fun rR1 =>
  forceNatList (projR2Band 0 320 126 B.b0) fun r0 =>
  forceNatList (projR2Band 1 446 26 B.b1) fun r1 =>
  forceNatList (projR2Band 2 472 19 B.b2) fun r2 =>
  forceNatList (projR2Band 3 491 16 B.b3) fun r3 =>
  forceNatList (projR2Band 4 507 14 B.b4) fun r4 =>
  forceNatList (projR2Band 5 521 11 B.b5) fun r5 =>
  forceNatList (projR2Band 6 532 9 B.b6) fun r6 =>
  forceNatList (concatRowLists (rowBits * 320) rR1 r0) fun c01 =>
  forceNatList (concatRowLists (rowBits * 26) r1 r2) fun c23 =>
  forceNatList (concatRowLists (rowBits * 16) r3 r4) fun c45 =>
  forceNatList (concatRowLists (rowBits * 11) r5 r6) fun c67 =>
  forceNatList (concatRowLists (rowBits * 446) c01 c23) fun cL =>
  forceNatList (concatRowLists (rowBits * 30) c45 c67) fun cR =>
  forceNatList (concatRowLists (rowBits * 491) cL cR) fun cAll =>
    trimAndPackRows tk cAll
end Task4791Tiers
