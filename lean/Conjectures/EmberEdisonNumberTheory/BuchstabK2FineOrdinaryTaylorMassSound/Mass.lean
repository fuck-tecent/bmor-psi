import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryExactMassSound.ExactMass
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryPackedMomentsSound.Moments

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean
-/

/-! The four-term Taylor mass bound and its combination with the exact scanner. -/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma left_taylor_deg3_le {d0 ch t : ℕ} (hd0 : 0 < d0) (hch : 1 ≤ ch)
    (hdom : 2 * (ch - 1) ≤ d0) (ht : t < ch) :
    (1 : ℝ) / ((d0 : ℝ) + 2 * (t : ℝ)) ≤
      (1 : ℝ) / (d0 : ℝ) - (2 * (t : ℝ)) / ((d0 : ℝ) ^ 2) +
      (4 * ((t : ℝ) ^ 2)) / ((d0 : ℝ) ^ 3) -
      (8 * ((d0 - 2 * (ch - 1) : ℕ) : ℝ) * ((t : ℝ) ^ 3)) / ((d0 : ℝ) ^ 5) := by
  have hdR : (0 : ℝ) < (d0 : ℝ) := Nat.cast_pos.mpr hd0
  set δ : ℝ := 2 * (t : ℝ)
  set M : ℝ := 2 * ((ch - 1 : ℕ) : ℝ)
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hδM : δ ≤ M := by
    dsimp [δ, M]
    have : (t : ℝ) ≤ ((ch - 1 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ ch - 1 by lia)
    linarith
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hsub : ((d0 - 2 * (ch - 1) : ℕ) : ℝ) = (d0 : ℝ) - M := by
    rw [Nat.cast_sub hdom]; dsimp [M]; push_cast; ring
  rw [hsub]
  have hdiff_nn : 0 ≤ (d0 : ℝ) * δ ^ 3 * (M - δ) + M * δ ^ 4 := by
    have h1 : 0 ≤ (d0 : ℝ) * δ ^ 3 * (M - δ) := mul_nonneg (mul_nonneg hdR.le (pow_nonneg hδ0 3)) (by linarith)
    have h2 : 0 ≤ M * δ ^ 4 := mul_nonneg hM0 (pow_nonneg hδ0 4)
    linarith
  have hden_pos : (0 : ℝ) < (d0 : ℝ) ^ 5 * ((d0 : ℝ) + δ) := by positivity
  have hcomb : ((1 : ℝ) / (d0 : ℝ) - (2 * (t : ℝ)) / ((d0 : ℝ) ^ 2) +
      (4 * ((t : ℝ) ^ 2)) / ((d0 : ℝ) ^ 3) -
      (8 * ((d0 : ℝ) - M) * ((t : ℝ) ^ 3)) / ((d0 : ℝ) ^ 5)) -
      (1 : ℝ) / ((d0 : ℝ) + 2 * (t : ℝ)) =
      ((d0 : ℝ) * δ ^ 3 * (M - δ) + M * δ ^ 4) / ((d0 : ℝ) ^ 5 * ((d0 : ℝ) + δ)) := by
    dsimp [δ]
    field_simp [hdR.ne', (show (d0 : ℝ) + 2 * (t : ℝ) ≠ 0 by positivity)]
    ring
  have hq_nn : 0 ≤ ((d0 : ℝ) * δ ^ 3 * (M - δ) + M * δ ^ 4) / ((d0 : ℝ) ^ 5 * ((d0 : ℝ) + δ)) :=
    div_nonneg hdiff_nn hden_pos.le
  linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma packLanes_split_half {w d : ℕ} {f : ℕ → ℕ}
    (hf : ∀ c < 2 ^ (d + 1), f c < 2 ^ w) :
    let halfBits := w <<< d
    let halfMask := (1 <<< halfBits) - 1
    (packLanes w (2 ^ (d + 1)) f &&& halfMask = packLanes w (2 ^ d) f) ∧
    (packLanes w (2 ^ (d + 1)) f >>> halfBits = packLanes w (2 ^ d) (fun c => f (2 ^ d + c))) := by
  set halfBits := w <<< d
  have hhb : halfBits = w * 2 ^ d := by dsimp [halfBits]; rw [Nat.shiftLeft_eq]
  set halfMask := (1 <<< halfBits) - 1
  have hhm : halfMask = 2 ^ halfBits - 1 := by dsimp [halfMask]; rw [Nat.shiftLeft_eq, one_mul]
  have hsplit : packLanes w (2 ^ (d + 1)) f =
      packLanes w (2 ^ d) f + packLanes w (2 ^ d) (fun c => f (2 ^ d + c)) * 2 ^ halfBits := by
    unfold packLanes
    rw [pow_succ', two_mul, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc, ← pow_add, hhb, show w * (2 ^ d + c) = w * c + w * 2 ^ d by ring]
  have hlo_lt : packLanes w (2 ^ d) f < 2 ^ halfBits := by
    rw [hhb]; exact packLanes_lt (fun c hc => hf c (by rw [pow_succ', two_mul]; lia))
  dsimp only
  constructor
  · change packLanes w (2 ^ (d + 1)) f &&& halfMask = _
    rw [hsplit, hhm, Nat.and_two_pow_sub_one_eq_mod, mul_comm _ (2 ^ halfBits),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
  · rw [hsplit, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo_lt, zero_add]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma sumChunksTree_sound (kFold pm : ℕ) :
    ∀ (d L c0 : ℕ) (acc : MassPN),
      16 * 2 ^ kFold ≤ L →
      let ch := 16 * 2 ^ kFold
      let s0 := packLanes ch (2 ^ d) (fun c => momBit 0 ch pm (c0 + c))
      let s1 := packLanes ch (2 ^ d) (fun c => momBit 1 ch pm (c0 + c))
      let s2 := packLanes ch (2 ^ d) (fun c => momBit 2 ch pm (c0 + c))
      let s3 := packLanes ch (2 ^ d) (fun c => momBit 3 ch pm (c0 + c))
      let res := sumChunksTree ch d L s0 s1 s2 s3 acc
      ((acc.p : ℝ) - (acc.n : ℝ)) / (P36 : ℝ) +
        ∑ k ∈ (Finset.range (ch * 2 ^ d)).filter (fun k => pm.testBit (ch * c0 + k)),
          (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) ≤
        ((res.p : ℝ) - (res.n : ℝ)) / (P36 : ℝ) := by
  set ch := 16 * 2 ^ kFold
  have hch_pos : 1 ≤ ch := by dsimp [ch]; have := Nat.two_pow_pos kFold; lia
  have hP36_pos : (0 : ℝ) < (P36 : ℝ) := by unfold P36; norm_num
  intro d
  induction d with
  | zero =>
    intro L c0 acc hchL
    have hs_eq : ∀ r, packLanes ch (2 ^ 0) (fun c => momBit r ch pm (c0 + c)) = momBit r ch pm c0 := by
      intro r; simp [packLanes]
    dsimp only
    rw [hs_eq 0, hs_eq 1, hs_eq 2, hs_eq 3]
    unfold sumChunksTree
    by_cases h0 : momBit 0 ch pm c0 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
      have hemp : (Finset.range ch).filter (fun k => pm.testBit (ch * c0 + k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk htb
        have hpos : 0 < momBit 0 ch pm c0 := by
          unfold momBit
          have hmem : k ∈ Finset.range ch := hk
          have hle := Finset.single_le_sum (f := fun i => i ^ 0 * if pm.testBit (ch * c0 + i) then 1 else 0)
            (fun _ _ => Nat.zero_le _) hmem
          simp only [htb, ↓reduceIte, pow_zero, mul_one] at hle
          lia
        lia
      rw [hemp, Finset.sum_empty, add_zero]
    · have h0b : (momBit 0 ch pm c0 == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]
      set s0 := momBit 0 ch pm c0
      set s1 := momBit 1 ch pm c0
      set s2 := momBit 2 ch pm c0
      set s3 := momBit 3 ch pm c0
      set d0 := 2 * L
      have hd0_pos : 0 < d0 := by dsimp [d0]; lia
      have hdom : 2 * (ch - 1) ≤ d0 := by dsimp [d0]; lia
      have hdR : (0 : ℝ) < (d0 : ℝ) := Nat.cast_pos.mpr hd0_pos
      have hsum_le :
          ∑ k ∈ (Finset.range ch).filter (fun k => pm.testBit (ch * c0 + k)),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) ≤
          (s0 : ℝ) / (d0 : ℝ) - (2 * (s1 : ℝ)) / ((d0 : ℝ) ^ 2) +
          (4 * (s2 : ℝ)) / ((d0 : ℝ) ^ 3) -
          (8 * ((d0 - 2 * (ch - 1) : ℕ) : ℝ) * (s3 : ℝ)) / ((d0 : ℝ) ^ 5) := by
        have h1 : ∑ k ∈ (Finset.range ch).filter (fun k => pm.testBit (ch * c0 + k)),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) =
            ∑ k ∈ Finset.range ch,
              (if pm.testBit (ch * c0 + k) then (1 : ℝ) / ((d0 : ℝ) + 2 * (k : ℝ)) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs
          · congr 1; dsimp [d0]; push_cast; ring
          · rfl
        rw [h1]
        have hmomR : ∀ r, (momBit r ch pm c0 : ℝ) =
            ∑ k ∈ Finset.range ch,
              (if pm.testBit (ch * c0 + k) then ((k : ℝ) ^ r) else 0) := by
          intro r; unfold momBit; push_cast
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        dsimp [s0, s1, s2, s3]
        rw [hmomR 0, hmomR 1, hmomR 2, hmomR 3]
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        split_ifs
        · simpa using left_taylor_deg3_le hd0_pos hch_pos hdom (Finset.mem_range.mp hk)
        · simp
      have ht0 : (s0 : ℝ) / (d0 : ℝ) ≤ (ceilDivNat (s0 * P36) d0 : ℝ) / (P36 : ℝ) := by
        have hcd := le_ceilDivNat_real (s0 * P36) d0 hd0_pos
        rw [div_le_div_iff₀ hdR hP36_pos]
        rw [div_le_iff₀ hdR] at hcd
        push_cast at hcd; linarith
      have ht1 : (((2 * s1 * P36) / (d0 * d0) : ℕ) : ℝ) / (P36 : ℝ) ≤ (2 * (s1 : ℝ)) / ((d0 : ℝ) ^ 2) := by
        have hd := nat_div_real_le (2 * s1 * P36) (d0 * d0) (by positivity)
        rw [div_le_div_iff₀ hP36_pos (pow_pos hdR 2)]
        rw [le_div_iff₀ (by positivity)] at hd
        push_cast at hd; nlinarith only [hd]
      have ht2 : (4 * (s2 : ℝ)) / ((d0 : ℝ) ^ 3) ≤
          (ceilDivNat (4 * s2 * P36) (d0 * d0 * d0) : ℝ) / (P36 : ℝ) := by
        have hcd := le_ceilDivNat_real (4 * s2 * P36) (d0 * d0 * d0) (by positivity)
        rw [div_le_div_iff₀ (pow_pos hdR 3) hP36_pos]
        rw [div_le_iff₀ (by positivity)] at hcd
        push_cast at hcd; nlinarith only [hcd]
      have ht3 : (((8 * (d0 - 2 * (ch - 1)) * s3 * P36) / (d0 * d0 * d0 * (d0 * d0)) : ℕ) : ℝ) / (P36 : ℝ) ≤
          (8 * ((d0 - 2 * (ch - 1) : ℕ) : ℝ) * (s3 : ℝ)) / ((d0 : ℝ) ^ 5) := by
        have hd := nat_div_real_le (8 * (d0 - 2 * (ch - 1)) * s3 * P36) (d0 * d0 * d0 * (d0 * d0)) (by positivity)
        rw [div_le_div_iff₀ hP36_pos (pow_pos hdR 5)]
        rw [le_div_iff₀ (by positivity)] at hd
        push_cast at hd; nlinarith only [hd]
      have hcast :
          (((acc.p + ceilDivNat (s0 * P36) d0 + ceilDivNat (4 * s2 * P36) (d0 * d0 * d0) : ℕ) : ℝ) -
           ((acc.n + (2 * s1 * P36) / (d0 * d0) +
             (8 * (d0 - 2 * (ch - 1)) * s3 * P36) / (d0 * d0 * d0 * (d0 * d0)) : ℕ) : ℝ)) / (P36 : ℝ) =
          ((acc.p : ℝ) - (acc.n : ℝ)) / (P36 : ℝ) +
          (ceilDivNat (s0 * P36) d0 : ℝ) / (P36 : ℝ) -
          (((2 * s1 * P36) / (d0 * d0) : ℕ) : ℝ) / (P36 : ℝ) +
          (ceilDivNat (4 * s2 * P36) (d0 * d0 * d0) : ℝ) / (P36 : ℝ) -
          (((8 * (d0 - 2 * (ch - 1)) * s3 * P36) / (d0 * d0 * d0 * (d0 * d0)) : ℕ) : ℝ) / (P36 : ℝ) := by
        push_cast; ring
      rw [hcast]
      linarith
  | succ d ih =>
    intro L c0 acc hchL
    dsimp only
    unfold sumChunksTree
    set s0 := packLanes ch (2 ^ (d + 1)) (fun c => momBit 0 ch pm (c0 + c))
    by_cases h0 : s0 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      have hemp : (Finset.range (ch * 2 ^ (d + 1))).filter (fun k => pm.testBit (ch * c0 + k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk htb
        have hklt : k < ch * 2 ^ (d + 1) := Finset.mem_range.mp hk
        set c := k / ch
        set r := k % ch
        have hc_lt : c < 2 ^ (d + 1) := (Nat.div_lt_iff_lt_mul (by lia)).mpr (by rw [mul_comm]; exact hklt)
        have hr_lt : r < ch := Nat.mod_lt k (by lia)
        have hkr : ch * c + r = k := Nat.div_add_mod k ch
        have hmom_pos : 0 < momBit 0 ch pm (c0 + c) := by
          unfold momBit
          have hle := Finset.single_le_sum
            (f := fun i => i ^ 0 * if pm.testBit (ch * (c0 + c) + i) then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr_lt)
          have heq : ch * (c0 + c) + r = ch * c0 + k := by rw [Nat.mul_add, Nat.add_assoc, hkr]
          rw [heq, htb] at hle
          simp only [↓reduceIte, pow_zero, mul_one] at hle; lia
        have hs0_pos : 0 < s0 := by
          dsimp [s0]; unfold packLanes
          have hle := Finset.single_le_sum
            (f := fun ℓ => momBit 0 ch pm (c0 + ℓ) * 2 ^ (ch * ℓ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hc_lt)
          have hpow : 1 ≤ 2 ^ (ch * c) := Nat.two_pow_pos _
          nlinarith only [hle, hmom_pos, hpow]
        lia
      rw [hemp, Finset.sum_empty, add_zero]
    · have h0b : (s0 == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hsp0 := packLanes_split_half (d := d) (w := ch)
        (fun c _ => momBit_lt_two_pow (r := 0) (k := kFold) (by decide)) (f := fun c => momBit 0 ch pm (c0 + c))
      have hsp1 := packLanes_split_half (d := d) (w := ch)
        (fun c _ => momBit_lt_two_pow (r := 1) (k := kFold) (by decide)) (f := fun c => momBit 1 ch pm (c0 + c))
      have hsp2 := packLanes_split_half (d := d) (w := ch)
        (fun c _ => momBit_lt_two_pow (r := 2) (k := kFold) (by decide)) (f := fun c => momBit 2 ch pm (c0 + c))
      have hsp3 := packLanes_split_half (d := d) (w := ch)
        (fun c _ => momBit_lt_two_pow (r := 3) (k := kFold) (by decide)) (f := fun c => momBit 3 ch pm (c0 + c))
      rw [hsp0.1, hsp0.2, hsp1.1, hsp1.2, hsp2.1, hsp2.2, hsp3.1, hsp3.2]
      have hadd_fn : ∀ r, (fun c => momBit r ch pm (c0 + (2 ^ d + c))) =
          (fun c => momBit r ch pm (c0 + 2 ^ d + c)) := fun r => by
        funext c; rw [Nat.add_assoc]
      rw [hadd_fn 0, hadd_fn 1, hadd_fn 2, hadd_fn 3]
      have hhb : ch <<< d = ch * 2 ^ d := Nat.shiftLeft_eq ch d
      rw [hhb]
      have h1 := ih L c0 acc hchL
      have h2 := ih (L + ch * 2 ^ d) (c0 + 2 ^ d)
        (sumChunksTree ch d L
          (packLanes ch (2 ^ d) (fun c => momBit 0 ch pm (c0 + c)))
          (packLanes ch (2 ^ d) (fun c => momBit 1 ch pm (c0 + c)))
          (packLanes ch (2 ^ d) (fun c => momBit 2 ch pm (c0 + c)))
          (packLanes ch (2 ^ d) (fun c => momBit 3 ch pm (c0 + c))) acc)
        (by lia)
      have hsum_split :
          ∑ k ∈ (Finset.range (ch * 2 ^ (d + 1))).filter (fun k => pm.testBit (ch * c0 + k)),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) =
          (∑ k ∈ (Finset.range (ch * 2 ^ d)).filter (fun k => pm.testBit (ch * c0 + k)),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ))) +
          (∑ k ∈ (Finset.range (ch * 2 ^ d)).filter (fun k => pm.testBit (ch * (c0 + 2 ^ d) + k)),
            (1 : ℝ) / (2 * (((L + ch * 2 ^ d) + k : ℕ) : ℝ))) := by
        simp only [Finset.sum_filter]
        rw [pow_succ', two_mul, Nat.mul_add, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show ch * c0 + (ch * 2 ^ d + k) = ch * (c0 + 2 ^ d) + k by ring, Nat.add_assoc]
      linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma evalWideMassSeg_sound {kFold logW L0 W : ℕ}
    (hlog : 4 + kFold ≤ logW) (hW : W ≤ 2 ^ logW)
    (hL0 : 16 * 2 ^ kFold ≤ L0) (hhi : 2 * (L0 + W) ≤ 13368 * 13368) :
    let res := evalWideMassSeg kFold logW L0 W
    ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / (2 * (i : ℝ)) ≤
      ((res.p : ℝ) - (res.n : ℝ)) / (P36 : ℝ) := by
  have hL0_pos : 1 ≤ L0 := (Nat.mul_pos (by decide : 0 < 16) (Nat.two_pow_pos kFold)).trans_le hL0
  have hmask := segPrimeMask_spec hL0_pos hhi
  set pm := segPrimeMask L0 W
  set ch := 16 * 2 ^ kFold
  set nLanes16 := 2 ^ (logW - 4)
  set d := logW - 4 - kFold
  have h16n : 16 * nLanes16 = 2 ^ logW := by
    dsimp [nLanes16]; rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le (by lia)]
  have hpm_lt : pm < 2 ^ (16 * nLanes16) := by
    rw [h16n]; exact lt_of_lt_of_le hmask.1 (Nat.pow_le_pow_right (by decide) hW)
  have hm0 := wideMom16_spec hpm_lt
  have hdvd : 2 ^ kFold ∣ nLanes16 := by
    dsimp [nLanes16]; exact Nat.pow_dvd_pow 2 (by lia)
  have hmf := foldK_spec pm kFold 0 nLanes16 (wideMom16 nLanes16 pm) hdvd
    (by simpa using hm0.1) (by simpa using hm0.2.1) (by simpa using hm0.2.2.1) (by simpa using hm0.2.2.2)
  have hdiv_eq : nLanes16 / 2 ^ kFold = 2 ^ d := by
    dsimp [nLanes16, d]; rw [Nat.pow_div (by lia) (by decide)]
  have hsum := sumChunksTree_sound kFold pm d L0 0 emptyMassPN hL0
  simp only [emptyMassPN, Nat.cast_zero, sub_self, zero_div, zero_add, Nat.mul_zero] at hsum
  have heval_eq : evalWideMassSeg kFold logW L0 W =
      sumChunksTree ch d L0
        (packLanes ch (2 ^ d) (momBit 0 ch pm))
        (packLanes ch (2 ^ d) (momBit 1 ch pm))
        (packLanes ch (2 ^ d) (momBit 2 ch pm))
        (packLanes ch (2 ^ d) (momBit 3 ch pm)) emptyMassPN := by
    unfold evalWideMassSeg
    have hch_eq : 16 <<< kFold = ch := by dsimp [ch]; rw [Nat.shiftLeft_eq]
    have hn_eq : 1 <<< (logW - 4) = nLanes16 := by dsimp [nLanes16]; rw [Nat.shiftLeft_eq, one_mul]
    dsimp only
    rw [hch_eq, hn_eq]
    have h0' : (foldK kFold 16 nLanes16 (wideMom16 nLanes16 pm)).s0 =
        packLanes ch (2 ^ d) (momBit 0 ch pm) := by simpa [ch, hdiv_eq] using hmf.1
    have h1' : (foldK kFold 16 nLanes16 (wideMom16 nLanes16 pm)).s1 =
        packLanes ch (2 ^ d) (momBit 1 ch pm) := by simpa [ch, hdiv_eq] using hmf.2.1
    have h2' : (foldK kFold 16 nLanes16 (wideMom16 nLanes16 pm)).s2 =
        packLanes ch (2 ^ d) (momBit 2 ch pm) := by simpa [ch, hdiv_eq] using hmf.2.2.1
    have h3' : (foldK kFold 16 nLanes16 (wideMom16 nLanes16 pm)).s3 =
        packLanes ch (2 ^ d) (momBit 3 ch pm) := by simpa [ch, hdiv_eq] using hmf.2.2.2
    rw [h0', h1', h2', h3']
  have hch2d : ch * 2 ^ d = 2 ^ logW := by
    dsimp [ch, d]
    rw [show (16 : ℕ) = 2 ^ 4 by decide, mul_assoc, ← pow_add, ← pow_add,
      Nat.add_sub_of_le (by lia), Nat.add_sub_of_le (by lia)]
  have himg_sum :
      ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / (2 * (i : ℝ)) =
      ∑ k ∈ (Finset.range (ch * 2 ^ d)).filter (fun k => pm.testBit k),
        (1 : ℝ) / (2 * ((L0 + k : ℕ) : ℝ)) := by
    have himg : oddPrimesIdx L0 (L0 + W) =
        ((Finset.range (ch * 2 ^ d)).filter (fun k => pm.testBit k)).image (L0 + ·) := by
      ext i
      simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hi1, hi2⟩, hpr⟩
        refine ⟨i - L0, ⟨by rw [hch2d]; lia, ?_⟩, by lia⟩
        rw [hmask.2 (i - L0) (by lia), show L0 + (i - L0) = i by lia]
        exact decide_eq_true hpr
      · rintro ⟨k, ⟨hk1, htb⟩, rfl⟩
        have hkW : k < W := by
          by_contra hge
          have hzero : pm.testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hmask.1 (Nat.pow_le_pow_right (by decide) (by lia)))
          rw [hzero] at htb; cases htb
        rw [hmask.2 k hkW, decide_eq_true_eq] at htb
        exact ⟨⟨by lia, by lia⟩, htb⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h => by lia)]
  dsimp only
  rw [heval_eq, himg_sum]
  exact hsum

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma runWideMassSegs_sound (kFold logW : ℕ) (hlog : 4 + kFold ≤ logW) :
    ∀ (fuel L L1 : ℕ) (acc : MassPN),
      16 * 2 ^ kFold ≤ L → 2 * L1 ≤ 13368 * 13368 →
      (L1 - L) ≤ fuel * (2 ^ logW) →
      let res := runWideMassSegs kFold logW fuel L L1 acc
      ((acc.p : ℝ) - (acc.n : ℝ)) / (P36 : ℝ) +
        ∑ i ∈ oddPrimesIdx L L1, (1 : ℝ) / (2 * (i : ℝ)) ≤
      ((res.p : ℝ) - (res.n : ℝ)) / (P36 : ℝ)
  | 0, L, L1, acc, _, _, hfuel => by
    have hle : L1 ≤ L := by lia
    have hemp : oddPrimesIdx L L1 = ∅ := by
      ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]; lia
    simp [runWideMassSegs, hemp]
  | fuel + 1, L, L1, acc, hL0, hhi, hfuel => by
    dsimp only
    unfold runWideMassSegs
    by_cases hle : L1 ≤ L
    · simp only [hle, ↓reduceIte]
      have hemp : oddPrimesIdx L L1 = ∅ := by
        ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]; lia
      simp [hemp]
    · simp only [hle, ↓reduceIte]
      have hsegW : 1 <<< logW = 2 ^ logW := by rw [Nat.shiftLeft_eq, one_mul]
      set W := min (1 <<< logW) (L1 - L)
      have hW_le : W ≤ 2 ^ logW := by dsimp [W]; rw [← hsegW]; exact Nat.min_le_left _ _
      have hLW_le : L + W ≤ L1 := by dsimp [W]; lia
      have hseg := evalWideMassSeg_sound hlog hW_le hL0 (by lia)
      have hfuel' : L1 - (L + W) ≤ fuel * 2 ^ logW := by
        dsimp [W]; rw [hsegW]
        by_cases hmin : 2 ^ logW ≤ L1 - L
        · rw [Nat.min_eq_left hmin]; lia
        · rw [Nat.min_eq_right (by lia)]; lia
      have hih := runWideMassSegs_sound kFold logW hlog fuel (L + W) L1
        (addMassPN acc (evalWideMassSeg kFold logW L W)) (by lia) hhi hfuel'
      have hu := oddPrimesIdx_union_disj (by lia : L ≤ L + W) hLW_le
      rw [hu.1, Finset.sum_union hu.2]
      have hadd :
          (((addMassPN acc (evalWideMassSeg kFold logW L W)).p : ℝ) -
           ((addMassPN acc (evalWideMassSeg kFold logW L W)).n : ℝ)) / (P36 : ℝ) =
          ((acc.p : ℝ) - (acc.n : ℝ)) / (P36 : ℝ) +
          (((evalWideMassSeg kFold logW L W).p : ℝ) -
           ((evalWideMassSeg kFold logW L W).n : ℝ)) / (P36 : ℝ) := by
        unfold addMassPN; push_cast; ring
      dsimp only at hseg hih
      linarith

lemma eps16_245_ge : 4000000 ≤ eps16 245 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma certMass36_valid {j : ℕ} (hj147 : 147 ≤ j) (hj304 : j ≤ 304) :
    ∑ p ∈ oddPrimesIoc (eps16 (j - 1)) (eps16 j), (1 : ℝ) / ((p : ℝ) - 1) ≤
      (certMass36 j : ℝ) / (P36 : ℝ) := by
  set A := eps16 (j - 1)
  set B := eps16 j
  have hA1 : 1 ≤ A := eps16_ge_one (by lia)
  have hB_le : B ≤ 178482300 := by
    have := eps16_mono_le hj304 le_rfl
    rwa [eps16_304_eq] at this
  set L0 := (A + 1) / 2
  set L1 := (B + 1) / 2
  have hL0_pos : 1 ≤ L0 := by dsimp [L0]; lia
  have hL1_hi : 2 * L1 ≤ 13368 * 13368 := by dsimp [L1]; lia
  have himg := oddPrimesIoc_eq_image_idx (B := B) hA1
  have hcast : ∀ i : ℕ, (((2 * i + 1 : ℕ) : ℝ) - 1) = 2 * (i : ℝ) := fun i => by push_cast; ring
  have hsum_eq : ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1) =
      ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / (2 * (i : ℝ)) := by
    rw [himg, Finset.sum_image (fun _ _ _ _ h => by lia)]
    refine Finset.sum_congr rfl fun i _ => by rw [hcast]
  rw [hsum_eq]
  unfold certMass36
  dsimp only
  change _ ≤ ((if L1 ≤ L0 then 0 else if j ≤ 245 then
      runExactMassSegs ((L1 - L0) / SEG_W_EXACT18 + 2) L0 L1 0
    else
      (runWideMassSegs (kFoldForBin18 j) (logWForBin18 j)
        ((L1 - L0) / (1 <<< logWForBin18 j) + 2) L0 L1 emptyMassPN).p -
      (runWideMassSegs (kFoldForBin18 j) (logWForBin18 j)
        ((L1 - L0) / (1 <<< logWForBin18 j) + 2) L0 L1 emptyMassPN).n : ℕ) : ℝ) / (P36 : ℝ)
  by_cases hle : L1 ≤ L0
  · simp only [hle, ↓reduceIte]
    have hemp : oddPrimesIdx L0 L1 = ∅ := by
      ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]; lia
    simp [hemp]
  · simp only [hle, ↓reduceIte]
    by_cases hj245 : j ≤ 245
    · simp only [hj245, ↓reduceIte]
      have hfuel : L1 - L0 ≤ ((L1 - L0) / SEG_W_EXACT18 + 2) * SEG_W_EXACT18 := by
        have hdm := Nat.div_add_mod (L1 - L0) SEG_W_EXACT18
        have hlt := Nat.mod_lt (L1 - L0) (show 0 < SEG_W_EXACT18 by decide)
        unfold SEG_W_EXACT18 at *
        lia
      have hrun := runExactMassSegs_sound ((L1 - L0) / SEG_W_EXACT18 + 2) L0 L1 0 hL0_pos hL1_hi hfuel
      simpa using hrun
    · simp only [hj245, ↓reduceIte]
      set kFold := kFoldForBin18 j
      set logW := logWForBin18 j
      have hparams : 4 + kFold ≤ logW ∧ 16 * 2 ^ kFold ≤ 16384 := by
        dsimp [kFold, logW, kFoldForBin18, logWForBin18]
        split_ifs <;> decide
      have hA_ge : 4000000 ≤ A := eps16_245_ge.trans (eps16_mono_le (by lia) (by lia))
      have hL0_big : 16 * 2 ^ kFold ≤ L0 := by dsimp [L0]; lia
      have hsegW : 1 <<< logW = 2 ^ logW := by rw [Nat.shiftLeft_eq, one_mul]
      have hfuel : L1 - L0 ≤ ((L1 - L0) / (1 <<< logW) + 2) * 2 ^ logW := by
        rw [hsegW]
        have hdm := Nat.div_add_mod (L1 - L0) (2 ^ logW)
        have hlt := Nat.mod_lt (L1 - L0) (Nat.two_pow_pos logW)
        have : 1 ≤ 2 ^ logW := Nat.two_pow_pos logW
        nlinarith only [hdm, hlt, this]
      have hrun := runWideMassSegs_sound kFold logW hparams.1
        ((L1 - L0) / (1 <<< logW) + 2) L0 L1 emptyMassPN hL0_big hL1_hi hfuel
      simp only [emptyMassPN, Nat.cast_zero, sub_self, zero_div, zero_add] at hrun
      set res := runWideMassSegs kFold logW ((L1 - L0) / (1 <<< logW) + 2) L0 L1 emptyMassPN
      have hsum_nn : 0 ≤ ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / (2 * (i : ℝ)) :=
        Finset.sum_nonneg fun i _ => by positivity
      have hP36_pos : (0 : ℝ) < (P36 : ℝ) := by unfold P36; norm_num
      have hpn_real : (0 : ℝ) ≤ ((res.p : ℝ) - (res.n : ℝ)) / (P36 : ℝ) := hsum_nn.trans hrun
      have hpn_le : res.n ≤ res.p := by
        have hsub_nn : (0 : ℝ) ≤ (res.p : ℝ) - (res.n : ℝ) := by
          have := mul_nonneg hpn_real hP36_pos.le
          rwa [div_mul_cancel₀ _ hP36_pos.ne'] at this
        have : (res.n : ℝ) ≤ (res.p : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub hpn_le]
      exact hrun

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
