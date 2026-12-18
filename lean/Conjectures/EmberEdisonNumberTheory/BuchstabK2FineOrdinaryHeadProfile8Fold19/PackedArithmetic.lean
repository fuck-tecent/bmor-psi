import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold19.Checker

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof

open HeadProfSwar

section SwarBitAlgebra

/-- Pack `N` lanes of width `W` bits into a single natural number. -/
def packW (W N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, f i * (2 ^ W) ^ i

/-- Pack `N` standard `B`-bit SWAR lanes. -/
abbrev packVec (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  packW B N f

private lemma packW_zero (W : ℕ) (f : ℕ → ℕ) : packW W 0 f = 0 := by
  simp [packW]

private lemma packW_one (W : ℕ) (f : ℕ → ℕ) : packW W 1 f = f 0 := by
  simp [packW]

lemma packW_congr {W N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, f i = g i) :
    packW W N f = packW W N g := by
  unfold packW
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

lemma packW_add (W N : ℕ) (f g : ℕ → ℕ) :
    packW W N f + packW W N g = packW W N (fun i => f i + g i) := by
  simp only [packW, ← Finset.sum_add_distrib, add_mul]

private lemma packW_sub {W N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, g i ≤ f i) :
    packW W N f - packW W N g = packW W N (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [packW_add]
  exact packW_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm

private lemma packW_mul_left (W N c : ℕ) (f : ℕ → ℕ) :
    c * packW W N f = packW W N (fun i => c * f i) := by
  simp only [packW, Finset.mul_sum, mul_assoc]

private lemma packW_mul_right (W N c : ℕ) (f : ℕ → ℕ) :
    packW W N f * c = packW W N (fun i => f i * c) := by
  simp only [packW, Finset.sum_mul, mul_right_comm]

private lemma packVec_split (M : ℕ) (f : ℕ → ℕ) :
    packVec (M + M) f = packVec M f + (packVec M (fun i => f (M + i)) <<< (M * B)) := by
  simp only [packVec, packW, Finset.sum_range_add, Nat.shiftLeft_eq, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_mul]
  ring

private lemma packW_lt (W N : ℕ) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ W) :
    packW W N f < (2 ^ W) ^ N := by
  induction N with
  | zero => simp [packW]
  | succ n ih =>
    simp only [packW, Finset.sum_range_succ, pow_succ]
    have h1 : packW W n f < (2 ^ W) ^ n := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f n + 1 ≤ 2 ^ W := hf n (Nat.lt_succ_self n)
    have h3 : (f n + 1) * (2 ^ W) ^ n ≤ 2 ^ W * (2 ^ W) ^ n := Nat.mul_le_mul_right _ h2
    have h4 : f n * (2 ^ W) ^ n + (2 ^ W) ^ n = (f n + 1) * (2 ^ W) ^ n := by ring
    have h5 : (2 ^ W) ^ n * 2 ^ W = 2 ^ W * (2 ^ W) ^ n := mul_comm _ _
    unfold packW at h1
    lia

private lemma testBit_add_mul_two_pow {a b s : ℕ} (ha : a < 2 ^ s) (k : ℕ) :
    (a + b * 2 ^ s).testBit k = if k < s then a.testBit k else b.testBit (k - s) := by
  by_cases hks : k < s
  · simp only [hks, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hsub : s = k + ((s - k - 1) + 1) := by lia
    have hpow : 2 ^ s = 2 ^ k * (2 * 2 ^ (s - k - 1)) := by
      conv_lhs => rw [hsub, pow_add, pow_succ']
    have hdiv : (a + b * 2 ^ s) / 2 ^ k = a / 2 ^ k + b * (2 * 2 ^ (s - k - 1)) := by
      rw [hpow, ← mul_assoc, mul_comm b (2 ^ k), mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    rw [hdiv]
    have hmod : (a / 2 ^ k + b * (2 * 2 ^ (s - k - 1))) % 2 = (a / 2 ^ k) % 2 := by
      rw [show b * (2 * 2 ^ (s - k - 1)) = 2 * (b * 2 ^ (s - k - 1)) by ring,
        Nat.add_mul_mod_self_left]
    rw [hmod]
  · simp only [hks, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hks' : k = s + (k - s) := by lia
    have hdiv : (a + b * 2 ^ s) / 2 ^ k = b / 2 ^ (k - s) := by
      conv_lhs => rw [hks', pow_add, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

private lemma testBit_packW (W : ℕ) (hW : 0 < W) (N : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ W) (k : ℕ) :
    (packW W N f).testBit k = if k / W < N then (f (k / W)).testBit (k % W) else false := by
  induction N with
  | zero => simp [packW]
  | succ n ih =>
    have hstep : packW W (n + 1) f = packW W n f + f n * 2 ^ (n * W) := by
      simp only [packW, Finset.sum_range_succ, pow_mul, mul_comm n W]
    have hlt : packW W n f < 2 ^ (n * W) := by
      rw [mul_comm n W, pow_mul]
      exact packW_lt W n f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    rw [hstep, testBit_add_mul_two_pow hlt]
    by_cases hk : k < n * W
    · have hdiv_lt : k / W < n := (Nat.div_lt_iff_lt_mul hW).mpr hk
      have hdiv_lt' : k / W < n + 1 := Nat.lt_succ_of_lt hdiv_lt
      simp only [hk, hdiv_lt', ↓reduceIte]
      rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))]
      simp only [hdiv_lt, ↓reduceIte]
    · simp only [hk, ↓reduceIte]
      have hge : n ≤ k / W := (Nat.le_div_iff_mul_le hW).mpr (Nat.le_of_not_lt hk)
      by_cases hk2 : k < (n + 1) * W
      · have hdiv_lt' : k / W < n + 1 := (Nat.div_lt_iff_lt_mul hW).mpr hk2
        have hdiv_eq : k / W = n := by lia
        have hmod_eq : k - n * W = k % W := by
          have hdm := Nat.div_add_mod k W
          rw [hdiv_eq, mul_comm W n] at hdm
          lia
        simp only [hdiv_lt', ↓reduceIte]; rw [hdiv_eq, hmod_eq]
      · have hge2 : n + 1 ≤ k / W := (Nat.le_div_iff_mul_le hW).mpr (Nat.le_of_not_lt hk2)
        have hnot : ¬ k / W < n + 1 := by lia
        simp only [hnot, ↓reduceIte]
        have hksub : W ≤ k - n * W := by
          have : (n + 1) * W = n * W + W := by ring
          lia
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (hf n (Nat.lt_succ_self n)) (Nat.pow_le_pow_right (by decide) hksub))

private lemma B_pos : 0 < B := by decide

private lemma testBit_packVec (N : ℕ) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ B) (k : ℕ) :
    (packVec N f).testBit k = if k / B < N then (f (k / B)).testBit (k % B) else false :=
  testBit_packW B B_pos N f hf k

private lemma packVec_land (N : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ B) (hg : ∀ i < N, g i < 2 ^ B) :
    packVec N f &&& packVec N g = packVec N (fun i => f i &&& g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_packVec N f hf, testBit_packVec N g hg,
    testBit_packVec N _ (fun i hi => lt_of_le_of_lt Nat.and_le_left (hf i hi))]
  by_cases h : k / B < N <;> simp [h, Nat.testBit_and]

private lemma packVec_xor (N : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ B) (hg : ∀ i < N, g i < 2 ^ B) :
    packVec N f ^^^ packVec N g = packVec N (fun i => f i ^^^ g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_packVec N f hf, testBit_packVec N g hg,
    testBit_packVec N _ (fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi))]
  by_cases h : k / B < N <;> simp [h, Nat.testBit_xor]

private lemma packVec_shiftRight_lane (N s : ℕ) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ B) :
    packVec N f >>> (s * B) = packVec N (fun i => if i + s < N then f (i + s) else 0) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, testBit_packVec N f hf,
    testBit_packVec N _ (fun i _ => by
      split_ifs with h
      · exact hf (i + s) h
      · exact Nat.two_pow_pos B)]
  have hdiv : (k + s * B) / B = k / B + s := by
    rw [Nat.add_mul_div_right _ _ B_pos]
  have hmod : (k + s * B) % B = k % B := by
    rw [Nat.add_mul_mod_self_right]
  rw [Nat.add_comm (s * B) k, hdiv, hmod]
  by_cases h1 : k / B + s < N
  · have h2 : k / B < N := by lia
    simp [h1, h2]
  · by_cases h2 : k / B < N <;> simp [h1, h2]

private lemma packVec_shiftRight_within (N s : ℕ) (f : ℕ → ℕ)
    (hdvd : ∀ i < N, 2 ^ s ∣ f i) :
    packVec N f >>> s = packVec N (fun i => f i >>> s) := by
  rw [Nat.shiftRight_eq_div_pow]
  have heq : packVec N f = packVec N (fun i => f i >>> s) * 2 ^ s := by
    rw [packW_mul_right]
    refine packW_congr fun i hi => ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.div_mul_cancel (hdvd i hi)]
  rw [heq, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]

private lemma geom_sum_pow (R N : ℕ) (hR : 1 < R) :
    (R ^ N - 1) / (R - 1) = ∑ i ∈ Finset.range N, R ^ i := by
  have hmul : (R - 1) * ∑ i ∈ Finset.range N, R ^ i = R ^ N - 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      have h1 : 1 ≤ R ^ n := Nat.one_le_pow n R (by lia)
      have h2 : (R - 1) * R ^ n + R ^ n = R ^ n * R := by
        zify [show 1 ≤ R by lia]
        ring
      have h3 : R ^ n ≤ R ^ n * R := Nat.le_mul_of_pos_right _ (by lia)
      lia
  rw [← hmul, Nat.mul_div_cancel_left _ (by lia)]

lemma one_shiftLeft_eq_pow (n : ℕ) : (1 <<< n) = 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]

private lemma laneMask_eq : LANE_MASK = 2 ^ B - 1 := by
  simp [LANE_MASK, one_shiftLeft_eq_pow]

private lemma laneMask_lt : LANE_MASK < 2 ^ B := by
  rw [laneMask_eq]
  exact Nat.sub_lt (Nat.two_pow_pos B) Nat.zero_lt_one

private lemma repLane_eq_packVec (N c : ℕ) :
    repLane N c = packVec N (fun _ => c) := by
  unfold repLane
  rw [one_shiftLeft_eq_pow, laneMask_eq, mul_comm N B, pow_mul,
    geom_sum_pow (2 ^ B) N (by exact Nat.one_lt_two_pow B_pos.ne')]
  simp [packVec, packW, Finset.mul_sum]

private lemma allMask_eq_packVec (N : ℕ) :
    (1 <<< (N * B)) - 1 = packVec N (fun _ => LANE_MASK) := by
  rw [one_shiftLeft_eq_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_two_pow_sub_one, testBit_packVec N _ (fun _ _ => laneMask_lt),
    laneMask_eq, Nat.testBit_two_pow_sub_one]
  have hmod : k % B < B := Nat.mod_lt k B_pos
  have hiff : k < N * B ↔ k / B < N := (Nat.div_lt_iff_lt_mul B_pos).symm
  by_cases h : k / B < N
  · simp [h, hmod, hiff.mpr h]
  · simp [h, show ¬ k < N * B from fun hk => h (hiff.mp hk)]

private lemma hiMask_eq_packVec (d i : ℕ) (hi : i < d) :
    hiMask d i = packVec (2 ^ d) (fun m => if m.testBit i then LANE_MASK else 0) := by
  unfold hiMask
  simp only [one_shiftLeft_eq_pow]
  set blockBits : ℕ := 2 ^ i * B
  set pairBits : ℕ := 2 * blockBits
  set nPairs : ℕ := 2 ^ (d - 1 - i)
  have hbb_pos : 0 < blockBits := Nat.mul_pos (Nat.two_pow_pos i) B_pos
  have hpb_pos : 0 < pairBits := by lia
  have hpb_lt : 1 < 2 ^ pairBits := Nat.one_lt_two_pow hpb_pos.ne'
  have htot : nPairs * pairBits = 2 ^ d * B := by
    dsimp only [nPairs, pairBits, blockBits]
    have hpow : 2 ^ (d - 1 - i) * 2 * 2 ^ i = 2 ^ d := by
      rw [← pow_succ, ← pow_add]
      congr 1; lia
    calc 2 ^ (d - 1 - i) * (2 * (2 ^ i * B))
        = (2 ^ (d - 1 - i) * 2 * 2 ^ i) * B := by ring
      _ = 2 ^ d * B := by rw [hpow]
  have hpack :
      ((2 ^ blockBits - 1) <<< blockBits) *
          ((2 ^ (nPairs * pairBits) - 1) / (2 ^ pairBits - 1)) =
        packW pairBits nPairs (fun _ => (2 ^ blockBits - 1) * 2 ^ blockBits) := by
    rw [mul_comm nPairs pairBits, show 2 ^ (pairBits * nPairs) = (2 ^ pairBits) ^ nPairs from pow_mul 2 pairBits nPairs,
      geom_sum_pow (2 ^ pairBits) nPairs hpb_lt, Nat.shiftLeft_eq]
    simp [packW, Finset.mul_sum]
  rw [hpack]
  have hone_lt : (2 ^ blockBits - 1) * 2 ^ blockBits < 2 ^ pairBits := by
    have h2 : 2 ^ pairBits = 2 ^ blockBits * 2 ^ blockBits := by
      dsimp only [pairBits]; rw [two_mul, pow_add]
    rw [h2]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos blockBits) Nat.zero_lt_one)
      (Nat.two_pow_pos blockBits)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_packW pairBits hpb_pos nPairs _ (fun _ _ => hone_lt),
    testBit_packVec (2 ^ d) _ (fun m _ => by
      split_ifs
      · exact laneMask_lt
      · exact Nat.two_pow_pos B)]
  have hlt_iff : k / pairBits < nPairs ↔ k / B < 2 ^ d := by
    rw [Nat.div_lt_iff_lt_mul hpb_pos, Nat.div_lt_iff_lt_mul B_pos, htot]
  by_cases hlt : k / B < 2 ^ d
  · have hlt' : k / pairBits < nPairs := hlt_iff.mpr hlt
    simp only [hlt, hlt', ↓reduceIte]
    have htb_one :
        ((2 ^ blockBits - 1) * 2 ^ blockBits).testBit (k % pairBits) =
          decide (blockBits ≤ k % pairBits) := by
      have h0 := testBit_add_mul_two_pow (a := 0) (b := 2 ^ blockBits - 1) (s := blockBits)
        (Nat.two_pow_pos blockBits) (k % pairBits)
      rw [Nat.zero_add] at h0
      rw [h0]
      by_cases hcm : k % pairBits < blockBits
      · simp [hcm, show ¬ blockBits ≤ k % pairBits by lia]
      · have hle : blockBits ≤ k % pairBits := by lia
        have hlt_rem : k % pairBits - blockBits < blockBits := by
          have := Nat.mod_lt k hpb_pos
          dsimp only [pairBits] at this
          lia
        simp [hcm, hle, Nat.testBit_two_pow_sub_one, hlt_rem]
    rw [htb_one]
    have hbit_eq : decide (blockBits ≤ k % pairBits) = (k / B).testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv_bb : k / blockBits = (k / B) / 2 ^ i := by
        dsimp only [blockBits]
        rw [mul_comm (2 ^ i) B, ← Nat.div_div_eq_div_mul]
      have hq : (k % pairBits) / blockBits = (k / blockBits) % 2 := by
        dsimp only [pairBits]
        have hdm := Nat.div_add_mod k (2 * blockBits)
        have hmod_lt := Nat.mod_lt k hpb_pos
        have hdiv1 : k / blockBits = 2 * (k / (2 * blockBits)) + (k % (2 * blockBits)) / blockBits := by
          conv_lhs => rw [← hdm]
          rw [show 2 * blockBits * (k / (2 * blockBits)) = blockBits * (2 * (k / (2 * blockBits))) by ring,
            Nat.mul_add_div hbb_pos]
        rw [hdiv1, Nat.mul_add_mod_self_left]
        exact (Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hbb_pos).mpr hmod_lt)).symm
      rw [← hdiv_bb]
      have hiff : blockBits ≤ k % pairBits ↔ (k / blockBits) % 2 = 1 := by
        rw [← hq]
        have hmod_lt : k % pairBits < 2 * blockBits := Nat.mod_lt k hpb_pos
        constructor
        · intro hle
          have h1 : 1 ≤ (k % pairBits) / blockBits := (Nat.le_div_iff_mul_le hbb_pos).mpr (by lia)
          have h2 : (k % pairBits) / blockBits < 2 := (Nat.div_lt_iff_lt_mul hbb_pos).mpr hmod_lt
          lia
        · intro heq
          have h1 : 1 ≤ (k % pairBits) / blockBits := by lia
          have := (Nat.le_div_iff_mul_le hbb_pos).mp h1
          lia
      simp [hiff]
    rw [hbit_eq]
    cases (k / B).testBit i with
    | false => simp
    | true =>
      simp only [↓reduceIte, laneMask_eq, Nat.testBit_two_pow_sub_one]
      exact (decide_eq_true (Nat.mod_lt k B_pos)).symm
  · have hlt' : ¬ k / pairBits < nPairs := fun h => hlt (hlt_iff.mp h)
    simp [hlt, hlt']

end SwarBitAlgebra

section SwarOpsSound

lemma testBit_two_pow_add_local (a n k : ℕ) (hn : n.testBit a = false) :
    (2 ^ a + n).testBit k = (decide (a = k) || n.testBit k) := by
  induction a generalizing n k with
  | zero =>
    have hev : n % 2 = 0 := by
      rw [Nat.testBit_zero] at hn
      simp only [decide_eq_false_iff_not] at hn
      lia
    cases k with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or]
      have : (1 + n) % 2 = 1 := by lia
      simp [this]
    | succ k' =>
      simp only [pow_zero, Nat.testBit_succ, decide_eq_false (Nat.zero_ne_add_one k'), Bool.false_or]
      have hdiv : (1 + n) / 2 = n / 2 := by lia
      rw [hdiv]
  | succ a' ih =>
    rw [Nat.testBit_succ] at hn
    cases k with
    | zero =>
      simp only [pow_succ', Nat.testBit_zero, decide_eq_false (Nat.succ_ne_zero a'), Bool.false_or]
      have : (2 * 2 ^ a' + n) % 2 = n % 2 := Nat.mul_add_mod_self_left 2 (2 ^ a') n
      rw [this]
    | succ k' =>
      simp only [pow_succ', Nat.testBit_succ, Nat.succ.injEq]
      have hdiv : (2 * 2 ^ a' + n) / 2 = 2 ^ a' + n / 2 := Nat.mul_add_div (by decide) (2 ^ a') n
      rw [hdiv]
      exact ih (n / 2) k' hn

lemma sosWithMasks_sound (d : ℕ) (f : ℕ → ℕ)
    (hsum_lt : ∀ m < 2 ^ d,
      (∑ m' ∈ Finset.range (2 ^ d),
        if (∀ b < d, m.testBit b = true → m'.testBit b = true) then f m' else 0) < 2 ^ B) :
    sosWithMasks (mkHiMasks d) (packVec (2 ^ d) f) =
      packVec (2 ^ d) (fun m =>
        ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < d, m.testBit b = true → m'.testBit b = true) then f m' else 0) := by
  classical
  have hgo :
      ∀ (rem j : ℕ) (g : ℕ → ℕ), rem + j = d →
        (∀ m < 2 ^ d, g m = ∑ m' ∈ Finset.range (2 ^ d),
          if (∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
             (∀ b, j ≤ b → m'.testBit b = m.testBit b)
          then f m' else 0) →
        sosWithMasks (mkHiMasksGo d rem j) (packVec (2 ^ d) g) =
          packVec (2 ^ d) (fun m =>
            ∑ m' ∈ Finset.range (2 ^ d),
              if (∀ b < d, m.testBit b = true → m'.testBit b = true) then f m' else 0) := by
    intro rem
    induction rem with
    | zero =>
      intro j g hjd hg
      have hjeq : j = d := by lia
      subst j
      simp only [mkHiMasksGo, sosWithMasks]
      refine packW_congr fun m hm => ?_
      rw [hg m hm]
      refine Finset.sum_congr rfl fun m' hm' => ?_
      have hm'_lt : m' < 2 ^ d := Finset.mem_range.mp hm'
      have hhi : ∀ b, d ≤ b → m'.testBit b = m.testBit b := fun b hb => by
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm'_lt (Nat.pow_le_pow_right (by decide) hb)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hb))]
      have hiff : ((∀ b < d, m.testBit b = true → m'.testBit b = true) ∧
          (∀ b, d ≤ b → m'.testBit b = m.testBit b)) ↔
          (∀ b < d, m.testBit b = true → m'.testBit b = true) := ⟨And.left, fun h => ⟨h, hhi⟩⟩
      simp only [hiff]
    | succ rem' ih =>
      intro j g hjd hg
      have hjd_lt : j < d := by lia
      have hg_lt : ∀ m < 2 ^ d, g m < 2 ^ B := fun m hm => by
        rw [hg m hm]
        refine lt_of_le_of_lt ?_ (hsum_lt m hm)
        refine Finset.sum_le_sum fun m' _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          intro b hb hmb
          by_cases hbj : b < j
          · exact h1.1 b hbj hmb
          · rw [h1.2 b (by lia), hmb]
        · exact Nat.zero_le _
        · exact le_rfl
      simp only [mkHiMasksGo, sosWithMasks]
      rw [hiMask_eq_packVec d j hjd_lt,
        packVec_land (2 ^ d) g _ hg_lt (fun m _ => by
          split_ifs
          · exact laneMask_lt
          · exact Nat.two_pow_pos B)]
      have hland_simp :
          packVec (2 ^ d) (fun m => g m &&& if m.testBit j = true then LANE_MASK else 0) =
            packVec (2 ^ d) (fun m => if m.testBit j = true then g m else 0) := by
        refine packW_congr fun m hm => ?_
        cases m.testBit j with
        | false => simp
        | true =>
          simp only [↓reduceIte, laneMask_eq]
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hg_lt m hm)]
      rw [hland_simp, one_shiftLeft_eq_pow,
        packVec_shiftRight_lane (2 ^ d) (2 ^ j) _ (fun m hm => by
          split_ifs
          · exact hg_lt m hm
          · exact Nat.two_pow_pos B),
        packW_add]
      set gNext : ℕ → ℕ := fun m =>
        g m + if m + 2 ^ j < 2 ^ d then
          if (m + 2 ^ j).testBit j = true then g (m + 2 ^ j) else 0
        else 0
      refine ih (j + 1) gNext (by lia) fun m hm => ?_
      dsimp only [gNext]
      by_cases hmj : m.testBit j = false
      · have hm2_lt : m + 2 ^ j < 2 ^ d := by
          have hq_even : (m / 2 ^ j) % 2 = 0 := by
            rw [Nat.testBit_eq_decide_div_mod_eq] at hmj
            simp only [decide_eq_false_iff_not] at hmj
            lia
          have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
          have hd_split : 2 ^ d = 2 ^ j * (2 * 2 ^ rem') := by
            rw [← hjd, show rem' + 1 + j = j + (rem' + 1) by lia, pow_add, pow_succ']
          have hq_lt : m / 2 ^ j < 2 * 2 ^ rem' := by
            rw [hd_split] at hm
            exact (Nat.div_lt_iff_lt_mul h2j_pos).mpr (by rw [mul_comm]; exact hm)
          have hdm := Nat.div_add_mod m (2 ^ j)
          have hmod_lt := Nat.mod_lt m h2j_pos
          have hmul : 2 ^ j * (m / 2 ^ j + 1 + 1) ≤ 2 ^ j * (2 * 2 ^ rem') :=
            Nat.mul_le_mul_left _ (by lia)
          have heq1 : 2 ^ j * (m / 2 ^ j + 1 + 1) = 2 ^ j * (m / 2 ^ j) + 2 ^ j + 2 ^ j := by ring
          rw [hd_split]; lia
        have hbit_add : ∀ b, (m + 2 ^ j).testBit b = (decide (b = j) || m.testBit b) := fun b => by
          rw [Nat.add_comm]
          simpa [eq_comm] using testBit_two_pow_add_local j m b hmj
        have hm2_j : (m + 2 ^ j).testBit j = true := by simp [hbit_add]
        simp only [hm2_lt, hm2_j, ↓reduceIte]
        rw [hg m hm, hg (m + 2 ^ j) hm2_lt, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have h1_iff :
            ((∀ b < j, (m + 2 ^ j).testBit b = true → m'.testBit b = true) ∧
              ∀ b, j ≤ b → m'.testBit b = (m + 2 ^ j).testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = true ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => hl b hb (by rw [hbit_add, hmb, Bool.or_true]),
              by simpa [hbit_add] using hr j le_rfl, fun b hb => by
                have h := hr b (by lia); rw [hbit_add] at h
                simpa [show b ≠ j by lia] using h⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨fun b hb hmb => hl b hb (by
              rw [hbit_add] at hmb; simpa [show b ≠ j by lia] using hmb), fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · simp [hbit_add, hmj']
            · rw [hbit_add, hr b (by lia)]; simp [show b ≠ j by lia]
        have h0_iff :
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              m'.testBit j = false ∧ ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩; exact ⟨hl, hmj ▸ hr j le_rfl, fun b hb => hr b (by lia)⟩
          · rintro ⟨hl, hmj', hr⟩
            refine ⟨hl, fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · rw [hmj', hmj]
            · exact hr b (by lia)
        have ht_iff :
            ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩; exact ⟨fun b hb => hl b (by lia), hr⟩
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => ?_, hr⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
            · exact hl b hlt hmb
            · rw [hmj] at hmb; exact absurd hmb Bool.false_ne_true
        simp only [h0_iff, h1_iff, ht_iff]
        cases hmj' : m'.testBit j <;> by_cases hP : ∀ b < j, m.testBit b = true → m'.testBit b = true <;>
          by_cases hQ : ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b <;> simp [hP]
      · have hmjt : m.testBit j = true := by cases hm_eq : m.testBit j <;> simp_all
        have hm2_j_false : (m + 2 ^ j).testBit j = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hmjt ⊢
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hmjt ⊢
          rw [Nat.add_div_right _ (Nat.two_pow_pos j)]
          lia
        simp only [hm2_j_false, Bool.false_eq_true, ↓reduceIte, ite_self, Nat.add_zero]
        rw [hg m hm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have hiff :
            ((∀ b < j, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j ≤ b → m'.testBit b = m.testBit b) ↔
            ((∀ b < j + 1, m.testBit b = true → m'.testBit b = true) ∧
              ∀ b, j + 1 ≤ b → m'.testBit b = m.testBit b) := by
          constructor
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb hmb => ?_, fun b hb => hr b (by lia)⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | hbeq
            · exact hl b hlt hmb
            · rw [hbeq, hr j le_rfl, hmjt]
          · rintro ⟨hl, hr⟩
            refine ⟨fun b hb => hl b (by lia), fun b hb => ?_⟩
            rcases eq_or_lt_of_le hb with rfl | hgt
            · rw [hl j (Nat.lt_succ_self j) hmjt, hmjt]
            · exact hr b (by lia)
        simp [hiff]
  refine hgo d 0 f (Nat.add_zero d) fun m hm => ?_
  rw [Finset.sum_eq_single m]
  · split_ifs with h
    · rfl
    · exact absurd ⟨fun _ hb => absurd hb (Nat.not_lt_zero _), fun _ _ => rfl⟩ h
  · intro m' _ hne
    split_ifs with h
    · exact absurd (Nat.eq_of_testBit_eq fun b => h.2 b (Nat.zero_le b)) hne
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot

private lemma halfBias_eq : HALF_BIAS = 2 ^ SIGN_BIT := by
  simp [HALF_BIAS, SIGN_BIT, one_shiftLeft_eq_pow]

private lemma two_mul_halfBias_lt : 2 * HALF_BIAS < 2 ^ B := by
  rw [halfBias_eq, ← pow_succ']
  exact Nat.pow_lt_pow_right (by decide) (by decide : SIGN_BIT + 1 < B)

private lemma hb_sub_lt {H B2 p q : ℕ} (hp : p < H) (h2 : 2 * H < B2) : H + p - q < B2 := by lia
private lemma hb_sub_lt_two {H p q : ℕ} (hp : p < H) : H + p - q < 2 * H := by lia
private lemma hb_le_add {H p q : ℕ} (hq : q < H) : q ≤ H + p := by lia
private lemma hb_ge_of_le {H p q : ℕ} (hq : q < H) (hqp : q ≤ p) : H ≤ H + p - q := by lia
private lemma hb_lt_of_gt {H p q : ℕ} (hq : q < H) (hqp : ¬ q ≤ p) : H + p - q < H := by lia
private lemma hb_sub_cancel_ge {H p q : ℕ} : H + p - q - H = p - q := by lia
private lemma hb_sub_cancel_lt {H p q : ℕ} (hq : q < H) (hqp : ¬ q ≤ p) : H - (H + p - q) = q - p := by lia
private lemma natAbs_sub_of_le {p q : ℕ} (h : q ≤ p) : ((p : ℤ) - (q : ℤ)).natAbs = p - q := by lia
private lemma natAbs_sub_of_gt {p q : ℕ} (h : ¬ q ≤ p) : ((p : ℤ) - (q : ℤ)).natAbs = q - p := by lia
private lemma div_eq_one_of_bounds {x H : ℕ} (hH : 0 < H) (h1 : H ≤ x) (h2 : x < 2 * H) : x / H = 1 := by
  have ha : 1 ≤ x / H := (Nat.le_div_iff_mul_le hH).mpr (by simpa using h1)
  have hb : x / H < 2 := (Nat.div_lt_iff_lt_mul hH).mpr h2
  lia

lemma halfBias_lt_two_pow_B : HALF_BIAS < 2 ^ B :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left HALF_BIAS (by decide)) two_mul_halfBias_lt

private lemma land_laneMask {x : ℕ} (hx : x < 2 ^ B) : x &&& LANE_MASK = x := by
  rw [laneMask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

private lemma absDiff_sign_lane {pi qi : ℕ} (hpi : pi < HALF_BIAS) (hqi : qi < HALF_BIAS) :
    ((HALF_BIAS + pi - qi) &&& 2 ^ SIGN_BIT) = if qi ≤ pi then 2 ^ SIGN_BIT else 0 := by
  have hdi_lt : HALF_BIAS + pi - qi < 2 * 2 ^ SIGN_BIT := halfBias_eq ▸ hb_sub_lt_two hpi
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hk : k = SIGN_BIT
  · subst hk
    simp only [decide_true, Bool.and_true]
    have hdiv : (HALF_BIAS + pi - qi) / 2 ^ SIGN_BIT = if qi ≤ pi then 1 else 0 := by
      split_ifs with hqp
      · exact div_eq_one_of_bounds (Nat.two_pow_pos SIGN_BIT) (halfBias_eq ▸ hb_ge_of_le hqi hqp) hdi_lt
      · exact Nat.div_eq_of_lt (halfBias_eq ▸ hb_lt_of_gt hqi hqp)
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    split_ifs with hqp
    · simp only [Nat.testBit_two_pow, decide_true]
    · simp only [Nat.zero_testBit]; rfl
  · have hne : SIGN_BIT ≠ k := Ne.symm hk
    simp only [decide_eq_false hne, Bool.and_false]
    split_ifs
    · simp only [Nat.testBit_two_pow, decide_eq_false hne]
    · exact (Nat.zero_testBit k).symm

private lemma absDiff_masks (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < HALF_BIAS) (hq : ∀ i < N, q i < HALF_BIAS) :
    let d := fun i => HALF_BIAS + p i - q i
    let posLane := packVec N (fun i => if q i ≤ p i then LANE_MASK else 0)
    let negLane := packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK)
    repLane N HALF_BIAS + packVec N p - packVec N q = packVec N d ∧
    ((packVec N d &&& repLane N (1 <<< SIGN_BIT)) >>> SIGN_BIT) * LANE_MASK = posLane ∧
    ((1 <<< (N * B)) - 1) ^^^ posLane = negLane := by
  dsimp only
  set d : ℕ → ℕ := fun i => HALF_BIAS + p i - q i
  have hd_lt : ∀ i < N, d i < 2 ^ B := fun i hi => hb_sub_lt (hp i hi) two_mul_halfBias_lt
  refine ⟨?_, ?_, ?_⟩
  · rw [repLane_eq_packVec, packW_add, packW_sub (fun i hi => hb_le_add (hq i hi))]
  · have hpb : packVec N d &&& repLane N (1 <<< SIGN_BIT) =
        packVec N (fun i => if q i ≤ p i then 2 ^ SIGN_BIT else 0) := by
      rw [repLane_eq_packVec, one_shiftLeft_eq_pow,
        packVec_land N d _ hd_lt (fun _ _ => halfBias_eq ▸ halfBias_lt_two_pow_B)]
      exact packW_congr fun i hi => absDiff_sign_lane (hp i hi) (hq i hi)
    rw [hpb, packVec_shiftRight_within N SIGN_BIT _ (fun i _ => by split_ifs; exact dvd_refl _; exact dvd_zero _),
      packW_mul_right]
    refine packW_congr fun i _ => ?_
    split_ifs
    · rw [Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.two_pow_pos SIGN_BIT), one_mul]
    · rw [Nat.shiftRight_eq_div_pow, Nat.zero_div, zero_mul]
  · rw [allMask_eq_packVec, packVec_xor N _ _ (fun _ _ => laneMask_lt)
      (fun i _ => by split_ifs; exact laneMask_lt; exact Nat.two_pow_pos B)]
    refine packW_congr fun i _ => ?_
    split_ifs
    · exact Nat.xor_self LANE_MASK
    · exact Nat.xor_zero LANE_MASK

private lemma absDiff_pos_part (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < HALF_BIAS) (hq : ∀ i < N, q i < HALF_BIAS) :
    let d := fun i => HALF_BIAS + p i - q i
    let posLane := packVec N (fun i => if q i ≤ p i then LANE_MASK else 0)
    (packVec N d &&& posLane) - (packVec N (fun _ => HALF_BIAS) &&& posLane) =
      packVec N (fun i => if q i ≤ p i then p i - q i else 0) := by
  dsimp only
  set d : ℕ → ℕ := fun i => HALF_BIAS + p i - q i
  have hd_lt : ∀ i < N, d i < 2 ^ B := fun i hi => hb_sub_lt (hp i hi) two_mul_halfBias_lt
  have hpl_lt : ∀ i < N, (if q i ≤ p i then LANE_MASK else 0) < 2 ^ B := fun i _ => by
    split_ifs; exact laneMask_lt; exact Nat.two_pow_pos B
  have h1 : packVec N d &&& packVec N (fun i => if q i ≤ p i then LANE_MASK else 0) =
      packVec N (fun i => if q i ≤ p i then d i else 0) := by
    rw [packVec_land N d _ hd_lt hpl_lt]
    exact packW_congr fun i hi => by split_ifs; exact land_laneMask (hd_lt i hi); exact Nat.and_zero _
  have h2 : packVec N (fun _ => HALF_BIAS) &&& packVec N (fun i => if q i ≤ p i then LANE_MASK else 0) =
      packVec N (fun i => if q i ≤ p i then HALF_BIAS else 0) := by
    rw [packVec_land N _ _ (fun _ _ => halfBias_lt_two_pow_B) hpl_lt]
    exact packW_congr fun i _ => by split_ifs; exact land_laneMask halfBias_lt_two_pow_B; exact Nat.and_zero _
  rw [h1, h2, packW_sub (fun i hi => by split_ifs with hqp; exact hb_ge_of_le (hq i hi) hqp; exact le_rfl)]
  refine packW_congr fun i _ => ?_
  by_cases hqp : q i ≤ p i
  · simp only [hqp, ↓reduceIte, d]; exact hb_sub_cancel_ge
  · simp only [hqp, ↓reduceIte, Nat.sub_self]

private lemma absDiff_neg_part (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < HALF_BIAS) (hq : ∀ i < N, q i < HALF_BIAS) :
    let d := fun i => HALF_BIAS + p i - q i
    let negLane := packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK)
    (packVec N (fun _ => HALF_BIAS) &&& negLane) - (packVec N d &&& negLane) =
      packVec N (fun i => if q i ≤ p i then 0 else q i - p i) := by
  dsimp only
  set d : ℕ → ℕ := fun i => HALF_BIAS + p i - q i
  have hd_lt : ∀ i < N, d i < 2 ^ B := fun i hi => hb_sub_lt (hp i hi) two_mul_halfBias_lt
  have hnl_lt : ∀ i < N, (if q i ≤ p i then 0 else LANE_MASK) < 2 ^ B := fun i _ => by
    split_ifs; exact Nat.two_pow_pos B; exact laneMask_lt
  have h3 : packVec N (fun _ => HALF_BIAS) &&& packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK) =
      packVec N (fun i => if q i ≤ p i then 0 else HALF_BIAS) := by
    rw [packVec_land N _ _ (fun _ _ => halfBias_lt_two_pow_B) hnl_lt]
    exact packW_congr fun i _ => by split_ifs; exact Nat.and_zero _; exact land_laneMask halfBias_lt_two_pow_B
  have h4 : packVec N d &&& packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK) =
      packVec N (fun i => if q i ≤ p i then 0 else d i) := by
    rw [packVec_land N d _ hd_lt hnl_lt]
    exact packW_congr fun i hi => by split_ifs; exact Nat.and_zero _; exact land_laneMask (hd_lt i hi)
  rw [h3, h4, packW_sub (fun i hi => by split_ifs with hqp; exact le_rfl; exact le_of_lt (hb_lt_of_gt (hq i hi) hqp))]
  refine packW_congr fun i hi => ?_
  by_cases hqp : q i ≤ p i
  · simp only [hqp, ↓reduceIte, Nat.sub_self]
  · simp only [hqp, ↓reduceIte, d]; exact hb_sub_cancel_lt (hq i hi) hqp

private lemma absDiff_combine (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < HALF_BIAS) (hq : ∀ i < N, q i < HALF_BIAS) :
    let d := fun i => HALF_BIAS + p i - q i
    let posLane := packVec N (fun i => if q i ≤ p i then LANE_MASK else 0)
    let negLane := packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK)
    ((packVec N d &&& posLane) - (repLane N HALF_BIAS &&& posLane)) +
    ((repLane N HALF_BIAS &&& negLane) - (packVec N d &&& negLane)) =
      packVec N (fun i => ((p i : ℤ) - (q i : ℤ)).natAbs) := by
  dsimp only
  rw [repLane_eq_packVec, absDiff_pos_part N p q hp hq, absDiff_neg_part N p q hp hq, packW_add]
  refine packW_congr fun i _ => ?_
  by_cases hqp : q i ≤ p i
  · simp only [hqp, ↓reduceIte, Nat.add_zero]; exact (natAbs_sub_of_le hqp).symm
  · simp only [hqp, ↓reduceIte, Nat.zero_add]; exact (natAbs_sub_of_gt hqp).symm

lemma absDiffPacked_sound (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < HALF_BIAS) (hq : ∀ i < N, q i < HALF_BIAS) :
    absDiffPacked ((1 <<< (N * B)) - 1) (repLane N HALF_BIAS) (repLane N (1 <<< SIGN_BIT))
        (packVec N p) (packVec N q) =
      packVec N (fun i => ((p i : ℤ) - (q i : ℤ)).natAbs) := by
  obtain ⟨hdiff, hpos, hneg⟩ := absDiff_masks N p q hp hq
  have hcomb := absDiff_combine N p q hp hq
  have hbody : ∀ (diff posLane negLane : ℕ),
      diff = packVec N (fun i => HALF_BIAS + p i - q i) →
      posLane = packVec N (fun i => if q i ≤ p i then LANE_MASK else 0) →
      negLane = packVec N (fun i => if q i ≤ p i then 0 else LANE_MASK) →
      ((diff &&& posLane) - (repLane N HALF_BIAS &&& posLane)) +
      ((repLane N HALF_BIAS &&& negLane) - (diff &&& negLane)) =
      packVec N (fun i => ((p i : ℤ) - (q i : ℤ)).natAbs) := by
    rintro _ _ _ rfl rfl rfl; exact hcomb
  unfold absDiffPacked
  exact hbody _ _ _ hdiff (by rw [hdiff, hpos]) (by rw [hdiff, hpos, hneg])

lemma dotPacked_sound (N : ℕ) (hN : 0 < N) (a w : ℕ → ℕ) (Ma Mw : ℕ)
    (ha : ∀ i < N, a i ≤ Ma) (hw : ∀ j < N, w j ≤ Mw)
    (hbound : N * Ma * Mw < 2 ^ B) :
    dotPacked N (packVec N a) (packVec N w) =
      ∑ i ∈ Finset.range N, a i * w (N - 1 - i) := by
  set R : ℕ := 2 ^ B
  have hR_pos : 0 < R := Nat.two_pow_pos B
  have hprod_sum :
      packVec N a * packVec N w =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, (a p.1 * w p.2) * R ^ (p.1 + p.2) := by
    rw [Finset.sum_product, packVec, packVec, packW, packW, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change a i * R ^ i * (w j * R ^ j) = a i * w j * R ^ (i + j)
    rw [pow_add]; ring
  set S := Finset.range N ×ˢ Finset.range N
  set Slo := S.filter (fun p => p.1 + p.2 < N - 1)
  set Smid := S.filter (fun p => p.1 + p.2 = N - 1)
  set Shi := S.filter (fun p => N ≤ p.1 + p.2)
  have hpart :
      ∑ p ∈ S, (a p.1 * w p.2) * R ^ (p.1 + p.2) =
        (∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2)) +
        (∑ p ∈ Smid, (a p.1 * w p.2) * R ^ (p.1 + p.2)) +
        (∑ p ∈ Shi, (a p.1 * w p.2) * R ^ (p.1 + p.2)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 < N - 1)
      (fun p => (a p.1 * w p.2) * R ^ (p.1 + p.2))).symm
    rw [h1]
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ p.1 + p.2 < N - 1))
      (fun p => p.1 + p.2 = N - 1) (fun p => (a p.1 * w p.2) * R ^ (p.1 + p.2))).symm
    rw [h2, ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_filter, Smid]; lia
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_filter, Shi]; lia
  -- Bound `Slo` as a packed sum over `k < N - 1`
  set c : ℕ → ℕ := fun k => ∑ p ∈ S.filter (fun p => p.1 + p.2 = k), a p.1 * w p.2
  have hc_lt : ∀ k < N, c k < R := by
    intro k hk
    have hcard : (S.filter (fun p => p.1 + p.2 = k)).card ≤ N := by
      have hsub : S.filter (fun p => p.1 + p.2 = k) ⊆
          (Finset.range N).image (fun i => (i, k - i)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hpk⟩
        rcases Finset.mem_product.mp hpS with ⟨hi, _⟩
        exact Finset.mem_image.mpr ⟨p.1, hi, by ext <;> simp; lia⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hle : c k ≤ (S.filter (fun p => p.1 + p.2 = k)).card * (Ma * Mw) := by
      calc c k ≤ ∑ _p ∈ S.filter (fun p => p.1 + p.2 = k), Ma * Mw := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hi, hj⟩
            exact Nat.mul_le_mul (ha p.1 (Finset.mem_range.mp hi)) (hw p.2 (Finset.mem_range.mp hj))
        _ = (S.filter (fun p => p.1 + p.2 = k)).card * (Ma * Mw) := by simp
    calc c k ≤ (S.filter (fun p => p.1 + p.2 = k)).card * (Ma * Mw) := hle
      _ ≤ N * (Ma * Mw) := Nat.mul_le_mul_right _ hcard
      _ = N * Ma * Mw := by ring
      _ < R := hbound
  have hlo_eq : ∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2) = packW B (N - 1) c := by
    rw [packW]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Slo) (t := Finset.range (N - 1))
      (g := fun p => p.1 + p.2) (f := fun p => (a p.1 * w p.2) * R ^ (p.1 + p.2))
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < N - 1 := Finset.mem_range.mp hk
    rw [Finset.sum_mul]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_filter, Slo]
      constructor
      · rintro ⟨⟨hpS, _⟩, rfl⟩; exact ⟨hpS, rfl⟩
      · rintro ⟨hpS, rfl⟩; exact ⟨⟨hpS, hk_lt⟩, rfl⟩
    · rw [(Finset.mem_filter.mp hp).2]
  have hlo_lt : ∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2) < R ^ (N - 1) := by
    rw [hlo_eq]
    exact packW_lt B (N - 1) c (fun k hk => hc_lt k (by lia))
  have hmid_eq :
      ∑ p ∈ Smid, (a p.1 * w p.2) * R ^ (p.1 + p.2) =
        (∑ i ∈ Finset.range N, a i * w (N - 1 - i)) * R ^ (N - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      ext
      · exact heq
      · dsimp only at heq; lia
    · intro i hi
      have hilt : i < N := Finset.mem_range.mp hi
      exact ⟨(i, N - 1 - i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr (by lia)⟩, by lia⟩, rfl⟩
    · intro p hp
      have hsum := (Finset.mem_filter.mp hp).2
      rw [hsum, show p.2 = N - 1 - p.1 by lia]
  have hmid_lt : (∑ i ∈ Finset.range N, a i * w (N - 1 - i)) < R := by
    have hcm : (∑ i ∈ Finset.range N, a i * w (N - 1 - i)) = c (N - 1) := by
      have := hmid_eq
      have hc_eq : ∑ p ∈ Smid, (a p.1 * w p.2) * R ^ (p.1 + p.2) = c (N - 1) * R ^ (N - 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
      rw [hc_eq] at this
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hR_pos (N - 1)) this.symm
    rw [hcm]
    exact hc_lt (N - 1) (by lia)
  have hhi_dvd : ∃ Q : ℕ, ∑ p ∈ Shi, (a p.1 * w p.2) * R ^ (p.1 + p.2) = Q * R * R ^ (N - 1) := by
    refine ⟨∑ p ∈ Shi, (a p.1 * w p.2) * R ^ (p.1 + p.2 - N), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hge : N ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
    have hsub : p.1 + p.2 = (p.1 + p.2 - N) + 1 + (N - 1) := by
      have h1 := Nat.sub_add_cancel hge
      have h2 := Nat.sub_add_cancel hN
      lia
    conv_lhs => rw [hsub, pow_add, pow_add, pow_one]
    ring
  rcases hhi_dvd with ⟨Q, hQ⟩
  unfold dotPacked
  rw [hprod_sum, hpart, hmid_eq, hQ, Nat.shiftRight_eq_div_pow, laneMask_eq,
    Nat.and_two_pow_sub_one_eq_mod, mul_comm (N - 1) B, pow_mul]
  change ((∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2)) +
      (∑ i ∈ Finset.range N, a i * w (N - 1 - i)) * R ^ (N - 1) +
      Q * R * R ^ (N - 1)) / R ^ (N - 1) % R = _
  rw [add_assoc, ← add_mul, Nat.add_mul_div_right _ _ (pow_pos hR_pos (N - 1)),
    Nat.div_eq_of_lt hlo_lt, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid_lt]

end SwarOpsSound

section BitRevAndMasks

def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, m => (m % 2) * 2 ^ d + bitRev d (m / 2)

lemma bitRev_lt (d m : ℕ) : bitRev d m < 2 ^ d := by
  induction d generalizing m with
  | zero => simp [bitRev]
  | succ d ih =>
    simp only [bitRev, pow_succ]
    have h1 := ih (m / 2)
    have h2 : m % 2 ≤ 1 := by lia
    have h3 : m % 2 * 2 ^ d ≤ 2 ^ d := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    lia

private lemma testBit_bitRev (d m b : ℕ) (hb : b < d) :
    (bitRev d m).testBit b = m.testBit (d - 1 - b) := by
  induction d generalizing m b with
  | zero => lia
  | succ d ih =>
    simp only [bitRev]
    rw [Nat.add_comm, testBit_add_mul_two_pow (bitRev_lt d (m / 2))]
    by_cases hbd : b < d
    · simp only [hbd, ↓reduceIte]
      rw [ih (m / 2) b hbd]
      have hidx : d + 1 - 1 - b = (d - 1 - b) + 1 := by lia
      rw [hidx, Nat.testBit_succ]
    · have hbeq : b = d := by lia
      subst b
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
      have h0 : d + 1 - 1 - d = 0 := by lia
      rw [h0, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

lemma bitRev_invol (d m : ℕ) (hm : m < 2 ^ d) : bitRev d (bitRev d m) = m := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < d
  · rw [testBit_bitRev d _ b hb, testBit_bitRev d m (d - 1 - b) (by lia)]
    congr 1; lia
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitRev_lt d _) (Nat.pow_le_pow_right (by decide) (by lia))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by lia)))]

lemma bitRev_superset_iff (d m m' : ℕ) :
    (∀ b < d, m.testBit b = true → m'.testBit b = true) ↔
    (∀ b < d, (bitRev d m).testBit b = true → (bitRev d m').testBit b = true) := by
  constructor
  · intro h b hb htb
    rw [testBit_bitRev d m b hb] at htb
    rw [testBit_bitRev d m' b hb]
    exact h (d - 1 - b) (by lia) htb
  · intro h b hb htb
    have h1 := h (d - 1 - b) (by lia)
    rw [testBit_bitRev d m (d - 1 - b) (by lia), testBit_bitRev d m' (d - 1 - b) (by lia),
      show d - 1 - (d - 1 - b) = b by lia] at h1
    exact h1 htb

lemma sum_bitRev {α : Type*} [AddCommMonoid α] (d : ℕ) (g : ℕ → α) :
    ∑ m ∈ Finset.range (2 ^ d), g (bitRev d m) = ∑ m ∈ Finset.range (2 ^ d), g m := by
  refine Finset.sum_nbij (bitRev d) ?_ ?_ ?_ ?_
  · intro m _; exact Finset.mem_range.mpr (bitRev_lt d m)
  · intro m1 hm1 m2 hm2 heq
    have h1 := congrArg (bitRev d) heq
    rwa [bitRev_invol d m1 (Finset.mem_range.mp hm1),
      bitRev_invol d m2 (Finset.mem_range.mp hm2)] at h1
  · intro m hm
    exact ⟨bitRev d m, Finset.mem_range.mpr (bitRev_lt d m),
      bitRev_invol d m (Finset.mem_range.mp hm)⟩
  · intro _ _; rfl

private lemma bitRev_succ_split (d j : ℕ) (hj : j < 2 ^ (d + 1)) :
    (j < 2 ^ d → bitRev (d + 1) j % 2 = 0 ∧ bitRev (d + 1) j / 2 = bitRev d j) ∧
    (2 ^ d ≤ j → bitRev (d + 1) j % 2 = 1 ∧ bitRev (d + 1) j / 2 = bitRev d (j - 2 ^ d)) := by
  set m := bitRev (d + 1) j
  have hm_lt : m < 2 ^ (d + 1) := bitRev_lt (d + 1) j
  have hinv : (m % 2) * 2 ^ d + bitRev d (m / 2) = j := by
    have := bitRev_invol (d + 1) j hj
    simpa [m, bitRev] using this
  have hbr_lt : bitRev d (m / 2) < 2 ^ d := bitRev_lt d (m / 2)
  have hm2_lt : m / 2 < 2 ^ d := by rw [pow_succ'] at hm_lt; lia
  constructor
  · intro hlt
    have hmod0 : m % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · exact h
      · rw [h, one_mul] at hinv; lia
    rw [hmod0, zero_mul, zero_add] at hinv
    refine ⟨hmod0, ?_⟩
    rw [← hinv, bitRev_invol d (m / 2) hm2_lt]
  · intro hge
    have hmod1 : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · rw [h, zero_mul, zero_add] at hinv; lia
      · exact h
    rw [hmod1, one_mul] at hinv
    have hsub : j - 2 ^ d = bitRev d (m / 2) := by lia
    refine ⟨hmod1, ?_⟩
    rw [hsub, bitRev_invol d (m / 2) hm2_lt]

abbrev MaskEntry := ℕ × ℕ × ℤ × ℕ × ℕ × ℕ

def stepMask (item : ℕ × ℕ) (e : MaskEntry) : MaskEntry :=
  ((item.1 - 1) * e.1, item.2 + e.2.1, -e.2.2.1,
   max (3 * item.2 + 1) (item.2 + e.2.2.2.2.1), item.2 + e.2.2.2.1, (item.1 - 2) * e.2.2.2.2.2)

private def runMasks (block : List (ℕ × ℕ)) (acc : List MaskEntry) : List MaskEntry :=
  block.foldl (fun a item => a ++ a.map (stepMask item)) acc

private def buildHeadMasksFrom (block : List (ℕ × ℕ)) (init : MaskEntry) : List MaskEntry :=
  runMasks block [init]

lemma buildHeadMasks_eq_from (block : List (ℕ × ℕ)) :
    buildHeadMasks block = buildHeadMasksFrom block (1, 0, 1, 0, 0, 1) := by
  rfl

private lemma runMasks_length (block : List (ℕ × ℕ)) (acc : List MaskEntry) :
    (runMasks block acc).length = acc.length * 2 ^ block.length := by
  induction block generalizing acc with
  | nil => simp [runMasks]
  | cons item rest ih =>
    simp only [runMasks, List.foldl_cons] at ih ⊢
    rw [ih, List.length_append, List.length_map, List.length_cons, pow_succ]
    ring

private lemma runMasks_getD_stride (block : List (ℕ × ℕ)) (acc : List MaskEntry)
    (d0 : MaskEntry) (k r : ℕ) (hk : k < 2 ^ block.length) (hr : r < acc.length) :
    (runMasks block acc).getD (k * acc.length + r) d0 =
      (runMasks block [acc.getD r d0]).getD k d0 := by
  induction block using List.reverseRecOn generalizing k with
  | nil =>
    have hk0 : k = 0 := by simp at hk; lia
    subst hk0
    simp [runMasks]
  | append_singleton bs item ih =>
    have hstep : ∀ l, runMasks (bs ++ [item]) l = runMasks bs l ++ (runMasks bs l).map (stepMask item) := by
      intro l; unfold runMasks; rw [List.foldl_append]; rfl
    rw [hstep acc, hstep [acc.getD r d0]]
    have hlen_acc : (runMasks bs acc).length = acc.length * 2 ^ bs.length := runMasks_length bs acc
    have hlen_one : (runMasks bs [acc.getD r d0]).length = 2 ^ bs.length := by
      simpa using runMasks_length bs [acc.getD r d0]
    simp only [List.length_append, List.length_singleton, pow_succ] at hk
    by_cases hkb : k < 2 ^ bs.length
    · have hidx_lt : k * acc.length + r < (runMasks bs acc).length := by
        rw [hlen_acc]
        have h1 : (k + 1) * acc.length ≤ 2 ^ bs.length * acc.length := Nat.mul_le_mul_right _ hkb
        have h2 : (k + 1) * acc.length = k * acc.length + acc.length := by ring
        rw [mul_comm acc.length]; lia
      have hL1 : (runMasks bs acc ++ List.map (stepMask item) (runMasks bs acc)).getD (k * acc.length + r) d0 =
          (runMasks bs acc).getD (k * acc.length + r) d0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map]; lia),
          List.getElem_append_left hidx_lt, ← List.getD_eq_getElem _ _ hidx_lt]
      have hR1 : (runMasks bs [acc.getD r d0] ++ List.map (stepMask item) (runMasks bs [acc.getD r d0])).getD k d0 =
          (runMasks bs [acc.getD r d0]).getD k d0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map, hlen_one]; lia),
          List.getElem_append_left (by rw [hlen_one]; exact hkb),
          ← List.getD_eq_getElem _ _ (by rw [hlen_one]; exact hkb)]
      rw [hL1, hR1]
      exact ih k hkb
    · set k' := k - 2 ^ bs.length
      have hk'_lt : k' < 2 ^ bs.length := by lia
      have hidx_ge : (runMasks bs acc).length ≤ k * acc.length + r := by
        rw [hlen_acc, mul_comm acc.length]
        have h1 : 2 ^ bs.length * acc.length ≤ k * acc.length := Nat.mul_le_mul_right _ (by lia)
        lia
      have hidx_sub : k * acc.length + r - (runMasks bs acc).length = k' * acc.length + r := by
        rw [hlen_acc, mul_comm acc.length]
        have h1 : k = 2 ^ bs.length + k' := by lia
        rw [h1, add_mul]; lia
      have hk'_idx_lt : k' * acc.length + r < (runMasks bs acc).length := by
        rw [hlen_acc]
        have h1 : (k' + 1) * acc.length ≤ 2 ^ bs.length * acc.length := Nat.mul_le_mul_right _ hk'_lt
        have h2 : (k' + 1) * acc.length = k' * acc.length + acc.length := by ring
        rw [mul_comm acc.length]; lia
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map]; lia),
        List.getElem_append_right hidx_ge, List.getElem_map,
        List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map, hlen_one]; lia),
        List.getElem_append_right (by rw [hlen_one]; lia), List.getElem_map]
      have hL : (runMasks bs acc)[k * acc.length + r - (runMasks bs acc).length]'(by lia) =
          (runMasks bs acc).getD (k' * acc.length + r) d0 := by
        rw [List.getD_eq_getElem _ _ hk'_idx_lt]; congr 1
      have hk_sub_eq : k - (runMasks bs [acc.getD r d0]).length = k' := by rw [hlen_one]
      have hR : (runMasks bs [acc.getD r d0])[k - (runMasks bs [acc.getD r d0]).length]'(by rw [hlen_one]; lia) =
          (runMasks bs [acc.getD r d0]).getD k' d0 := by
        symm
        rw [List.getD_eq_getElem _ _ (by rw [hlen_one]; exact hk'_lt)]
        congr 1
        exact hk_sub_eq.symm
      rw [hL, hR, ih k' hk'_lt]

def entryAt (block : List (ℕ × ℕ)) (init : MaskEntry) (j : ℕ) : MaskEntry :=
  (buildHeadMasksFrom block init).getD (bitRev block.length j) (1, 0, 1, 0, 0, 1)

private lemma entryAt_nil (init : MaskEntry) (j : ℕ) :
    entryAt [] init j = init := by
  simp [entryAt, buildHeadMasksFrom, runMasks, bitRev]

private lemma entryAt_cons (item : ℕ × ℕ) (rest : List (ℕ × ℕ)) (init : MaskEntry)
    (j : ℕ) (hj : j < 2 ^ (rest.length + 1)) :
    entryAt (item :: rest) init j =
      if j < 2 ^ rest.length then entryAt rest init j
      else entryAt rest (stepMask item init) (j - 2 ^ rest.length) := by
  unfold entryAt buildHeadMasksFrom
  simp only [List.length_cons]
  have hrun : runMasks (item :: rest) [init] = runMasks rest [init, stepMask item init] := by
    simp [runMasks]
  rw [hrun]
  set m := bitRev (rest.length + 1) j
  have hm_lt : m < 2 ^ (rest.length + 1) := bitRev_lt (rest.length + 1) j
  have hm2_lt : m / 2 < 2 ^ rest.length := by rw [pow_succ'] at hm_lt; lia
  have hdecomp : m = (m / 2) * 2 + m % 2 := by lia
  have hmod_lt : m % 2 < ([init, stepMask item init] : List MaskEntry).length := by simp; lia
  have hstride := runMasks_getD_stride rest [init, stepMask item init] (1, 0, 1, 0, 0, 1)
    (m / 2) (m % 2) hm2_lt hmod_lt
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hstride
  rw [← hdecomp] at hstride
  rw [hstride]
  have hsp := bitRev_succ_split rest.length j hj
  by_cases hjlt : j < 2 ^ rest.length
  · simp only [hjlt, ↓reduceIte]
    have ⟨hmod0, hdiv⟩ := hsp.1 hjlt
    change m % 2 = 0 at hmod0
    change m / 2 = bitRev rest.length j at hdiv
    rw [hmod0, hdiv]; rfl
  · simp only [hjlt, ↓reduceIte]
    have ⟨hmod1, hdiv⟩ := hsp.2 (by lia)
    change m % 2 = 1 at hmod1
    change m / 2 = bitRev rest.length (j - 2 ^ rest.length) at hdiv
    rw [hmod1, hdiv]; rfl

lemma packWeightsRec_spec (block : List (ℕ × ℕ)) (ph deg pc : ℕ) :
    let d := block.length
    let ws := packWeightsRec block (2 ^ d * B) ph deg pc
    let init : MaskEntry := (ph, deg, 1, 0, 0, pc)
    ws.m0 = packVec (2 ^ d) (fun j => (entryAt block init (2 ^ d - 1 - j)).1) ∧
    ws.d0 = packVec (2 ^ d) (fun j =>
      let e := entryAt block init (2 ^ d - 1 - j); e.1 * e.2.1) ∧
    ws.mP = packVec (2 ^ d) (fun j => (entryAt block init (2 ^ d - 1 - j)).2.2.2.2.2) ∧
    ws.dP = packVec (2 ^ d) (fun j =>
      let e := entryAt block init (2 ^ d - 1 - j); e.2.2.2.2.2 * e.2.1) := by
  induction block generalizing ph deg pc with
  | nil =>
    simp [packWeightsRec, packVec, packW_one, entryAt_nil]
  | cons item rest ih =>
    simp only [List.length_cons, packWeightsRec]
    have hhalf : (2 ^ (rest.length + 1) * B) / 2 = 2 ^ rest.length * B := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hhalf]
    have ihLo := ih ((item.1 - 1) * ph) (item.2 + deg) ((item.1 - 2) * pc)
    have ihHi := ih ph deg pc
    have hpow : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by rw [pow_succ]; ring
    have hstep_eq : stepMask item (ph, deg, 1, 0, 0, pc) =
        ((item.1 - 1) * ph, item.2 + deg, -1, max (3 * item.2 + 1) (item.2 + 0), item.2 + 0, (item.1 - 2) * pc) := rfl
    -- Better: split each of the 4 fields with `packVec_split` directly!
    have hsplit : ∀ (F : MaskEntry → ℕ),
        (∀ b a1 a2 a6 s1 s2 u1 u2 l1 l2 j, j < 2 ^ b.length →
          F (entryAt b (a1, a2, s1, u1, l1, a6) j) = F (entryAt b (a1, a2, s2, u2, l2, a6) j)) →
        packVec (2 ^ rest.length)
            (fun j => F (entryAt rest ((item.1 - 1) * ph, item.2 + deg, 1, 0, 0, (item.1 - 2) * pc) (2 ^ rest.length - 1 - j))) +
          (packVec (2 ^ rest.length)
            (fun j => F (entryAt rest (ph, deg, 1, 0, 0, pc) (2 ^ rest.length - 1 - j))) <<< (2 ^ rest.length * B)) =
        packVec (2 ^ (rest.length + 1))
            (fun j => F (entryAt (item :: rest) (ph, deg, 1, 0, 0, pc) (2 ^ (rest.length + 1) - 1 - j))) := by
      intro F hF
      rw [hpow, packVec_split]
      congr 1
      · refine packW_congr fun j hj => ?_
        have hj' : 2 ^ rest.length + 2 ^ rest.length - 1 - j < 2 ^ (rest.length + 1) := by rw [hpow]; lia
        rw [entryAt_cons item rest _ _ hj']
        have hnot : ¬ (2 ^ rest.length + 2 ^ rest.length - 1 - j < 2 ^ rest.length) := by lia
        simp only [hnot, ↓reduceIte, hstep_eq]
        have hsub : 2 ^ rest.length + 2 ^ rest.length - 1 - j - 2 ^ rest.length = 2 ^ rest.length - 1 - j := by lia
        rw [hsub]
        exact hF rest _ _ _ 1 (-1) 0 (max (3 * item.2 + 1) (item.2 + 0)) 0 (item.2 + 0) _ (by lia)
      · congr 1
        refine packW_congr fun j hj => ?_
        have hj' : 2 ^ rest.length + 2 ^ rest.length - 1 - (2 ^ rest.length + j) < 2 ^ (rest.length + 1) := by
          rw [hpow]; lia
        rw [entryAt_cons item rest _ _ hj']
        have hlt : 2 ^ rest.length + 2 ^ rest.length - 1 - (2 ^ rest.length + j) < 2 ^ rest.length := by lia
        simp only [hlt, ↓reduceIte]
        have hsub : 2 ^ rest.length + 2 ^ rest.length - 1 - (2 ^ rest.length + j) = 2 ^ rest.length - 1 - j := by lia
        rw [hsub]
    have hF_base : ∀ (b : List (ℕ × ℕ)) (a1 a2 a6 : ℕ) (s1 s2 : ℤ) (u1 u2 l1 l2 j : ℕ),
        j < 2 ^ b.length →
        let e1 := entryAt b (a1, a2, s1, u1, l1, a6) j
        let e2 := entryAt b (a1, a2, s2, u2, l2, a6) j
        e1.1 = e2.1 ∧ e1.2.1 = e2.2.1 ∧ e1.2.2.2.2.2 = e2.2.2.2.2.2 := by
      intro b
      induction b with
      | nil => intro _ _ _ _ _ _ _ _ _ _ _; simp [entryAt_nil]
      | cons it rs ihr =>
        intro a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj
        simp only [List.length_cons] at hj
        rw [entryAt_cons it rs _ j hj, entryAt_cons it rs _ j hj]
        split_ifs with hlt
        · exact ihr a1 a2 a6 s1 s2 u1 u2 l1 l2 j hlt
        · exact ihr ((it.1 - 1) * a1) (it.2 + a2) ((it.1 - 2) * a6) (-s1) (-s2)
            (max (3 * it.2 + 1) (it.2 + l1)) (max (3 * it.2 + 1) (it.2 + l2))
            (it.2 + u1) (it.2 + u2) (j - 2 ^ rs.length) (by rw [pow_succ] at hj; lia)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ihLo.1, ihHi.1]; exact hsplit (fun e => e.1) fun b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj =>
        (hF_base b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj).1
    · rw [ihLo.2.1, ihHi.2.1]; exact hsplit (fun e => e.1 * e.2.1) fun b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj => by
        have h := hF_base b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj; rw [h.1, h.2.1]
    · rw [ihLo.2.2.1, ihHi.2.2.1]; exact hsplit (fun e => e.2.2.2.2.2) fun b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj =>
        (hF_base b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj).2.2
    · rw [ihLo.2.2.2, ihHi.2.2.2]; exact hsplit (fun e => e.2.2.2.2.2 * e.2.1) fun b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj => by
        have h := hF_base b a1 a2 a6 s1 s2 u1 u2 l1 l2 j hj; rw [h.2.2, h.2.1]

private lemma entryAt_ignore_deg_pc (b : List (ℕ × ℕ)) (ph : ℕ) (sgn : ℤ) (tU tL : ℕ)
    (d1 d2 pc1 pc2 j : ℕ) (hj : j < 2 ^ b.length) :
    let e1 := entryAt b (ph, d1, sgn, tU, tL, pc1) j
    let e2 := entryAt b (ph, d2, sgn, tU, tL, pc2) j
    e1.1 = e2.1 ∧ e1.2.2.1 = e2.2.2.1 ∧ e1.2.2.2.1 = e2.2.2.2.1 ∧ e1.2.2.2.2.1 = e2.2.2.2.2.1 := by
  induction b generalizing ph sgn tU tL d1 d2 pc1 pc2 j with
  | nil => simp [entryAt_nil]
  | cons it rs ih =>
    simp only [List.length_cons] at hj
    rw [entryAt_cons it rs _ j hj, entryAt_cons it rs _ j hj]
    split_ifs with hlt
    · exact ih ph sgn tU tL d1 d2 pc1 pc2 j hlt
    · exact ih ((it.1 - 1) * ph) (-sgn) (max (3 * it.2 + 1) (it.2 + tL)) (it.2 + tU)
        (it.2 + d1) (it.2 + d2) ((it.1 - 2) * pc1) ((it.1 - 2) * pc2)
        (j - 2 ^ rs.length) (by rw [pow_succ] at hj; lia)

lemma buildRawLt_spec (side denom kLo : ℕ) (block : List (ℕ × ℕ))
    (ph : ℕ) (isPos : Bool) (tU tL : ℕ) :
    let d := block.length
    let r := buildRawLt side denom kLo block (2 ^ d * B) ph isPos tU tL
    let init : MaskEntry := (ph, 0, if isPos then 1 else -1, tU, tL, 1)
    r.pos = packVec (2 ^ d) (fun j =>
      let e := entryAt block init j
      if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < kLo ∧ e.2.2.1 = 1 then denom / e.1 else 0) ∧
    r.neg = packVec (2 ^ d) (fun j =>
      let e := entryAt block init j
      if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < kLo ∧ e.2.2.1 = -1 then denom / e.1 else 0) := by
  induction block generalizing ph isPos tU tL with
  | nil =>
    cases isPos <;> simp [buildRawLt, packVec, packW_one, entryAt_nil] <;> split_ifs <;> simp
  | cons item rest ih =>
    simp only [List.length_cons, buildRawLt]
    have hhalf : (2 ^ (rest.length + 1) * B) / 2 = 2 ^ rest.length * B := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hhalf]
    have ihLo := ih ph isPos tU tL
    have ihHi := ih ((item.1 - 1) * ph) (!isPos) (max (3 * item.2 + 1) (item.2 + tL)) (item.2 + tU)
    have hpow : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by rw [pow_succ]; ring
    have hsgn : (if (!isPos) then (1 : ℤ) else -1) = -(if isPos then (1 : ℤ) else -1) := by
      cases isPos <;> rfl
    have hsplit : ∀ (want : ℤ),
        packVec (2 ^ rest.length) (fun j =>
          let e := entryAt rest (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
          if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < kLo ∧ e.2.2.1 = want then denom / e.1 else 0) +
        (packVec (2 ^ rest.length) (fun j =>
          let e := entryAt rest ((item.1 - 1) * ph, 0, if !isPos then 1 else -1,
            max (3 * item.2 + 1) (item.2 + tL), item.2 + tU, 1) j
          if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < kLo ∧ e.2.2.1 = want then denom / e.1 else 0) <<<
          (2 ^ rest.length * B)) =
        packVec (2 ^ (rest.length + 1)) (fun j =>
          let e := entryAt (item :: rest) (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
          if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) < kLo ∧ e.2.2.1 = want then denom / e.1 else 0) := by
      intro want
      rw [hpow, packVec_split]
      congr 1
      · refine packW_congr fun j hj => ?_
        rw [entryAt_cons item rest _ j (by rw [hpow]; lia)]
        simp [hj]
      · congr 1
        refine packW_congr fun j hj => ?_
        rw [entryAt_cons item rest _ (2 ^ rest.length + j) (by rw [hpow]; lia)]
        have hnot : ¬ (2 ^ rest.length + j < 2 ^ rest.length) := by lia
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, stepMask, ← hsgn]
        have hig := entryAt_ignore_deg_pc rest ((item.1 - 1) * ph) (if !isPos then 1 else -1)
          (max (3 * item.2 + 1) (item.2 + tL)) (item.2 + tU) 0 (item.2 + 0) 1 ((item.1 - 2) * 1) j hj
        rw [hig.1, hig.2.1, hig.2.2.1, hig.2.2.2]
    exact ⟨by rw [ihLo.1, ihHi.1]; exact hsplit 1, by rw [ihLo.2, ihHi.2]; exact hsplit (-1)⟩

def buckPosAt (bs : List BucketNode) (t : ℕ) : ℕ :=
  match bs.find? (fun b => b.t == t) with
  | some b => b.pos
  | none => 0

def buckNegAt (bs : List BucketNode) (t : ℕ) : ℕ :=
  match bs.find? (fun b => b.t == t) with
  | some b => b.neg
  | none => 0

private lemma buck_find_of_lt_head {b : BucketNode} {bs : List BucketNode} {t : ℕ}
    (hsort : (b :: bs).Pairwise (fun x y => x.t < y.t)) (hlt : t < b.t) :
    (b :: bs).find? (fun x => x.t == t) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [beq_iff_eq]
  rcases List.mem_cons.mp hx with rfl | hx'
  · lia
  · have := (List.pairwise_cons.mp hsort).1 x hx'
    lia

lemma buckPosAt_cons_of_lt {b : BucketNode} {bs : List BucketNode} {t : ℕ}
    (hsort : (b :: bs).Pairwise (fun x y => x.t < y.t)) (hlt : t < b.t) :
    buckPosAt (b :: bs) t = 0 := by
  simp [buckPosAt, buck_find_of_lt_head hsort hlt]

lemma buckNegAt_cons_of_lt {b : BucketNode} {bs : List BucketNode} {t : ℕ}
    (hsort : (b :: bs).Pairwise (fun x y => x.t < y.t)) (hlt : t < b.t) :
    buckNegAt (b :: bs) t = 0 := by
  simp [buckNegAt, buck_find_of_lt_head hsort hlt]

private lemma buck_map_shift (halfBits : ℕ) (ys : List BucketNode) :
    let ys' := ys.map (fun b => ⟨b.t, b.pos <<< halfBits, b.neg <<< halfBits⟩)
    (ys.Pairwise (fun x y => x.t < y.t) → ys'.Pairwise (fun x y => x.t < y.t)) ∧
    (∀ kLo kHi, (∀ b ∈ ys, kLo ≤ b.t ∧ b.t ≤ kHi) → ∀ b ∈ ys', kLo ≤ b.t ∧ b.t ≤ kHi) ∧
    (∀ t, buckPosAt ys' t = buckPosAt ys t <<< halfBits ∧
          buckNegAt ys' t = buckNegAt ys t <<< halfBits) := by
  refine ⟨fun hs => ?_, fun kLo kHi hr b hb => ?_, fun t => ?_⟩
  · exact List.pairwise_map.mpr hs
  · rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
    exact hr b0 hb0
  · induction ys with
    | nil => simp [buckPosAt, buckNegAt]
    | cons a rs ih =>
      simp only [List.map_cons, buckPosAt, buckNegAt, List.find?_cons]
      by_cases hat : (a.t == t) = true
      · simp [hat]
      · have hf : (a.t == t) = false := by cases h : (a.t == t) <;> simp_all
        simp only [hf]
        exact ih

private lemma mergeBuckAux_spec (halfBits kLo kHi : ℕ) :
    ∀ (f : ℕ) (xs ys : List BucketNode),
      xs.length + ys.length ≤ f →
      xs.Pairwise (fun a b => a.t < b.t) →
      ys.Pairwise (fun a b => a.t < b.t) →
      (∀ b ∈ xs, kLo ≤ b.t ∧ b.t ≤ kHi) →
      (∀ b ∈ ys, kLo ≤ b.t ∧ b.t ≤ kHi) →
      let out := mergeBuckAux halfBits f xs ys
      out.Pairwise (fun a b => a.t < b.t) ∧
      (∀ b ∈ out, kLo ≤ b.t ∧ b.t ≤ kHi) ∧
      (∀ t, buckPosAt out t = buckPosAt xs t + (buckPosAt ys t <<< halfBits) ∧
            buckNegAt out t = buckNegAt xs t + (buckNegAt ys t <<< halfBits)) := by
  intro f
  induction f with
  | zero =>
    intro xs ys hlen _ _ _ _
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by lia)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by lia)
    subst hx; subst hy
    simp [mergeBuckAux, buckPosAt, buckNegAt]
  | succ f' ih =>
    intro xs ys hlen hsx hsy hrx hry
    cases xs with
    | nil =>
      have hm := buck_map_shift halfBits ys
      refine ⟨hm.1 hsy, hm.2.1 kLo kHi hry, fun t => ?_⟩
      simpa [mergeBuckAux, buckPosAt, buckNegAt] using hm.2.2 t
    | cons a xs1 =>
      cases ys with
      | nil =>
        refine ⟨hsx, hrx, fun t => ?_⟩
        simp [mergeBuckAux, buckPosAt, buckNegAt]
      | cons b ys1 =>
        simp only [mergeBuckAux]
        have hsx' := List.pairwise_cons.mp hsx
        have hsy' := List.pairwise_cons.mp hsy
        have hrx_a := hrx a List.mem_cons_self
        have hrx_tl : ∀ c ∈ xs1, kLo ≤ c.t ∧ c.t ≤ kHi := fun c hc => hrx c (List.mem_cons_of_mem a hc)
        have hry_b := hry b List.mem_cons_self
        have hry_tl : ∀ c ∈ ys1, kLo ≤ c.t ∧ c.t ≤ kHi := fun c hc => hry c (List.mem_cons_of_mem b hc)
        have hmem_merge : ∀ {f0 : ℕ} {l1 l2 : List BucketNode} {c : BucketNode},
            c ∈ mergeBuckAux halfBits f0 l1 l2 →
            (∃ x ∈ l1, c.t = x.t) ∨ (∃ y ∈ l2, c.t = y.t) := by
          intro f0
          induction f0 with
          | zero => intro l1 _ c hc; exact Or.inl ⟨c, hc, rfl⟩
          | succ f1 ih1 =>
            intro l1 l2 c hc
            cases l1 with
            | nil =>
              rcases List.mem_map.mp hc with ⟨y, hy, rfl⟩
              exact Or.inr ⟨y, hy, rfl⟩
            | cons u us =>
              cases l2 with
              | nil => exact Or.inl ⟨c, hc, rfl⟩
              | cons v vs =>
                simp only [mergeBuckAux] at hc
                split_ifs at hc
                · rcases List.mem_cons.mp hc with hcu | htl
                  · exact Or.inl ⟨u, List.mem_cons_self, congrArg BucketNode.t hcu⟩
                  · rcases ih1 htl with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
                    · exact Or.inl ⟨x, List.mem_cons_of_mem u hx, he⟩
                    · exact Or.inr ⟨y, hy, he⟩
                · rcases List.mem_cons.mp hc with hcv | htl
                  · exact Or.inr ⟨v, List.mem_cons_self, by rw [hcv]⟩
                  · rcases ih1 htl with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
                    · exact Or.inl ⟨x, hx, he⟩
                    · exact Or.inr ⟨y, List.mem_cons_of_mem v hy, he⟩
                · rcases List.mem_cons.mp hc with hcu | htl
                  · exact Or.inl ⟨u, List.mem_cons_self, by rw [hcu]⟩
                  · rcases ih1 htl with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
                    · exact Or.inl ⟨x, List.mem_cons_of_mem u hx, he⟩
                    · exact Or.inr ⟨y, List.mem_cons_of_mem v hy, he⟩
        by_cases hab : a.t < b.t
        · simp only [hab, ↓reduceIte]
          have hrec := ih xs1 (b :: ys1) (by simp only [List.length_cons] at hlen ⊢; lia) hsx'.2 hsy hrx_tl hry
          refine ⟨List.pairwise_cons.mpr ⟨fun c hc => ?_, hrec.1⟩, ?_, fun t => ?_⟩
          · rcases hmem_merge hc with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
            · rw [he]; exact hsx'.1 x hx
            · rw [he]
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hab
              · exact lt_trans hab (hsy'.1 y hy')
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | htl
            · exact hrx_a
            · exact hrec.2.1 c htl
          · by_cases hta : a.t = t
            · subst hta
              have hy0 := buckPosAt_cons_of_lt hsy hab
              have hy0n := buckNegAt_cons_of_lt hsy hab
              rw [hy0, hy0n]; simp [buckPosAt, buckNegAt]
            · have hne : (a.t == t) = false := beq_false_of_ne hta
              simpa [buckPosAt, buckNegAt, List.find?_cons, hne] using hrec.2.2 t
        · by_cases hba : b.t < a.t
          · simp only [hab, hba, ↓reduceIte]
            have hrec := ih (a :: xs1) ys1 (by simp only [List.length_cons] at hlen ⊢; lia) hsx hsy'.2 hrx hry_tl
            refine ⟨List.pairwise_cons.mpr ⟨fun c hc => ?_, hrec.1⟩, ?_, fun t => ?_⟩
            · rcases hmem_merge hc with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
              · rw [he]
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hba
                · exact lt_trans hba (hsx'.1 x hx')
              · rw [he]; exact hsy'.1 y hy
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | htl
              · exact hry_b
              · exact hrec.2.1 c htl
            · by_cases htb : b.t = t
              · subst htb
                have hx0 := buckPosAt_cons_of_lt hsx hba
                have hx0n := buckNegAt_cons_of_lt hsx hba
                rw [hx0, hx0n]; simp [buckPosAt, buckNegAt]
              · have hne : (b.t == t) = false := beq_false_of_ne htb
                simpa [buckPosAt, buckNegAt, List.find?_cons, hne] using hrec.2.2 t
          · have heq : a.t = b.t := by lia
            simp only [hab, hba, ↓reduceIte]
            have hrec := ih xs1 ys1 (by simp at hlen; lia) hsx'.2 hsy'.2 hrx_tl hry_tl
            refine ⟨List.pairwise_cons.mpr ⟨fun c hc => ?_, hrec.1⟩, ?_, fun t => ?_⟩
            · rcases hmem_merge hc with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
              · rw [he]; exact hsx'.1 x hx
              · rw [he, heq]; exact hsy'.1 y hy
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | htl
              · exact hrx_a
              · exact hrec.2.1 c htl
            · by_cases hta : a.t = t
              · subst hta
                simp [buckPosAt, buckNegAt, heq.symm]
              · have hnea : (a.t == t) = false := beq_false_of_ne hta
                have hneb : (b.t == t) = false := beq_false_of_ne (by lia)
                simpa [buckPosAt, buckNegAt, List.find?_cons, hnea, hneb] using hrec.2.2 t

lemma buildBucketsRange_spec (side denom kLo kHi : ℕ) (block : List (ℕ × ℕ))
    (ph : ℕ) (isPos : Bool) (tU tL : ℕ) :
    let d := block.length
    let bs := buildBucketsRange side denom kLo kHi block (2 ^ d * B) ph isPos tU tL
    let init : MaskEntry := (ph, 0, if isPos then 1 else -1, tU, tL, 1)
    bs.Pairwise (fun a b => a.t < b.t) ∧
    (∀ b ∈ bs, kLo ≤ b.t ∧ b.t ≤ kHi) ∧
    (∀ t, kLo ≤ t → t ≤ kHi →
      buckPosAt bs t = packVec (2 ^ d) (fun j =>
        let e := entryAt block init j
        if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = 1 then denom / e.1 else 0) ∧
      buckNegAt bs t = packVec (2 ^ d) (fun j =>
        let e := entryAt block init j
        if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = -1 then denom / e.1 else 0)) := by
  induction block generalizing ph isPos tU tL with
  | nil =>
    simp only [List.length_nil, pow_zero, buildBucketsRange]
    set th := if side == 0 then tU else tL
    by_cases hrg : (kLo <= th && th <= kHi) = true
    · simp only [hrg, ↓reduceIte]
      have hrg' : kLo ≤ th ∧ th ≤ kHi := by simpa [Bool.and_eq_true] using hrg
      cases isPos with
      | true =>
        refine ⟨by simp, by simp [hrg'], fun t _ _ => ?_⟩
        simp only [buckPosAt, buckNegAt, packVec, packW_one, entryAt_nil, ↓reduceIte, List.find?_cons, List.find?_nil]
        by_cases hteq : th = t
        · have hbt : (th == t) = true := beq_iff_eq.mpr hteq
          rw [hbt]; dsimp only [th] at hteq; simp only [beq_iff_eq] at hteq
          simp [hteq]
        · have hbf : (th == t) = false := beq_false_of_ne hteq
          rw [hbf]; dsimp only [th] at hteq; simp only [beq_iff_eq] at hteq
          simp [hteq]
      | false =>
        refine ⟨by simp, by simp [hrg'], fun t _ _ => ?_⟩
        simp only [buckPosAt, buckNegAt, packVec, packW_one, entryAt_nil, Bool.false_eq_true, ↓reduceIte, List.find?_cons, List.find?_nil]
        by_cases hteq : th = t
        · have hbt : (th == t) = true := beq_iff_eq.mpr hteq
          rw [hbt]; dsimp only [th] at hteq; simp only [beq_iff_eq] at hteq
          simp [hteq]
        · have hbf : (th == t) = false := beq_false_of_ne hteq
          rw [hbf]; dsimp only [th] at hteq; simp only [beq_iff_eq] at hteq
          simp [hteq]
    · simp only [hrg, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (kLo ≤ th ∧ th ≤ kHi) := by simpa [Bool.and_eq_true] using hrg
      refine ⟨by simp, by simp, fun t ht1 ht2 => ?_⟩
      have hne : th ≠ t := fun h => hnot ⟨h ▸ ht1, h ▸ ht2⟩
      cases isPos <;>
        (simp only [buckPosAt, buckNegAt, List.find?_nil, packVec, packW_one, entryAt_nil];
         change 0 = (if th = t ∧ _ then denom / ph else 0) ∧ 0 = (if th = t ∧ _ then denom / ph else 0);
         simp [hne])
  | cons item rest ih =>
    simp only [List.length_cons, buildBucketsRange]
    have hhalf : (2 ^ (rest.length + 1) * B) / 2 = 2 ^ rest.length * B := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hhalf]
    set lo := buildBucketsRange side denom kLo kHi rest (2 ^ rest.length * B) ph isPos tU tL
    set hi := buildBucketsRange side denom kLo kHi rest (2 ^ rest.length * B)
      ((item.1 - 1) * ph) (!isPos) (max (3 * item.2 + 1) (item.2 + tL)) (item.2 + tU)
    have ihLo := ih ph isPos tU tL
    have ihHi := ih ((item.1 - 1) * ph) (!isPos) (max (3 * item.2 + 1) (item.2 + tL)) (item.2 + tU)
    have hpow : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by rw [pow_succ]; ring
    have hsgn : (if (!isPos) then (1 : ℤ) else -1) = -(if isPos then (1 : ℤ) else -1) := by
      cases isPos <;> rfl
    have hcomb : ∀ (out : List BucketNode),
        out.Pairwise (fun a b => a.t < b.t) →
        (∀ b ∈ out, kLo ≤ b.t ∧ b.t ≤ kHi) →
        (∀ t, buckPosAt out t = buckPosAt lo t + (buckPosAt hi t <<< (2 ^ rest.length * B)) ∧
              buckNegAt out t = buckNegAt lo t + (buckNegAt hi t <<< (2 ^ rest.length * B))) →
        out.Pairwise (fun a b => a.t < b.t) ∧
        (∀ b ∈ out, kLo ≤ b.t ∧ b.t ≤ kHi) ∧
        (∀ t, kLo ≤ t → t ≤ kHi →
          buckPosAt out t = packVec (2 ^ (rest.length + 1)) (fun j =>
            let e := entryAt (item :: rest) (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
            if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = 1 then denom / e.1 else 0) ∧
          buckNegAt out t = packVec (2 ^ (rest.length + 1)) (fun j =>
            let e := entryAt (item :: rest) (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
            if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = -1 then denom / e.1 else 0)) := by
      intro out hso hro hbo
      refine ⟨hso, hro, fun t ht1 ht2 => ?_⟩
      have hsplit : ∀ (want : ℤ),
          packVec (2 ^ rest.length) (fun j =>
            let e := entryAt rest (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
            if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = want then denom / e.1 else 0) +
          (packVec (2 ^ rest.length) (fun j =>
            let e := entryAt rest ((item.1 - 1) * ph, 0, if !isPos then 1 else -1,
              max (3 * item.2 + 1) (item.2 + tL), item.2 + tU, 1) j
            if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = want then denom / e.1 else 0) <<<
            (2 ^ rest.length * B)) =
          packVec (2 ^ (rest.length + 1)) (fun j =>
            let e := entryAt (item :: rest) (ph, 0, if isPos then 1 else -1, tU, tL, 1) j
            if (if side == 0 then e.2.2.2.1 else e.2.2.2.2.1) = t ∧ e.2.2.1 = want then denom / e.1 else 0) := by
        intro want
        rw [hpow, packVec_split]
        congr 1
        · refine packW_congr fun j hj => ?_
          rw [entryAt_cons item rest _ j (by rw [hpow]; lia)]
          simp [hj]
        · congr 1
          refine packW_congr fun j hj => ?_
          rw [entryAt_cons item rest _ (2 ^ rest.length + j) (by rw [hpow]; lia)]
          have hnot : ¬ (2 ^ rest.length + j < 2 ^ rest.length) := by lia
          simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, stepMask, ← hsgn]
          have hig := entryAt_ignore_deg_pc rest ((item.1 - 1) * ph) (if !isPos then 1 else -1)
            (max (3 * item.2 + 1) (item.2 + tL)) (item.2 + tU) 0 (item.2 + 0) 1 ((item.1 - 2) * 1) j hj
          rw [hig.1, hig.2.1, hig.2.2.1, hig.2.2.2]
      exact ⟨by rw [(hbo t).1, (ihLo.2.2 t ht1 ht2).1, (ihHi.2.2 t ht1 ht2).1]; exact hsplit 1,
             by rw [(hbo t).2, (ihLo.2.2 t ht1 ht2).2, (ihHi.2.2 t ht1 ht2).2]; exact hsplit (-1)⟩
    cases hlo : lo with
    | nil =>
      cases hhi : hi with
      | nil =>
        refine hcomb [] (by simp) (by simp) fun t => by simp [hlo, hhi, buckPosAt, buckNegAt]
      | cons b bs =>
        have hm := buck_map_shift (2 ^ rest.length * B) (b :: bs)
        refine hcomb _ (hm.1 (hhi ▸ ihHi.1)) (hm.2.1 kLo kHi (hhi ▸ ihHi.2.1)) fun t => ?_
        simpa [hlo, hhi, buckPosAt, buckNegAt] using hm.2.2 t
    | cons a as =>
      cases hhi : hi with
      | nil =>
        refine hcomb (a :: as) (hlo ▸ ihLo.1) (hlo ▸ ihLo.2.1) fun t => by
          simp [hlo, hhi, buckPosAt, buckNegAt]
      | cons b bs =>
        have hm := mergeBuckAux_spec (2 ^ rest.length * B) kLo kHi
          ((a :: as).length + (b :: bs).length) (a :: as) (b :: bs) le_rfl
          (hlo ▸ ihLo.1) (hhi ▸ ihHi.1) (hlo ▸ ihLo.2.1) (hhi ▸ ihHi.2.1)
        refine hcomb _ hm.1 hm.2.1 fun t => by simpa [hlo, hhi] using hm.2.2 t

end BitRevAndMasks

end BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof
