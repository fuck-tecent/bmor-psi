import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryExactMassSound.MassCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

lemma scanExactTree_sound :
    ∀ (d L pm acc : ℕ), 1 ≤ L → pm < 2 ^ (2 ^ d) →
      (acc : ℝ) / (P36 : ℝ) +
        ∑ k ∈ (Finset.range (2 ^ d)).filter (fun k => pm.testBit k),
          (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) ≤
      (scanExactTree d L pm acc : ℝ) / (P36 : ℝ)
  | 0, L, pm, acc, hL1, hpm => by
    have hP36_pos : (0 : ℝ) < (P36 : ℝ) := by unfold P36; norm_num
    unfold scanExactTree
    by_cases h0 : pm = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true,
        Finset.filter_false, Finset.sum_empty, add_zero, le_refl]
    · have hpm1 : pm = 1 := by norm_num at hpm; lia
      subst hpm1
      simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        pow_zero, Finset.range_one]
      have hflt : ({0} : Finset ℕ).filter (fun k => (1 : ℕ).testBit k) = {0} := by decide
      rw [hflt, Finset.sum_singleton, Nat.add_zero]
      have hcd := le_ceilDivNat_real P36 (2 * L) (by lia)
      have h2L_pos : (0 : ℝ) < 2 * (L : ℝ) := by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        linarith
      have hterm : (1 : ℝ) / (2 * (L : ℝ)) ≤ (ceilDivNat P36 (2 * L) : ℝ) / (P36 : ℝ) := by
        rw [div_le_div_iff₀ h2L_pos hP36_pos, one_mul]
        rw [div_le_iff₀ (by exact_mod_cast h2L_pos)] at hcd
        push_cast at hcd
        linarith
      have hadd : ((acc + ceilDivNat P36 (2 * L) : ℕ) : ℝ) / (P36 : ℝ) =
          (acc : ℝ) / (P36 : ℝ) + (ceilDivNat P36 (2 * L) : ℝ) / (P36 : ℝ) := by
        push_cast; ring
      linarith
  | d + 1, L, pm, acc, hL1, hpm => by
    unfold scanExactTree
    by_cases h0 : pm = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true,
        Finset.filter_false, Finset.sum_empty, add_zero, le_refl]
    · have h0b : (pm == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      set half := 1 <<< d
      have hhalf : half = 2 ^ d := by dsimp [half]; rw [Nat.shiftLeft_eq, one_mul]
      set mask := (1 <<< half) - 1
      have hmask : mask = 2 ^ half - 1 := by dsimp [mask]; rw [Nat.shiftLeft_eq, one_mul]
      have hlo_lt : pm &&& mask < 2 ^ (2 ^ d) := by
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod, hhalf]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hhi_lt : pm >>> half < 2 ^ (2 ^ d) := by
        rw [Nat.shiftRight_eq_div_pow, hhalf]
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, ← two_mul, ← pow_succ']
        exact hpm
      have h1 := scanExactTree_sound d L (pm &&& mask) acc hL1 hlo_lt
      have h2 := scanExactTree_sound d (L + half) (pm >>> half)
        (scanExactTree d L (pm &&& mask) acc) (by lia) hhi_lt
      have hsplit :
          ∑ k ∈ (Finset.range (2 ^ (d + 1))).filter (fun k => pm.testBit k),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ)) =
          (∑ k ∈ (Finset.range (2 ^ d)).filter (fun k => (pm &&& mask).testBit k),
            (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ))) +
          (∑ k ∈ (Finset.range (2 ^ d)).filter (fun k => (pm >>> half).testBit k),
            (1 : ℝ) / (2 * (((L + half) + k : ℕ) : ℝ))) := by
        simp only [Finset.sum_filter]
        rw [pow_succ', two_mul, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkd : k < 2 ^ d := Finset.mem_range.mp hk
          rw [Nat.testBit_and, hmask, Nat.testBit_two_pow_sub_one, hhalf,
            decide_eq_true hkd, Bool.and_true]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.testBit_shiftRight, hhalf, Nat.add_assoc]
      linarith

lemma evalExactMassSeg_sound {L0 W : ℕ}
    (hL0 : 1 ≤ L0) (hW : W ≤ SEG_W_EXACT18) (hhi : 2 * (L0 + W) ≤ 13368 * 13368) :
    ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / (2 * (i : ℝ)) ≤
      (evalExactMassSeg L0 W : ℝ) / (P36 : ℝ) := by
  have hmask := segPrimeMask_spec hL0 hhi
  have hW16 : W ≤ 2 ^ 16 := by unfold SEG_W_EXACT18 at hW; lia
  have hlt : segPrimeMask L0 W < 2 ^ (2 ^ 16) :=
    lt_of_lt_of_le hmask.1 (Nat.pow_le_pow_right (by decide) hW16)
  have hscan := scanExactTree_sound 16 L0 (segPrimeMask L0 W) 0 hL0 hlt
  simp only [Nat.cast_zero, zero_div, zero_add] at hscan
  have heq : ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / (2 * (i : ℝ)) =
      ∑ k ∈ (Finset.range (2 ^ 16)).filter (fun k => (segPrimeMask L0 W).testBit k),
        (1 : ℝ) / (2 * ((L0 + k : ℕ) : ℝ)) := by
    have himg : oddPrimesIdx L0 (L0 + W) =
        ((Finset.range (2 ^ 16)).filter (fun k => (segPrimeMask L0 W).testBit k)).image (L0 + ·) := by
      ext i
      simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hi1, hi2⟩, hpr⟩
        refine ⟨i - L0, ⟨by lia, ?_⟩, by lia⟩
        rw [hmask.2 (i - L0) (by lia), show L0 + (i - L0) = i by lia]
        exact decide_eq_true hpr
      · rintro ⟨k, ⟨hk16, htb⟩, rfl⟩
        have hkW : k < W := by
          by_contra hge
          have hzero : (segPrimeMask L0 W).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hmask.1 (Nat.pow_le_pow_right (by decide) (by lia)))
          rw [hzero] at htb; cases htb
        rw [hmask.2 k hkW, decide_eq_true_eq] at htb
        exact ⟨⟨by lia, by lia⟩, htb⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h => by lia)]
  rw [heq]; exact hscan

lemma runExactMassSegs_sound :
    ∀ (fuel L L1 acc : ℕ), 1 ≤ L → 2 * L1 ≤ 13368 * 13368 →
      (L1 - L) ≤ fuel * SEG_W_EXACT18 →
      (acc : ℝ) / (P36 : ℝ) + ∑ i ∈ oddPrimesIdx L L1, (1 : ℝ) / (2 * (i : ℝ)) ≤
        (runExactMassSegs fuel L L1 acc : ℝ) / (P36 : ℝ)
  | 0, L, L1, acc, _, _, hfuel => by
    have hle : L1 ≤ L := by lia
    have hemp : oddPrimesIdx L L1 = ∅ := by
      ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]; lia
    simp [runExactMassSegs, hemp]
  | fuel + 1, L, L1, acc, hL1, hhi, hfuel => by
    unfold runExactMassSegs
    by_cases hle : L1 ≤ L
    · simp only [hle, ↓reduceIte]
      have hemp : oddPrimesIdx L L1 = ∅ := by
        ext i; simp only [oddPrimesIdx, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]; lia
      simp [hemp]
    · simp only [hle, ↓reduceIte]
      set W := min SEG_W_EXACT18 (L1 - L)
      have hW_le : W ≤ SEG_W_EXACT18 := Nat.min_le_left _ _
      have hW_sub : W ≤ L1 - L := Nat.min_le_right _ _
      have hLW_le : L + W ≤ L1 := by lia
      have hseg := evalExactMassSeg_sound hL1 hW_le (by lia)
      have hfuel' : L1 - (L + W) ≤ fuel * SEG_W_EXACT18 := by
        dsimp only [W]
        by_cases hmin : SEG_W_EXACT18 ≤ L1 - L
        · rw [Nat.min_eq_left hmin, Nat.sub_add_eq]
          rw [Nat.succ_mul] at hfuel
          exact Nat.sub_le_of_le_add hfuel
        · rw [Nat.min_eq_right (Nat.le_of_not_ge hmin),
            Nat.add_sub_of_le (Nat.le_of_not_ge hle), Nat.sub_self]
          exact Nat.zero_le _
      have hih := runExactMassSegs_sound fuel (L + W) L1 (acc + evalExactMassSeg L W)
        (hL1.trans (Nat.le_add_right L W)) hhi hfuel'
      have hu := oddPrimesIdx_union_disj (Nat.le_add_right L W) hLW_le
      rw [hu.1, Finset.sum_union hu.2]
      have hadd : ((acc + evalExactMassSeg L W : ℕ) : ℝ) / (P36 : ℝ) =
          (acc : ℝ) / (P36 : ℝ) + (evalExactMassSeg L W : ℝ) / (P36 : ℝ) := by
        push_cast; ring
      linarith

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
