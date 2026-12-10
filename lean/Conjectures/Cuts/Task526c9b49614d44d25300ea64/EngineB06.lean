import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB05

section
namespace Ap2PowCoordEngine
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse

def chunkNegSqTermZ (W K d bK b2K c : ℕ) (as : List (List ℕ)) (i : ℕ) (acc : List ℕ) : List ℕ :=
  let acc1 :=
    if i < as.length ∧ 2 * i ≤ c ∧ c - i < as.length then
      if 2 * i = c then
        let lo := (negSqI bK b2K d (as.getD i [])).map (fun x => (splitChunkZ W K x).1)
        listAddZ bK acc lo
      else
        let lo := (negConvI bK b2K d (as.getD i []) (as.getD (c - i) [])).map (fun x => (splitChunkZ W K x).1)
        listAddZ bK (listAddZ bK acc lo) lo
    else acc
  if i < as.length ∧ 0 < c ∧ 2 * i + 1 ≤ c ∧ c - 1 - i < as.length then
    if 2 * i + 1 = c then
      let hi := (negSqI bK b2K d (as.getD i [])).map (fun x => (splitChunkZ W K x).2)
      listAddZ bK acc1 hi
    else
      let hi := (negConvI bK b2K d (as.getD i []) (as.getD (c - 1 - i) [])).map (fun x => (splitChunkZ W K x).2)
      listAddZ bK (listAddZ bK acc1 hi) hi
  else acc1

def chunkNegSqRangeZ (W K d bK b2K c : ℕ) (as : List (List ℕ)) : ℕ → ℕ → List ℕ → List ℕ
  | _, 0, acc => acc
  | i0, cnt + 1, acc =>
    chunkNegSqRangeZ W K d bK b2K c as (i0 + 1) cnt (chunkNegSqTermZ W K d bK b2K c as i0 acc)

def chunkNegSqAtZ (W K d : ℕ) (as : List (List ℕ)) (c : ℕ) : List ℕ :=
  chunkNegSqRangeZ W K d (biasFast W K) (biasFast W (2 * K)) c as 0 (min as.length (c / 2 + 1))
    (List.replicate (2 ^ d) (biasFast W K))

theorem chunkNegSqRangeZ_add (W K d bK b2K c : ℕ) (as : List (List ℕ)) (i0 a b : ℕ) (acc : List ℕ) :
    chunkNegSqRangeZ W K d bK b2K c as i0 (a + b) acc =
      chunkNegSqRangeZ W K d bK b2K c as (i0 + a) b
        (chunkNegSqRangeZ W K d bK b2K c as i0 a acc) := by
  induction a generalizing i0 acc with
  | zero => simp [chunkNegSqRangeZ]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    dsimp only [chunkNegSqRangeZ]
    rw [ih (i0 + 1) (chunkNegSqTermZ W K d bK b2K c as i0 acc), show i0 + (a + 1) = i0 + 1 + a by omega]

private def negSqLoSym (K nA d : ℕ) (F : ℕ → ℕ → ℤ) (c i t m : ℕ) : ℤ :=
  if i < nA ∧ 2 * i ≤ c ∧ c - i < nA then
    (if 2 * i = c then 1 else 2) * specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v ((c - i) * K + s)) t m
  else 0

private def negSqHiSym (K nA d : ℕ) (F : ℕ → ℕ → ℤ) (c i t m : ℕ) : ℤ :=
  if i < nA ∧ 0 < c ∧ 2 * i + 1 ≤ c ∧ c - 1 - i < nA then
    (if 2 * i + 1 = c then 1 else 2) * specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v ((c - 1 - i) * K + s)) t (K + m)
  else 0

private def partialNegSqSym (K nA d : ℕ) (F : ℕ → ℕ → ℤ) (c i0 t m : ℕ) : ℤ :=
  ∑ i ∈ range i0, (negSqLoSym K nA d F c i t m + negSqHiSym K nA d F c i t m)

private theorem partialNegSqSym_bound {K nA d : ℕ} (hK : 0 < K) {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (c i0 : ℕ) {t m : ℕ} (ht : t < 2 ^ d) (hm : m < K)
    (wLo wHi : ℤ) (hwLo0 : 0 ≤ wLo) (hwLo_le : wLo ≤ if 2 * i0 = c then 1 else 2)
    (hwHi0 : 0 ≤ wHi) (hwHi_le : wHi ≤ if 2 * i0 + 1 = c then 1 else 2) :
    |partialNegSqSym K nA d F c i0 t m +
      wLo * (if i0 < nA ∧ 2 * i0 ≤ c ∧ c - i0 < nA then specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - i0) * K + s)) t m else 0) +
      wHi * (if i0 < nA ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < nA then specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - 1 - i0) * K + s)) t (K + m) else 0)| ≤
      (fullConvN SA SA (c * K + m) : ℤ) := by
  let S_i : ℕ → ℤ := fun i =>
    (if 2 * i ≤ c ∧ c - i < nA then (if 2 * i = c then 1 else 2) * (convN K (fun r => SA (i * K + r)) (fun s => SA ((c - i) * K + s)) m : ℤ) else 0) +
    (if 0 < c ∧ 2 * i + 1 ≤ c ∧ c - 1 - i < nA then (if 2 * i + 1 = c then 1 else 2) * (convN K (fun r => SA (i * K + r)) (fun s => SA ((c - 1 - i) * K + s)) (K + m) : ℤ) else 0)
  have hSi_nn : ∀ i, 0 ≤ S_i i := fun i => by dsimp only [S_i]; refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity
  have hconv_eq : ∀ i j z, convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SA (j * K + s) : ℤ)) z =
      (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) z : ℤ) := fun i j z => by
    unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  have hlo_le : ∀ i, |negSqLoSym K nA d F c i t m| ≤
      (if i < nA ∧ 2 * i ≤ c ∧ c - i < nA then (if 2 * i = c then 1 else 2) * (convN K (fun r => SA (i * K + r)) (fun s => SA ((c - i) * K + s)) m : ℤ) else 0) := by
    intro i; unfold negSqLoSym; split_ifs with h h2
    · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => F v ((c - i) * K + s)) (fun s => (SA ((c - i) * K + s) : ℤ)) :=
        fun s hs => hFSA _ (by nlinarith)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((specNeg_entry_le hLi hLj ht m).trans_eq (hconv_eq _ _ _)) (by positivity)
    · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => F v ((c - i) * K + s)) (fun s => (SA ((c - i) * K + s) : ℤ)) :=
        fun s hs => hFSA _ (by nlinarith)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((specNeg_entry_le hLi hLj ht m).trans_eq (hconv_eq _ _ _)) (by positivity)
    · simp
  have hhi_le : ∀ i, |negSqHiSym K nA d F c i t m| ≤
      (if i < nA ∧ 0 < c ∧ 2 * i + 1 ≤ c ∧ c - 1 - i < nA then (if 2 * i + 1 = c then 1 else 2) * (convN K (fun r => SA (i * K + r)) (fun s => SA ((c - 1 - i) * K + s)) (K + m) : ℤ) else 0) := by
    intro i; unfold negSqHiSym; split_ifs with h h2
    · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => F v ((c - 1 - i) * K + s)) (fun s => (SA ((c - 1 - i) * K + s) : ℤ)) :=
        fun s hs => hFSA _ (by nlinarith)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((specNeg_entry_le hLi hLj ht (K + m)).trans_eq (hconv_eq _ _ _)) (by positivity)
    · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => F v ((c - 1 - i) * K + s)) (fun s => (SA ((c - 1 - i) * K + s) : ℤ)) :=
        fun s hs => hFSA _ (by nlinarith)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((specNeg_entry_le hLi hLj ht (K + m)).trans_eq (hconv_eq _ _ _)) (by positivity)
    · simp
  have hcol : ∑ i ∈ range nA, S_i i = (fullConvN SA SA (c * K + m) : ℤ) := by
    have hfc := fullConvZ_chunk (nA := nA) (nB := nA) hK (F := fun x => (SA x : ℤ)) (G := fun y => (SA y : ℤ))
      (fun x hx => by simp [hSA0 x hx]) (fun y hy => by simp [hSA0 y hy]) c m hm
    have hLHS : fullConvZ (fun x => (SA x : ℤ)) (fun y => (SA y : ℤ)) (c * K + m) = (fullConvN SA SA (c * K + m) : ℤ) := by
      unfold fullConvZ fullConvN; push_cast; rfl
    rw [hLHS] at hfc; rw [hfc]
    simp_rw [S_i, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [sum_upper_collapse_Z nA c (fun i j => (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) m : ℤ))
          (fun i j => by exact_mod_cast convN_symm K _ _ m)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [hconv_eq]
    · rcases c with _ | c'
      · simp
      · have hhi_sum := sum_upper_collapse_Z nA c' (fun i j => (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) (K + m) : ℤ))
            (fun i j => by exact_mod_cast convN_symm K _ _ (K + m))
        have hL : (∑ i ∈ range nA, if 0 < c' + 1 ∧ 2 * i + 1 ≤ c' + 1 ∧ c' + 1 - 1 - i < nA then
              (if 2 * i + 1 = c' + 1 then 1 else 2) * (convN K (fun r => SA (i * K + r)) (fun s => SA ((c' + 1 - 1 - i) * K + s)) (K + m) : ℤ) else 0) =
            ∑ i ∈ range nA, if 2 * i ≤ c' ∧ c' - i < nA then (if 2 * i = c' then 1 else 2) * (convN K (fun r => SA (i * K + r)) (fun s => SA ((c' - i) * K + s)) (K + m) : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [show (0 < c' + 1) ↔ True by simp, true_and, Nat.add_sub_cancel]
          by_cases h1 : 2 * i ≤ c' ∧ c' - i < nA
          · rw [if_pos (by omega), if_pos h1]
            by_cases h2 : 2 * i = c' <;> simp [show (2 * i + 1 = c' + 1) ↔ (2 * i = c') by omega, h2]
          · rw [if_neg (by omega), if_neg h1]
        rw [hL, hhi_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i + j = c' <;> simp [hij, show (i + j + 1 = c' + 1) ↔ (i + j = c') by omega, hconv_eq]
  rw [← hcol]
  have hp_eq : partialNegSqSym K nA d F c i0 t m =
      ∑ i ∈ range (min i0 nA), (negSqLoSym K nA d F c i t m + negSqHiSym K nA d F c i t m) := by
    unfold partialNegSqSym
    by_cases hle : i0 ≤ nA
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle), ← Finset.sum_range_add_sum_Ico _ (le_of_not_ge hle)]
      have hz : ∑ i ∈ Finset.Ico nA i0, (negSqLoSym K nA d F c i t m + negSqHiSym K nA d F c i t m) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hge := (Finset.mem_Ico.mp hi).1
          simp [negSqLoSym, negSqHiSym, show ¬ i < nA by omega]
      rw [hz, add_zero]
  rw [hp_eq]
  have hterm_le : ∀ i ∈ range nA, |negSqLoSym K nA d F c i t m| + |negSqHiSym K nA d F c i t m| ≤ S_i i := fun i hi => by
    have hiA := mem_range.mp hi
    exact add_le_add (by simpa [hiA] using hlo_le i) (by simpa [hiA] using hhi_le i)
  have hpref : ∀ s ⊆ range nA, ∑ i ∈ s, (|negSqLoSym K nA d F c i t m| + |negSqHiSym K nA d F c i t m|) ≤ ∑ i ∈ range nA, S_i i :=
    fun s hs => (Finset.sum_le_sum fun i hi => hterm_le i (hs hi)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => hSi_nn i)
  by_cases hi0A : i0 < nA
  · rw [min_eq_left hi0A.le]
    have hdisj : insert i0 (range i0) ⊆ range nA := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact mem_range.mpr hi0A
      · exact mem_range.mpr ((mem_range.mp hx').trans hi0A)
    have hcur_le : |wLo * (if i0 < nA ∧ 2 * i0 ≤ c ∧ c - i0 < nA then specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - i0) * K + s)) t m else 0)| +
        |wHi * (if i0 < nA ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < nA then specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - 1 - i0) * K + s)) t (K + m) else 0)| ≤
        |negSqLoSym K nA d F c i0 t m| + |negSqHiSym K nA d F c i0 t m| := by
      refine add_le_add ?_ ?_
      · unfold negSqLoSym; by_cases h : i0 < nA ∧ 2 * i0 ≤ c ∧ c - i0 < nA
        · have hite : |(if 2 * i0 = c then (1 : ℤ) else 2)| = if 2 * i0 = c then 1 else 2 :=
            abs_of_nonneg (by split_ifs <;> norm_num)
          rw [if_pos h, if_pos h, abs_mul, abs_mul, abs_of_nonneg hwLo0, hite]
          exact mul_le_mul_of_nonneg_right hwLo_le (abs_nonneg _)
        · rw [if_neg h, if_neg h, mul_zero, abs_zero]
      · unfold negSqHiSym; by_cases h : i0 < nA ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < nA
        · have hite : |(if 2 * i0 + 1 = c then (1 : ℤ) else 2)| = if 2 * i0 + 1 = c then 1 else 2 :=
            abs_of_nonneg (by split_ifs <;> norm_num)
          rw [if_pos h, if_pos h, abs_mul, abs_mul, abs_of_nonneg hwHi0, hite]
          exact mul_le_mul_of_nonneg_right hwHi_le (abs_nonneg _)
        · rw [if_neg h, if_neg h, mul_zero, abs_zero]
    calc |∑ i ∈ range i0, (negSqLoSym K nA d F c i t m + negSqHiSym K nA d F c i t m) +
            wLo * (if i0 < nA ∧ 2 * i0 ≤ c ∧ c - i0 < nA then specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - i0) * K + s)) t m else 0) +
            wHi * (if i0 < nA ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < nA then specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - 1 - i0) * K + s)) t (K + m) else 0)|
        ≤ |∑ i ∈ range i0, (negSqLoSym K nA d F c i t m + negSqHiSym K nA d F c i t m)| +
            (|wLo * _| + |wHi * _|) := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans (by ring_nf; exact le_rfl))
      _ ≤ ∑ i ∈ range i0, (|negSqLoSym K nA d F c i t m| + |negSqHiSym K nA d F c i t m|) +
            (|negSqLoSym K nA d F c i0 t m| + |negSqHiSym K nA d F c i0 t m|) :=
          (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_add_le _ _)) hcur_le)
      _ = ∑ i ∈ insert i0 (range i0), (|negSqLoSym K nA d F c i t m| + |negSqHiSym K nA d F c i t m|) := by
          rw [Finset.sum_insert (Finset.notMem_range_self), add_comm]
      _ ≤ ∑ i ∈ range nA, S_i i := hpref _ hdisj
  · simp only [show ¬ i0 < nA by omega, false_and, ↓reduceIte, mul_zero, add_zero]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_add_le _ _)).trans
      (hpref _ (Finset.range_mono (min_le_right _ _)))

theorem chunkNegSqRangeZ_eq {W K d : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as : List (List ℕ)} {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (has : ∀ i < as.length, EncList W K (2 ^ d) (as.getD i []) (fun u r => F u (i * K + r)))
    (hFSA : ∀ x < as.length * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSA : ∀ x < as.length * K, (SA x : ℤ) < 2 ^ (W - 1))
    {c : ℕ} (hGuard : ∀ m < (c + 1) * K, (3 : ℤ) * (fullConvN SA SA m : ℤ) < 2 ^ (W - 1))
    (i0 cnt : ℕ) (acc : List ℕ)
    (hacc : EncList W K (2 ^ d) acc (partialNegSqSym K as.length d F c i0)) :
    EncList W K (2 ^ d) (chunkNegSqRangeZ W K d (biasFast W K) (biasFast W (2 * K)) c as i0 cnt acc)
      (partialNegSqSym K as.length d F c (i0 + cnt)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have hGuard1 : ∀ m < (c + 1) * K, (fullConvN SA SA m : ℤ) < 2 ^ (W - 1) := fun m hm =>
    (le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide : (1 : ℤ) ≤ 3)).trans_lt (hGuard m hm)
  induction cnt generalizing i0 acc with
  | zero => simpa [chunkNegSqRangeZ] using hacc
  | succ cnt ih =>
    dsimp only [chunkNegSqRangeZ]
    refine ih (i0 + 1) _ ?_ |> fun h => by
      simpa only [show i0 + 1 + cnt = i0 + (cnt + 1) by omega] using h
    have mk_bnd : ∀ (wLo wHi : ℤ), 0 ≤ wLo → wLo ≤ (if 2 * i0 = c then 1 else 2) →
        0 ≤ wHi → wHi ≤ (if 2 * i0 + 1 = c then 1 else 2) →
        ∀ t < 2 ^ d, InBounds W K (fun m => partialNegSqSym K as.length d F c i0 t m +
          wLo * (if i0 < as.length ∧ 2 * i0 ≤ c ∧ c - i0 < as.length then specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - i0) * K + s)) t m else 0) +
          wHi * (if i0 < as.length ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < as.length then specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - 1 - i0) * K + s)) t (K + m) else 0)) :=
      fun wLo wHi hw1 hw2 hw3 hw4 t ht m hm => by
        have hbd := partialNegSqSym_bound hK hFSA hSA0 c i0 ht hm wLo wHi hw1 hw2 hw3 hw4
        exact abs_lt.mp (hbd.trans_lt (hGuard1 (c * K + m) (by nlinarith))) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have h1_in := mk_bnd 1 0 (by omega) (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega)
    have hlo_fin_in := mk_bnd (if 2 * i0 = c then 1 else 2) 0 (by split_ifs <;> omega) le_rfl (by omega) (by split_ifs <;> omega)
    have hhi1_in := mk_bnd (if 2 * i0 = c then 1 else 2) 1 (by split_ifs <;> omega) le_rfl (by omega) (by split_ifs <;> omega)
    have hhi_fin_in : ∀ t < 2 ^ d, InBounds W K (partialNegSqSym K as.length d F c (i0 + 1) t) := fun t ht m hm => by
      have hb := mk_bnd (if 2 * i0 = c then 1 else 2) (if 2 * i0 + 1 = c then 1 else 2)
        (by split_ifs <;> omega) le_rfl (by split_ifs <;> omega) le_rfl t ht m hm
      have heq : partialNegSqSym K as.length d F c (i0 + 1) t m =
          partialNegSqSym K as.length d F c i0 t m +
            (if 2 * i0 = c then 1 else 2) * (if i0 < as.length ∧ 2 * i0 ≤ c ∧ c - i0 < as.length then
              specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - i0) * K + s)) t m else 0) +
            (if 2 * i0 + 1 = c then 1 else 2) * (if i0 < as.length ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < as.length then
              specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - 1 - i0) * K + s)) t (K + m) else 0) := by
        unfold partialNegSqSym negSqLoSym negSqHiSym
        rw [Finset.sum_range_succ]
        by_cases h1 : i0 < as.length ∧ 2 * i0 ≤ c ∧ c - i0 < as.length <;>
          by_cases h2 : i0 < as.length ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < as.length <;>
          simp [h1, h2, add_assoc]
      rw [heq]; exact hb
    have mk_negConv_enc : ∀ i j, i < as.length → j < as.length → (z : ℕ) → i + j = z → z < c →
        EncList W (2 * K) (2 ^ d)
          (negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i []) (as.getD j []))
          (specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v (j * K + s))) := by
      intro i j hiA hjA z hij hzc
      have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => F v (j * K + s)) (fun s => (SA (j * K + s) : ℤ)) :=
        fun s hs => hFSA _ (by nlinarith)
      have hSP : ∀ w < 2 * K, 3 * convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SA (j * K + s) : ℤ)) w < 2 ^ (W - 1) := fun w hw => by
        have hconv_eq : convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SA (j * K + s) : ℤ)) w =
            (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) w : ℤ) := by
          unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        rw [hconv_eq]
        exact (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (convN_piece_le_full K i j w)) (by decide)).trans_lt
          (hGuard _ (by rw [hij]; nlinarith))
      have hneg := negConvI_eq W K hW (fun r => (SA (i * K + r) : ℤ)) (fun s => (SA (j * K + s) : ℤ))
        (fun _ _ => Int.natCast_nonneg _) (fun _ _ => Int.natCast_nonneg _)
        (fun r hr => hSA _ (by nlinarith)) (fun s hs => hSA _ (by nlinarith)) hSP d
        (as.getD i []) (as.getD j []) _ _ (has i hiA) (has j hjA) hLi hLj
      rwa [← biasFast_eq (by omega) hK28', ← biasFast_eq (by omega) hK28] at hneg
    have mk_negConv_lo : ∀ i j, i < as.length → j < as.length → i + j = c →
        (∀ t < 2 ^ d, InBounds W K
          (specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v (j * K + s)) t)) ∧
        (negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i []) (as.getD j [])).length = 2 ^ d ∧
        ∀ t < 2 ^ d,
          (splitChunkZ W K ((negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i []) (as.getD j [])).getD t 0)).1 =
            encZ W K (specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v (j * K + s)) t) := by
      intro i j hiA hjA hij
      have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => F v (j * K + s)) (fun s => (SA (j * K + s) : ℤ)) :=
        fun s hs => hFSA _ (by nlinarith)
      have hlo_bnd : ∀ t < 2 ^ d, InBounds W K
          (specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v (j * K + s)) t) := fun t ht m hm => by
        have hb1 := specNeg_entry_le hLi hLj ht m
        have hconv_eq : convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SA (j * K + s) : ℤ)) m =
            (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) m : ℤ) := by
          unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        have hb2 := convN_piece_le_full (SA := SA) (SB := SA) K i j m
        have hlt : (fullConvN SA SA ((i + j) * K + m) : ℤ) < 2 ^ (W - 1) := by
          rw [hij]; exact hGuard1 _ (by nlinarith)
        exact abs_lt.mp ((hb1.trans (hconv_eq ▸ Int.ofNat_le.mpr hb2)).trans_lt hlt) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hneg := negConvI_lo_eq hW (has i hiA) (has j hjA) hLi hLj
        (fun r hr => hSA _ (by nlinarith)) (fun s hs => hSA _ (by nlinarith)) hlo_bnd
      rw [← biasFast_eq (by omega) hK28', ← biasFast_eq (by omega) hK28] at hneg
      exact ⟨hlo_bnd, hneg⟩
    have hadd1 : ∀ x y, listAddZ (biasFast W K) x y = listAddZ (bias W K) x y :=
      fun _ _ => by rw [biasFast_eq (by omega) hK28']
    let acc1 :=
      if i0 < as.length ∧ 2 * i0 ≤ c ∧ c - i0 < as.length then
        if 2 * i0 = c then
          let lo := (negSqI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 [])).map (fun x => (splitChunkZ W K x).1)
          listAddZ (biasFast W K) acc lo
        else
          let lo := (negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (as.getD (c - i0) [])).map (fun x => (splitChunkZ W K x).1)
          listAddZ (biasFast W K) (listAddZ (biasFast W K) acc lo) lo
      else acc
    have hlo_step : EncList W K (2 ^ d) acc1
        (fun t m => partialNegSqSym K as.length d F c i0 t m + negSqLoSym K as.length d F c i0 t m) := by
      dsimp only [acc1]
      split_ifs with h1 heq
      · rcases h1 with ⟨hiA, hic, hciA⟩
        have hci_eq : c - i0 = i0 := by omega
        obtain ⟨hlo_bnd, hneg_len, hneg_sp⟩ := mk_negConv_lo i0 i0 hiA hiA (by omega)
        rw [← negSqI_eq_negConvI] at hneg_len hneg_sp
        have hlo_enc : EncList W K (2 ^ d)
            ((negSqI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 [])).map (fun x => (splitChunkZ W K x).1))
            (negSqLoSym K as.length d F c i0) := by
          refine ⟨by rw [List.length_map, hneg_len], fun t ht => ?_⟩
          have ht_len : t < (negSqI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 [])).length :=
            hneg_len.symm ▸ ht
          refine ⟨fun m hm => ?_, ?_⟩
          · change -(2 ^ (W - 1) : ℤ) ≤ _ ∧ _ < (2 ^ (W - 1) : ℤ)
            dsimp only [negSqLoSym]
            rw [if_pos ⟨hiA, hic, hciA⟩, if_pos heq, one_mul, hci_eq]
            exact hlo_bnd t ht m hm
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some]
          have hget := hneg_sp t ht
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at hget
          rw [hget]
          exact congrArg (encZ W K) (funext fun m => by simp [negSqLoSym, hiA, hic, hciA, heq, hci_eq])
        rw [hadd1]
        exact EncList_add hW hacc hlo_enc (fun t ht m hm => by
          simpa [negSqLoSym, hiA, hic, hciA, heq] using hlo_fin_in t ht m hm)
      · rcases h1 with ⟨hiA, hic, hciA⟩
        obtain ⟨hlo_bnd, hneg_len, hneg_sp⟩ := mk_negConv_lo i0 (c - i0) hiA hciA (by omega)
        let single := fun t m => specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - i0) * K + s)) t m
        have hlo_enc : EncList W K (2 ^ d)
            ((negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (as.getD (c - i0) [])).map (fun x => (splitChunkZ W K x).1))
            single := by
          refine ⟨by rw [List.length_map, hneg_len], fun t ht => ?_⟩
          have ht_len : t < (negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (as.getD (c - i0) [])).length :=
            hneg_len.symm ▸ ht
          refine ⟨fun m hm => hlo_bnd t ht m hm, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some]
          have hget := hneg_sp t ht
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at hget
          rw [hget]
        rw [hadd1, hadd1]
        have h1_enc := EncList_add hW hacc hlo_enc (fun t ht m hm => by
          have hb := h1_in t ht m hm
          dsimp only at hb ⊢
          rw [if_pos ⟨hiA, hic, hciA⟩] at hb
          simpa only [single, zero_mul, mul_zero, add_zero, one_mul] using hb)
        have h2_enc := EncList_add hW h1_enc hlo_enc (fun t ht m hm => by
          have hb := hlo_fin_in t ht m hm
          dsimp only at hb ⊢
          have h2' : partialNegSqSym K as.length d F c i0 t m + single t m + single t m =
              partialNegSqSym K as.length d F c i0 t m +
                (if 2 * i0 = c then 1 else 2) * (if i0 < as.length ∧ 2 * i0 ≤ c ∧ c - i0 < as.length then single t m else 0) + 0 := by
            rw [if_neg heq, if_pos ⟨hiA, hic, hciA⟩]; ring
          rw [zero_mul] at hb
          rw [h2']; exact hb)
        exact EncList_congr h2_enc fun t _ m _ => by
          dsimp only [single, negSqLoSym]
          rw [if_pos ⟨hiA, hic, hciA⟩, if_neg heq]
          ring
      · exact EncList_congr hacc fun t _ m _ => by simp [negSqLoSym, h1]
    unfold chunkNegSqTermZ
    dsimp only
    by_cases h2 : i0 < as.length ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < as.length
    · rw [if_pos h2]
      rcases h2 with ⟨hiA, hcpos, hic, hciA⟩
      by_cases heq2 : 2 * i0 + 1 = c
      · rw [if_pos heq2]
        have hneg := mk_negConv_enc i0 (c - 1 - i0) hiA hciA (c - 1) (by omega) (by omega)
        have hci_eq : c - 1 - i0 = i0 := by omega
        rw [hci_eq] at hneg
        rw [← negSqI_eq_negConvI] at hneg
        have hhi_enc : EncList W K (2 ^ d)
            ((negSqI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 [])).map (fun x => (splitChunkZ W K x).2))
            (negSqHiSym K as.length d F c i0) := by
          refine ⟨by rw [List.length_map, hneg.1], fun t ht => ?_⟩
          have ht_len : t < (negSqI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 [])).length :=
            hneg.1.symm ▸ ht
          have hsp := splitChunkZ_eq hW (hneg.2 t ht).1
          refine ⟨fun m hm => ?_, ?_⟩
          · change -(2 ^ (W - 1) : ℤ) ≤ _ ∧ _ < (2 ^ (W - 1) : ℤ)
            dsimp only [negSqHiSym]
            rw [if_pos ⟨hiA, hcpos, hic, hciA⟩, if_pos heq2, one_mul, hci_eq]
            exact (hneg.2 t ht).1 (K + m) (by omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some]
          have hget := (hneg.2 t ht).2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at hget
          rw [hget, hsp]
          exact congrArg (encZ W K) (funext fun m => by simp [negSqHiSym, hiA, hcpos, hic, hciA, heq2, hci_eq])
        have hadd : EncList W K (2 ^ d)
            (listAddZ (biasFast W K) acc1 ((negSqI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 [])).map (fun x => (splitChunkZ W K x).2)))
            (fun t m => (partialNegSqSym K as.length d F c i0 t m + negSqLoSym K as.length d F c i0 t m) + negSqHiSym K as.length d F c i0 t m) := by
          rw [hadd1]
          exact EncList_add hW hlo_step hhi_enc (fun t ht m hm => by
            have hb := hhi_fin_in t ht m hm
            dsimp only at hb ⊢
            have h3' : partialNegSqSym K as.length d F c i0 t m + negSqLoSym K as.length d F c i0 t m + negSqHiSym K as.length d F c i0 t m =
                partialNegSqSym K as.length d F c (i0 + 1) t m := by
              unfold partialNegSqSym; rw [Finset.sum_range_succ]; ring
            rw [h3']; exact hb)
        exact EncList_congr hadd fun t _ m _ => by
          simp [partialNegSqSym, Finset.sum_range_succ, add_assoc]
      · rw [if_neg heq2]
        have hneg := mk_negConv_enc i0 (c - 1 - i0) hiA hciA (c - 1) (by omega) (by omega)
        let single := fun t m => specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => F v ((c - 1 - i0) * K + s)) t (K + m)
        have hhi_enc : EncList W K (2 ^ d)
            ((negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (as.getD (c - 1 - i0) [])).map (fun x => (splitChunkZ W K x).2))
            single := by
          refine ⟨by rw [List.length_map, hneg.1], fun t ht => ?_⟩
          have ht_len : t < (negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (as.getD (c - 1 - i0) [])).length :=
            hneg.1.symm ▸ ht
          have hsp := splitChunkZ_eq hW (hneg.2 t ht).1
          refine ⟨fun m hm => (hneg.2 t ht).1 (K + m) (by omega), ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some]
          have hget := (hneg.2 t ht).2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at hget
          rw [hget, hsp]
        rw [hadd1, hadd1]
        have h1_enc := EncList_add hW hlo_step hhi_enc (fun t ht m hm => by
          simpa [single, negSqLoSym, hiA, hcpos, hic, hciA, add_assoc] using hhi1_in t ht m hm)
        have h2_enc := EncList_add hW h1_enc hhi_enc (fun t ht m hm => by
          have hb := hhi_fin_in t ht m hm
          dsimp only at hb ⊢
          have h3' : partialNegSqSym K as.length d F c i0 t m + negSqLoSym K as.length d F c i0 t m + single t m + single t m =
              partialNegSqSym K as.length d F c (i0 + 1) t m := by
            unfold partialNegSqSym negSqHiSym
            rw [Finset.sum_range_succ, if_pos ⟨hiA, hcpos, hic, hciA⟩, if_neg heq2]
            simp only [single]; ring
          rw [h3']; exact hb)
        exact EncList_congr h2_enc fun t _ m _ => by
          dsimp only [single, partialNegSqSym, negSqHiSym]
          rw [Finset.sum_range_succ, if_pos ⟨hiA, hcpos, hic, hciA⟩, if_neg heq2]
          ring
    · rw [if_neg h2]
      exact EncList_congr hlo_step fun t _ m _ => by
        unfold partialNegSqSym negSqHiSym; rw [Finset.sum_range_succ, if_neg h2]; ring

theorem chunkNegSqAtZ_eq {W K d : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as : List (List ℕ)} {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (has : ∀ i < as.length, EncList W K (2 ^ d) (as.getD i []) (fun u r => F u (i * K + r)))
    (hFSA : ∀ x < as.length * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → ∀ u < 2 ^ d, F u x = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSA : ∀ x < as.length * K, (SA x : ℤ) < 2 ^ (W - 1))
    {c : ℕ} (hGuard : ∀ m < (c + 1) * K, (3 : ℤ) * (fullConvN SA SA m : ℤ) < 2 ^ (W - 1)) :
    EncList W K (2 ^ d) (chunkNegSqAtZ W K d as c)
      (fun t m => fullNegConv d F F t (c * K + m)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have hinit : EncList W K (2 ^ d) (List.replicate (2 ^ d) (biasFast W K))
      (partialNegSqSym K as.length d F c 0) := by
    refine ⟨List.length_replicate .., fun t ht => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos ht, Option.getD_some,
      biasFast_eq (by omega) hK28', bias_eq W K (by omega), encZ]
    refine ⟨fun m _ => ⟨by simp [partialNegSqSym], by simp [partialNegSqSym]⟩,
      pack_congr W K fun m _ => by
        simp only [partialNegSqSym, Finset.sum_range_zero, Int.zero_add, zero_add]
        exact (Int.toNat_natCast (2 ^ (W - 1))).symm⟩
  unfold chunkNegSqAtZ
  have hres := chunkNegSqRangeZ_eq hW hK hK28 has hFSA hSA0 hSA hGuard 0 (min as.length (c / 2 + 1))
    (List.replicate (2 ^ d) (biasFast W K)) hinit
  refine EncList_congr hres fun t _ m hm => ?_
  rw [Nat.zero_add, fullNegConv_chunk (nA := as.length) (nB := as.length) hK hF0 hF0 t c m hm]
  have hpad : partialNegSqSym K as.length d F c (min as.length (c / 2 + 1)) t m =
      partialNegSqSym K as.length d F c as.length t m := by
    unfold partialNegSqSym
    rw [← Finset.sum_range_add_sum_Ico _ (min_le_left as.length (c / 2 + 1))]
    have hz : ∑ i ∈ Finset.Ico (min as.length (c / 2 + 1)) as.length,
        (negSqLoSym K as.length d F c i t m + negSqHiSym K as.length d F c i t m) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hge := (Finset.mem_Ico.mp hi).1
        unfold negSqLoSym negSqHiSym
        rcases min_le_iff.mp hge with h | h
        · have hiA := (Finset.mem_Ico.mp hi).2; omega
        · rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [hz, add_zero]
  rw [hpad]
  unfold partialNegSqSym
  simp only [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hc1 := sum_upper_collapse_Z as.length c
        (fun i j => specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v (j * K + s)) t m)
        (fun i j => specNeg_symm d K _ _ (by omega))
    rw [← hc1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiA := mem_range.mp hi
    simp [negSqLoSym, hiA]
  · rcases c with _ | c'
    · simp [negSqHiSym]
    · have hc2 := sum_upper_collapse_Z as.length c'
          (fun i j => specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v (j * K + s)) t (K + m))
          (fun i j => specNeg_symm d K _ _ (by omega))
      have hL : (∑ i ∈ range as.length, negSqHiSym K as.length d F (c' + 1) i t m) =
          ∑ i ∈ range as.length, if 2 * i ≤ c' ∧ c' - i < as.length then
            (if 2 * i = c' then 1 else 2) * specNeg d K (fun u r => F u (i * K + r)) (fun v s => F v ((c' - i) * K + s)) t (K + m) else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiA := mem_range.mp hi
        unfold negSqHiSym
        simp only [hiA, true_and, show 0 < c' + 1 by omega, Nat.add_sub_cancel]
        by_cases h1 : 2 * i ≤ c' ∧ c' - i < as.length
        · rw [if_pos (by omega), if_pos h1]
          by_cases h2 : 2 * i = c' <;> simp [show (2 * i + 1 = c' + 1) ↔ (2 * i = c') by omega, h2]
        · rw [if_neg (by omega), if_neg h1]
      rw [hL, hc2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i + j = c' <;> simp [hij, show (i + j + 1 = c' + 1) ↔ (i + j = c') by omega]

/-! ### Per-Chunk Stage Wrappers and Scalar `(0, 0)` Bridge -/

theorem stageMul1D_chunks_sound {k σ p K : ℕ} (hk : k ≤ 4) (hp2 : 2 ≤ p) (hp7 : p ≤ 7)
    (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28) (hKeq : K = KStage k p)
    (hnOut : nOutStage k p = nChunks K (limStage k p))
    {F G : ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hFA : ∀ x, |F x| ≤ (SA x : ℤ))
    (hGB : ∀ y, |G y| ≤ (SB y : ℤ))
    (hConv : ∀ m < limStage k p, fwdBlock k σ 0 (resStageFn k p) 0 m = fullConvZ F G m)
    (hS : ∀ m < limS k p, stageFn k p m < 2 ^ 28)
    (hGuard : ∀ m < nOutStage k p * K, (fullConvN SA SB m : ℤ) < 2 ^ 43)
    {rawAt : ℕ → ℕ} {outList : List ℕ}
    (hraw : ∀ c < nOutStage k p, rawAt c = encZ 44 K (fun m => fullConvZ F G (c * K + m)))
    (hout_len : outList.length = nOutStage k p)
    (hout_eq : ∀ c < nOutStage k p, outList.getD c 0 = truncChunkZ 44 K (limStage k p) c (rawAt c)) :
    BlockStage0 k σ p outList ∧
    (∀ c < nOutStage k p,
      (∀ r < K, |truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * K + r)| < (2 ^ 43 : ℤ)) ∧
      outList.getD c 0 = encZ 44 K (fun i => truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * K + i))) ∧
    (∀ x, nOutStage k p * K ≤ x → truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) x = 0) := by
  have hlim_eq : limStage k p = limS k p := by simp [limS, show p ≠ 1 by omega]
  have hlt28 : ∀ m < nOutStage k p * K, |truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) m| < (2 ^ 43 : ℤ) :=
    fun m _ => by
      rw [hlim_eq]
      exact (stage_entry_lt28 hk (by omega) hp7 (Nat.zero_le k) hS 0 (by simp [coordDim]) (limS k p) m le_rfl (σ := σ)).trans
        (by norm_num : (2 ^ 28 : ℤ) < 2 ^ 43)
  have hcongr : ∀ x, truncFnZ (limStage k p) (fullConvZ F G) x =
      truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) x := fun x => by
    unfold truncFnZ; split_ifs with h
    · exact (hConv x h).symm
    · rfl
  have hraw_in : ∀ c < nOutStage k p, InBounds 44 K (fun m => fullConvZ F G (c * K + m)) := fun c hc m hm => by
    have h1 := fullConvZ_abs_le hFA hGB (c * K + m)
    have hlt := h1.trans_lt (hGuard (c * K + m) (mul_add_lt_mul hc hm))
    exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hout_enc : ∀ c < nOutStage k p,
      (∀ r < K, |truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * K + r)| < (2 ^ 43 : ℤ)) ∧
      outList.getD c 0 = encZ 44 K (fun i => truncFnZ (limStage k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * K + i)) := by
    intro c hc
    refine ⟨fun r hr => hlt28 _ (mul_add_lt_mul hc hr), ?_⟩
    rw [hout_eq c hc, hraw c hc, truncChunkZ_eq (by decide) (by omega) (hraw_in c hc)]
    exact congrArg (encZ 44 K) (funext fun i => hcongr (c * K + i))
  have hlim_le : limStage k p ≤ nOutStage k p * K := by
    rw [hnOut]
    have hdiv := Nat.div_add_mod (limStage k p + K - 1) K
    have hmod := Nat.mod_lt (limStage k p + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hblk : BlockStage0 k σ p outList := by
    refine ⟨hout_len, fun c hc => ?_⟩
    subst hKeq
    have hp1 : p ≠ 1 := by omega
    simpa only [limS, hp1, ↓reduceIte] using (hout_enc c hc).2
  exact ⟨hblk, hout_enc, fun x hx => by simp [truncFnZ, if_neg (by omega : ¬ (x < limStage k p))]⟩

theorem stageMulVec_chunks_sound {k σ t p d K : ℕ} (hk : k ≤ 4) (ht : t ≤ k) (hp2 : 2 ≤ p) (hp7 : p ≤ 7)
    (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28) (hKeq : K = KStage k p) (hdim : coordDim t = 2 ^ d)
    (hnOut : nOutStage k p = nChunks K (limStage k p))
    {F G : ℕ → ℕ → ℤ}
    (hConv : ∀ u < 2 ^ d, ∀ m < limStage k p, fwdBlock k σ t (resStageFn k p) u m = fullNegConv d F G u m)
    {rawAt : ℕ → List ℕ} {outList : List (List ℕ)}
    (hraw : ∀ c < nOutStage k p, EncList 44 K (2 ^ d) (rawAt c) (fun u m => fullNegConv d F G u (c * K + m)))
    (hout_len : outList.length = nOutStage k p)
    (hout_eq : ∀ c < nOutStage k p, outList.getD c [] = (rawAt c).map (truncChunkZ 44 K (limStage k p) c)) :
    BlockStagePos k σ t p outList ∧
    (∀ u x, nOutStage k p * K ≤ x → truncFnZ (limStage k p) (fwdBlock k σ t (resStageFn k p) u) x = 0) := by
  have _ := hk; have _ := ht; have _ := hp2; have _ := hp7
  have hcongr : ∀ u, u < 2 ^ d → ∀ x, truncFnZ (limStage k p) (fullNegConv d F G u) x =
      truncFnZ (limStage k p) (fwdBlock k σ t (resStageFn k p) u) x := fun u hu x => by
    unfold truncFnZ; split_ifs with h
    · exact (hConv u hu x h).symm
    · rfl
  have hout_enc : ∀ c < nOutStage k p,
      EncList 44 K (2 ^ d) (outList.getD c [])
        (fun u i => truncFnZ (limStage k p) (fwdBlock k σ t (resStageFn k p) u) (c * K + i)) := by
    intro c hc
    have hrc := hraw c hc
    rw [hout_eq c hc]
    refine ⟨by rw [List.length_map, hrc.1], fun u hu => ?_⟩
    have hu_len : u < (rawAt c).length := hrc.1.symm ▸ hu
    have hIn : InBounds 44 K (fun i => truncFnZ (limStage k p) (fullNegConv d F G u) (c * K + i)) := fun i hi => by
      dsimp only; unfold truncFnZ; split_ifs
      · exact (hrc.2 u hu).1 i hi
      · exact ⟨by norm_num, by norm_num⟩
    have hIn' : InBounds 44 K (fun i => truncFnZ (limStage k p) (fwdBlock k σ t (resStageFn k p) u) (c * K + i)) :=
      fun i hi => by dsimp only; rw [← hcongr u hu (c * K + i)]; exact hIn i hi
    refine ⟨hIn', ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len, Option.map_some, Option.getD_some]
    have hget := (hrc.2 u hu).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len, Option.getD_some] at hget
    rw [hget, truncChunkZ_eq (by decide) (by omega) (hrc.2 u hu).1]
    exact congrArg (encZ 44 K) (funext fun i => hcongr u hu (c * K + i))
  have hlim_le : limStage k p ≤ nOutStage k p * K := by
    rw [hnOut]
    have hdiv := Nat.div_add_mod (limStage k p + K - 1) K
    have hmod := Nat.mod_lt (limStage k p + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  have hblk : BlockStagePos k σ t p outList := by
    refine ⟨hout_len, fun c hc => ?_⟩
    subst hKeq; rw [hdim]
    have hp1 : p ≠ 1 := by omega
    simpa only [limS, hp1, ↓reduceIte] using hout_enc c hc
  exact ⟨hblk, fun u x hx => by simp [truncFnZ, if_neg (by omega : ¬ (x < limStage k p))]⟩

private theorem fwdCyc_zero_zero (d : ℕ) (v : ℕ → ℕ → ℤ) (m : ℕ) :
    fwdCyc 0 d v 0 m = ∑ u ∈ range (2 ^ d), v u m := by
  induction d generalizing v with
  | zero => simp [fwdCyc]
  | succ r ih =>
    simp only [fwdCyc, show (0 : ℕ) ≠ r + 1 by omega, ↓reduceIte, ih]
    rw [pow_succ', show 2 * 2 ^ r = 2 ^ r + 2 ^ r by omega, Finset.sum_range_add, ← Finset.sum_add_distrib]

theorem fwdBlock_zero_zero_resStageFn {k p m : ℕ} (hk : k ≤ 4) (hp1 : 1 ≤ p) (hp7 : p ≤ 7) :
    fwdBlock k 0 0 (resStageFn k p) 0 m = (stageFn k p m : ℤ) := by
  unfold fwdBlock
  rw [fwdCyc_zero_zero k]
  have hcb : ∀ v, c2Branch k 0 (resStageFn k p) v m = resStageFn k p v m + resStageFn k p (2 ^ k + v) m :=
    fun v => by simp [c2Branch]
  simp_rw [hcb, Finset.sum_add_distrib]
  have h1 := sum_resStageFn hk hp1 hp7 m
  have hnn : ∀ u, |resStageFn k p u m| = resStageFn k p u m := fun u => by
    unfold resStageFn; split_ifs <;> exact abs_of_nonneg (Int.natCast_nonneg _)
  simp_rw [hnn] at h1
  rw [← h1, show 2 * 2 ^ k = 2 ^ k + 2 ^ k by omega, Finset.sum_range_add]

theorem blockStage0_of_scalar {k p : ℕ} (hk : k ≤ 4) (hp1 : 1 ≤ p) (hp7 : p ≤ 7) (m : ℕ) :
    truncFnZ (limS k p) (fwdBlock k 0 0 (resStageFn k p) 0) m =
      (truncFn (limS k p) (stageFn k p) m : ℤ) := by
  unfold truncFnZ truncFn
  split_ifs
  · exact fwdBlock_zero_zero_resStageFn hk hp1 hp7
  · rfl

theorem repackN96to30_eq {d M : ℕ} (hM : M ≤ 2 ^ d) {f : ℕ → ℕ} (hf : Fits 30 M f) :
    repackN96to30 d M (packed 96 M f) = packed 30 M f := by
  unfold repackN96to30
  have hf30 : Fits 30 (2 ^ d) (fun i => if i < M then f i else 0) := fun i _ => by
    dsimp only; split_ifs with h
    · exact hf i h
    · exact Nat.two_pow_pos 30
  have hf96 : Fits 96 (2 ^ d) (fun i => if i < M then f i else 0) := fun i hi =>
    (hf30 i hi).trans (by norm_num)
  rw [← padded 96 M (2 ^ d) f hM, compactFast_eq d 96 30 _ (by omega),
    compact_eq d 96 30 (by decide) (by decide) _ hf30, padded 30 M (2 ^ d) f hM]

theorem blockStage0_30_of_scalar {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    (hK : 0 < KStage k p) (hK_le : KStage k p ≤ 2 ^ dChunk k p) (hK28 : KStage k p < 2 ^ 28)
    {xs : List ℕ} (hlen : xs.length = nOutStage k p)
    (hxs : ∀ c < nOutStage k p, xs.getD c 0 = packed 96 (KStage k p) (fun i => truncFn (limS k p) (stageFn k p) (c * KStage k p + i)))
    (hlt : ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    BlockStage0_30 k 0 p (xs.map (fun x => repackN96to30 (dChunk k p) (KStage k p) x + biasFast 30 (KStage k p))) := by
  have hp_eq : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega
  have hp1 : 1 ≤ p := by rcases hp_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hp7 : p ≤ 7 := by rcases hp_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨by simp [hlen], fun c hc => ?_⟩
  have hcl : c < xs.length := hlen.symm ▸ hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcl, Option.map_some, Option.getD_some]
  have hget : xs[c]'hcl = packed 96 (KStage k p) (fun i => truncFn (limS k p) (stageFn k p) (c * KStage k p + i)) := by
    have h := hxs c hc
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some] using h
  have hfit30 : Fits 30 (KStage k p) (fun i => truncFn (limS k p) (stageFn k p) (c * KStage k p + i)) := fun i _ => by
    dsimp only; unfold truncFn; split_ifs with hm
    · exact (hlt _ hm).trans (by norm_num)
    · positivity
  rw [hget, repackN96to30_eq hK_le hfit30, biasFast_eq (by decide) hK28, bias_eq 30 (KStage k p) (by decide), pack_add, encZ]
  refine pack_congr 30 (KStage k p) fun i _ => ?_
  rw [blockStage0_of_scalar hk hp1 hp7]
  rw [show ((truncFn (limS k p) (stageFn k p) (c * KStage k p + i) : ℕ) : ℤ) + 2 ^ (30 - 1) =
    ((truncFn (limS k p) (stageFn k p) (c * KStage k p + i) + 2 ^ 29 : ℕ) : ℤ) by push_cast; norm_num]
  rw [Int.toNat_natCast, add_comm]

def s8OfBlock0 (k : ℕ) (b4 : List ℕ) : ℕ :=
  let K1 := Kchunk k
  let d1 := d1Chunk k
  let K8 := K1 / 256
  let b4_4 := b4.map (coarsen4Z 44 (d1 - 2) (K1 / 4))
  let b4_16 := b4_4.map (coarsen4Z 44 (d1 - 4) (K1 / 16))
  let b4_64 := b4_16.map (coarsen4Z 44 (d1 - 6) (K1 / 64))
  let b4_256 := b4_64.map (coarsen4Z 44 (d1 - 8) K8)
  let x44 := (truncChunksZ 44 K8 (limStage k 8) b4_256).getD 0 0
  let x96 := expandPow2 16 44 96 (x44 - biasFast 44 K8)
  (truncChunksN 96 K8 (limStage k 8) (chunkSqN 96 K8 1 [x96])).getD 0 0

theorem s8OfBlock0_eq {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {b4 : List ℕ} (hb4 : BlockStage0 k 0 4 b4) :
    s8OfBlock0 k b4 =
      packed 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) i) := by
  have hp : ∀ k ≤ 4,
      0 < Kchunk k / 256 ∧
      Kchunk k / 256 ≤ 2 ^ 16 ∧
      2 * (Kchunk k / 256) < 2 ^ 28 ∧
      Kchunk k / 4 ≤ 2 ^ (d1Chunk k - 2) ∧
      Kchunk k / 16 ≤ 2 ^ (d1Chunk k - 4) ∧
      Kchunk k / 64 ≤ 2 ^ (d1Chunk k - 6) ∧
      Kchunk k / 256 ≤ 2 ^ (d1Chunk k - 8) ∧
      2 * (Kchunk k / 4) < 2 ^ 28 ∧
      2 * (Kchunk k / 16) < 2 ^ 28 ∧
      2 * (Kchunk k / 64) < 2 ^ 28 ∧
      4 * (Kchunk k / 4) = Kchunk k ∧
      4 * (Kchunk k / 16) = Kchunk k / 4 ∧
      4 * (Kchunk k / 64) = Kchunk k / 16 ∧
      4 * (Kchunk k / 256) = Kchunk k / 64 ∧
      nOutStage k 8 = 1 ∧
      1 ≤ nOutStage k 4 ∧
      limStage k 8 ≤ Kchunk k / 256 ∧
      limStage k 8 * 256 ≤ limStage k 4 ∧
      256 ∣ jBase k ∧
      132 * 2 ^ (19 - k) ≤ c1NumChunks k * Kchunk k := by decide
  obtain ⟨hK8_pos, hK8_le16, hK8_28, hd2, hd4, hd6, hd8, hm4_28, hm16_28, hm64_28,
    hK4_mul, hK4_16, hK4_64, hK4_256, hno8, hno4_pos, hlim8_le, hlim84, hjB256, h132_le⟩ := hp k hk
  have hSuppK : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + c1NumChunks k * Kchunk k := fun a =>
    ⟨(hSupp a).1, (hSupp a).2.trans_le (Nat.add_le_add_left h132_le _)⟩
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  have hK8_eq : KStage k 8 = Kchunk k / 256 := by simp [KStage, stageStride]
  have hlim4_eq : limS k 4 = limStage k 4 := by simp [limS]
  have hb4_len : b4.length = nOutStage k 4 := hb4.1
  have hb4_enc : ∀ c < nOutStage k 4, b4.getD c 0 = encZ 44 (Kchunk k)
      (fun i => truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0) (c * Kchunk k + i)) := by
    intro c hc
    have h := hb4.2 c hc
    rwa [hK4_eq, hlim4_eq] at h
  have hlimS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hb4_le28 : ∀ x < nOutStage k 4 * (4 * (Kchunk k / 4)),
      |truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0) x| ≤ (2 ^ 28 : ℤ) := fun x _ =>
    (stage_entry_lt28 hk (by decide) (by decide) (Nat.zero_le k) hlimS4 0 (by simp [coordDim]) (limS k 4) x le_rfl).le
  have hb4_4 := coarsenListZ_step_eq (s := 4) (M := Kchunk k / 4) (nOut := nOutStage k 4)
    (B := 2 ^ 28) (by norm_num) (coarsen4Z 44 (d1Chunk k - 2) (Kchunk k / 4))
    (fun hf => coarsen4Z_eq (by decide) hd2 hm4_28 (by norm_num) (by norm_num) hf)
    hb4_len (fun c hc => by rw [hK4_mul]; exact hb4_enc c hc) hb4_le28
  have hb4_4_le30 : ∀ x < nOutStage k 4 * (4 * (Kchunk k / 16)),
      |coarsenFnZ 4 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0)) x| ≤ (2 ^ 30 : ℤ) := fun x hx => by
    have hle := Finset.abs_sum_le_sum_abs (fun j => truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0) (4 * x + j)) (range 4)
    have hsum : ∑ _j ∈ range 4, (2 ^ 28 : ℤ) = 2 ^ 30 := by norm_num
    refine hle.trans ((Finset.sum_le_sum fun j hj => hb4_le28 (4 * x + j) ?_).trans_eq hsum)
    have hj4 := mem_range.mp hj
    rw [hK4_16] at hx
    calc 4 * x + j < 4 * (x + 1) := by omega
      _ ≤ 4 * (nOutStage k 4 * (Kchunk k / 4)) := Nat.mul_le_mul_left 4 hx
      _ = nOutStage k 4 * (4 * (Kchunk k / 4)) := by ring
  have hb4_16 := coarsenListZ_step_eq (s := 4) (M := Kchunk k / 16) (nOut := nOutStage k 4)
    (B := 2 ^ 30) (by norm_num) (coarsen4Z 44 (d1Chunk k - 4) (Kchunk k / 16))
    (fun hf => coarsen4Z_eq (by decide) hd4 hm16_28 (by norm_num) (by norm_num) hf)
    hb4_4.1 (fun c hc => by rw [hK4_16]; exact (hb4_4.2 c hc).2) hb4_4_le30
  have hb4_16_enc : ∀ c < nOutStage k 4,
      ((b4.map (coarsen4Z 44 (d1Chunk k - 2) (Kchunk k / 4))).map (coarsen4Z 44 (d1Chunk k - 4) (Kchunk k / 16))).getD c 0 =
        encZ 44 (Kchunk k / 16) (fun i => coarsenFnZ 16 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0)) (c * (Kchunk k / 16) + i)) := by
    intro c hc
    have h := (hb4_16.2 c hc).2
    have hfun : (fun i => coarsenFnZ 4 (coarsenFnZ 4 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0))) (c * (Kchunk k / 16) + i)) =
        (fun i => coarsenFnZ 16 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0)) (c * (Kchunk k / 16) + i)) :=
      funext fun i => coarsenFnZ_step 4 4 _ _
    rwa [hfun] at h
  have hb4_16_le32 : ∀ x < nOutStage k 4 * (4 * (Kchunk k / 64)),
      |coarsenFnZ 16 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0)) x| ≤ (2 ^ 32 : ℤ) := fun x hx => by
    have hle := Finset.abs_sum_le_sum_abs (fun j => truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0) (16 * x + j)) (range 16)
    have hsum : ∑ _j ∈ range 16, (2 ^ 28 : ℤ) = 2 ^ 32 := by norm_num
    refine hle.trans ((Finset.sum_le_sum fun j hj => hb4_le28 (16 * x + j) ?_).trans_eq hsum)
    have hj16 := mem_range.mp hj
    rw [hK4_64] at hx
    calc 16 * x + j < 16 * (x + 1) := by omega
      _ ≤ 16 * (nOutStage k 4 * (Kchunk k / 16)) := Nat.mul_le_mul_left 16 hx
      _ = nOutStage k 4 * (4 * (4 * (Kchunk k / 16))) := by ring
      _ = nOutStage k 4 * (4 * (Kchunk k / 4)) := by rw [hK4_16]
  have hb4_64 := coarsenListZ_step_eq (s := 4) (M := Kchunk k / 64) (nOut := nOutStage k 4)
    (B := 2 ^ 32) (by norm_num) (coarsen4Z 44 (d1Chunk k - 6) (Kchunk k / 64))
    (fun hf => coarsen4Z_eq (by decide) hd6 hm64_28 (by norm_num) (by norm_num) hf)
    hb4_16.1 (fun c hc => by rw [hK4_64]; exact hb4_16_enc c hc) hb4_16_le32
  have hb4_64_enc : ∀ c < nOutStage k 4,
      (((b4.map (coarsen4Z 44 (d1Chunk k - 2) (Kchunk k / 4))).map (coarsen4Z 44 (d1Chunk k - 4) (Kchunk k / 16))).map
          (coarsen4Z 44 (d1Chunk k - 6) (Kchunk k / 64))).getD c 0 =
        encZ 44 (Kchunk k / 64) (fun i => coarsenFnZ 64 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0)) (c * (Kchunk k / 64) + i)) := by
    intro c hc
    have h := (hb4_64.2 c hc).2
    have hfun : (fun i => coarsenFnZ 4 (coarsenFnZ 16 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0))) (c * (Kchunk k / 64) + i)) =
        (fun i => coarsenFnZ 64 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0)) (c * (Kchunk k / 64) + i)) :=
      funext fun i => coarsenFnZ_step 4 16 _ _
    rwa [hfun] at h
  have hb4_64_le34 : ∀ x < nOutStage k 4 * (4 * (Kchunk k / 256)),
      |coarsenFnZ 64 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0)) x| ≤ (2 ^ 34 : ℤ) := fun x hx => by
    have hle := Finset.abs_sum_le_sum_abs (fun j => truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0) (64 * x + j)) (range 64)
    have hsum : ∑ _j ∈ range 64, (2 ^ 28 : ℤ) = 2 ^ 34 := by norm_num
    refine hle.trans ((Finset.sum_le_sum fun j hj => hb4_le28 (64 * x + j) ?_).trans_eq hsum)
    have hj64 := mem_range.mp hj
    rw [hK4_256] at hx
    calc 64 * x + j < 64 * (x + 1) := by omega
      _ ≤ 64 * (nOutStage k 4 * (Kchunk k / 64)) := Nat.mul_le_mul_left 64 hx
      _ = nOutStage k 4 * (4 * (16 * (Kchunk k / 64))) := by ring
      _ = nOutStage k 4 * (4 * (4 * (4 * (Kchunk k / 64)))) := by ring
      _ = nOutStage k 4 * (4 * (Kchunk k / 4)) := by rw [hK4_64, hK4_16]
  have hb4_256 := coarsenListZ_step_eq (s := 4) (M := Kchunk k / 256) (nOut := nOutStage k 4)
    (B := 2 ^ 34) (by norm_num) (coarsen4Z 44 (d1Chunk k - 8) (Kchunk k / 256))
    (fun hf => coarsen4Z_eq (by decide) hd8 hK8_28 (by norm_num) (by norm_num) hf)
    hb4_64.1 (fun c hc => by rw [hK4_256]; exact hb4_64_enc c hc) hb4_64_le34
  let b4_256 := (((b4.map (coarsen4Z 44 (d1Chunk k - 2) (Kchunk k / 4))).map
    (coarsen4Z 44 (d1Chunk k - 4) (Kchunk k / 16))).map
    (coarsen4Z 44 (d1Chunk k - 6) (Kchunk k / 64))).map (coarsen4Z 44 (d1Chunk k - 8) (Kchunk k / 256))
  let F256 := coarsenFnZ 256 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0))
  have hb4_256_enc : ∀ c < b4_256.length,
      InBounds 44 (Kchunk k / 256) (fun i => F256 (c * (Kchunk k / 256) + i)) ∧
      b4_256.getD c 0 = encZ 44 (Kchunk k / 256) (fun i => F256 (c * (Kchunk k / 256) + i)) := by
    intro c hc
    have h := hb4_256.2 c (hb4_256.1 ▸ hc)
    have hfun : (fun i => coarsenFnZ 4 (coarsenFnZ 64 (truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0))) (c * (Kchunk k / 256) + i)) =
        (fun i => F256 (c * (Kchunk k / 256) + i)) := funext fun i => coarsenFnZ_step 4 64 _ _
    rwa [hfun] at h
  have hn8_chunks : nChunks (Kchunk k / 256) (limStage k 8) = 1 := by
    simpa only [nOutStage, KStage, stageStride, show (8 : ℕ) ≠ 1 by decide, ↓reduceIte, nChunks] using hno8
  have hx44_eq : (truncChunksZ 44 (Kchunk k / 256) (limStage k 8) b4_256).getD 0 0 =
      encZ 44 (Kchunk k / 256) (fun i => truncFnZ (limStage k 8) F256 i) := by
    have hmin : 0 < min b4_256.length (nChunks (Kchunk k / 256) (limStage k 8)) := by
      rw [hb4_256.1, hn8_chunks]; exact lt_min hno4_pos (by decide)
    have h := truncChunksZ_getD (by decide : 2 ≤ 44) hK8_pos (by omega) hb4_256_enc 0 hmin
    simpa only [Nat.zero_mul, Nat.zero_add] using h
  let f8N : ℕ → ℕ := truncFn (limStage k 8) (coarsenFn 256 (limStage k 4) (stageFn k 4))
  have hF256_eq : ∀ m, F256 m = (coarsenFn 256 (limStage k 4) (stageFn k 4) m : ℤ) := fun m => by
    unfold F256 coarsenFnZ coarsenFn
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    have h := blockStage0_of_scalar (p := 4) hk (by decide) (by decide) (256 * m + r)
    simpa only [limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hf8_eq : ∀ i, truncFnZ (limStage k 8) F256 i = (f8N i : ℤ) := fun i => by
    unfold truncFnZ f8N truncFn
    split_ifs
    · exact hF256_eq i
    · rfl
  have hf8_lt : ∀ m, f8N m < 2 ^ 36 := fun m => by
    unfold f8N truncFn
    split_ifs with hm
    · unfold coarsenFn
      have hsum : ∑ _u ∈ range 256, 2 ^ 28 = 2 ^ 36 := by norm_num
      calc ∑ u ∈ range 256, truncFn (limStage k 4) (stageFn k 4) (256 * m + u)
          < ∑ _u ∈ range 256, 2 ^ 28 := Finset.sum_lt_sum_of_nonempty (by simp) fun u hu => by
            have hu' := mem_range.mp hu
            have hmu : 256 * m + u < limStage k 4 := by omega
            simp only [truncFn, hmu, ↓reduceIte]
            exact hlimS4 _ hmu
        _ = 2 ^ 36 := hsum
    · exact Nat.two_pow_pos 36
  have hx44_sub : (truncChunksZ 44 (Kchunk k / 256) (limStage k 8) b4_256).getD 0 0 -
      biasFast 44 (Kchunk k / 256) = packed 44 (Kchunk k / 256) f8N := by
    rw [hx44_eq]
    have henc : encZ 44 (Kchunk k / 256) (fun i => truncFnZ (limStage k 8) F256 i) =
        packed 44 (Kchunk k / 256) f8N + biasFast 44 (Kchunk k / 256) := by
      rw [encZ, biasFast_eq (by decide) (by omega), bias_eq 44 (Kchunk k / 256) (by decide), pack_add]
      refine pack_congr 44 (Kchunk k / 256) fun i _ => ?_
      rw [hf8_eq i]
      rw [show ((f8N i : ℕ) : ℤ) + (2 ^ (44 - 1) : ℤ) = ((f8N i + 2 ^ 43 : ℕ) : ℤ) by push_cast; norm_num]
      rw [Int.toNat_natCast]
    rw [henc, Nat.add_sub_cancel]
  have hx96 : expandPow2 16 44 96 ((truncChunksZ 44 (Kchunk k / 256) (limStage k 8) b4_256).getD 0 0 -
      biasFast 44 (Kchunk k / 256)) = packed 96 (Kchunk k / 256) f8N := by
    rw [hx44_sub]
    exact expandPow2_n (by decide) (by decide) hK8_le16 f8N fun i _ => (hf8_lt i).trans (by norm_num)
  have hK8_cap : (Kchunk k / 256) * (2 ^ 36 * 2 ^ 36) < 2 ^ 96 :=
    calc (Kchunk k / 256) * (2 ^ 36 * 2 ^ 36) ≤ 2 ^ 16 * (2 ^ 36 * 2 ^ 36) := Nat.mul_le_mul_right _ hK8_le16
      _ < 2 ^ 96 := by norm_num
  have hf8_0 : ∀ x, [packed 96 (Kchunk k / 256) f8N].length * (Kchunk k / 256) ≤ x → f8N x = 0 := by
    intro x hx
    simp only [List.length_singleton, Nat.one_mul] at hx
    simp [f8N, truncFn, if_neg (by omega : ¬ (x < limStage k 8))]
  have hsq0 := chunkMulN_eq (W := 96) (K := Kchunk k / 256) (nOut := 1) (bf := 36) (bg := 36)
    (by decide) hK8_pos
    (as := [packed 96 (Kchunk k / 256) f8N]) (bs := [packed 96 (Kchunk k / 256) f8N])
    (fun i hi => by simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi; simp)
    (fun j hj => by simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj; simp)
    hf8_0 hf8_0 (fun x _ => hf8_lt x) (fun y _ => hf8_lt y) (by decide) (by decide) hK8_cap 0 (by decide)
  rw [← chunkSqN_eq_chunkMulN] at hsq0
  simp only [Nat.zero_mul, Nat.zero_add] at hsq0
  have hfit_conv : Fits 96 (Kchunk k / 256) (fun m => fullConvN f8N f8N m) := fun m hm => by
    unfold fullConvN
    calc ∑ x ∈ range (m + 1), f8N x * f8N (m - x)
        ≤ ∑ _x ∈ range (m + 1), (2 ^ 36 * 2 ^ 36) := Finset.sum_le_sum fun x _ => Nat.mul_le_mul (hf8_lt x).le (hf8_lt _).le
      _ = (m + 1) * (2 ^ 36 * 2 ^ 36) := by simp
      _ ≤ (Kchunk k / 256) * (2 ^ 36 * 2 ^ 36) := Nat.mul_le_mul_right _ hm
      _ < 2 ^ 96 := hK8_cap
  unfold s8OfBlock0
  dsimp only
  rw [hx96]
  have hmin_tr : 0 < min (chunkSqN 96 (Kchunk k / 256) 1 [packed 96 (Kchunk k / 256) f8N]).length
      (nChunks (Kchunk k / 256) (limStage k 8)) := by
    rw [chunkSqN_len, hn8_chunks]; decide
  rw [truncChunksN_get 96 (Kchunk k / 256) (limStage k 8) _ hmin_tr, hsq0,
    truncChunkN_eq (by decide) hfit_conv, hno8, Nat.one_mul, hK8_eq]
  simp only [Nat.zero_mul, Nat.zero_add]
  refine pack_congr 96 (Kchunk k / 256) fun i _ => ?_
  unfold truncFn
  split_ifs with hi
  · rw [pairStage_conv_eq (r := 4) hk hSuppK (by decide) (by decide) (by decide) hjB256
      (limStage k 4) (limStage k 4) (limStage k 8) hlim84 hlim84 rfl i hi]
    exact fullConvN_trunc_eq
      (fun x hx => by simp only [f8N, truncFn, hx, ↓reduceIte])
      (fun y hy => by simp only [f8N, truncFn, hy, ↓reduceIte]) hi hi
  · rfl

/-! ## Split-Stage Wrappers for Multi-File Execution (`stage2`, `stage3`, `stages 4..7`) -/

def chunkMulAtZ (W K : ℕ) (as bs : List ℕ) (c : ℕ) : ℕ :=
  chunkMulRangeZ W K (biasFast W K) (biasFast W (2 * K)) c as bs 0 (min as.length (c + 1)) (biasFast W K)

theorem stage2Vec_chunks_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {b1 b2 : List (List ℕ)}
    (hb1 : BlockStagePos k σ t 1 b1)
    (hb2_len : b2.length = nOutStage k 2)
    (hb2_eq : ∀ c < nOutStage k 2,
      b2.getD c [] = (chunkNegSqAtZ 44 (Kchunk k) (t - 1) b1 c).map (truncChunkZ 44 (Kchunk k) (limStage k 2) c)) :
    BlockStagePos k σ t 2 b2 := by
  have c2d := coord_params_ok k hk 2 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  rw [hK2_eq] at c2d
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb1_enc : ∀ c < b1.length, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b1.getD c [])
      (fun u r => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * Kchunk k + r)) := fun c hc => by
    have h := hb1.2 c (hb1.1 ▸ hc)
    rwa [hK1_eq, hdim] at h
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  let F1 := fun u x => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) x
  let SA1 := truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)
  have hFSA : ∀ x < b1.length * Kchunk k, ∑ u ∈ range (2 ^ (t - 1)), |F1 u x| ≤ (SA1 x : ℤ) := fun x _ => by
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht (limS k 1) x
    simpa only [F1, SA1, hdim, limS, ↓reduceIte] using this
  have hF0 : ∀ x, b1.length * Kchunk k ≤ x → ∀ u < 2 ^ (t - 1), F1 u x = 0 := fun x hx u _ => by
    rw [hb1_len] at hx; simp [F1, truncFnZ, limS, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hSA0 : ∀ x, b1.length * Kchunk k ≤ x → SA1 x = 0 := fun x hx => by
    rw [hb1_len] at hx; simp [SA1, truncFn, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hSA : ∀ x < b1.length * Kchunk k, (SA1 x : ℤ) < 2 ^ 43 := fun _ _ =>
    truncBlk_lt43 hlimS1 (c1NumChunks k * Kchunk k) _ (by simp [limS])
  have hconv2 : ∀ u < 2 ^ (t - 1), ∀ m < limStage k 2, fwdBlock k σ t (resStageFn k 2) u m = fullNegConv (t - 1) F1 F1 u m := by
    intro u hu m hm
    have h := runBlock_conv_pair (σ := σ) (t := t) (p := 2) (r1 := 1) (r2 := 1) hk ht hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (fun w x _ => resStage1_trunc_eq hk hSupp w x) (fun w x _ => resStage1_trunc_eq hk hSupp w x) u (hdim ▸ hu) m hm
    simp only [if_neg ht0] at h
    rw [h]
    unfold fullNegConv negMulZ
    refine Finset.sum_congr rfl fun x hx => congrArg₂ (· - ·) ?_ ?_ <;>
    · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
      split_ifs
      · have hx_lt : x < limStage k 2 := by have := mem_range.mp hx; omega
        have hmx_lt : m - x < limStage k 2 := by omega
        simp [F1, truncFnZ, hx_lt, hmx_lt]
      · rfl
  have hraw : ∀ c < nOutStage k 2,
      EncList 44 (Kchunk k) (2 ^ (t - 1)) (chunkNegSqAtZ 44 (Kchunk k) (t - 1) b1 c)
        (fun u m => fullNegConv (t - 1) F1 F1 u (c * Kchunk k + m)) := by
    intro c hc
    refine chunkNegSqAtZ_eq (by decide) c2d.2.2.2.1 c2d.2.2.1 hb1_enc hFSA hF0 hSA0 hSA (fun m hm => ?_)
    have hm' : m < nOutStage k 2 * KStage k 2 := by
      rw [hK2_eq]
      exact hm.trans_le (Nat.mul_le_mul_right _ hc)
    have hg := hb.raw_guard_lt 2 (by decide) m (Nat.lt_of_lt_of_le hm' (hraw_le 2 (by decide)))
    have hg' : fullConvN SA1 SA1 m < 2 ^ 41 := by simpa only [stageRawFn, SA1, limS] using hg
    have hlt3 : 3 * fullConvN SA1 SA1 m < 2 ^ 43 := by omega
    exact_mod_cast hlt3
  exact (stageMulVec_chunks_sound hk ht (by decide) (by decide) c2d.2.2.2.1 c2d.2.2.1
    hK2_eq.symm hdim (c2d.2.2.2.2.2 (by decide)) hconv2 hraw hb2_len hb2_eq).1

theorem stage3Vec_chunks_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {b1 b2 b3 : List (List ℕ)}
    (hb1 : BlockStagePos k σ t 1 b1)
    (hb2 : BlockStagePos k σ t 2 b2)
    (hb3_len : b3.length = nOutStage k 3)
    (hb3_eq : ∀ c < nOutStage k 3,
      b3.getD c [] = (chunkNegConvAtZ 44 (Kchunk k) (t - 1) (truncVecZ 44 (Kchunk k) (limStage k 3) b2) b1 c).map
        (truncChunkZ 44 (Kchunk k) (limStage k 3) c)) :
    BlockStagePos k σ t 3 b3 := by
  have c3d := coord_params_ok k hk 3 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK3_eq : KStage k 3 = Kchunk k := by simp [KStage, stageStride]
  rw [hK3_eq] at c3d
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hn_le : ∀ k ≤ 4, nOutStage k 3 ≤ nOutStage k 2 ∧ limStage k 3 ≤ limStage k 2 := by decide
  obtain ⟨hn32, hl32⟩ := hn_le k hk
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb1_enc : ∀ c < b1.length, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b1.getD c [])
      (fun u r => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * Kchunk k + r)) := fun c hc => by
    have h := hb1.2 c (hb1.1 ▸ hc)
    rwa [hK1_eq, hdim] at h
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hb2_enc : ∀ c < nOutStage k 2, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b2.getD c [])
      (fun u r => truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u) (c * Kchunk k + r)) := fun c hc => by
    have h := hb2.2 c hc
    simpa only [hK2_eq, hdim, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  let b2_3 := truncVecZ 44 (Kchunk k) (limStage k 3) b2
  have hb2_3_pt := preTruncZ_vec_sound (d := t - 1) c3d.2.2.2.1 (by omega)
    (hle_n := by rw [← c3d.2.2.2.2.2 (by decide), hb2_len]; exact hn32) (fun c hc => hb2_enc c (hb2_len ▸ hc))
  rw [← c3d.2.2.2.2.2 (by decide)] at hb2_3_pt
  have hb2_3_len : b2_3.length = nOutStage k 3 := hb2_3_pt.1
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  let F2 := fun u x => truncFnZ (limStage k 3) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u)) x
  let F1 := fun u x => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) x
  let SA2 := truncFn (limStage k 3) (stageFn k 2)
  let SA1 := truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)
  have hb2_3_enc : ∀ i < b2_3.length, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b2_3.getD i []) (fun u r => F2 u (i * Kchunk k + r)) :=
    fun c hc => hb2_3_pt.2.1 c (hb2_3_len ▸ hc)
  have hb2_3_SA : ∀ x < b2_3.length * Kchunk k, ∑ u ∈ range (2 ^ (t - 1)), |F2 u x| ≤ (SA2 x : ℤ) := fun x _ => by
    have htr : ∀ u, F2 u x = truncFnZ (limStage k 3) (fwdBlock k σ t (resStageFn k 2) u) x := fun u => by
      unfold F2 truncFnZ
      by_cases h1 : x < limStage k 3
      · simp [h1, h1.trans_le hl32]
      · simp [h1]
    simp_rw [htr]
    have := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht (limStage k 3) x
    simpa only [SA2, hdim] using this
  have hFSA1 : ∀ x < b1.length * Kchunk k, ∑ u ∈ range (2 ^ (t - 1)), |F1 u x| ≤ (SA1 x : ℤ) := fun x _ => by
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht (limS k 1) x
    simpa only [F1, SA1, hdim, limS, ↓reduceIte] using this
  have hb2_3_0 : ∀ x, b2_3.length * Kchunk k ≤ x → ∀ u < 2 ^ (t - 1), F2 u x = 0 := fun x hx u _ =>
    hb2_3_pt.2.2 u x (hb2_3_len ▸ hx)
  have hb1_0 : ∀ x, b1.length * Kchunk k ≤ x → ∀ u < 2 ^ (t - 1), F1 u x = 0 := fun x hx u _ => by
    rw [hb1_len] at hx; simp [F1, truncFnZ, limS, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hSA2_0 : ∀ x, b2_3.length * Kchunk k ≤ x → SA2 x = 0 := fun x hx => by
    rw [hb2_3_len] at hx
    simp [SA2, truncFn, if_neg (by have := c3d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 3))]
  have hSA1_0 : ∀ x, b1.length * Kchunk k ≤ x → SA1 x = 0 := fun x hx => by
    rw [hb1_len] at hx; simp [SA1, truncFn, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hSA2_lt : ∀ x < b2_3.length * Kchunk k, (SA2 x : ℤ) < 2 ^ 43 := fun _ _ =>
    truncBlk_lt43 hlimS2 (limStage k 3) _ (by simpa [limS] using hl32)
  have hSA1_lt : ∀ y < b1.length * Kchunk k, (SA1 y : ℤ) < 2 ^ 43 := fun _ _ =>
    truncBlk_lt43 hlimS1 (c1NumChunks k * Kchunk k) _ (by simp [limS])
  have hconv3 : ∀ u < 2 ^ (t - 1), ∀ m < limStage k 3, fwdBlock k σ t (resStageFn k 3) u m = fullNegConv (t - 1) F2 F1 u m := by
    intro u hu m hm
    have h := runBlock_conv_pair (σ := σ) (t := t) (p := 3) (r1 := 2) (r2 := 1) hk ht hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (resStage_trunc_ge hl32) (fun w x _ => resStage1_trunc_eq hk hSupp w x) u (hdim ▸ hu) m hm
    simp only [if_neg ht0] at h
    rw [h]
    unfold fullNegConv negMulZ
    refine Finset.sum_congr rfl fun x _ => congrArg₂ (· - ·) ?_ ?_ <;>
    · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
      split_ifs
      · exact congrArg₂ (· * ·) rfl (by simp [F1, truncFnZ, show m - x < limStage k 3 by omega])
      · rfl
  have hraw : ∀ c < nOutStage k 3,
      EncList 44 (Kchunk k) (2 ^ (t - 1)) (chunkNegConvAtZ 44 (Kchunk k) (t - 1) b2_3 b1 c)
        (fun u m => fullNegConv (t - 1) F2 F1 u (c * Kchunk k + m)) := by
    intro c hc
    unfold chunkNegConvAtZ
    refine chunkNegConvRangeZ_range_eq (by decide) c3d.2.2.2.1 c3d.2.2.1
      hb2_3_enc hb1_enc hb2_3_SA hFSA1 hb2_3_0 hb1_0 hSA2_0 hSA1_0 hSA2_lt hSA1_lt le_rfl fun m hm => ?_
    have hm' : m < nOutStage k 3 * KStage k 3 := by
      rw [hK3_eq]
      exact hm.trans_le (Nat.mul_le_mul_right _ hc)
    have hg := hb.raw_guard_lt 3 (by decide) m (Nat.lt_of_lt_of_le hm' (hraw_le 3 (by decide)))
    have hg' : fullConvN SA2 SA1 m < 2 ^ 41 := by simpa only [stageRawFn, SA2, SA1, limS] using hg
    have hlt3 : 3 * fullConvN SA2 SA1 m < 2 ^ 43 := by omega
    exact_mod_cast hlt3
  exact (stageMulVec_chunks_sound hk ht (by decide) (by decide) c3d.2.2.2.1 c3d.2.2.1
    hK3_eq.symm hdim (c3d.2.2.2.2.2 (by decide)) hconv3 hraw hb3_len hb3_eq).1

theorem stage4Vec_chunks_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {b2 b4 : List (List ℕ)}
    (hb2 : BlockStagePos k σ t 2 b2)
    (hb4_len : b4.length = nOutStage k 4)
    (hb4_eq : ∀ c < nOutStage k 4,
      b4.getD c [] = (chunkNegSqAtZ 44 (Kchunk k) (t - 1)
        (truncVecZ 44 (Kchunk k) (limStage k 4) b2) c).map (truncChunkZ 44 (Kchunk k) (limStage k 4) c)) :
    BlockStagePos k σ t 4 b4 := by
  have c4d := coord_params_ok k hk 4 (by decide)
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  rw [hK4_eq] at c4d
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hn_le : ∀ k ≤ 4, nOutStage k 4 ≤ nOutStage k 2 ∧ limStage k 4 ≤ limStage k 2 := by decide
  obtain ⟨hn42, hl42⟩ := hn_le k hk
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hb2_enc : ∀ c < nOutStage k 2, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b2.getD c [])
      (fun u r => truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u) (c * Kchunk k + r)) := fun c hc => by
    have h := hb2.2 c hc
    simpa only [hK2_eq, hdim, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  let b2_4 := truncVecZ 44 (Kchunk k) (limStage k 4) b2
  have hb2_4_pt := preTruncZ_vec_sound (d := t - 1) c4d.2.2.2.1 (by omega)
    (hle_n := by rw [← c4d.2.2.2.2.2 (by decide), hb2_len]; exact hn42) (fun c hc => hb2_enc c (hb2_len ▸ hc))
  rw [← c4d.2.2.2.2.2 (by decide)] at hb2_4_pt
  have hb2_4_len : b2_4.length = nOutStage k 4 := hb2_4_pt.1
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  let F2 := fun u x => truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u)) x
  let SA2 := truncFn (limStage k 4) (stageFn k 2)
  have hb2_4_enc : ∀ i < b2_4.length, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b2_4.getD i []) (fun u r => F2 u (i * Kchunk k + r)) :=
    fun c hc => hb2_4_pt.2.1 c (hb2_4_len ▸ hc)
  have hb2_4_SA : ∀ x < b2_4.length * Kchunk k, ∑ u ∈ range (2 ^ (t - 1)), |F2 u x| ≤ (SA2 x : ℤ) := fun x _ => by
    have htr : ∀ u, F2 u x = truncFnZ (limStage k 4) (fwdBlock k σ t (resStageFn k 2) u) x := fun u => by
      unfold F2 truncFnZ
      by_cases h1 : x < limStage k 4
      · simp [h1, h1.trans_le hl42]
      · simp [h1]
    simp_rw [htr]
    have := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht (limStage k 4) x
    simpa only [SA2, hdim] using this
  have hb2_4_0 : ∀ x, b2_4.length * Kchunk k ≤ x → ∀ u < 2 ^ (t - 1), F2 u x = 0 := fun x hx u _ =>
    hb2_4_pt.2.2 u x (hb2_4_len ▸ hx)
  have hSA2_0 : ∀ x, b2_4.length * Kchunk k ≤ x → SA2 x = 0 := fun x hx => by
    rw [hb2_4_len] at hx
    simp [SA2, truncFn, if_neg (by have := c4d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 4))]
  have hSA2_lt : ∀ x < b2_4.length * Kchunk k, (SA2 x : ℤ) < 2 ^ 43 := fun _ _ =>
    truncBlk_lt43 hlimS2 (limStage k 4) _ (by simpa [limS] using hl42)
  have hconv4 : ∀ u < 2 ^ (t - 1), ∀ m < limStage k 4, fwdBlock k σ t (resStageFn k 4) u m = fullNegConv (t - 1) F2 F2 u m := by
    intro u hu m hm
    have h := runBlock_conv_pair (σ := σ) (t := t) (p := 4) (r1 := 2) (r2 := 2) hk ht hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (resStage_trunc_ge hl42) (resStage_trunc_ge hl42) u (hdim ▸ hu) m hm
    simpa only [if_neg ht0, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hraw : ∀ c < nOutStage k 4,
      EncList 44 (Kchunk k) (2 ^ (t - 1)) (chunkNegSqAtZ 44 (Kchunk k) (t - 1) b2_4 c)
        (fun u m => fullNegConv (t - 1) F2 F2 u (c * Kchunk k + m)) := fun c hc => by
    refine chunkNegSqAtZ_eq (by decide) c4d.2.2.2.1 c4d.2.2.1
      hb2_4_enc hb2_4_SA hb2_4_0 hSA2_0 hSA2_lt fun m hm => ?_
    have hm' : m < nOutStage k 4 * KStage k 4 := by rw [hK4_eq]; exact hm.trans_le (Nat.mul_le_mul_right _ hc)
    have hg := hb.raw_guard_lt 4 (by decide) m (Nat.lt_of_lt_of_le hm' (hraw_le 4 (by decide)))
    have hg' : fullConvN SA2 SA2 m < 2 ^ 41 := by simpa only [stageRawFn, SA2, limS] using hg
    have hlt3 : 3 * fullConvN SA2 SA2 m < 2 ^ 43 := by omega
    exact_mod_cast hlt3
  exact (stageMulVec_chunks_sound hk ht (by decide) (by decide) c4d.2.2.2.1 c4d.2.2.1
    hK4_eq.symm hdim (c4d.2.2.2.2.2 (by decide)) hconv4 hraw hb4_len hb4_eq).1

def runBlockPos_from_b123 (k t : ℕ) (b1 b2 b3 : List (List ℕ)) : BlockOutPos :=
  bindB (runStage4_pos k t b2) fun b4 =>
  bindB (runStages567_pos k t b1 b2 b3 b4) fun b567 =>
  ⟨b1, b2, b3, b4, b567.1, b567.2.1, b567.2.2⟩

theorem runBlockPos_from_b123_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {b1 b2 b3 : List (List ℕ)}
    (hb1 : BlockStagePos k σ t 1 b1)
    (hb2 : BlockStagePos k σ t 2 b2)
    (hb3 : BlockStagePos k σ t 3 b3)
    (hb : ScalarBounds k) :
    BlockSoundPos k σ t (runBlockPos_from_b123 k t b1 b2 b3) := by
  unfold runBlockPos_from_b123
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b4 hb4_eq => ?_
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b567 hb567_eq => ?_
  have hb4 := hb4_eq ▸ stage4Vec_sound hk ht1 ht hSupp hb hb2
  have hb567 := stage567Vec_sound hk ht1 ht hSupp hb hb1 hb2 hb3 hb4
  rw [← hb567_eq] at hb567
  exact ⟨hb1, hb2, hb3, hb4, hb567.1, hb567.2.1, hb567.2.2⟩

theorem stage2_1D_chunks_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {b1 b2 : List ℕ}
    (hb1 : BlockStage0 k σ 1 b1)
    (hb2_len : b2.length = nOutStage k 2)
    (hb2_eq : ∀ c < nOutStage k 2,
      b2.getD c 0 = truncChunkZ 44 (Kchunk k) (limStage k 2) c (chunkSqAtZ 44 (Kchunk k) b1 c)) :
    BlockStage0 k σ 2 b2 := by
  have c2d := coord_params_ok k hk 2 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  rw [hK2_eq] at c2d
  have hdim0 : coordDim 0 = 1 := rfl
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  let F1 := fun x => truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) x
  let SA1 := truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)
  have hb1_enc : ∀ c < b1.length, (∀ r < Kchunk k, |F1 (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b1.getD c 0 = encZ 44 (Kchunk k) (fun r => F1 (c * Kchunk k + r)) := fun c hc => by
    refine ⟨fun r _ => (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS1 0 (by simp [coordDim]) (limS k 1) _ le_rfl).trans (by norm_num), ?_⟩
    simpa only [hK1_eq] using hb1.2 c (hb1.1 ▸ hc)
  have hFA : ∀ x < b1.length * Kchunk k, |F1 x| ≤ (SA1 x : ℤ) := fun x _ => by
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht0 (limS k 1) x
    simpa only [F1, SA1, hdim0, range_one, sum_singleton, limS, ↓reduceIte] using this
  have hFA_all : ∀ x, |F1 x| ≤ (SA1 x : ℤ) := fun x => by
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht0 (limS k 1) x
    simpa only [F1, SA1, hdim0, range_one, sum_singleton, limS, ↓reduceIte] using this
  have hF0 : ∀ x, b1.length * Kchunk k ≤ x → F1 x = 0 := fun x hx => by
    rw [hb1_len] at hx; simp [F1, truncFnZ, limS, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hSA0 : ∀ x, b1.length * Kchunk k ≤ x → SA1 x = 0 := fun x hx => by
    rw [hb1_len] at hx; simp [SA1, truncFn, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hconv2 : ∀ m < limStage k 2, fwdBlock k σ 0 (resStageFn k 2) 0 m = fullConvZ F1 F1 m := by
    intro m hm
    have h := runBlock_conv_pair (σ := σ) (t := 0) (p := 2) (r1 := 1) (r2 := 1) hk ht0 hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (fun w x _ => resStage1_trunc_eq hk hSupp w x) (fun w x _ => resStage1_trunc_eq hk hSupp w x) 0 (by simp [coordDim]) m hm
    simp only [↓reduceIte] at h
    rw [h]; unfold fullConvZ; refine Finset.sum_congr rfl fun x hx => ?_
    have hx_lt : x < limStage k 2 := by have := mem_range.mp hx; omega
    have hmx_lt : m - x < limStage k 2 := by omega
    simp only [F1, truncFnZ, if_pos hx_lt, if_pos hmx_lt]
  have hGuardAll : ∀ m < nOutStage k 2 * Kchunk k, (fullConvN SA1 SA1 m : ℤ) < 2 ^ 43 := fun m hm => by
    have hm' : m < nOutStage k 2 * KStage k 2 := hK2_eq.symm ▸ hm
    have hg := hb.raw_guard_lt 2 (by decide) m (Nat.lt_of_lt_of_le hm' (hraw_le 2 (by decide)))
    have hg' : fullConvN SA1 SA1 m < 2 ^ 41 := by simpa only [stageRawFn, SA1, limS] using hg
    exact_mod_cast hg'.trans (by norm_num : 2 ^ 41 < 2 ^ 43)
  have hraw : ∀ c < nOutStage k 2, chunkSqAtZ 44 (Kchunk k) b1 c = encZ 44 (Kchunk k) (fun m => fullConvZ F1 F1 (c * Kchunk k + m)) :=
    fun c hc => chunkSqAtZ_eq (by decide) c2d.2.2.2.1 c2d.2.2.1 hb1_enc hFA hF0 hSA0
      (fun m hm => hGuardAll m (hm.trans_le (Nat.mul_le_mul_right _ hc)))
  exact (stageMul1D_chunks_sound hk (by decide) (by decide) c2d.2.2.2.1 c2d.2.2.1 hK2_eq.symm (c2d.2.2.2.2.2 (by decide))
    hFA_all hFA_all hconv2 hlimS2 hGuardAll hraw hb2_len hb2_eq).1

theorem stage3_1D_chunks_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {b1 b2 b3 : List ℕ}
    (hb1 : BlockStage0 k σ 1 b1)
    (hb2 : BlockStage0 k σ 2 b2)
    (hb3_len : b3.length = nOutStage k 3)
    (hb3_eq : ∀ c < nOutStage k 3,
      b3.getD c 0 = truncChunkZ 44 (Kchunk k) (limStage k 3) c
        (chunkMulAtZ 44 (Kchunk k) (truncChunksZ 44 (Kchunk k) (limStage k 3) b2) b1 c)) :
    BlockStage0 k σ 3 b3 := by
  have c3d := coord_params_ok k hk 3 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK3_eq : KStage k 3 = Kchunk k := by simp [KStage, stageStride]
  rw [hK3_eq] at c3d
  have hdim0 : coordDim 0 = 1 := rfl
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hn_le : ∀ k ≤ 4, nOutStage k 3 ≤ nOutStage k 2 ∧ limStage k 3 ≤ limStage k 2 := by decide
  obtain ⟨hn32, hl32⟩ := hn_le k hk
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hlimS3 : ∀ m < limS k 3, stageFn k 3 m < 2 ^ 28 := fun m hm => hb.stage_lt 3 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  let F1 := fun x => truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) x
  let SA1 := truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)
  let F2 := fun x => truncFnZ (limStage k 3) (truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)) x
  let SA2 := truncFn (limStage k 3) (stageFn k 2)
  have hb1_enc : ∀ c < b1.length, (∀ r < Kchunk k, |F1 (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b1.getD c 0 = encZ 44 (Kchunk k) (fun r => F1 (c * Kchunk k + r)) := fun c hc => by
    refine ⟨fun r _ => (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS1 0 (by simp [coordDim]) (limS k 1) _ le_rfl).trans (by norm_num), ?_⟩
    simpa only [hK1_eq] using hb1.2 c (hb1.1 ▸ hc)
  have hb2_enc : ∀ c < nOutStage k 2, (∀ r < Kchunk k, |truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b2.getD c 0 = encZ 44 (Kchunk k) (fun r => truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) (c * Kchunk k + r)) := fun c hc => by
    refine ⟨fun r _ => ?_, ?_⟩
    · have h := stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) (c * Kchunk k + r) le_rfl (σ := σ)
      simpa only [limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h.trans (by norm_num)
    · simpa only [hK2_eq, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using hb2.2 c hc
  let b2_3 := truncChunksZ 44 (Kchunk k) (limStage k 3) b2
  have hb2_3_pt := preTruncZ_list_sound c3d.2.2.2.1 (by omega)
    (hle_n := by rw [← c3d.2.2.2.2.2 (by decide), hb2_len]; exact hn32)
    (hF_lt := fun m _ => (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) m le_rfl).trans (by norm_num))
    (fun c hc => ⟨fun r hr => abs_lt.mp ((hb2_enc c (hb2_len ▸ hc)).1 r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩, (hb2_enc c (hb2_len ▸ hc)).2⟩)
  rw [← c3d.2.2.2.2.2 (by decide)] at hb2_3_pt
  have hb2_3_len : b2_3.length = nOutStage k 3 := hb2_3_pt.1
  have hb2_3_enc : ∀ c < b2_3.length, (∀ r < Kchunk k, |F2 (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b2_3.getD c 0 = encZ 44 (Kchunk k) (fun r => F2 (c * Kchunk k + r)) := fun c hc => hb2_3_pt.2.1 c (hb2_3_len ▸ hc)
  have hFA2_all : ∀ x, |F2 x| ≤ (SA2 x : ℤ) := fun x => by
    have htr : F2 x = truncFnZ (limStage k 3) (fwdBlock k σ 0 (resStageFn k 2) 0) x := by
      unfold F2 truncFnZ
      by_cases h1 : x < limStage k 3
      · simp [h1, h1.trans_le hl32]
      · simp [h1]
    rw [htr]
    have := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht0 (limStage k 3) x
    simpa only [SA2, hdim0, range_one, sum_singleton] using this
  have hFA1_all : ∀ x, |F1 x| ≤ (SA1 x : ℤ) := fun x => by
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht0 (limS k 1) x
    simpa only [F1, SA1, hdim0, range_one, sum_singleton, limS, ↓reduceIte] using this
  have hF2_0 : ∀ x, b2_3.length * Kchunk k ≤ x → F2 x = 0 := fun x hx => hb2_3_pt.2.2 x (hb2_3_len ▸ hx)
  have hF1_0 : ∀ x, b1.length * Kchunk k ≤ x → F1 x = 0 := fun x hx => by
    rw [hb1_len] at hx; simp [F1, truncFnZ, limS, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hSA2_0 : ∀ x, b2_3.length * Kchunk k ≤ x → SA2 x = 0 := fun x hx => by
    rw [hb2_3_len] at hx; simp [SA2, truncFn, if_neg (by have := c3d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 3))]
  have hSA1_0 : ∀ x, b1.length * Kchunk k ≤ x → SA1 x = 0 := fun x hx => by
    rw [hb1_len] at hx; simp [SA1, truncFn, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hconv3 : ∀ m < limStage k 3, fwdBlock k σ 0 (resStageFn k 3) 0 m = fullConvZ F2 F1 m := by
    intro m hm
    have h := runBlock_conv_pair (σ := σ) (t := 0) (p := 3) (r1 := 2) (r2 := 1) hk ht0 hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (resStage_trunc_ge hl32) (fun w x _ => resStage1_trunc_eq hk hSupp w x) 0 (by simp [coordDim]) m hm
    simp only [↓reduceIte] at h
    rw [h]; unfold fullConvZ; refine Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) rfl ?_
    simp [F1, truncFnZ, show m - x < limStage k 3 by omega]
  have hGuardAll : ∀ m < nOutStage k 3 * Kchunk k, (fullConvN SA2 SA1 m : ℤ) < 2 ^ 43 := fun m hm => by
    have hm' : m < nOutStage k 3 * KStage k 3 := hK3_eq.symm ▸ hm
    have hg := hb.raw_guard_lt 3 (by decide) m (Nat.lt_of_lt_of_le hm' (hraw_le 3 (by decide)))
    have hg' : fullConvN SA2 SA1 m < 2 ^ 41 := by simpa only [stageRawFn, SA2, SA1, limS] using hg
    exact_mod_cast hg'.trans (by norm_num : 2 ^ 41 < 2 ^ 43)
  have hraw : ∀ c < nOutStage k 3,
      chunkMulAtZ 44 (Kchunk k) b2_3 b1 c = encZ 44 (Kchunk k) (fun m => fullConvZ F2 F1 (c * Kchunk k + m)) := by
    intro c hc; unfold chunkMulAtZ
    exact chunkMulRangeZ_range_eq (by decide) c3d.2.2.2.1 c3d.2.2.1 hb2_3_enc hb1_enc
      (fun x _ => hFA2_all x) (fun y _ => hFA1_all y) hF2_0 hF1_0 hSA2_0 hSA1_0 le_rfl
      fun m hm => hGuardAll m (hm.trans_le (Nat.mul_le_mul_right _ hc))
  exact (stageMul1D_chunks_sound hk (by decide) (by decide) c3d.2.2.2.1 c3d.2.2.1 hK3_eq.symm (c3d.2.2.2.2.2 (by decide))
    hFA2_all hFA1_all hconv3 hlimS3 hGuardAll hraw hb3_len hb3_eq).1

theorem stage4_1D_chunks_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {b2 b4 : List ℕ}
    (hb2 : BlockStage0 k σ 2 b2)
    (hb4_len : b4.length = nOutStage k 4)
    (hb4_eq : ∀ c < nOutStage k 4,
      b4.getD c 0 = truncChunkZ 44 (Kchunk k) (limStage k 4) c
        (chunkSqAtZ 44 (Kchunk k) (truncChunksZ 44 (Kchunk k) (limStage k 4) b2) c)) :
    BlockStage0 k σ 4 b4 := by
  have c4d := coord_params_ok k hk 4 (by decide)
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  rw [hK4_eq] at c4d
  have hdim0 : coordDim 0 = 1 := rfl
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hn_le : ∀ k ≤ 4, nOutStage k 4 ≤ nOutStage k 2 ∧ limStage k 4 ≤ limStage k 2 := by decide
  obtain ⟨hn42, hl42⟩ := hn_le k hk
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hlimS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  let F2 := fun x => truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)) x
  let SA2 := truncFn (limStage k 4) (stageFn k 2)
  have hb2_enc : ∀ c < nOutStage k 2, (∀ r < Kchunk k, |truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b2.getD c 0 = encZ 44 (Kchunk k) (fun r => truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) (c * Kchunk k + r)) := fun c hc => by
    refine ⟨fun r _ => ?_, ?_⟩
    · have h := stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) (c * Kchunk k + r) le_rfl (σ := σ)
      simpa only [limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h.trans (by norm_num)
    · simpa only [hK2_eq, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using hb2.2 c hc
  let b2_4 := truncChunksZ 44 (Kchunk k) (limStage k 4) b2
  have hb2_4_pt := preTruncZ_list_sound c4d.2.2.2.1 (by omega)
    (hle_n := by rw [← c4d.2.2.2.2.2 (by decide), hb2_len]; exact hn42)
    (hF_lt := fun m _ => (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) m le_rfl).trans (by norm_num))
    (fun c hc => ⟨fun r hr => abs_lt.mp ((hb2_enc c (hb2_len ▸ hc)).1 r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩, (hb2_enc c (hb2_len ▸ hc)).2⟩)
  rw [← c4d.2.2.2.2.2 (by decide)] at hb2_4_pt
  have hb2_4_len : b2_4.length = nOutStage k 4 := hb2_4_pt.1
  have hb2_4_enc : ∀ c < b2_4.length, (∀ r < Kchunk k, |F2 (c * Kchunk k + r)| < (2 ^ 43 : ℤ)) ∧
      b2_4.getD c 0 = encZ 44 (Kchunk k) (fun r => F2 (c * Kchunk k + r)) := fun c hc => hb2_4_pt.2.1 c (hb2_4_len ▸ hc)
  have hFA2_lt : ∀ x < b2_4.length * Kchunk k, |F2 x| ≤ (SA2 x : ℤ) := fun x _ => by
    have htr : F2 x = truncFnZ (limStage k 4) (fwdBlock k σ 0 (resStageFn k 2) 0) x := by
      unfold F2 truncFnZ
      by_cases h1 : x < limStage k 4
      · simp [h1, h1.trans_le hl42]
      · simp [h1]
    rw [htr]
    have := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht0 (limStage k 4) x
    simpa only [SA2, hdim0, range_one, sum_singleton] using this
  have hFA2_all : ∀ x, |F2 x| ≤ (SA2 x : ℤ) := fun x => by
    have htr : F2 x = truncFnZ (limStage k 4) (fwdBlock k σ 0 (resStageFn k 2) 0) x := by
      unfold F2 truncFnZ
      by_cases h1 : x < limStage k 4
      · simp [h1, h1.trans_le hl42]
      · simp [h1]
    rw [htr]
    have := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht0 (limStage k 4) x
    simpa only [SA2, hdim0, range_one, sum_singleton] using this
  have hF2_0 : ∀ x, b2_4.length * Kchunk k ≤ x → F2 x = 0 := fun x hx => hb2_4_pt.2.2 x (hb2_4_len ▸ hx)
  have hSA2_0 : ∀ x, b2_4.length * Kchunk k ≤ x → SA2 x = 0 := fun x hx => by
    rw [hb2_4_len] at hx; simp [SA2, truncFn, if_neg (by have := c4d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 4))]
  have hconv4 : ∀ m < limStage k 4, fwdBlock k σ 0 (resStageFn k 4) 0 m = fullConvZ F2 F2 m := by
    intro m hm
    have h := runBlock_conv_pair (σ := σ) (t := 0) (p := 4) (r1 := 2) (r2 := 2) hk ht0 hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (resStage_trunc_ge hl42) (resStage_trunc_ge hl42) 0 (by simp [coordDim]) m hm
    simpa only [↓reduceIte, limS, show (2 : ℕ) ≠ 1 by decide] using h
  have hGuardAll : ∀ m < nOutStage k 4 * Kchunk k, (fullConvN SA2 SA2 m : ℤ) < 2 ^ 43 := fun m hm => by
    have hm' : m < nOutStage k 4 * KStage k 4 := hK4_eq.symm ▸ hm
    have hg := hb.raw_guard_lt 4 (by decide) m (Nat.lt_of_lt_of_le hm' (hraw_le 4 (by decide)))
    have hg' : fullConvN SA2 SA2 m < 2 ^ 41 := by simpa only [stageRawFn, SA2, limS] using hg
    exact_mod_cast hg'.trans (by norm_num : 2 ^ 41 < 2 ^ 43)
  have hraw : ∀ c < nOutStage k 4,
      chunkSqAtZ 44 (Kchunk k) b2_4 c = encZ 44 (Kchunk k) (fun m => fullConvZ F2 F2 (c * Kchunk k + m)) :=
    fun c hc => chunkSqAtZ_eq (by decide) c4d.2.2.2.1 c4d.2.2.1 hb2_4_enc hFA2_lt hF2_0 hSA2_0
      (fun m hm => hGuardAll m (hm.trans_le (Nat.mul_le_mul_right _ hc)))
  exact (stageMul1D_chunks_sound hk (by decide) (by decide) c4d.2.2.2.1 c4d.2.2.1 hK4_eq.symm (c4d.2.2.2.2.2 (by decide))
    hFA2_all hFA2_all hconv4 hlimS4 hGuardAll hraw hb4_len hb4_eq).1

def runBlock0_from_b123 (k : ℕ) (b1 b2 b3 : List ℕ) : BlockOut0 :=
  bindB (runStage4_0 k b2) fun b4 =>
  bindB (runStages567_0 k b1 b2 b3 b4) fun b567 =>
  ⟨b1, b2, b3, b4, b567.1, b567.2.1, b567.2.2⟩

theorem runBlock0_from_b123_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {b1 b2 b3 : List ℕ}
    (hb1 : BlockStage0 k σ 1 b1)
    (hb2 : BlockStage0 k σ 2 b2)
    (hb3 : BlockStage0 k σ 3 b3)
    (hb : ScalarBounds k) :
    BlockSound0 k σ (runBlock0_from_b123 k b1 b2 b3) := by
  unfold runBlock0_from_b123
  refine bindB_apply _ _ (BlockSound0 k σ) fun b4 hb4_eq => ?_
  refine bindB_apply _ _ (BlockSound0 k σ) fun b567 hb567_eq => ?_
  have hb4 := hb4_eq ▸ stage4_1D_sound hk hSupp hb hb2
  have hb567 := stage567_1D_sound hk hSupp hb hb1 hb2 hb3 hb4
  rw [← hb567_eq] at hb567
  exact ⟨hb1, hb2, hb3, hb4, hb567.1, hb567.2.1, hb567.2.2⟩

private theorem fwdCyc_zero_eq (m : ℕ) (v : ℕ → ℕ → ℤ) (i : ℕ) :
    fwdCyc 0 m v 0 i = ∑ u ∈ range (2 ^ m), v u i := by
  induction m generalizing v with
  | zero => simp [fwdCyc]
  | succ m ih =>
    unfold fwdCyc
    rw [if_neg (Nat.zero_ne_add_one m), ih, Finset.sum_add_distrib,
      show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, Finset.sum_range_add]

theorem fwdBlock_zero_zero_resStageFn4 {k : ℕ} (hk : k ≤ 4) (m : ℕ) :
    fwdBlock k 0 0 (resStageFn k 4) 0 m = (stageFn k 4 m : ℤ) := by
  unfold fwdBlock
  rw [fwdCyc_zero_eq]
  simp only [c2Branch, ↓reduceIte, Finset.sum_add_distrib, ← Finset.sum_range_add,
    show 2 ^ k + 2 ^ k = 2 * 2 ^ k by ring]
  simp only [resStageFn, show (4 : ℕ) ≤ 4 by decide, ↓reduceIte]
  rw [← Nat.cast_sum, sum_oddResidues_count hk]
  simp [stageFn]

def s8FromB4 (k : ℕ) (b4 : List ℕ) : ℕ :=
  let K8 := Kchunk k / 256
  let b4_256_Z := coarsenTruncListZ 8 44 K8 (limStage k 8) b4
  let u := b4_256_Z.getD 0 0 - biasFast 44 K8
  let v := expandPow2Fast (d1Chunk k - 8) 44 96 u
  truncChunkN 96 K8 (limStage k 8) 0 ((chunkSqN 96 K8 1 [v]).getD 0 0)

def s8FromB4_of_co (k : ℕ) (b4_256_0 : ℕ) : ℕ :=
  let K8 := Kchunk k / 256
  let u := b4_256_0 - biasFast 44 K8
  let v := expandPow2Fast (d1Chunk k - 8) 44 96 u
  truncChunkN 96 K8 (limStage k 8) 0 ((chunkSqN 96 K8 1 [v]).getD 0 0)

theorem s8FromB4_sound {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b4 : List ℕ} (hb4 : BlockStage0 k 0 4 b4) :
    s8FromB4 k b4 = packed 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) i) := by
  have hp8 :
      KStage k 8 = Kchunk k / 256 ∧
      0 < KStage k 8 ∧
      2 ^ 8 * KStage k 8 = KStage k 4 ∧
      2 ^ (8 - 1) * KStage k 8 < 2 ^ 28 ∧
      KStage k 8 < 2 ^ 28 ∧
      KStage k 8 ≤ 2 ^ (d1Chunk k - 8) ∧
      nOutStage k 8 = 1 ∧
      nChunks (KStage k 8) (limStage k 8) ≤ nOutStage k 4 ∧
      limStage k 8 ≤ KStage k 8 ∧
      limStage k 8 * 256 ≤ limStage k 4 ∧
      256 ∣ jBase k ∧
      132 * 2 ^ (19 - k) ≤ c1NumChunks k * Kchunk k ∧
      (KStage k 8 + 1) * (2 ^ 36 * 2 ^ 36) < 2 ^ 96 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp8 with ⟨hK8_eq, hK8_pos, h28K, hK8_r28, hK8_28, hK8_d, hno8, hn84, hlim8_le, hl84, hjB, h132, hcap8⟩
  have hSuppK : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + c1NumChunks k * Kchunk k := fun a =>
    ⟨(hSupp a).1, (hSupp a).2.trans_le (Nat.add_le_add_left h132 _)⟩
  have hK4_eq : KStage k 4 = 2 ^ 8 * KStage k 8 := h28K.symm
  have hlimS4 : limS k 4 = limStage k 4 := by simp [limS]
  let F : ℕ → ℤ := truncFnZ (limStage k 4) (fwdBlock k 0 0 (resStageFn k 4) 0)
  have hF_nat : ∀ x, F x = (truncFn (limStage k 4) (stageFn k 4) x : ℤ) := fun x => by
    unfold F truncFnZ truncFn
    split_ifs with hx
    · exact fwdBlock_zero_zero_resStageFn4 hk x
    · rfl
  have hF_le : ∀ x < nChunks (KStage k 8) (limStage k 8) * (2 ^ 8 * KStage k 8), |F x| ≤ (2 ^ 28 : ℤ) := by
    intro x _
    rw [hF_nat x]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    unfold truncFn
    split_ifs with hm
    · exact_mod_cast (hb.stage_lt 4 (by decide) x (by simpa [limS] using hm)).le
    · norm_num
  have hb4_enc : ∀ c < b4.length, b4.getD c 0 = encZ 44 (2 ^ 8 * KStage k 8) (fun j => F (c * (2 ^ 8 * KStage k 8) + j)) := by
    intro c hc
    have hc4 : c < nOutStage k 4 := hb4.1 ▸ hc
    have he := hb4.2 c hc4
    simpa only [← hK4_eq, ← hlimS4, F] using he
  have hco := coarsenTruncListZ_sound (r := 8) (Kout := KStage k 8) (lim := limStage k 8) (B := (2 ^ 28 : ℤ))
    (by decide) hK8_pos hK8_r28 (hb4.1.symm ▸ hn84) (by norm_num) (by norm_num) hF_le hb4_enc
  have hnChunks8 : nChunks (KStage k 8) (limStage k 8) = 1 :=
    (show nOutStage k 8 = nChunks (KStage k 8) (limStage k 8) from rfl) ▸ hno8
  have hc0_lt : 0 < nChunks (KStage k 8) (limStage k 8) := hnChunks8 ▸ by decide
  have hc0_eq := (hco.2.1 0 hc0_lt).2
  simp only [Nat.zero_mul, Nat.zero_add] at hc0_eq
  let G : ℕ → ℕ := fun i => truncFn (limStage k 8) (coarsenFn 256 (limStage k 4) (stageFn k 4)) i
  have hGF_eq : ∀ i, truncFnZ (limStage k 8) (coarsenFnZ (2 ^ 8) F) i = (G i : ℤ) := fun i => by
    unfold truncFnZ G truncFn
    split_ifs with hi
    · unfold coarsenFnZ coarsenFn
      rw [show (2 ^ 8 : ℕ) = 256 by decide, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact hF_nat _
    · rfl
  have hG_lt : ∀ i, G i < 2 ^ 36 := fun i => by
    unfold G truncFn
    split_ifs with hi
    · unfold coarsenFn
      calc ∑ u ∈ range 256, truncFn (limStage k 4) (stageFn k 4) (256 * i + u)
          < ∑ _u ∈ range 256, 2 ^ 28 := by
            refine Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by decide)⟩ fun u _ => ?_
            unfold truncFn; split_ifs with hm
            · exact hb.stage_lt 4 (by decide) _ (by simpa [limS] using hm)
            · exact Nat.two_pow_pos 28
        _ = 2 ^ 36 := by norm_num
    · exact Nat.two_pow_pos 36
  have hG_fit44 : Fits 44 (KStage k 8) G := fun i _ => (hG_lt i).trans (by norm_num)
  have hb4_256_packed : (coarsenTruncListZ 8 44 (KStage k 8) (limStage k 8) b4).getD 0 0 =
      packed 44 (KStage k 8) (fun i => G i + 2 ^ 43) := by
    rw [hc0_eq, encZ]
    refine pack_congr 44 (KStage k 8) fun i _ => ?_
    rw [hGF_eq i, show 44 - 1 = 43 by decide]
    exact Int.toNat_natCast (G i + 2 ^ 43)
  have hu_packed : (coarsenTruncListZ 8 44 (KStage k 8) (limStage k 8) b4).getD 0 0 - biasFast 44 (KStage k 8) =
      packed 44 (KStage k 8) G := by
    rw [hb4_256_packed, biasFast_eq (by decide) hK8_28, bias, Nat.one_shiftLeft,
      show 44 - 1 = 43 by decide, constant_eq 44 (KStage k 8) (2 ^ 43) (by decide),
      pack_sub 44 (KStage k 8) _ _ (fun i _ => Nat.le_add_left _ _)]
    exact pack_congr 44 (KStage k 8) fun i _ => Nat.add_sub_cancel _ _
  have hv_packed : expandPow2Fast (d1Chunk k - 8) 44 96
      ((coarsenTruncListZ 8 44 (KStage k 8) (limStage k 8) b4).getD 0 0 - biasFast 44 (KStage k 8)) =
      packed 96 (KStage k 8) G := by
    rw [hu_packed]
    exact expandPow2Fast_n (by decide) (by decide) hK8_d G hG_fit44
  set v := expandPow2Fast (d1Chunk k - 8) 44 96
    ((coarsenTruncListZ 8 44 (KStage k 8) (limStage k 8) b4).getD 0 0 - biasFast 44 (KStage k 8))
  have hG0 : ∀ x, [v].length * KStage k 8 ≤ x → G x = 0 := fun x hx => by
    simp only [List.length_singleton, Nat.one_mul] at hx
    unfold G truncFn
    exact if_neg (by omega)
  have hG36 : ∀ x < [v].length * KStage k 8, G x < 2 ^ 36 := fun x _ => hG_lt x
  have hK8_cap : KStage k 8 * (2 ^ 36 * 2 ^ 36) < 2 ^ 96 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hcap8
  have hsq_eq : (chunkSqN 96 (KStage k 8) 1 [v]).getD 0 0 =
      packed 96 (KStage k 8) (fun i => fullConvN G G i) := by
    rw [chunkSqN_eq_chunkMulN]
    have hmul := chunkMulN_eq (W := 96) (K := KStage k 8) (nOut := 1) (bf := 36) (bg := 36)
      (by decide) hK8_pos
      (as := [v]) (bs := [v]) (F := G) (G := G)
      (fun i hi => by
        have hi0 : i = 0 := by simpa using hi
        subst hi0
        simpa [List.getD_cons_zero] using hv_packed)
      (fun j hj => by
        have hj0 : j = 0 := by simpa using hj
        subst hj0
        simpa [List.getD_cons_zero] using hv_packed)
      hG0 hG0 hG36 hG36 (by decide) (by decide) hK8_cap 0 (by decide)
    simpa only [Nat.zero_mul, Nat.zero_add] using hmul
  have hconv_fit : Fits 96 (KStage k 8) (fun i => fullConvN G G i) := fun i hi => by
    unfold fullConvN
    calc ∑ x ∈ range (i + 1), G x * G (i - x)
        ≤ ∑ _x ∈ range (i + 1), 2 ^ 36 * 2 ^ 36 :=
          Finset.sum_le_sum fun x _ => Nat.mul_le_mul (hG_lt x).le (hG_lt (i - x)).le
      _ = (i + 1) * (2 ^ 36 * 2 ^ 36) := by simp
      _ ≤ (KStage k 8 + 1) * (2 ^ 36 * 2 ^ 36) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 96 := hcap8
  unfold s8FromB4
  dsimp only
  rw [← hK8_eq, hsq_eq, truncChunkN_eq (by decide) hconv_fit, hno8, Nat.one_mul]
  refine pack_congr 96 (KStage k 8) fun i _ => ?_
  simp only [Nat.zero_mul, Nat.zero_add]
  unfold truncFn
  split_ifs with hm
  · have hps := pairStage_conv_eq (r := 4) hk hSuppK (by decide) (by decide) (by decide) hjB
      (limStage k 4) (limStage k 4) (limStage k 8) hl84 hl84 rfl i hm
    rw [hps]
    exact fullConvN_trunc_eq (fun x hx => by simp only [G, truncFn, hx, ↓reduceIte])
      (fun y hy => by simp only [G, truncFn, hy, ↓reduceIte]) hm hm
  · rfl


end Ap2PowCoordEngine
end
