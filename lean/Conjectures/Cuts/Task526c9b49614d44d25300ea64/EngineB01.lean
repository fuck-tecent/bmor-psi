import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistCode
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.HistBank
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Dilate
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA

section
namespace Ap2PowCoordEngine
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse


/-! ## Helper Definitions for Signed Chunked Convolution and Group Transform -/

def truncFnZ (lim : ℕ) (f : ℕ → ℤ) (m : ℕ) : ℤ :=
  if m < lim then f m else 0

def coarsenFnZ (s : ℕ) (f : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ r ∈ range s, f (s * m + r)

def fullConvZ (F G : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ x ∈ range (m + 1), F x * G (m - x)

def negMulZ (d : ℕ) (a b : ℕ → ℤ) (t : ℕ) : ℤ :=
  (∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), if u + v = t then a u * b v else 0) -
  (∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), if u + v = 2 ^ d + t then a u * b v else 0)

def fullNegConv (d : ℕ) (F G : ℕ → ℕ → ℤ) (t m : ℕ) : ℤ :=
  ∑ x ∈ range (m + 1), negMulZ d (fun u => F u x) (fun v => G v (m - x)) t

def groupMulZ (k : ℕ) (a b : ℕ → ℤ) (u : ℕ) : ℤ :=
  ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
    if groupMulIdx k u1 u2 = u then a u1 * b u2 else 0

def fullGroupConv (k : ℕ) (F G : ℕ → ℕ → ℤ) (u m : ℕ) : ℤ :=
  ∑ x ∈ range (m + 1), groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) u

def dChunk (k p : ℕ) : ℕ :=
  let d1 := d1Chunk k
  match p with
  | 5 => d1 - 2
  | 6 => d1 - 4
  | 7 => d1 - 6
  | _ => d1

theorem coord_params_ok : ∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
    KStage k p ≤ 2 ^ dChunk k p ∧
    KStage k p < 2 ^ 28 ∧
    2 * KStage k p < 2 ^ 28 ∧
    0 < KStage k p ∧
    (limS k p ≤ nOutStage k p * KStage k p) ∧
    (p ≥ 2 → nOutStage k p = nChunks (KStage k p) (limStage k p)) := by
  decide

theorem mul_add_lt_mul {c n K r : ℕ} (hc : c < n) (hr : r < K) : c * K + r < n * K := by
  have : (c + 1) * K ≤ n * K := Nat.mul_le_mul_right K hc
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-! ## Chunked 1D Signed Multiplication (`chunkMulZ`) -/

def listAddAtZ (b idx val : ℕ) (xs : List ℕ) : List ℕ :=
  if idx < xs.length then xs.set idx (addZ b (xs.getD idx 0) val) else xs

theorem listAddAtZ_len (b idx val : ℕ) (xs : List ℕ) :
    (listAddAtZ b idx val xs).length = xs.length := by
  unfold listAddAtZ
  split_ifs <;> simp

theorem listAddAtZ_getD (b idx val : ℕ) (xs : List ℕ) (c : ℕ) :
    (listAddAtZ b idx val xs).getD c 0 =
      if idx < xs.length ∧ c = idx then addZ b (xs.getD idx 0) val else xs.getD c 0 := by
  unfold listAddAtZ
  by_cases hi : idx < xs.length
  · rw [if_pos hi]
    by_cases hci : c = idx
    · subst hci
      simp only [hi, and_self, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_self hi,
        Option.getD_some]
    · simp only [hi, hci, and_false, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm hci)]
  · rw [if_neg hi, if_neg (by intro h; exact hi h.1)]

def chunkMulZ_inner (W K nOut bK b2K i : ℕ) (a : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], acc => acc
  | j, b :: bs, acc =>
    let acc' :=
      if i + j < nOut then
        let sp := splitChunkZ W K (mulZ bK b2K a b)
        let acc1 := listAddAtZ bK (i + j) sp.1 acc
        if i + j + 1 < nOut then listAddAtZ bK (i + j + 1) sp.2 acc1 else acc1
      else acc
    chunkMulZ_inner W K nOut bK b2K i a (j + 1) bs acc'

theorem chunkMulZ_inner_len (W K nOut bK b2K i a j₀ : ℕ) (bs acc : List ℕ) :
    (chunkMulZ_inner W K nOut bK b2K i a j₀ bs acc).length = acc.length := by
  induction bs generalizing j₀ acc with
  | nil => simp [chunkMulZ_inner]
  | cons b bs ih =>
    dsimp only [chunkMulZ_inner]
    rw [ih]
    split_ifs <;> simp [listAddAtZ_len]

def chunkMulZ_outer (W K nOut bK b2K : ℕ) : ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | _, [], _, acc => acc
  | i, a :: as, bs, acc =>
    chunkMulZ_outer W K nOut bK b2K (i + 1) as bs
      (chunkMulZ_inner W K nOut bK b2K i a 0 bs acc)

theorem chunkMulZ_outer_len (W K nOut bK b2K i₀ : ℕ) (as bs acc : List ℕ) :
    (chunkMulZ_outer W K nOut bK b2K i₀ as bs acc).length = acc.length := by
  induction as generalizing i₀ acc with
  | nil => simp [chunkMulZ_outer]
  | cons a as ih =>
    dsimp only [chunkMulZ_outer]
    rw [ih, chunkMulZ_inner_len]

def chunkMulZ (W K nOut : ℕ) (as bs : List ℕ) : List ℕ :=
  let bK := biasFast W K
  let b2K := biasFast W (2 * K)
  chunkMulZ_outer W K nOut bK b2K 0 as bs (List.replicate nOut bK)

theorem chunkMulZ_len (W K nOut : ℕ) (as bs : List ℕ) :
    (chunkMulZ W K nOut as bs).length = nOut := by
  unfold chunkMulZ
  rw [chunkMulZ_outer_len, List.length_replicate]

theorem fullConvZ_chunk {K nA nB : ℕ} (hK : 0 < K) {F G : ℕ → ℤ}
    (hF : ∀ x, nA * K ≤ x → F x = 0) (hG : ∀ y, nB * K ≤ y → G y = 0)
    (c m : ℕ) (hm : m < K) :
    fullConvZ F G (c * K + m) =
      ∑ i ∈ range nA, ∑ j ∈ range nB,
        ((if i + j = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
         (if i + j + 1 = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0)) := by
  have hreidx : fullConvZ F G (c * K + m) =
      ∑ x ∈ range (nA * K), ∑ y ∈ range (nB * K), if x + y = c * K + m then F x * G y else 0 := by
    unfold fullConvZ
    have hsplit : ∀ x ∈ range (c * K + m + 1),
        F x * G (c * K + m - x) = ∑ y ∈ range (nB * K), if x + y = c * K + m then F x * G y else 0 := by
      intro x hx
      have hxle : x ≤ c * K + m := Nat.lt_succ_iff.mp (mem_range.mp hx)
      by_cases hy : c * K + m - x < nB * K
      · rw [Finset.sum_eq_single (c * K + m - x)]
        · rw [if_pos (by omega)]
        · intro y _ hne; rw [if_neg (by omega)]
        · intro hnot; exact (hnot (mem_range.mpr hy)).elim
      · have hGz : G (c * K + m - x) = 0 := hG _ (by omega)
        rw [hGz, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro y hyy
        have hyK : y < nB * K := mem_range.mp hyy
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hsplit]
    by_cases hA : c * K + m + 1 ≤ nA * K
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hA
      let L := c * K + m + 1
      change (∑ x ∈ range L, _) = _
      conv_rhs => rw [show nA * K = L + d from hd, Finset.sum_range_add]
      have hz : (∑ x ∈ range d, ∑ y ∈ range (nB * K),
          if L + x + y = c * K + m then F (L + x) * G y else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        dsimp only [L]; rw [if_neg (by omega)]
      rw [hz, add_zero]
    · have hle : nA * K ≤ c * K + m + 1 := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      conv_lhs => rw [hd, Finset.sum_range_add]
      have hz : (∑ x ∈ range d, ∑ y ∈ range (nB * K),
          if nA * K + x + y = c * K + m then F (nA * K + x) * G y else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        split_ifs
        · rw [hF (nA * K + x) (by omega), zero_mul]
        · rfl
      rw [hz, add_zero]
  rw [hreidx]
  have sum_range_mul_Z : ∀ n K (f : ℕ → ℤ),
      ∑ x ∈ range (n * K), f x = ∑ i ∈ range n, ∑ r ∈ range K, f (i * K + r) := by
    intro n K f
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [sum_range_mul_Z nA K]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, sum_range_mul_Z nB K]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hconv_piece : ∀ z < 2 * K,
      convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) z =
        ∑ r ∈ range K, ∑ s ∈ range K, if r + s = z then F (i * K + r) * G (j * K + s) else 0 := by
    intro z _
    unfold convZ
    have hsplit_r : (∑ r ∈ range K, ∑ s ∈ range K, if r + s = z then F (i * K + r) * G (j * K + s) else 0) =
        ∑ r ∈ range K, if r < min K (z + 1) then
          (if z - r < K then F (i * K + r) * G (j * K + (z - r)) else 0) else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrK : r < K := mem_range.mp hr
      by_cases hrz : r < min K (z + 1)
      · rw [if_pos hrz]
        by_cases hzk : z - r < K
        · rw [if_pos hzk, Finset.sum_eq_single (z - r)]
          · rw [if_pos (by omega)]
          · intro s _ hne; rw [if_neg (by omega)]
          · intro hnot; exact (hnot (mem_range.mpr hzk)).elim
        · rw [if_neg hzk]
          apply Finset.sum_eq_zero; intro s hs
          have hsK : s < K := mem_range.mp hs
          rw [if_neg (by omega)]
      · rw [if_neg hrz]
        apply Finset.sum_eq_zero; intro s _
        rw [if_neg (by omega)]
    rw [hsplit_r]
    symm
    refine (Finset.sum_subset (Finset.range_mono (min_le_left K (z + 1))) ?_).symm.trans
      (Finset.sum_congr rfl fun r hr => if_pos (mem_range.mp hr))
    intro r _ hr
    exact if_neg (by simpa [mem_range] using hr)
  have h1 : (∑ r ∈ range K, ∑ s ∈ range K,
      if (i * K + r) + (j * K + s) = c * K + m then F (i * K + r) * G (j * K + s) else 0) =
      ((if i + j = c then ∑ r ∈ range K, ∑ s ∈ range K,
          if r + s = m then F (i * K + r) * G (j * K + s) else 0 else 0) +
       (if i + j + 1 = c then ∑ r ∈ range K, ∑ s ∈ range K,
          if r + s = K + m then F (i * K + r) * G (j * K + s) else 0 else 0)) := by
    by_cases h0 : i + j = c
    · have h1ne : ¬ (i + j + 1 = c) := by omega
      rw [if_pos h0, if_neg h1ne, add_zero]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have : (i * K + r) + (j * K + s) = c * K + m ↔ r + s = m := by
        rw [← h0]; ring_nf; omega
      simp [this]
    · by_cases h1c : i + j + 1 = c
      · rw [if_neg h0, if_pos h1c, zero_add]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        have : (i * K + r) + (j * K + s) = c * K + m ↔ r + s = K + m := by
          rw [← h1c]; ring_nf; omega
        simp [this]
      · rw [if_neg h0, if_neg h1c, add_zero]
        apply Finset.sum_eq_zero; intro r hr
        apply Finset.sum_eq_zero; intro s hs
        have hrK : r < K := mem_range.mp hr
        have hsK : s < K := mem_range.mp hs
        have hne : (i * K + r) + (j * K + s) ≠ c * K + m := by
          intro heq
          have heq' : (i + j) * K + (r + s) = c * K + m := by
            calc (i + j) * K + (r + s) = (i * K + r) + (j * K + s) := by ring
              _ = c * K + m := heq
          rcases Nat.lt_or_ge (r + s) K with hrs | hrs
          · have hdiv2 : (c * K + m) / K = c := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hm, Nat.zero_add]
            have hdiv3 : ((i + j) * K + (r + s)) / K = i + j := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hrs, Nat.zero_add]
            rw [heq'] at hdiv3; exact h0 (hdiv3.symm.trans hdiv2)
          · have hrs' : r + s - K < K := by omega
            have hdiv2 : (c * K + m) / K = c := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hm, Nat.zero_add]
            have hKmul : (i + j + 1) * K = (i + j) * K + K := by ring
            have heq2 : (i + j) * K + (r + s) = (i + j + 1) * K + (r + s - K) := by
              rw [hKmul]; omega
            have hdiv3 : ((i + j) * K + (r + s)) / K = i + j + 1 := by
              rw [heq2, Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hrs', Nat.zero_add]
            rw [heq'] at hdiv3; exact h1c (hdiv3.symm.trans hdiv2)
        rw [if_neg hne]
  change (∑ r ∈ range K, ∑ s ∈ range K,
      if (i * K + r) + (j * K + s) = c * K + m then F (i * K + r) * G (j * K + s) else 0) = _
  rw [h1, hconv_piece m (by omega), hconv_piece (K + m) (by omega)]

def partialPairOk (nOut i₀ j₀ i j : ℕ) : Prop :=
  (i < i₀ ∨ (i = i₀ ∧ j < j₀)) ∧ i + j < nOut

private instance (nOut i₀ j₀ i j : ℕ) : Decidable (partialPairOk nOut i₀ j₀ i j) := by
  unfold partialPairOk; infer_instance

private def partialMulZ (K nA nB nOut : ℕ) (F G : ℕ → ℤ) (i₀ j₀ c m : ℕ) : ℤ :=
  ∑ i ∈ range nA, ∑ j ∈ range nB,
    if partialPairOk nOut i₀ j₀ i j then
      ((if i + j = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
       (if i + j + 1 = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0))
    else 0

def partialMulN (K nA nB nOut : ℕ) (SA SB : ℕ → ℕ) (i₀ j₀ c m : ℕ) : ℕ :=
  ∑ i ∈ range nA, ∑ j ∈ range nB,
    if partialPairOk nOut i₀ j₀ i j then
      ((if i + j = c then convN K (fun r => SA (i * K + r)) (fun s => SB (j * K + s)) m else 0) +
       (if i + j + 1 = c then convN K (fun r => SA (i * K + r)) (fun s => SB (j * K + s)) (K + m) else 0))
    else 0

theorem convZ_abs_le_convN (K : ℕ) {a b : ℕ → ℤ} {sa sb : ℕ → ℕ}
    (ha : ∀ r < K, |a r| ≤ (sa r : ℤ)) (hb : ∀ s < K, |b s| ≤ (sb s : ℤ)) (z : ℕ) :
    |convZ K a b z| ≤ (convN K sa sb z : ℤ) := by
  unfold convZ convN
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  have hrK : r < K := (mem_range.mp hr).trans_le (min_le_left _ _)
  split_ifs with h
  · rw [abs_mul]
    exact mul_le_mul (ha r hrK) (hb (z - r) h) (abs_nonneg _) (Int.natCast_nonneg _)
  · simp

theorem convN_piece_le_full {SA SB : ℕ → ℕ} (K i j z : ℕ) :
    convN K (fun r => SA (i * K + r)) (fun s => SB (j * K + s)) z ≤
      fullConvN SA SB ((i + j) * K + z) := by
  unfold convN fullConvN
  have h1 : (∑ r ∈ range (min K (z + 1)),
        if z - r < K then SA (i * K + r) * SB (j * K + (z - r)) else 0) ≤
      ∑ r ∈ range (min K (z + 1)), SA (i * K + r) * SB ((i + j) * K + z - (i * K + r)) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_le : r ≤ z := Nat.lt_succ_iff.mp ((mem_range.mp hr).trans_le (min_le_right _ _))
    split_ifs
    · rw [show (i + j) * K + z - (i * K + r) = j * K + (z - r) by
        rw [Nat.add_mul]; omega]
    · exact Nat.zero_le _
  have himg : (∑ r ∈ range (min K (z + 1)), SA (i * K + r) * SB ((i + j) * K + z - (i * K + r))) =
      ∑ x ∈ (range (min K (z + 1))).image (fun r => i * K + r),
        SA x * SB ((i + j) * K + z - x) := by
    rw [Finset.sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h)]
  have hsub : (range (min K (z + 1))).image (fun r => i * K + r) ⊆
      range ((i + j) * K + z + 1) := by
    intro x hx
    rcases mem_image.mp hx with ⟨r, hr, rfl⟩
    have hr_le : r ≤ z := Nat.lt_succ_iff.mp ((mem_range.mp hr).trans_le (min_le_right _ _))
    rw [mem_range, Nat.add_mul]
    omega
  exact (h1.trans_eq himg).trans (Finset.sum_le_sum_of_subset hsub)

private theorem partialMulZ_abs_le (K nA nB nOut : ℕ) {F G : ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, |F x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < nB * K, |G y| ≤ (SB y : ℤ))
    (i₀ j₀ c m : ℕ) (hm : m < K) :
    |partialMulZ K nA nB nOut F G i₀ j₀ c m| ≤ (partialMulN K nA nB nOut SA SB i₀ j₀ c m : ℤ) := by
  unfold partialMulZ partialMulN
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hiA : i < nA := mem_range.mp hi
  have hjB : j < nB := mem_range.mp hj
  have hFi : ∀ r < K, |F (i * K + r)| ≤ (SA (i * K + r) : ℤ) := fun r hr =>
    hFSA _ (by nlinarith)
  have hGj : ∀ s < K, |G (j * K + s)| ≤ (SB (j * K + s) : ℤ) := fun s hs =>
    hGSB _ (by nlinarith)
  by_cases hp : partialPairOk nOut i₀ j₀ i j
  · simp only [hp, ↓reduceIte, Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h1 : i + j = c
      · simp only [h1, ↓reduceIte]; exact convZ_abs_le_convN K hFi hGj m
      · simp [h1]
    · by_cases h2 : i + j + 1 = c
      · simp only [h2, ↓reduceIte]; exact convZ_abs_le_convN K hFi hGj (K + m)
      · simp [h2]
  · simp [hp]

theorem partialMulN_le_full {K nA nB nOut : ℕ} (hK : 0 < K) {SA SB : ℕ → ℕ}
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, nB * K ≤ y → SB y = 0)
    (i₀ j₀ c m : ℕ) (hm : m < K) :
    partialMulN K nA nB nOut SA SB i₀ j₀ c m ≤ fullConvN SA SB (c * K + m) := by
  have hle : partialMulN K nA nB nOut SA SB i₀ j₀ c m ≤
      ∑ i ∈ range nA, ∑ j ∈ range nB,
        ((if i + j = c then convN K (fun r => SA (i * K + r)) (fun s => SB (j * K + s)) m else 0) +
         (if i + j + 1 = c then convN K (fun r => SA (i * K + r)) (fun s => SB (j * K + s)) (K + m) else 0)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> simp
  exact hle.trans_eq (fullConvN_chunk hK hSA0 hSB0 c m hm).symm

private theorem partialMulZ_step_add (K nA nB nOut : ℕ) (F G : ℕ → ℤ)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < nA) (hj₀ : j₀ < nB) (hij : i₀ + j₀ < nOut) (c m : ℕ) :
    partialMulZ K nA nB nOut F G i₀ (j₀ + 1) c m =
      partialMulZ K nA nB nOut F G i₀ j₀ c m +
        ((if i₀ + j₀ = c then convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) m else 0) +
         (if i₀ + j₀ + 1 = c then convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) (K + m) else 0)) := by
  unfold partialMulZ
  have hi_split : ∀ i ∈ range nA,
      (∑ j ∈ range nB, if partialPairOk nOut i₀ (j₀ + 1) i j then
          ((if i + j = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
           (if i + j + 1 = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0))
        else 0) =
      (∑ j ∈ range nB, if partialPairOk nOut i₀ j₀ i j then
          ((if i + j = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
           (if i + j + 1 = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0))
        else 0) +
      if i = i₀ then
        ((if i₀ + j₀ = c then convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) m else 0) +
         (if i₀ + j₀ + 1 = c then convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) (K + m) else 0))
      else 0 := by
    intro i _
    by_cases hii : i = i₀
    · subst hii
      rw [if_pos rfl]
      have hterm : ∀ j ∈ range nB,
          (if partialPairOk nOut i j₀ i j then
              ((if i + j = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
               (if i + j + 1 = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0))
            else 0) +
          (if j = j₀ then
              ((if i + j₀ = c then convZ K (fun r => F (i * K + r)) (fun s => G (j₀ * K + s)) m else 0) +
               (if i + j₀ + 1 = c then convZ K (fun r => F (i * K + r)) (fun s => G (j₀ * K + s)) (K + m) else 0))
            else 0) =
          if partialPairOk nOut i (j₀ + 1) i j then
            ((if i + j = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
             (if i + j + 1 = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0))
          else 0 := by
        intro j _
        by_cases hjj : j = j₀
        · subst hjj
          have hp0 : ¬ partialPairOk nOut i j i j := by simp [partialPairOk]
          have hp1 : partialPairOk nOut i (j + 1) i j := ⟨Or.inr ⟨rfl, Nat.lt_succ_self j⟩, hij⟩
          simp [hp0, hp1]
        · have heqv : partialPairOk nOut i (j₀ + 1) i j ↔ partialPairOk nOut i j₀ i j := by
            simp only [partialPairOk, true_and]; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> omega
          simp [hjj, heqv]
      have hterm' : ∀ j ∈ range nB,
          (if partialPairOk nOut i (j₀ + 1) i j then
              ((if i + j = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
               (if i + j + 1 = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0))
            else 0) =
          (if partialPairOk nOut i j₀ i j then
              ((if i + j = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
               (if i + j + 1 = c then convZ K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0))
            else 0) +
          if j = j₀ then
            ((if i + j₀ = c then convZ K (fun r => F (i * K + r)) (fun s => G (j₀ * K + s)) m else 0) +
             (if i + j₀ + 1 = c then convZ K (fun r => F (i * K + r)) (fun s => G (j₀ * K + s)) (K + m) else 0))
          else 0 := fun j hj => (hterm j hj).symm
      rw [Finset.sum_congr rfl hterm', Finset.sum_add_distrib,
        Finset.sum_eq_single j₀ (fun j _ hne => if_neg hne) (fun h => (h (mem_range.mpr hj₀)).elim), if_pos rfl]
    · rw [if_neg hii, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heqv : partialPairOk nOut i₀ (j₀ + 1) i j ↔ partialPairOk nOut i₀ j₀ i j := by
        simp only [partialPairOk, hii, false_and, or_false]
      simp [heqv]
  rw [Finset.sum_congr rfl hi_split, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i₀ (fun i _ hne => if_neg hne) (fun h => (h (mem_range.mpr hi₀)).elim), if_pos rfl]

private theorem partialMulZ_step_skip (K nA nB nOut : ℕ) (F G : ℕ → ℤ)
    {i₀ j₀ : ℕ} (hij : ¬ i₀ + j₀ < nOut) (c m : ℕ) :
    partialMulZ K nA nB nOut F G i₀ (j₀ + 1) c m = partialMulZ K nA nB nOut F G i₀ j₀ c m := by
  unfold partialMulZ
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have heqv : partialPairOk nOut i₀ (j₀ + 1) i j ↔ partialPairOk nOut i₀ j₀ i j := by
    unfold partialPairOk
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases h1 with hlt | ⟨rfl, hjlt⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨rfl, ?_⟩
        by_contra hge
        have : j = j₀ := by omega
        subst this; exact hij h2
    · rintro ⟨h1, h2⟩
      exact ⟨by rcases h1 with hlt | ⟨rfl, hjlt⟩; exact Or.inl hlt; exact Or.inr ⟨rfl, by omega⟩, h2⟩
  simp [heqv]

/-! ### `lo`-Only Chunk Extraction Helpers (Zero Extra Hypotheses) -/

private theorem getD_take {xs : List ℕ} {n i : ℕ} (hi : i < n) :
    (xs.take n).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]

private theorem getD_drop {xs : List ℕ} {n i : ℕ} :
    (xs.drop n).getD i 0 = xs.getD (n + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem listAddZ_len {b : ℕ} {xs ys : List ℕ} :
    (listAddZ b xs ys).length = min xs.length ys.length := by
  simp [listAddZ]

private theorem listSubZ_len {b : ℕ} {xs ys : List ℕ} :
    (listSubZ b xs ys).length = min xs.length ys.length := by
  simp [listSubZ]

private theorem getD_append_lt {xs ys : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_ge {xs ys : List ℕ} {i : ℕ} (hi : xs.length ≤ i) :
    (xs ++ ys).getD i 0 = ys.getD (i - xs.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_zipWith {f : ℕ → ℕ → ℕ} {xs ys : List ℕ} {i : ℕ}
    (hx : i < xs.length) (hy : i < ys.length) :
    (List.zipWith f xs ys).getD i 0 = f (xs.getD i 0) (ys.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, hx, hy]

private theorem sum_ite_conv_add_left (R K : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (a b c : ℕ → ℕ → ℤ) (m : ℕ) :
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (fun i => a u i + b u i) (c v) m else 0) =
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (c v) m else 0) +
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (b u) (c v) m else 0) := by
  simp only [convZ_add_left, ite_add_zero, Finset.sum_add_distrib]

private theorem sum_ite_conv_add_right (R K : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (a b c : ℕ → ℕ → ℤ) (m : ℕ) :
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (fun j => b v j + c v j) m else 0) =
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (b v) m else 0) +
    (∑ u ∈ range R, ∑ v ∈ range R, if P u v then convZ K (a u) (c v) m else 0) := by
  simp only [convZ_add_right, ite_add_zero, Finset.sum_add_distrib]

private def EncEval (W K z : ℕ) (V : ℤ) : Prop :=
  (z : ℤ) = (bias W K : ℤ) + V

private def sumPow (W K : ℕ) : ℕ :=
  ∑ i ∈ range K, (2 ^ W) ^ i

private theorem bias_eq_sumPow {W K : ℕ} (hW : 1 ≤ W) :
    bias W K = 2 ^ (W - 1) * sumPow W K := by
  rw [bias_eq W K hW, packed, word, sumPow, Finset.mul_sum]

private theorem sumPow_mul {W K : ℕ} :
    ((2 ^ W : ℤ) - 1) * (sumPow W K : ℤ) = (2 ^ W : ℤ) ^ K - 1 := by
  unfold sumPow
  push_cast
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem sumPow_two_mul (W K : ℕ) :
    sumPow W (2 * K) = sumPow W K + (2 ^ W) ^ K * sumPow W K := by
  unfold sumPow
  rw [show 2 * K = K + K by omega, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, Nat.mul_comm]

private theorem bias_two_mul {W K : ℕ} (hW : 1 ≤ W) :
    bias W (2 * K) = bias W K + (2 ^ W) ^ K * bias W K := by
  rw [bias_eq_sumPow hW, bias_eq_sumPow hW, sumPow_two_mul]
  ring

private theorem evalZ_two_mul (W K : ℕ) (h : ℕ → ℤ) :
    evalZ W (2 * K) h = evalZ W K h + (2 ^ W : ℤ) ^ K * evalZ W K (fun j => h (K + j)) := by
  unfold evalZ
  rw [show 2 * K = K + K by omega, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

private theorem evalZ_abs_bound {W K : ℕ} (hW : 2 ≤ W) {f : ℕ → ℤ} {s : ℕ → ℕ}
    (hfs : ∀ i < K, |f i| ≤ (s i : ℤ)) (hs : ∀ i < K, (s i : ℤ) < 2 ^ (W - 1)) :
    |evalZ W K f| ≤ ((2 ^ (W - 1) : ℤ) - 1) * (sumPow W K : ℤ) := by
  have hpow_nn : ∀ i : ℕ, (0 : ℤ) ≤ ((2 : ℤ) ^ W) ^ i := fun i => pow_nonneg (by positivity) _
  unfold evalZ sumPow
  push_cast
  rw [Finset.mul_sum]
  calc |∑ i ∈ range K, f i * ((2 : ℤ) ^ W) ^ i|
      ≤ ∑ i ∈ range K, |f i * ((2 : ℤ) ^ W) ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ range K, |f i| * ((2 : ℤ) ^ W) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hpow_nn i)]
    _ ≤ ∑ i ∈ range K, ((2 ^ (W - 1) : ℤ) - 1) * ((2 : ℤ) ^ W) ^ i := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hpow_nn i)
        have hiK := mem_range.mp hi
        have h1 := hfs i hiK
        have h2 := hs i hiK
        omega

private theorem sum_evalZ_abs_bound {W K d : ℕ} (hW : 2 ≤ W) {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ i < K, ∑ u ∈ range (2 ^ d), |F u i| ≤ (SA i : ℤ))
    (hSA : ∀ i < K, (SA i : ℤ) < 2 ^ (W - 1)) :
    ∑ u ∈ range (2 ^ d), |evalZ W K (F u)| ≤ ((2 ^ (W - 1) : ℤ) - 1) * (sumPow W K : ℤ) := by
  have hpow_nn : ∀ i : ℕ, (0 : ℤ) ≤ ((2 : ℤ) ^ W) ^ i := fun i => pow_nonneg (by positivity) _
  have h1 : ∀ u ∈ range (2 ^ d), |evalZ W K (F u)| ≤ ∑ i ∈ range K, |F u i| * ((2 : ℤ) ^ W) ^ i := fun u _ => by
    unfold evalZ
    calc |∑ i ∈ range K, F u i * ((2 : ℤ) ^ W) ^ i|
        ≤ ∑ i ∈ range K, |F u i * ((2 : ℤ) ^ W) ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ range K, |F u i| * ((2 : ℤ) ^ W) ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hpow_nn i)]
  calc ∑ u ∈ range (2 ^ d), |evalZ W K (F u)|
      ≤ ∑ u ∈ range (2 ^ d), ∑ i ∈ range K, |F u i| * ((2 : ℤ) ^ W) ^ i :=
        Finset.sum_le_sum h1
    _ = ∑ i ∈ range K, (∑ u ∈ range (2 ^ d), |F u i|) * ((2 : ℤ) ^ W) ^ i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    _ ≤ ∑ i ∈ range K, ((2 ^ (W - 1) : ℤ) - 1) * ((2 : ℤ) ^ W) ^ i := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hpow_nn i)
        have hiK := mem_range.mp hi
        have h2 := hFSA i hiK
        have h3 := hSA i hiK
        omega
    _ = ((2 ^ (W - 1) : ℤ) - 1) * (sumPow W K : ℤ) := by
        unfold sumPow; push_cast; rw [Finset.mul_sum]

private theorem bound_le_bias {W K : ℕ} (hW : 2 ≤ W) {E : ℤ}
    (hE : E ≤ ((2 ^ (W - 1) : ℤ) - 1) * (sumPow W K : ℤ)) :
    E ≤ (bias W K : ℤ) := by
  rw [bias_eq_sumPow (by omega)]
  push_cast
  have hs0 : (0 : ℤ) ≤ (sumPow W K : ℤ) := Int.natCast_nonneg _
  nlinarith

private theorem two_mul_prod_le_bias {W K : ℕ} (hW : 2 ≤ W) {Ex Ey : ℤ}
    (hEx0 : 0 ≤ Ex) (hEy0 : 0 ≤ Ey)
    (hEx : Ex ≤ ((2 ^ (W - 1) : ℤ) - 1) * (sumPow W K : ℤ))
    (hEy : Ey ≤ ((2 ^ (W - 1) : ℤ) - 1) * (sumPow W K : ℤ)) :
    2 * (Ex * Ey) ≤ (bias W (2 * K) : ℤ) := by
  let B : ℤ := (2 : ℤ) ^ W
  let H : ℤ := (2 : ℤ) ^ (W - 1)
  have hBH : B = 2 * H := by
    dsimp [B, H]
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
  have hH_pos : 2 ≤ H := by
    dsimp [H]
    exact_mod_cast (by
      calc 2 ^ 1 ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ (W - 1) := rfl)
  have hB_gt : 1 < B := by linarith
  have hs0 : (0 : ℤ) ≤ (sumPow W K : ℤ) := Int.natCast_nonneg _
  have h2Ex : 2 * Ex ≤ B ^ K - 1 := by
    have h1 : 2 * Ex ≤ (B - 1) * (sumPow W K : ℤ) := by nlinarith [hBH]
    exact h1.trans_eq (sumPow_mul (W := W) (K := K))
  have h2Ey : 2 * Ey ≤ B ^ K - 1 := by
    have h1 : 2 * Ey ≤ (B - 1) * (sumPow W K : ℤ) := by nlinarith [hBH]
    exact h1.trans_eq (sumPow_mul (W := W) (K := K))
  have hX1 : 1 ≤ B ^ K := one_le_pow₀ (by linarith)
  have hprod : (2 * Ex) * (2 * Ey) ≤ (B ^ K - 1) * (B ^ K - 1) :=
    mul_le_mul h2Ex h2Ey (by linarith) (by linarith)
  have halg : (B - 1) * ((B ^ K - 1) * (B ^ K - 1)) ≤ B * (B ^ (2 * K) - 1) := by
    have hpow2 : B ^ (2 * K) = (B ^ K) * (B ^ K) := by rw [two_mul, pow_add]
    rw [hpow2]
    nlinarith [mul_nonneg (show 0 ≤ B ^ K - 1 by linarith) (show 0 ≤ (B ^ K - 1) + 2 * B by linarith)]
  have hbias2 : (B - 1) * (bias W (2 * K) : ℤ) = H * (B ^ (2 * K) - 1) := by
    rw [bias_eq_sumPow (by omega)]
    push_cast
    calc (B - 1) * (H * (sumPow W (2 * K) : ℤ))
        = H * ((B - 1) * (sumPow W (2 * K) : ℤ)) := by ring
      _ = H * (B ^ (2 * K) - 1) := by rw [sumPow_mul (W := W) (K := 2 * K)]
  have hscaled : 2 * (B - 1) * (2 * (Ex * Ey)) ≤ 2 * (B - 1) * (bias W (2 * K) : ℤ) := by
    calc 2 * (B - 1) * (2 * (Ex * Ey))
        = (B - 1) * ((2 * Ex) * (2 * Ey)) := by ring
      _ ≤ (B - 1) * ((B ^ K - 1) * (B ^ K - 1)) := mul_le_mul_of_nonneg_left hprod (by linarith)
      _ ≤ B * (B ^ (2 * K) - 1) := halg
      _ = 2 * (H * (B ^ (2 * K) - 1)) := by rw [hBH]; ring
      _ = 2 * (B - 1) * (bias W (2 * K) : ℤ) := by rw [← hbias2]; ring
  nlinarith

private theorem addZ_eval {W M x y : ℕ} {Vx Vy : ℤ}
    (hx : EncEval W M x Vx) (hy : EncEval W M y Vy) (hlo : -(bias W M : ℤ) ≤ Vx + Vy) :
    EncEval W M (addZ (bias W M) x y) (Vx + Vy) := by
  unfold EncEval at hx hy ⊢
  unfold addZ
  have hle : bias W M ≤ x + y := by omega
  zify [hle]
  linarith

private theorem subZ_eval {W M x y : ℕ} {Vx Vy : ℤ}
    (hx : EncEval W M x Vx) (hy : EncEval W M y Vy) (hlo : -(bias W M : ℤ) ≤ Vx - Vy) :
    EncEval W M (subZ (bias W M) x y) (Vx - Vy) := by
  unfold EncEval at hx hy ⊢
  unfold subZ
  have hle : y ≤ x + bias W M := by omega
  zify [hle]
  linarith

private theorem mulZ_eval {W K x y : ℕ} {Vx Vy : ℤ}
    (hx : EncEval W K x Vx) (hy : EncEval W K y Vy) (hlo : -(bias W (2 * K) : ℤ) ≤ Vx * Vy) :
    EncEval W (2 * K) (mulZ (bias W K) (bias W (2 * K)) x y) (Vx * Vy) := by
  unfold EncEval at hx hy ⊢
  unfold mulZ
  dsimp only
  by_cases h1 : x < bias W K <;> by_cases h2 : y < bias W K
  · have hb1 : Nat.blt x (bias W K) = true := Nat.blt_eq.mpr h1
    have hb2 : Nat.blt y (bias W K) = true := Nat.blt_eq.mpr h2
    simp only [hb1, hb2, ↓reduceIte, beq_self_eq_true]
    have hZ : (((bias W K - x) * (bias W K - y) : ℕ) : ℤ) = Vx * Vy := by
      rw [Nat.cast_mul, Int.ofNat_sub h1.le, Int.ofNat_sub h2.le]; nlinarith
    rw [Nat.cast_add, hZ]
  · have hb1 : Nat.blt x (bias W K) = true := Nat.blt_eq.mpr h1
    have hb2 : Nat.blt y (bias W K) = false := by
      cases hc : Nat.blt y (bias W K); rfl; exfalso; exact h2 (Nat.blt_eq.mp hc)
    simp only [hb1, hb2, Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
    have hZ : (((bias W K - x) * (y - bias W K) : ℕ) : ℤ) = -(Vx * Vy) := by
      rw [Nat.cast_mul, Int.ofNat_sub h1.le, Int.ofNat_sub (Nat.le_of_not_lt h2)]; nlinarith
    have hle : (bias W K - x) * (y - bias W K) ≤ bias W (2 * K) := by
      rw [← Int.ofNat_le, hZ]; linarith
    rw [Int.ofNat_sub hle, hZ]; ring
  · have hb1 : Nat.blt x (bias W K) = false := by
      cases hc : Nat.blt x (bias W K); rfl; exfalso; exact h1 (Nat.blt_eq.mp hc)
    have hb2 : Nat.blt y (bias W K) = true := Nat.blt_eq.mpr h2
    simp only [hb1, hb2]
    change EncEval W (2 * K) (bias W (2 * K) - (x - bias W K) * (bias W K - y)) (Vx * Vy)
    have hZ : (((x - bias W K) * (bias W K - y) : ℕ) : ℤ) = -(Vx * Vy) := by
      rw [Nat.cast_mul, Int.ofNat_sub (Nat.le_of_not_lt h1), Int.ofNat_sub h2.le]; nlinarith
    have hle : (x - bias W K) * (bias W K - y) ≤ bias W (2 * K) := by
      rw [← Int.ofNat_le, hZ]; linarith
    unfold EncEval; rw [Int.ofNat_sub hle, hZ]; ring
  · have hb1 : Nat.blt x (bias W K) = false := by
      cases hc : Nat.blt x (bias W K); rfl; exfalso; exact h1 (Nat.blt_eq.mp hc)
    have hb2 : Nat.blt y (bias W K) = false := by
      cases hc : Nat.blt y (bias W K); rfl; exfalso; exact h2 (Nat.blt_eq.mp hc)
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    have hZ : (((x - bias W K) * (y - bias W K) : ℕ) : ℤ) = Vx * Vy := by
      rw [Nat.cast_mul, Int.ofNat_sub (Nat.le_of_not_lt h1), Int.ofNat_sub (Nat.le_of_not_lt h2)]; nlinarith
    rw [Nat.cast_add, hZ]

private theorem splitChunkZ_lo_of_eval {W K z : ℕ} (hW : 2 ≤ W) {h : ℕ → ℤ}
    (hlo : InBounds W K h) (hz : EncEval W (2 * K) z (evalZ W (2 * K) h)) :
    (splitChunkZ W K z).1 = encZ W K h := by
  have hQ_eq : (z : ℤ) = (encZ W K h : ℤ) + (2 ^ (W * K) : ℤ) * ((bias W K : ℤ) + evalZ W K (fun j => h (K + j))) := by
    rw [hz, bias_two_mul (by omega), evalZ_two_mul W K h, encZ_cast (by omega) hlo]
    push_cast
    rw [pow_mul]
    ring
  have hlow_lt : encZ W K h < 2 ^ (W * K) := encZ_lt hW hlo
  have hQ_nn : 0 ≤ (bias W K : ℤ) + evalZ W K (fun j => h (K + j)) := by
    by_contra hlt
    push_neg at hlt
    have hle : (bias W K : ℤ) + evalZ W K (fun j => h (K + j)) ≤ -1 := by omega
    have hpow : (0 : ℤ) ≤ 2 ^ (W * K) := by positivity
    have hneg : (2 ^ (W * K) : ℤ) * ((bias W K : ℤ) + evalZ W K (fun j => h (K + j))) ≤ -(2 ^ (W * K) : ℤ) := by nlinarith
    have hz0 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg z
    have hltZ : (encZ W K h : ℤ) < 2 ^ (W * K) := by exact_mod_cast hlow_lt
    linarith
  set q : ℕ := ((bias W K : ℤ) + evalZ W K (fun j => h (K + j))).toNat
  have hq_nat : z = encZ W K h + q * 2 ^ (W * K) := by
    zify
    rw [Int.toNat_of_nonneg hQ_nn]
    linarith [hQ_eq]
  have hhi : z >>> (W * K) = q := by
    rw [Nat.shiftRight_eq_div_pow, hq_nat, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
  unfold splitChunkZ
  dsimp only
  rw [hhi, Nat.shiftLeft_eq]
  rw [hq_nat, Nat.add_sub_cancel]

theorem mulZ_lo_eq {W K : ℕ} (hW : 2 ≤ W) {f g : ℕ → ℤ}
    (hf_abs : ∀ r < K, |f r| < (2 ^ (W - 1) : ℤ))
    (hg_abs : ∀ s < K, |g s| < (2 ^ (W - 1) : ℤ))
    (hlo : InBounds W K (convZ K f g)) :
    (splitChunkZ W K (mulZ (bias W K) (bias W (2 * K)) (encZ W K f) (encZ W K g))).1 =
      encZ W K (convZ K f g) := by
  have hf : InBounds W K f := fun r hr => abs_lt.mp (hf_abs r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hg : InBounds W K g := fun s hs => abs_lt.mp (hg_abs s hs) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hEf : EncEval W K (encZ W K f) (evalZ W K f) := by
    unfold EncEval; rw [encZ_cast (by omega) hf]; ring
  have hEg : EncEval W K (encZ W K g) (evalZ W K g) := by
    unfold EncEval; rw [encZ_cast (by omega) hg]; ring
  have hS1 : (2 : ℤ) ^ (W - 1) ≤ (2 ^ (W - 1) : ℕ) := by norm_num
  have hf_le : ∀ r < K, |f r| ≤ (((2 ^ (W - 1) - 1 : ℕ) : ℕ) : ℤ) := fun r hr => by
    have := hf_abs r hr
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    push_cast; omega
  have hg_le : ∀ s < K, |g s| ≤ (((2 ^ (W - 1) - 1 : ℕ) : ℕ) : ℤ) := fun s hs => by
    have := hg_abs s hs
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    push_cast; omega
  have hs_lt : ((2 ^ (W - 1) - 1 : ℕ) : ℤ) < 2 ^ (W - 1) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]; push_cast; omega
  have hEx := evalZ_abs_bound hW hf_le (fun _ _ => hs_lt)
  have hEy := evalZ_abs_bound hW hg_le (fun _ _ => hs_lt)
  have hprod := two_mul_prod_le_bias hW (abs_nonneg _) (abs_nonneg _) hEx hEy
  have hmul_lo : -(bias W (2 * K) : ℤ) ≤ evalZ W K f * evalZ W K g := by
    have h1 : |evalZ W K f * evalZ W K g| ≤ (bias W (2 * K) : ℤ) := by
      rw [abs_mul]
      linarith [mul_nonneg (abs_nonneg (evalZ W K f)) (abs_nonneg (evalZ W K g))]
    exact (abs_le.mp h1).1
  have hEv := mulZ_eval hEf hEg hmul_lo
  rw [evalZ_mul W K f g] at hEv
  exact splitChunkZ_lo_of_eval hW hlo hEv

private theorem abs_evalZ_specOpen_le {W K d : ℕ} (F G : ℕ → ℕ → ℤ) (s : ℕ) :
    |evalZ W (2 * K) (specOpen d K F G s)| ≤
      (∑ u ∈ range (2 ^ d), |evalZ W K (F u)|) * (∑ v ∈ range (2 ^ d), |evalZ W K (G v)|) := by
  have hev : evalZ W (2 * K) (specOpen d K F G s) =
      ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
        if u + v = s then evalZ W K (F u) * evalZ W K (G v) else 0 := by
    have h1 : specOpen d K F G s = fun m => ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
        if u + v = s then convZ K (F u) (G v) m else 0 := rfl
    rw [h1, ← evalZ_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← evalZ_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u + v = s
    · simp [huv, evalZ_mul]
    · simp [huv, evalZ]
  rw [hev]
  calc |∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
          if u + v = s then evalZ W K (F u) * evalZ W K (G v) else 0|
      ≤ ∑ u ∈ range (2 ^ d), |∑ v ∈ range (2 ^ d),
          if u + v = s then evalZ W K (F u) * evalZ W K (G v) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
          |if u + v = s then evalZ W K (F u) * evalZ W K (G v) else 0| :=
        Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d), |evalZ W K (F u)| * |evalZ W K (G v)| := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        split_ifs
        · rw [abs_mul]
        · rw [abs_zero]; positivity
    _ = (∑ u ∈ range (2 ^ d), |evalZ W K (F u)|) * (∑ v ∈ range (2 ^ d), |evalZ W K (G v)|) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private theorem convOpen_eval {W K : ℕ} (hW : 2 ≤ W) :
    ∀ (d : ℕ) (xs ys : List ℕ) (F G : ℕ → ℕ → ℤ) (SA SB : ℕ → ℕ),
      EncList W K (2 ^ d) xs F →
      EncList W K (2 ^ d) ys G →
      L1Bounded K (2 ^ d) F (fun r => (SA r : ℤ)) →
      L1Bounded K (2 ^ d) G (fun s => (SB s : ℤ)) →
      (∀ r < K, (SA r : ℤ) < 2 ^ (W - 1)) →
      (∀ s < K, (SB s : ℤ) < 2 ^ (W - 1)) →
      (convOpen (bias W K) (bias W (2 * K)) d xs ys).length = 2 * 2 ^ d ∧
      ∀ t < 2 * 2 ^ d, EncEval W (2 * K)
        ((convOpen (bias W K) (bias W (2 * K)) d xs ys).getD t 0)
        (evalZ W (2 * K) (specOpen d K F G t)) := by
  intro d
  induction d with
  | zero =>
    intro xs ys F G SA SB hxs hys hFSA hGSB hSA hSB
    refine ⟨by simp [convOpen], fun t ht => ?_⟩
    have hEx := sum_evalZ_abs_bound hW hFSA hSA
    have hEy := sum_evalZ_abs_bound hW hGSB hSB
    have h2mul := two_mul_prod_le_bias hW
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) hEx hEy
    have ht_cases : t = 0 ∨ t = 1 := by simp only [pow_zero, Nat.mul_one] at ht; omega
    rcases ht_cases with rfl | rfl
    · simp only [convOpen, List.getD_cons_zero]
      have hx0 : EncEval W K (xs.getD 0 0) (evalZ W K (F 0)) := by
        unfold EncEval
        rw [(hxs.2 0 (by decide)).2, encZ_cast (by omega) (hxs.2 0 (by decide)).1]
        ring
      have hy0 : EncEval W K (ys.getD 0 0) (evalZ W K (G 0)) := by
        unfold EncEval
        rw [(hys.2 0 (by decide)).2, encZ_cast (by omega) (hys.2 0 (by decide)).1]
        ring
      have hlo : -(bias W (2 * K) : ℤ) ≤ evalZ W K (F 0) * evalZ W K (G 0) := by
        have h1 : |evalZ W K (F 0) * evalZ W K (G 0)| ≤ (bias W (2 * K) : ℤ) := by
          rw [abs_mul]
          have hfx : |evalZ W K (F 0)| = ∑ u ∈ range (2 ^ 0), |evalZ W K (F u)| := by simp
          have hgy : |evalZ W K (G 0)| = ∑ v ∈ range (2 ^ 0), |evalZ W K (G v)| := by simp
          rw [hfx, hgy]
          linarith [mul_nonneg (abs_nonneg (evalZ W K (F 0))) (abs_nonneg (evalZ W K (G 0)))]
        exact (abs_le.mp h1).1
      have hmv := mulZ_eval hx0 hy0 hlo
      have hsp : evalZ W (2 * K) (specOpen 0 K F G 0) = evalZ W K (F 0) * evalZ W K (G 0) := by
        rw [evalZ_mul W K (F 0) (G 0)]
        refine congrArg (evalZ W (2 * K)) (funext fun m => ?_)
        simp [specOpen]
      rwa [hsp]
    · simp only [convOpen, List.getD_cons_succ, List.getD_cons_zero]
      have hsp0 : specOpen 0 K F G 1 = fun _ => 0 := funext fun m => by simp [specOpen]
      unfold EncEval
      rw [hsp0]
      simp [evalZ]
  | succ d ih =>
    intro xs ys F G SA SB hxs hys hFSA hGSB hSA hSB
    let n := 2 ^ d
    have hn_sh : 1 <<< d = n := by simp [n, Nat.one_shiftLeft]
    have h2n_succ : 2 ^ (d + 1) = 2 * n := by rw [pow_succ']
    let F1 : ℕ → ℕ → ℤ := fun u m => F (n + u) m
    let G1 : ℕ → ℕ → ℤ := fun v m => G (n + v) m
    let F2 : ℕ → ℕ → ℤ := fun u m => F u m + F1 u m
    let G2 : ℕ → ℕ → ℤ := fun v m => G v m + G1 v m
    have hx0 : EncList W K n (xs.take n) F := EncList_take (h2n_succ ▸ hxs)
    have hy0 : EncList W K n (ys.take n) G := EncList_take (h2n_succ ▸ hys)
    have hx1 : EncList W K n (xs.drop n) F1 := EncList_drop (h2n_succ ▸ hxs)
    have hy1 : EncList W K n (ys.drop n) G1 := EncList_drop (h2n_succ ▸ hys)
    have hF0 : L1Bounded K n F (fun r => (SA r : ℤ)) := L1_take (h2n_succ ▸ hFSA)
    have hG0 : L1Bounded K n G (fun s => (SB s : ℤ)) := L1_take (h2n_succ ▸ hGSB)
    have hF1 : L1Bounded K n F1 (fun r => (SA r : ℤ)) := L1_drop (h2n_succ ▸ hFSA)
    have hG1 : L1Bounded K n G1 (fun s => (SB s : ℤ)) := L1_drop (h2n_succ ▸ hGSB)
    have hF2 : L1Bounded K n F2 (fun r => (SA r : ℤ)) := L1_fold_add (h2n_succ ▸ hFSA)
    have hG2 : L1Bounded K n G2 (fun s => (SB s : ℤ)) := L1_fold_add (h2n_succ ▸ hGSB)
    have hx2 := EncList_add hW hx0 hx1 (InBounds_of_L1 hF2 hSA)
    have hy2 := EncList_add hW hy0 hy1 (InBounds_of_L1 hG2 hSB)
    have ih0 := ih (xs.take n) (ys.take n) F G SA SB hx0 hy0 hF0 hG0 hSA hSB
    have ih1 := ih (xs.drop n) (ys.drop n) F1 G1 SA SB hx1 hy1 hF1 hG1 hSA hSB
    have ih2 := ih (listAddZ (bias W K) (xs.take n) (xs.drop n))
      (listAddZ (bias W K) (ys.take n) (ys.drop n)) F2 G2 SA SB hx2 hy2 hF2 hG2 hSA hSB
    let p0 := convOpen (bias W K) (bias W (2 * K)) d (xs.take n) (ys.take n)
    let p1 := convOpen (bias W K) (bias W (2 * K)) d (xs.drop n) (ys.drop n)
    let p2 := convOpen (bias W K) (bias W (2 * K)) d
      (listAddZ (bias W K) (xs.take n) (xs.drop n)) (listAddZ (bias W K) (ys.take n) (ys.drop n))
    let S0 := ∑ u ∈ range n, |evalZ W K (F u)|
    let S1 := ∑ u ∈ range n, |evalZ W K (F1 u)|
    let T0 := ∑ v ∈ range n, |evalZ W K (G v)|
    let T1 := ∑ v ∈ range n, |evalZ W K (G1 v)|
    have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hT0_nn : 0 ≤ T0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hT1_nn : 0 ≤ T1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hEx_eq : S0 + S1 = ∑ u ∈ range (2 ^ (d + 1)), |evalZ W K (F u)| := by
      dsimp [S0, S1, F1]; rw [h2n_succ, two_mul, Finset.sum_range_add]
    have hEy_eq : T0 + T1 = ∑ v ∈ range (2 ^ (d + 1)), |evalZ W K (G v)| := by
      dsimp [T0, T1, G1]; rw [h2n_succ, two_mul, Finset.sum_range_add]
    have hEx := sum_evalZ_abs_bound hW hFSA hSA
    have hEy := sum_evalZ_abs_bound hW hGSB hSB
    have hprod := two_mul_prod_le_bias hW (by linarith [hS0_nn, hS1_nn]) (by linarith [hT0_nn, hT1_nn])
      (hEx_eq.symm ▸ hEx) (hEy_eq.symm ▸ hEy)
    have hST_le : (S0 + S1) * (T0 + T1) ≤ (bias W (2 * K) : ℤ) := by
      nlinarith [mul_nonneg (show 0 ≤ S0 + S1 by linarith) (show 0 ≤ T0 + T1 by linarith)]
    have hsub_len : (listSubZ (bias W (2 * K)) p2 p0).length = 2 * n := by
      rw [listSubZ_len, ih2.1, ih0.1, min_self]
    let mid := listSubZ (bias W (2 * K)) (listSubZ (bias W (2 * K)) p2 p0) p1
    have hmid_len : mid.length = 2 * n := by
      dsimp [mid]; rw [listSubZ_len, hsub_len, ih1.1, min_self]
    have hmid_spec : ∀ s < 2 * n,
        EncEval W (2 * K) (mid.getD s 0)
          (evalZ W (2 * K) (fun m => specOpen d K F G1 s m + specOpen d K F1 G s m)) := by
      intro s hs
      have hdiff1_eq : evalZ W (2 * K) (specOpen d K F2 G2 s) - evalZ W (2 * K) (specOpen d K F G s) =
          evalZ W (2 * K) (specOpen d K F G1 s) + evalZ W (2 * K) (specOpen d K F1 G s) +
            evalZ W (2 * K) (specOpen d K F1 G1 s) := by
        have hpt : ∀ m, specOpen d K F2 G2 s m - specOpen d K F G s m =
            specOpen d K F G1 s m + specOpen d K F1 G s m + specOpen d K F1 G1 s m := fun m => by
          dsimp [specOpen, F2, G2]
          rw [sum_ite_conv_add_left (2 ^ d) K (fun u v => u + v = s),
            sum_ite_conv_add_right (2 ^ d) K (fun u v => u + v = s),
            sum_ite_conv_add_right (2 ^ d) K (fun u v => u + v = s)]
          ring
        have hsub : evalZ W (2 * K) (specOpen d K F2 G2 s) - evalZ W (2 * K) (specOpen d K F G s) =
            evalZ W (2 * K) (fun m => specOpen d K F2 G2 s m - specOpen d K F G s m) := by
          simp only [evalZ, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [hsub]
        simp_rw [hpt]
        have hadd1 : ∀ (a b c : ℕ → ℤ),
            evalZ W (2 * K) (fun m => a m + b m + c m) =
              evalZ W (2 * K) a + evalZ W (2 * K) b + evalZ W (2 * K) c := fun a b c => by
          simp only [evalZ, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        exact hadd1 ..
      have h1_bnd : |evalZ W (2 * K) (specOpen d K F2 G2 s) - evalZ W (2 * K) (specOpen d K F G s)| ≤
          (bias W (2 * K) : ℤ) := by
        rw [hdiff1_eq]
        have hb01 := abs_evalZ_specOpen_le (W := W) (K := K) (d := d) F G1 s
        have hb10 := abs_evalZ_specOpen_le (W := W) (K := K) (d := d) F1 G s
        have hb11 := abs_evalZ_specOpen_le (W := W) (K := K) (d := d) F1 G1 s
        calc |evalZ W (2 * K) (specOpen d K F G1 s) + evalZ W (2 * K) (specOpen d K F1 G s) +
                evalZ W (2 * K) (specOpen d K F1 G1 s)|
            ≤ |evalZ W (2 * K) (specOpen d K F G1 s)| + |evalZ W (2 * K) (specOpen d K F1 G s)| +
                |evalZ W (2 * K) (specOpen d K F1 G1 s)| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ S0 * T1 + S1 * T0 + S1 * T1 := by linarith
          _ ≤ (S0 + S1) * (T0 + T1) := by nlinarith [mul_nonneg hS0_nn hT0_nn]
          _ ≤ (bias W (2 * K) : ℤ) := hST_le
      have hev1 : EncEval W (2 * K) ((listSubZ (bias W (2 * K)) p2 p0).getD s 0)
          (evalZ W (2 * K) (specOpen d K F2 G2 s) - evalZ W (2 * K) (specOpen d K F G s)) := by
        rw [listSubZ, getD_zipWith (ih2.1 ▸ hs) (ih0.1 ▸ hs)]
        exact subZ_eval (ih2.2 s hs) (ih0.2 s hs) (abs_le.mp h1_bnd).1
      have hdiff2_eq : (evalZ W (2 * K) (specOpen d K F2 G2 s) - evalZ W (2 * K) (specOpen d K F G s)) -
            evalZ W (2 * K) (specOpen d K F1 G1 s) =
          evalZ W (2 * K) (fun m => specOpen d K F G1 s m + specOpen d K F1 G s m) := by
        rw [hdiff1_eq, add_sub_cancel_right]
        simp only [evalZ, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      have h2_bnd : |(evalZ W (2 * K) (specOpen d K F2 G2 s) - evalZ W (2 * K) (specOpen d K F G s)) -
            evalZ W (2 * K) (specOpen d K F1 G1 s)| ≤ (bias W (2 * K) : ℤ) := by
        rw [hdiff2_eq]
        have hev_add : evalZ W (2 * K) (fun m => specOpen d K F G1 s m + specOpen d K F1 G s m) =
            evalZ W (2 * K) (specOpen d K F G1 s) + evalZ W (2 * K) (specOpen d K F1 G s) := by
          simp only [evalZ, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [hev_add]
        have hb01 := abs_evalZ_specOpen_le (W := W) (K := K) (d := d) F G1 s
        have hb10 := abs_evalZ_specOpen_le (W := W) (K := K) (d := d) F1 G s
        calc |evalZ W (2 * K) (specOpen d K F G1 s) + evalZ W (2 * K) (specOpen d K F1 G s)|
            ≤ |evalZ W (2 * K) (specOpen d K F G1 s)| + |evalZ W (2 * K) (specOpen d K F1 G s)| := abs_add_le _ _
          _ ≤ S0 * T1 + S1 * T0 := add_le_add hb01 hb10
          _ ≤ (S0 + S1) * (T0 + T1) := by nlinarith [mul_nonneg hS0_nn hT0_nn, mul_nonneg hS1_nn hT1_nn]
          _ ≤ (bias W (2 * K) : ℤ) := hST_le
      dsimp [mid]
      rw [listSubZ, getD_zipWith (hsub_len ▸ hs) (ih1.1 ▸ hs), ← hdiff2_eq]
      exact subZ_eval hev1 (ih1.2 s hs) (abs_le.mp h2_bnd).1
    have hres_len : (convOpen (bias W K) (bias W (2 * K)) (d + 1) xs ys).length = 2 * 2 ^ (d + 1) := by
      unfold convOpen
      dsimp only
      rw [hn_sh, List.length_append, List.length_append, List.length_append,
        List.length_take, List.length_drop, listAddZ_len, listAddZ_len,
        List.length_drop, List.length_take, List.length_drop, List.length_take,
        ih0.1, ih1.1, hmid_len]
      dsimp only [n]
      have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      omega
    refine ⟨hres_len, fun t ht => ?_⟩
    rw [h2n_succ] at ht
    have hsp_eq : evalZ W (2 * K) (specOpen (d + 1) K F G t) =
        evalZ W (2 * K) (fun m =>
          (if t < 2 * n then specOpen d K F G t m else 0) +
          (if n ≤ t ∧ t < 3 * n then specOpen d K F G1 (t - n) m + specOpen d K F1 G (t - n) m else 0) +
          (if 2 * n ≤ t then specOpen d K F1 G1 (t - 2 * n) m else 0)) := by
      refine congrArg (evalZ W (2 * K)) (funext fun m => ?_)
      have hst := specOpen_step d K F G t m
      dsimp only at hst
      rw [hst]
      congr 2
      split_ifs with hnt
      · dsimp [specOpen, F1, G1]
        rw [sum_ite_conv_add_left (2 ^ d) K (fun u v => u + v = t - n),
          sum_ite_conv_add_right (2 ^ d) K (fun u v => u + v = t - n),
          sum_ite_conv_add_right (2 ^ d) K (fun u v => u + v = t - n)]
        ring
      · rfl
    have ht_spec_bnd : |evalZ W (2 * K) (specOpen (d + 1) K F G t)| ≤ (bias W (2 * K) : ℤ) := by
      have hb := abs_evalZ_specOpen_le (W := W) (K := K) (d := d + 1) F G t
      rw [← hEx_eq, ← hEy_eq] at hb
      exact hb.trans hST_le
    unfold convOpen
    dsimp only
    rw [hn_sh]
    change EncEval W (2 * K)
      (((p0.take n ++ listAddZ (bias W (2 * K)) (p0.drop n) (mid.take n)) ++
        listAddZ (bias W (2 * K)) (mid.drop n) (p1.take n) ++ p1.drop n).getD t 0)
      (evalZ W (2 * K) (specOpen (d + 1) K F G t))
    have hl0 : (p0.take n).length = n := by
      rw [List.length_take, ih0.1]; dsimp only [n]; omega
    have hl1 : (listAddZ (bias W (2 * K)) (p0.drop n) (mid.take n)).length = n := by
      rw [listAddZ_len, List.length_drop, List.length_take, ih0.1, hmid_len]; dsimp only [n]; omega
    have hl2 : (listAddZ (bias W (2 * K)) (mid.drop n) (p1.take n)).length = n := by
      rw [listAddZ_len, List.length_drop, List.length_take, hmid_len, ih1.1]; dsimp only [n]; omega
    have hl3 : (p1.drop n).length = n := by
      rw [List.length_drop, ih1.1]; dsimp only [n]; omega
    by_cases h0 : t < n
    · rw [getD_append_lt (by rw [List.length_append, List.length_append, hl0, hl1, hl2]; omega),
        getD_append_lt (by rw [List.length_append, hl0, hl1]; omega),
        getD_append_lt (by rw [hl0]; omega), getD_take h0]
      have hsp0 : specOpen (d + 1) K F G t = specOpen d K F G t := funext fun m => by
        have hst := specOpen_step d K F G t m
        dsimp only at hst
        rw [hst, if_pos (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
      rw [hsp0]
      exact ih0.2 t (by omega)
    · by_cases h1 : t < 2 * n
      · rw [getD_append_lt (by rw [List.length_append, List.length_append, hl0, hl1, hl2]; omega),
          getD_append_lt (by rw [List.length_append, hl0, hl1]; omega),
          getD_append_ge (by rw [hl0]; omega), hl0]
        rw [listAddZ, getD_zipWith (by rw [List.length_drop, ih0.1]; dsimp only [n]; omega)
          (by rw [List.length_take, hmid_len]; dsimp only [n]; omega),
          getD_drop, getD_take (by omega)]
        rw [show n + (t - n) = t by omega]
        have hsp1 : evalZ W (2 * K) (specOpen (d + 1) K F G t) =
            evalZ W (2 * K) (specOpen d K F G t) +
            evalZ W (2 * K) (fun m => specOpen d K F G1 (t - n) m + specOpen d K F1 G (t - n) m) := by
          rw [hsp_eq]
          simp only [show t < 2 * n by omega, show n ≤ t ∧ t < 3 * n by omega, show ¬ (2 * n ≤ t) by omega,
            and_self, ↓reduceIte, add_zero]
          simp only [evalZ, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [hsp1]
        exact addZ_eval (ih0.2 t h1) (hmid_spec (t - n) (by omega)) (by rw [← hsp1]; exact (abs_le.mp ht_spec_bnd).1)
      · by_cases h2 : t < 3 * n
        · rw [getD_append_lt (by rw [List.length_append, List.length_append, hl0, hl1, hl2]; omega),
            getD_append_ge (by rw [List.length_append, hl0, hl1]; omega),
            show (p0.take n ++ listAddZ (bias W (2 * K)) (p0.drop n) (mid.take n)).length = 2 * n by
              rw [List.length_append, hl0, hl1]; omega]
          rw [listAddZ, getD_zipWith (by rw [List.length_drop, hmid_len]; dsimp only [n]; omega)
            (by rw [List.length_take, ih1.1]; dsimp only [n]; omega),
            getD_drop, getD_take (by omega)]
          rw [show n + (t - 2 * n) = t - n by omega]
          have hsp2 : evalZ W (2 * K) (specOpen (d + 1) K F G t) =
              evalZ W (2 * K) (fun m => specOpen d K F G1 (t - n) m + specOpen d K F1 G (t - n) m) +
              evalZ W (2 * K) (specOpen d K F1 G1 (t - 2 * n)) := by
            rw [hsp_eq]
            simp only [show ¬ (t < 2 * n) by omega, show n ≤ t ∧ t < 3 * n by omega, show 2 * n ≤ t by omega,
              and_self, ↓reduceIte, zero_add]
            simp only [evalZ, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun m _ => by ring
          rw [hsp2]
          exact addZ_eval (hmid_spec (t - n) (by omega)) (ih1.2 (t - 2 * n) (by omega))
            (by rw [← hsp2]; exact (abs_le.mp ht_spec_bnd).1)
        · rw [getD_append_ge (by rw [List.length_append, List.length_append, hl0, hl1, hl2]; omega),
            show (p0.take n ++ listAddZ (bias W (2 * K)) (p0.drop n) (mid.take n) ++
              listAddZ (bias W (2 * K)) (mid.drop n) (p1.take n)).length = 3 * n by
              rw [List.length_append, List.length_append, hl0, hl1, hl2]; omega,
            getD_drop, show n + (t - 3 * n) = t - 2 * n by omega]
          have hsp3 : specOpen (d + 1) K F G t = specOpen d K F1 G1 (t - 2 * n) := funext fun m => by
            have hst := specOpen_step d K F G t m
            dsimp only at hst
            rw [hst, if_neg (by omega), if_neg (by omega), if_pos (by omega), zero_add, zero_add]
          rw [hsp3]
          exact ih1.2 (t - 2 * n) (by omega)

private theorem negConv_lo_eq {W K d : ℕ} (hW : 2 ≤ W) {xs ys : List ℕ} {F G : ℕ → ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hxs : EncList W K (2 ^ d) xs F)
    (hys : EncList W K (2 ^ d) ys G)
    (hFSA : L1Bounded K (2 ^ d) F (fun r => (SA r : ℤ)))
    (hGSB : L1Bounded K (2 ^ d) G (fun s => (SB s : ℤ)))
    (hSA : ∀ r < K, (SA r : ℤ) < 2 ^ (W - 1))
    (hSB : ∀ s < K, (SB s : ℤ) < 2 ^ (W - 1))
    (hlo : ∀ t < 2 ^ d, InBounds W K (specNeg d K F G t)) :
    (negConv (bias W K) (bias W (2 * K)) d xs ys).length = 2 ^ d ∧
    ∀ t < 2 ^ d, (splitChunkZ W K ((negConv (bias W K) (bias W (2 * K)) d xs ys).getD t 0)).1 =
      encZ W K (specNeg d K F G t) := by
  have hEx := sum_evalZ_abs_bound hW hFSA hSA
  have hEy := sum_evalZ_abs_bound hW hGSB hSB
  have h2mul := two_mul_prod_le_bias hW
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hEx hEy
  cases d with
  | zero =>
    refine ⟨by simp [negConv], fun t ht => ?_⟩
    have ht0 : t = 0 := by simp at ht; exact ht
    subst ht0
    simp only [negConv, List.getD_cons_zero]
    have hx0 : EncEval W K (xs.getD 0 0) (evalZ W K (F 0)) := by
      unfold EncEval; rw [(hxs.2 0 (by decide)).2, encZ_cast (by omega) (hxs.2 0 (by decide)).1]; ring
    have hy0 : EncEval W K (ys.getD 0 0) (evalZ W K (G 0)) := by
      unfold EncEval; rw [(hys.2 0 (by decide)).2, encZ_cast (by omega) (hys.2 0 (by decide)).1]; ring
    have hmv_lo : -(bias W (2 * K) : ℤ) ≤ evalZ W K (F 0) * evalZ W K (G 0) := by
      have h1 : |evalZ W K (F 0) * evalZ W K (G 0)| ≤ (bias W (2 * K) : ℤ) := by
        rw [abs_mul]
        have hfx : |evalZ W K (F 0)| = ∑ u ∈ range (2 ^ 0), |evalZ W K (F u)| := by simp
        have hgy : |evalZ W K (G 0)| = ∑ v ∈ range (2 ^ 0), |evalZ W K (G v)| := by simp
        rw [hfx, hgy]
        linarith [mul_nonneg (abs_nonneg (evalZ W K (F 0))) (abs_nonneg (evalZ W K (G 0)))]
      exact (abs_le.mp h1).1
    have hev := mulZ_eval hx0 hy0 hmv_lo
    have hsp : evalZ W (2 * K) (specNeg 0 K F G 0) = evalZ W K (F 0) * evalZ W K (G 0) := by
      rw [evalZ_mul W K (F 0) (G 0)]
      refine congrArg (evalZ W (2 * K)) (funext fun m => ?_)
      simp [specNeg, specOpen]
    exact splitChunkZ_lo_of_eval hW (hlo 0 (by decide)) (hsp.symm ▸ hev)
  | succ d =>
    have hco := convOpen_eval hW (d + 1) xs ys F G SA SB hxs hys hFSA hGSB hSA hSB
    let n := 2 ^ (d + 1)
    have hn_sh : 1 <<< (d + 1) = n := by simp [n, Nat.one_shiftLeft]
    have hlen : (negConv (bias W K) (bias W (2 * K)) (d + 1) xs ys).length = n := by
      unfold negConv negReduce
      dsimp only
      rw [hn_sh, listSubZ_len, List.length_take, List.length_drop, hco.1]
      omega
    refine ⟨hlen, fun t ht => ?_⟩
    have ht_n : t < n := ht
    have hev_neg : EncEval W (2 * K) ((negConv (bias W K) (bias W (2 * K)) (d + 1) xs ys).getD t 0)
        (evalZ W (2 * K) (specNeg (d + 1) K F G t)) := by
      unfold negConv negReduce
      dsimp only
      rw [hn_sh, listSubZ, getD_zipWith (by simp [hco.1]; omega) (by simp [hco.1]; omega),
        getD_take ht_n, getD_drop]
      have hsub_ev : evalZ W (2 * K) (specOpen (d + 1) K F G t) -
            evalZ W (2 * K) (specOpen (d + 1) K F G (n + t)) =
          evalZ W (2 * K) (specNeg (d + 1) K F G t) := by
        simp only [evalZ, specNeg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      have hb1 := abs_evalZ_specOpen_le (W := W) (K := K) (d := d + 1) F G t
      have hb2 := abs_evalZ_specOpen_le (W := W) (K := K) (d := d + 1) F G (n + t)
      have hneg_bnd : |evalZ W (2 * K) (specNeg (d + 1) K F G t)| ≤ (bias W (2 * K) : ℤ) := by
        rw [← hsub_ev]
        exact (abs_sub _ _).trans ((add_le_add hb1 hb2).trans (by linarith))
      rw [← hsub_ev]
      exact subZ_eval (hco.2 t (by omega)) (hco.2 (n + t) (by omega)) (by rw [hsub_ev]; exact (abs_le.mp hneg_bnd).1)
    exact splitChunkZ_lo_of_eval hW (hlo t ht) hev_neg

private theorem getD_takeCE {xs : List ℤ} {n i : ℕ} (hi : i < n) :
    (xs.take n).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]

private theorem getD_dropCE {xs : List ℤ} {n i : ℕ} :
    (xs.drop n).getD i 0 = xs.getD (n + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_append_ltCE {xs ys : List ℤ} {i : ℕ} (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_geCE {xs ys : List ℤ} {i : ℕ} (hi : xs.length ≤ i) :
    (xs ++ ys).getD i 0 = ys.getD (i - xs.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_zipWithCE {f : ℤ → ℤ → ℤ} {xs ys : List ℤ} {i : ℕ}
    (hx : i < xs.length) (hy : i < ys.length) :
    (List.zipWith f xs ys).getD i 0 = f (xs.getD i 0) (ys.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, hx, hy]

private theorem getD_append5CE (A0 A1 A2 A3 A4 : List ℤ) (n t : ℕ) (hn : 0 < n)
    (h0 : A0.length = n) (h1 : A1.length = n - 1) (h2 : A2.length = 1)
    (h3 : A3.length = n - 1) :
    (A0 ++ A1 ++ A2 ++ A3 ++ A4).getD t 0 =
      if t < n then A0.getD t 0
      else if t < 2 * n - 1 then A1.getD (t - n) 0
      else if t = 2 * n - 1 then A2.getD 0 0
      else if t < 3 * n - 1 then A3.getD (t - 2 * n) 0
      else A4.getD (t - (3 * n - 1)) 0 := by
  have hL2 : (A0 ++ A1).length = 2 * n - 1 := by rw [List.length_append, h0, h1]; omega
  have hL3 : (A0 ++ A1 ++ A2).length = 2 * n := by rw [List.length_append, hL2, h2]; omega
  have hL4 : (A0 ++ A1 ++ A2 ++ A3).length = 3 * n - 1 := by rw [List.length_append, hL3, h3]; omega
  by_cases hc0 : t < n
  · rw [if_pos hc0, getD_append_ltCE (hL4 ▸ by omega), getD_append_ltCE (hL3 ▸ by omega),
      getD_append_ltCE (hL2 ▸ by omega), getD_append_ltCE (h0 ▸ hc0)]
  · rw [if_neg hc0]
    by_cases hc1 : t < 2 * n - 1
    · rw [if_pos hc1, getD_append_ltCE (hL4 ▸ by omega), getD_append_ltCE (hL3 ▸ by omega),
        getD_append_ltCE (hL2 ▸ hc1), getD_append_geCE (h0 ▸ by omega), h0]
    · rw [if_neg hc1]
      by_cases hc2 : t = 2 * n - 1
      · subst hc2
        rw [if_pos rfl, getD_append_ltCE (hL4 ▸ by omega), getD_append_ltCE (hL3 ▸ by omega),
          getD_append_geCE (hL2 ▸ le_rfl), hL2, Nat.sub_self]
      · rw [if_neg hc2]
        by_cases hc3 : t < 3 * n - 1
        · rw [if_pos hc3, getD_append_ltCE (hL4 ▸ hc3), getD_append_geCE (hL3 ▸ by omega), hL3]
        · rw [if_neg hc3, getD_append_geCE (hL4 ▸ by omega), hL4]

private def openSpecCE (n : ℕ) (xs ys : List ℤ) (s : ℕ) : ℤ :=
  ∑ u ∈ range n, ∑ v ∈ range n, if u + v = s then xs.getD u 0 * ys.getD v 0 else 0

private theorem openSpecCE_vanish (n s : ℕ) (xs ys : List ℤ) (hs : 2 * n - 1 ≤ s) :
    openSpecCE n xs ys s = 0 := by
  apply Finset.sum_eq_zero; intro u hu
  apply Finset.sum_eq_zero; intro v hv
  have := mem_range.mp hu; have := mem_range.mp hv
  rw [if_neg (by omega)]

private theorem openSpecCE_cross (n s : ℕ) (x0 x1 y0 y1 : List ℤ)
    (hx0 : x0.length = n) (hx1 : x1.length = n)
    (hy0 : y0.length = n) (hy1 : y1.length = n) :
    openSpecCE n (listAddI x0 x1) (listAddI y0 y1) s - openSpecCE n x0 y0 s - openSpecCE n x1 y1 s =
      openSpecCE n x0 y1 s + openSpecCE n x1 y0 s := by
  have hx01 : ∀ u ∈ range n, (listAddI x0 x1).getD u 0 = x0.getD u 0 + x1.getD u 0 := fun u hu => by
    rw [listAddI, getD_zipWithCE (hx0 ▸ mem_range.mp hu) (hx1 ▸ mem_range.mp hu)]
  have hy01 : ∀ v ∈ range n, (listAddI y0 y1).getD v 0 = y0.getD v 0 + y1.getD v 0 := fun v hv => by
    rw [listAddI, getD_zipWithCE (hy0 ▸ mem_range.mp hv) (hy1 ▸ mem_range.mp hv)]
  have hP2 : openSpecCE n (listAddI x0 x1) (listAddI y0 y1) s =
      openSpecCE n x0 y0 s + openSpecCE n x0 y1 s + openSpecCE n x1 y0 s + openSpecCE n x1 y1 s := by
    dsimp [openSpecCE]
    have hterm : (∑ u ∈ range n, ∑ v ∈ range n,
          if u + v = s then (listAddI x0 x1).getD u 0 * (listAddI y0 y1).getD v 0 else 0) =
        ∑ u ∈ range n, ∑ v ∈ range n,
          ((if u + v = s then x0.getD u 0 * y0.getD v 0 else 0) +
           (if u + v = s then x0.getD u 0 * y1.getD v 0 else 0) +
           (if u + v = s then x1.getD u 0 * y0.getD v 0 else 0) +
           (if u + v = s then x1.getD u 0 * y1.getD v 0 else 0)) := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      rw [hx01 u hu, hy01 v hv]
      split_ifs <;> ring
    rw [hterm]
    simp only [Finset.sum_add_distrib]
  linarith

private theorem openSpecCE_split (n t : ℕ) (xs ys : List ℤ) :
    openSpecCE (n + n) xs ys t =
      openSpecCE n (xs.take n) (ys.take n) t +
        (if n ≤ t ∧ t < 3 * n - 1 then
          openSpecCE n (xs.take n) (ys.drop n) (t - n) + openSpecCE n (xs.drop n) (ys.take n) (t - n)
         else 0) +
        (if 2 * n ≤ t then openSpecCE n (xs.drop n) (ys.drop n) (t - 2 * n) else 0) := by
  dsimp [openSpecCE]
  rw [Finset.sum_range_add]
  simp_rw [Finset.sum_range_add]
  have h00 : (∑ u ∈ range n, ∑ v ∈ range n, if u + v = t then xs.getD u 0 * ys.getD v 0 else 0) =
      ∑ u ∈ range n, ∑ v ∈ range n, if u + v = t then (xs.take n).getD u 0 * (ys.take n).getD v 0 else 0 := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [getD_takeCE (mem_range.mp hu), getD_takeCE (mem_range.mp hv)]
  have h11 : (∑ u ∈ range n, ∑ v ∈ range n,
        if (n + u) + (n + v) = t then xs.getD (n + u) 0 * ys.getD (n + v) 0 else 0) =
      if 2 * n ≤ t then
        ∑ u ∈ range n, ∑ v ∈ range n, if u + v = t - 2 * n then (xs.drop n).getD u 0 * (ys.drop n).getD v 0 else 0
      else 0 := by
    split_ifs with ht2
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [getD_dropCE, getD_dropCE]
      have heq : ((n + u) + (n + v) = t) ↔ (u + v = t - 2 * n) := by omega
      simp [heq]
    · apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _; rw [if_neg (by omega)]
  have h01 : (∑ u ∈ range n, ∑ v ∈ range n,
        if u + (n + v) = t then xs.getD u 0 * ys.getD (n + v) 0 else 0) =
      if n ≤ t ∧ t < 3 * n - 1 then
        ∑ u ∈ range n, ∑ v ∈ range n, if u + v = t - n then (xs.take n).getD u 0 * (ys.drop n).getD v 0 else 0
      else 0 := by
    split_ifs with hnt
    · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
      rw [getD_takeCE (mem_range.mp hu), getD_dropCE]
      have heq : (u + (n + v) = t) ↔ (u + v = t - n) := by omega
      simp [heq]
    · apply Finset.sum_eq_zero; intro u hu; apply Finset.sum_eq_zero; intro v hv
      have := mem_range.mp hu; have := mem_range.mp hv; rw [if_neg (by omega)]
  have h10 : (∑ u ∈ range n, ∑ v ∈ range n,
        if (n + u) + v = t then xs.getD (n + u) 0 * ys.getD v 0 else 0) =
      if n ≤ t ∧ t < 3 * n - 1 then
        ∑ u ∈ range n, ∑ v ∈ range n, if u + v = t - n then (xs.drop n).getD u 0 * (ys.take n).getD v 0 else 0
      else 0 := by
    split_ifs with hnt
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
      rw [getD_dropCE, getD_takeCE (mem_range.mp hv)]
      have heq : ((n + u) + v = t) ↔ (u + v = t - n) := by omega
      simp [heq]
    · apply Finset.sum_eq_zero; intro u hu; apply Finset.sum_eq_zero; intro v hv
      have := mem_range.mp hu; have := mem_range.mp hv; rw [if_neg (by omega)]
  simp only [Finset.sum_add_distrib, h00, h01, h10, h11]
  split_ifs <;> ring

private theorem convOpenI_combineCE (n t : ℕ) (hn : 0 < n) (ht : t < 4 * n - 1)
    (p0 p1 mid : List ℤ) (P0 P1 M : ℕ → ℤ)
    (hp0l : p0.length = 2 * n - 1) (hp1l : p1.length = 2 * n - 1) (hmidl : mid.length = 2 * n - 1)
    (hp0 : ∀ s < 2 * n - 1, p0.getD s 0 = P0 s)
    (hp1 : ∀ s < 2 * n - 1, p1.getD s 0 = P1 s)
    (hmid : ∀ s < 2 * n - 1, mid.getD s 0 = M s)
    (hP0v : ∀ s, 2 * n - 1 ≤ s → P0 s = 0) :
    (p0.take n ++ listAddI (p0.drop n) (mid.take (n - 1)) ++ [mid.getD (n - 1) 0] ++
      listAddI (mid.drop n) (p1.take (n - 1)) ++ p1.drop (n - 1)).getD t 0 =
      P0 t + (if n ≤ t ∧ t < 3 * n - 1 then M (t - n) else 0) + (if 2 * n ≤ t then P1 (t - 2 * n) else 0) := by
  have h0 : (p0.take n).length = n := by rw [List.length_take, hp0l]; omega
  have h1 : (listAddI (p0.drop n) (mid.take (n - 1))).length = n - 1 := by
    rw [listAddI, List.length_zipWith, List.length_drop, List.length_take, hp0l, hmidl]; omega
  have h2 : ([mid.getD (n - 1) 0] : List ℤ).length = 1 := rfl
  have h3 : (listAddI (mid.drop n) (p1.take (n - 1))).length = n - 1 := by
    rw [listAddI, List.length_zipWith, List.length_drop, List.length_take, hmidl, hp1l]; omega
  rw [getD_append5CE _ _ _ _ _ n t hn h0 h1 h2 h3]
  by_cases hc0 : t < n
  · rw [if_pos hc0, getD_takeCE hc0, hp0 t (by omega)]
    rw [if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  · rw [if_neg hc0]
    by_cases hc1 : t < 2 * n - 1
    · rw [if_pos hc1]
      have hj : t - n < n - 1 := by omega
      have hp0d : (p0.drop n).length = n - 1 := by rw [List.length_drop, hp0l]; omega
      have hm0t : (mid.take (n - 1)).length = n - 1 := by rw [List.length_take, hmidl]; omega
      rw [listAddI, getD_zipWithCE (hp0d ▸ hj) (by rw [hm0t]; exact hj), getD_dropCE, getD_takeCE hj,
        show n + (t - n) = t by omega, hp0 t hc1, hmid (t - n) (by omega)]
      rw [if_pos (⟨by omega, by omega⟩ : n ≤ t ∧ t < 3 * n - 1), if_neg (by omega), add_zero]
    · rw [if_neg hc1]
      by_cases hc2 : t = 2 * n - 1
      · subst hc2
        rw [if_pos rfl]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        rw [← List.getD_eq_getElem?_getD, show n - 1 = 2 * n - 1 - n by omega,
          hmid (2 * n - 1 - n) (by omega), hP0v (2 * n - 1) le_rfl]
        rw [if_pos (⟨by omega, by omega⟩ : n ≤ 2 * n - 1 ∧ 2 * n - 1 < 3 * n - 1),
          if_neg (by omega), zero_add, add_zero]
      · rw [if_neg hc2]
        by_cases hc3 : t < 3 * n - 1
        · rw [if_pos hc3]
          have hj : t - 2 * n < n - 1 := by omega
          have hmd : (mid.drop n).length = n - 1 := by rw [List.length_drop, hmidl]; omega
          have hp1t : (p1.take (n - 1)).length = n - 1 := by rw [List.length_take, hp1l]; omega
          rw [listAddI, getD_zipWithCE (hmd ▸ hj) (by rw [hp1t]; exact hj), getD_dropCE, getD_takeCE hj,
            show n + (t - 2 * n) = t - n by omega, hmid (t - n) (by omega), hp1 (t - 2 * n) (by omega),
            hP0v t (by omega)]
          rw [if_pos (⟨by omega, hc3⟩ : n ≤ t ∧ t < 3 * n - 1), if_pos (by omega), zero_add]
        · rw [if_neg hc3]
          rw [getD_dropCE, show n - 1 + (t - (3 * n - 1)) = t - 2 * n by omega,
            hp1 (t - 2 * n) (by omega), hP0v t (by omega)]
          rw [if_neg (by omega), if_pos (by omega), zero_add, zero_add]

private theorem convOpenI_spec_ce (d : ℕ) : ∀ (xs ys : List ℤ),
    xs.length = 2 ^ d → ys.length = 2 ^ d →
    ∀ t < 2 * 2 ^ d - 1,
      (convOpenI d xs ys).getD t 0 =
        ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
          if u + v = t then xs.getD u 0 * ys.getD v 0 else 0 := by
  induction d with
  | zero =>
    intro xs ys _ _ t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp [convOpenI]
  | succ d ih =>
    intro xs ys hxlen hylen t ht
    change (convOpenI (d + 1) xs ys).getD t 0 = openSpecCE (2 ^ (d + 1)) xs ys t
    have hn : 0 < 2 ^ d := Nat.two_pow_pos d
    have h2n : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hx0len : (xs.take (2 ^ d)).length = 2 ^ d := by rw [List.length_take, hxlen]; omega
    have hx1len : (xs.drop (2 ^ d)).length = 2 ^ d := by rw [List.length_drop, hxlen]; omega
    have hy0len : (ys.take (2 ^ d)).length = 2 ^ d := by rw [List.length_take, hylen]; omega
    have hy1len : (ys.drop (2 ^ d)).length = 2 ^ d := by rw [List.length_drop, hylen]; omega
    have hx01len : (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d))).length = 2 ^ d := by
      rw [listAddI, List.length_zipWith, hx0len, hx1len, min_self]
    have hy01len : (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d))).length = 2 ^ d := by
      rw [listAddI, List.length_zipWith, hy0len, hy1len, min_self]
    have hp0l := convOpenI_len d (xs.take (2 ^ d)) (ys.take (2 ^ d))
    have hp1l := convOpenI_len d (xs.drop (2 ^ d)) (ys.drop (2 ^ d))
    have hp2l := convOpenI_len d (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
      (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d)))
    have hmidl : (listSubI (listSubI (convOpenI d (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
        (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d))))
        (convOpenI d (xs.take (2 ^ d)) (ys.take (2 ^ d))))
        (convOpenI d (xs.drop (2 ^ d)) (ys.drop (2 ^ d)))).length = 2 * 2 ^ d - 1 := by
      rw [listSubI, List.length_zipWith, listSubI, List.length_zipWith, hp2l, hp0l, hp1l, min_self, min_self]
    have hp0 : ∀ s < 2 * 2 ^ d - 1,
        (convOpenI d (xs.take (2 ^ d)) (ys.take (2 ^ d))).getD s 0 =
          openSpecCE (2 ^ d) (xs.take (2 ^ d)) (ys.take (2 ^ d)) s :=
      fun s hs => ih _ _ hx0len hy0len s hs
    have hp1 : ∀ s < 2 * 2 ^ d - 1,
        (convOpenI d (xs.drop (2 ^ d)) (ys.drop (2 ^ d))).getD s 0 =
          openSpecCE (2 ^ d) (xs.drop (2 ^ d)) (ys.drop (2 ^ d)) s :=
      fun s hs => ih _ _ hx1len hy1len s hs
    have hp2 : ∀ s < 2 * 2 ^ d - 1,
        (convOpenI d (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
          (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d)))).getD s 0 =
          openSpecCE (2 ^ d) (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
            (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d))) s :=
      fun s hs => ih _ _ hx01len hy01len s hs
    have hmid : ∀ s < 2 * 2 ^ d - 1,
        (listSubI (listSubI (convOpenI d (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
          (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d))))
          (convOpenI d (xs.take (2 ^ d)) (ys.take (2 ^ d))))
          (convOpenI d (xs.drop (2 ^ d)) (ys.drop (2 ^ d)))).getD s 0 =
          openSpecCE (2 ^ d) (xs.take (2 ^ d)) (ys.drop (2 ^ d)) s +
            openSpecCE (2 ^ d) (xs.drop (2 ^ d)) (ys.take (2 ^ d)) s := by
      intro s hs
      have hsub1l : (listSubI (convOpenI d (listAddI (xs.take (2 ^ d)) (xs.drop (2 ^ d)))
          (listAddI (ys.take (2 ^ d)) (ys.drop (2 ^ d))))
          (convOpenI d (xs.take (2 ^ d)) (ys.take (2 ^ d)))).length = 2 * 2 ^ d - 1 := by
        rw [listSubI, List.length_zipWith, hp2l, hp0l, min_self]
      rw [listSubI, getD_zipWithCE (hsub1l ▸ hs) (hp1l ▸ hs),
        listSubI, getD_zipWithCE (hp2l ▸ hs) (hp0l ▸ hs),
        hp2 s hs, hp0 s hs, hp1 s hs,
        openSpecCE_cross (2 ^ d) s _ _ _ _ hx0len hx1len hy0len hy1len]
    rw [h2n, openSpecCE_split (2 ^ d) t xs ys]
    unfold convOpenI
    dsimp only
    rw [Nat.one_shiftLeft]
    exact convOpenI_combineCE (2 ^ d) t hn (by rw [pow_succ'] at ht; omega) _ _ _ _ _ _
      hp0l hp1l hmidl hp0 hp1 hmid (fun s hs => openSpecCE_vanish (2 ^ d) s _ _ hs)

theorem negConvI_lo_eq {W K d : ℕ} (hW : 2 ≤ W) {xs ys : List ℕ} {F G : ℕ → ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hxs : EncList W K (2 ^ d) xs F)
    (hys : EncList W K (2 ^ d) ys G)
    (hFSA : L1Bounded K (2 ^ d) F (fun r => (SA r : ℤ)))
    (hGSB : L1Bounded K (2 ^ d) G (fun s => (SB s : ℤ)))
    (hSA : ∀ r < K, (SA r : ℤ) < 2 ^ (W - 1))
    (hSB : ∀ s < K, (SB s : ℤ) < 2 ^ (W - 1))
    (hlo : ∀ t < 2 ^ d, InBounds W K (specNeg d K F G t)) :
    (negConvI (bias W K) (bias W (2 * K)) d xs ys).length = 2 ^ d ∧
    ∀ t < 2 ^ d, (splitChunkZ W K ((negConvI (bias W K) (bias W (2 * K)) d xs ys).getD t 0)).1 =
      encZ W K (specNeg d K F G t) := by
  have hEx := sum_evalZ_abs_bound hW hFSA hSA
  have hEy := sum_evalZ_abs_bound hW hGSB hSB
  have h2mul := two_mul_prod_le_bias hW
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hEx hEy
  let bK := bias W K
  let b2K := bias W (2 * K)
  let zsA := xs.map (fun (x : ℕ) => (x : ℤ) - (bK : ℤ))
  let zsB := ys.map (fun (y : ℕ) => (y : ℤ) - (bK : ℤ))
  have hzsA_len : zsA.length = 2 ^ d := by simp [zsA, hxs.1]
  have hzsB_len : zsB.length = 2 ^ d := by simp [zsB, hys.1]
  have hzsA_get : ∀ u < 2 ^ d, zsA.getD u 0 = evalZ W K (F u) := fun u hu => by
    have hxlt : u < xs.length := hxs.1 ▸ hu
    rw [show zsA.getD u 0 = (xs.getD u 0 : ℤ) - (bK : ℤ) by
      simp only [zsA, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hxlt, Option.map_some, Option.getD_some]]
    rw [(hxs.2 u hu).2, encZ_cast (by omega) (hxs.2 u hu).1]
    dsimp [bK]; ring
  have hzsB_get : ∀ v < 2 ^ d, zsB.getD v 0 = evalZ W K (G v) := fun v hv => by
    have hylt : v < ys.length := hys.1 ▸ hv
    rw [show zsB.getD v 0 = (ys.getD v 0 : ℤ) - (bK : ℤ) by
      simp only [zsB, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hylt, Option.map_some, Option.getD_some]]
    rw [(hys.2 v hv).2, encZ_cast (by omega) (hys.2 v hv).1]
    dsimp [bK]; ring
  let cs := convOpenI d zsA zsB
  have hcs_len : cs.length = 2 * 2 ^ d - 1 := convOpenI_len d zsA zsB
  have hspec_eval : ∀ s, (∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
        if u + v = s then evalZ W (2 * K) (convZ K (F u) (G v)) else 0) =
      evalZ W (2 * K) (specOpen d K F G s) := fun s => by
    have hite : ∀ u v, (if u + v = s then evalZ W (2 * K) (convZ K (F u) (G v)) else 0) =
        ∑ m ∈ range (2 * K), (if u + v = s then convZ K (F u) (G v) m else 0) * ((2 : ℤ) ^ W) ^ m := by
      intro u v; split_ifs <;> simp [evalZ]
    simp_rw [hite]
    trans ∑ u ∈ range (2 ^ d), ∑ m ∈ range (2 * K), ∑ v ∈ range (2 ^ d),
        (if u + v = s then convZ K (F u) (G v) m else 0) * ((2 : ℤ) ^ W) ^ m
    · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      simp only [evalZ, specOpen]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [← Finset.sum_mul]
  have hcs_get : ∀ s < 2 * 2 ^ d - 1, cs.getD s 0 = evalZ W (2 * K) (specOpen d K F G s) := fun s hs => by
    rw [convOpenI_spec_ce d zsA zsB hzsA_len hzsB_len s hs]
    have hcongr : (∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
        if u + v = s then zsA.getD u 0 * zsB.getD v 0 else 0) =
        ∑ u ∈ range (2 ^ d), ∑ v ∈ range (2 ^ d),
          if u + v = s then evalZ W (2 * K) (convZ K (F u) (G v)) else 0 := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      split_ifs
      · rw [hzsA_get u (mem_range.mp hu), hzsB_get v (mem_range.mp hv), evalZ_mul]
      · rfl
    rw [hcongr]
    exact hspec_eval s
  have hred_len : (negReduceI d cs).length = 2 ^ d := negReduceI_len d hcs_len
  refine ⟨negConvI_len _ _ _ _ _, fun t ht => ?_⟩
  have hred_get : (negReduceI d cs).getD t 0 = evalZ W (2 * K) (specNeg d K F G t) := by
    have hlt_len : (listSubI (cs.take ((1 <<< d) - 1)) (cs.drop (1 <<< d))).length = 2 ^ d - 1 := by
      simp [listSubI, hcs_len, Nat.one_shiftLeft]
      have := Nat.two_pow_pos d; omega
    by_cases htl : t < 2 ^ d - 1
    · have ht1 : t < (cs.take ((1 <<< d) - 1)).length := by simp [hcs_len, Nat.one_shiftLeft]; omega
      have ht2 : t < (cs.drop (1 <<< d)).length := by simp [hcs_len, Nat.one_shiftLeft]; omega
      unfold negReduceI
      rw [getD_append_ltCE (hlt_len ▸ htl), listSubI, getD_zipWithCE ht1 ht2,
        getD_takeCE (by rw [Nat.one_shiftLeft]; exact htl), getD_dropCE, Nat.one_shiftLeft,
        hcs_get t (by omega), hcs_get (2 ^ d + t) (by omega)]
      simp only [evalZ, specNeg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    · have hteq : t = 2 ^ d - 1 := by omega
      subst hteq
      have hge : (listSubI (cs.take ((1 <<< d) - 1)) (cs.drop (1 <<< d))).length ≤ 2 ^ d - 1 := by omega
      unfold negReduceI
      rw [getD_append_geCE hge, hlt_len, Nat.sub_self, Nat.one_shiftLeft]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      rw [← List.getD_eq_getElem?_getD, hcs_get (2 ^ d - 1) (by omega)]
      have hvan : ∀ m, specOpen d K F G (2 ^ d + (2 ^ d - 1)) m = 0 := fun m => by
        apply Finset.sum_eq_zero; intro u hu; apply Finset.sum_eq_zero; intro v hv
        have := mem_range.mp hu; have := mem_range.mp hv; rw [if_neg (by omega)]
      simp only [evalZ, specNeg, hvan, sub_zero]
  have hsub_ev : evalZ W (2 * K) (specOpen d K F G t) -
        evalZ W (2 * K) (specOpen d K F G (2 ^ d + t)) =
      evalZ W (2 * K) (specNeg d K F G t) := by
    simp only [evalZ, specNeg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hb1 := abs_evalZ_specOpen_le (W := W) (K := K) (d := d) F G t
  have hb2 := abs_evalZ_specOpen_le (W := W) (K := K) (d := d) F G (2 ^ d + t)
  have hneg_bnd : |evalZ W (2 * K) (specNeg d K F G t)| ≤ (bias W (2 * K) : ℤ) := by
    rw [← hsub_ev]
    exact (abs_sub _ _).trans ((add_le_add hb1 hb2).trans (by linarith))
  have hget : (negConvI bK b2K d xs ys).getD t 0 =
      ((negReduceI d cs).getD t 0 + (b2K : ℤ)).toNat := by
    have hrt : t < (negReduceI d cs).length := hred_len ▸ ht
    simp only [negConvI, cs, zsA, zsB, bK, b2K, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hrt, Option.map_some, Option.getD_some]
  have hnn : 0 ≤ evalZ W (2 * K) (specNeg d K F G t) + (b2K : ℤ) := by
    have := (abs_le.mp hneg_bnd).1; dsimp [b2K]; omega
  have hev_neg : EncEval W (2 * K) ((negConvI (bias W K) (bias W (2 * K)) d xs ys).getD t 0)
      (evalZ W (2 * K) (specNeg d K F G t)) := by
    unfold EncEval
    rw [show bias W K = bK from rfl, show bias W (2 * K) = b2K from rfl,
      hget, hred_get, Int.toNat_of_nonneg hnn]
    ring
  exact splitChunkZ_lo_of_eval hW (hlo t ht) hev_neg

private theorem chunkMulZ_inner_eq {W K nOut nA nB : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {F G : ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, |F x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < nB * K, |G y| ≤ (SB y : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, nB * K ≤ y → SB y = 0)
    (hGuard : ∀ m < nOut * K, (fullConvN SA SB m : ℤ) < 2 ^ (W - 1))
    {i₀ : ℕ} (hi₀ : i₀ < nA)
    (hF_chunk : ∀ r < K, |F (i₀ * K + r)| < (2 ^ (W - 1) : ℤ))
    (a : ℕ) (ha : a = encZ W K (fun r => F (i₀ * K + r)))
    (j₀ : ℕ) (bs : List ℕ) (hbs_len : j₀ + bs.length = nB)
    (hbs_get : ∀ j < bs.length,
      (∀ s < K, |G ((j₀ + j) * K + s)| < (2 ^ (W - 1) : ℤ)) ∧
      bs.getD j 0 = encZ W K (fun s => G ((j₀ + j) * K + s)))
    (acc : List ℕ) (hacc_len : acc.length = nOut)
    (hacc_bnd : ∀ c < nOut, InBounds W K (partialMulZ K nA nB nOut F G i₀ j₀ c))
    (hacc_eq : ∀ c < nOut, acc.getD c 0 = encZ W K (partialMulZ K nA nB nOut F G i₀ j₀ c)) :
    (chunkMulZ_inner W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ a j₀ bs acc).length = nOut ∧
    (∀ c < nOut, InBounds W K (partialMulZ K nA nB nOut F G i₀ nB c)) ∧
    (∀ c < nOut, (chunkMulZ_inner W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ a j₀ bs acc).getD c 0 =
      encZ W K (partialMulZ K nA nB nOut F G i₀ nB c)) := by
  have hK28' : K < 2 ^ 28 := by omega
  induction bs generalizing j₀ acc with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hbs_len
    subst hbs_len
    exact ⟨hacc_len, hacc_bnd, hacc_eq⟩
  | cons b bs ih =>
    simp only [List.length_cons] at hbs_len
    have hj₀B : j₀ < nB := by omega
    have hb_spec := hbs_get 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hb_spec
    have hFi_in : InBounds W K (fun r => F (i₀ * K + r)) := fun r hr => by
      have h := hF_chunk r hr; exact abs_lt.mp h |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hGj_in : InBounds W K (fun s => G (j₀ * K + s)) := fun s hs => by
      have h := hb_spec.1 s hs; exact abs_lt.mp h |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hbs_rest : ∀ j < bs.length,
        (∀ s < K, |G ((j₀ + 1 + j) * K + s)| < (2 ^ (W - 1) : ℤ)) ∧
        bs.getD j 0 = encZ W K (fun s => G ((j₀ + 1 + j) * K + s)) := fun j hj => by
      have h := hbs_get (j + 1) (Nat.succ_lt_succ hj)
      simpa only [List.getD_cons_succ, show j₀ + (j + 1) = j₀ + 1 + j by omega] using h
    by_cases hij : i₀ + j₀ < nOut
    · have hlo_bnd : InBounds W K (convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s))) := by
        intro z hz
        have hab : |convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) z| ≤
            (convN K (fun r => SA (i₀ * K + r)) (fun s => SB (j₀ * K + s)) z : ℤ) :=
          convZ_abs_le_convN K (fun r hr => hFSA _ (by nlinarith)) (fun s hs => hGSB _ (by nlinarith)) z
        have hle : convN K (fun r => SA (i₀ * K + r)) (fun s => SB (j₀ * K + s)) z ≤
            fullConvN SA SB ((i₀ + j₀) * K + z) := convN_piece_le_full K i₀ j₀ z
        have hlt : (fullConvN SA SB ((i₀ + j₀) * K + z) : ℤ) < 2 ^ (W - 1) :=
          hGuard _ (mul_add_lt_mul hij hz)
        have hltZ : |convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) z| < 2 ^ (W - 1) :=
          hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt hlt)
        exact abs_lt.mp hltZ |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hmul_lo : (splitChunkZ W K (mulZ (biasFast W K) (biasFast W (2 * K)) a b)).1 =
          encZ W K (convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s))) := by
        rw [biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28, ha, hb_spec.2]
        exact mulZ_lo_eq hW hF_chunk hb_spec.1 hlo_bnd
      have hnext_bnd : ∀ c < nOut, InBounds W K (partialMulZ K nA nB nOut F G i₀ (j₀ + 1) c) := by
        intro c hc m hm
        have hab := partialMulZ_abs_le K nA nB nOut hFSA hGSB i₀ (j₀ + 1) c m hm
        have hle := @partialMulN_le_full K nA nB nOut hK SA SB hSA0 hSB0 i₀ (j₀ + 1) c m hm
        have hlt : (fullConvN SA SB (c * K + m) : ℤ) < 2 ^ (W - 1) := hGuard _ (mul_add_lt_mul hc hm)
        exact abs_lt.mp (hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt hlt)) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      let acc1 := listAddAtZ (biasFast W K) (i₀ + j₀) (splitChunkZ W K (mulZ (biasFast W K) (biasFast W (2 * K)) a b)).1 acc
      have hacc1_len : acc1.length = nOut := by rw [listAddAtZ_len, hacc_len]
      have hacc1_eq : ∀ c < nOut, acc1.getD c 0 = encZ W K (fun m =>
          partialMulZ K nA nB nOut F G i₀ j₀ c m +
          (if i₀ + j₀ = c then convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) m else 0)) := by
        intro c hc
        dsimp only [acc1]
        rw [listAddAtZ_getD, hacc_len, hmul_lo]
        by_cases hcc : c = i₀ + j₀
        · subst hcc
          rw [if_pos ⟨hij, rfl⟩, hacc_eq _ hij, biasFast_eq (by omega) hK28']
          have hsum_in : InBounds W K (fun m => partialMulZ K nA nB nOut F G i₀ j₀ (i₀ + j₀) m +
              convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) m) := by
            intro m hm
            have hstep := partialMulZ_step_add K nA nB nOut F G hi₀ hj₀B hij (i₀ + j₀) m
            have heq0 : (i₀ + j₀ = i₀ + j₀) := rfl
            have hne : ¬ (i₀ + j₀ + 1 = i₀ + j₀) := by omega
            dsimp only
            simp only [heq0, ↓reduceIte, hne, add_zero] at hstep
            rw [← hstep]
            exact hnext_bnd (i₀ + j₀) hij m hm
          rw [addZ_eq hW (hacc_bnd _ hij) hlo_bnd hsum_in]
          refine congrArg (encZ W K) (funext fun m => by simp)
        · have hnot : ¬ (i₀ + j₀ < nOut ∧ c = i₀ + j₀) := fun h => hcc h.2
          rw [if_neg hnot, hacc_eq c hc]
          refine congrArg (encZ W K) (funext fun m => by
            have hne : i₀ + j₀ ≠ c := fun h => hcc h.symm
            simp [hne])
      have hacc1_in : ∀ c < nOut, InBounds W K (fun m =>
          partialMulZ K nA nB nOut F G i₀ j₀ c m +
          (if i₀ + j₀ = c then convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) m else 0)) := by
        intro c hc m hm
        dsimp only
        by_cases hcc : i₀ + j₀ = c
        · rw [if_pos hcc]
          have hstep := partialMulZ_step_add K nA nB nOut F G hi₀ hj₀B hij c m
          have hne : ¬ (c + 1 = c) := by omega
          simp only [hcc, ↓reduceIte, hne, add_zero] at hstep
          rw [← hstep]
          exact hnext_bnd c hc m hm
        · rw [if_neg hcc, add_zero]; exact hacc_bnd c hc m hm
      by_cases hij1 : i₀ + j₀ + 1 < nOut
      · have hprod_bnd : InBounds W (2 * K) (convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s))) := by
          intro z hz
          have hab : |convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) z| ≤
              (convN K (fun r => SA (i₀ * K + r)) (fun s => SB (j₀ * K + s)) z : ℤ) :=
            convZ_abs_le_convN K (fun r hr => hFSA _ (by nlinarith)) (fun s hs => hGSB _ (by nlinarith)) z
          have hle : convN K (fun r => SA (i₀ * K + r)) (fun s => SB (j₀ * K + s)) z ≤
              fullConvN SA SB ((i₀ + j₀) * K + z) := convN_piece_le_full K i₀ j₀ z
          have hlt_full : (i₀ + j₀) * K + z < nOut * K := by
            have : i₀ + j₀ + 2 ≤ nOut := hij1
            nlinarith
          have hlt : (fullConvN SA SB ((i₀ + j₀) * K + z) : ℤ) < 2 ^ (W - 1) := hGuard _ hlt_full
          have hltZ : |convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) z| < 2 ^ (W - 1) :=
            hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt hlt)
          exact abs_lt.mp hltZ |> fun ⟨l, u⟩ => ⟨l.le, u⟩
        have hmul_hi : (splitChunkZ W K (mulZ (biasFast W K) (biasFast W (2 * K)) a b)).2 =
            encZ W K (fun m => convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) (K + m)) := by
          rw [biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28, ha, hb_spec.2,
            mulZ_eq hW hFi_in hGj_in hprod_bnd, splitChunkZ_eq hW hprod_bnd]
        let acc2 := listAddAtZ (biasFast W K) (i₀ + j₀ + 1) (splitChunkZ W K (mulZ (biasFast W K) (biasFast W (2 * K)) a b)).2 acc1
        have hacc2_len : acc2.length = nOut := by rw [listAddAtZ_len, hacc1_len]
        have hacc2_eq : ∀ c < nOut, acc2.getD c 0 = encZ W K (partialMulZ K nA nB nOut F G i₀ (j₀ + 1) c) := by
          intro c hc
          dsimp only [acc2]
          rw [listAddAtZ_getD, hacc1_len, hmul_hi]
          by_cases hcc : c = i₀ + j₀ + 1
          · subst hcc
            rw [if_pos ⟨hij1, rfl⟩, hacc1_eq _ hij1, biasFast_eq (by omega) hK28']
            have hne0 : ¬ (i₀ + j₀ = i₀ + j₀ + 1) := by omega
            have hstep : ∀ m, (partialMulZ K nA nB nOut F G i₀ j₀ (i₀ + j₀ + 1) m +
                if i₀ + j₀ = i₀ + j₀ + 1 then convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) m else 0) +
                convZ K (fun r => F (i₀ * K + r)) (fun s => G (j₀ * K + s)) (K + m) =
                partialMulZ K nA nB nOut F G i₀ (j₀ + 1) (i₀ + j₀ + 1) m := fun m => by
              rw [partialMulZ_step_add K nA nB nOut F G hi₀ hj₀B hij (i₀ + j₀ + 1) m,
                if_neg hne0, if_pos rfl, zero_add, add_zero]
            have hadd := addZ_eq hW (hacc1_in _ hij1) (fun m hm => hprod_bnd (K + m) (by omega))
              (fun m hm => by dsimp only; rw [hstep m]; exact hnext_bnd _ hij1 m hm)
            rw [hadd]
            exact congrArg (encZ W K) (funext hstep)
          · have hnot : ¬ (i₀ + j₀ + 1 < nOut ∧ c = i₀ + j₀ + 1) := fun h => hcc h.2
            rw [if_neg hnot, hacc1_eq c hc]
            refine congrArg (encZ W K) (funext fun m => by
              rw [partialMulZ_step_add K nA nB nOut F G hi₀ hj₀B hij c m]
              have hne : i₀ + j₀ + 1 ≠ c := fun h => hcc h.symm
              simp [hne])
        have hstep := ih (j₀ + 1) (by omega) hbs_rest acc2 hacc2_len hnext_bnd hacc2_eq
        simpa only [chunkMulZ_inner, if_pos hij, if_pos hij1] using hstep
      · have hacc1_eq' : ∀ c < nOut, acc1.getD c 0 = encZ W K (partialMulZ K nA nB nOut F G i₀ (j₀ + 1) c) := by
          intro c hc
          rw [hacc1_eq c hc]
          refine congrArg (encZ W K) (funext fun m => by
            rw [partialMulZ_step_add K nA nB nOut F G hi₀ hj₀B hij c m]
            have hne : i₀ + j₀ + 1 ≠ c := by omega
            simp [hne])
        have hstep := ih (j₀ + 1) (by omega) hbs_rest acc1 hacc1_len hnext_bnd hacc1_eq'
        simpa only [chunkMulZ_inner, if_pos hij, if_neg hij1] using hstep
    · have hnext_bnd : ∀ c < nOut, InBounds W K (partialMulZ K nA nB nOut F G i₀ (j₀ + 1) c) := by
        intro c hc m hm
        rw [partialMulZ_step_skip K nA nB nOut F G hij c m]
        exact hacc_bnd c hc m hm
      have hacc_eq' : ∀ c < nOut, acc.getD c 0 = encZ W K (partialMulZ K nA nB nOut F G i₀ (j₀ + 1) c) := by
        intro c hc
        rw [hacc_eq c hc]
        refine congrArg (encZ W K) (funext fun m => (partialMulZ_step_skip K nA nB nOut F G hij c m).symm)
      have hstep := ih (j₀ + 1) (by omega) hbs_rest acc hacc_len hnext_bnd hacc_eq'
      simpa only [chunkMulZ_inner, if_neg hij] using hstep

private theorem chunkMulZ_outer_eq {W K nOut nA nB : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {F G : ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, |F x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < nB * K, |G y| ≤ (SB y : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, nB * K ≤ y → SB y = 0)
    (hGuard : ∀ m < nOut * K, (fullConvN SA SB m : ℤ) < 2 ^ (W - 1))
    (i₀ : ℕ) (as bs : List ℕ) (has_len : i₀ + as.length = nA) (hbs_len : bs.length = nB)
    (has_get : ∀ i < as.length,
      (∀ r < K, |F ((i₀ + i) * K + r)| < (2 ^ (W - 1) : ℤ)) ∧
      as.getD i 0 = encZ W K (fun r => F ((i₀ + i) * K + r)))
    (hbs_get : ∀ j < bs.length,
      (∀ s < K, |G (j * K + s)| < (2 ^ (W - 1) : ℤ)) ∧
      bs.getD j 0 = encZ W K (fun s => G (j * K + s)))
    (acc : List ℕ) (hacc_len : acc.length = nOut)
    (hacc_bnd : ∀ c < nOut, InBounds W K (partialMulZ K nA nB nOut F G i₀ 0 c))
    (hacc_eq : ∀ c < nOut, acc.getD c 0 = encZ W K (partialMulZ K nA nB nOut F G i₀ 0 c)) :
    (chunkMulZ_outer W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ as bs acc).length = nOut ∧
    (∀ c < nOut, (chunkMulZ_outer W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ as bs acc).getD c 0 =
      encZ W K (partialMulZ K nA nB nOut F G nA 0 c)) := by
  induction as generalizing i₀ acc with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at has_len
    subst has_len
    exact ⟨hacc_len, hacc_eq⟩
  | cons a as ih =>
    simp only [List.length_cons] at has_len
    have hi₀A : i₀ < nA := by omega
    have ha_spec := has_get 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at ha_spec
    have hbs_get' : ∀ j < bs.length,
        (∀ s < K, |G ((0 + j) * K + s)| < (2 ^ (W - 1) : ℤ)) ∧
        bs.getD j 0 = encZ W K (fun s => G ((0 + j) * K + s)) := by
      simpa only [Nat.zero_add] using hbs_get
    have hinner := chunkMulZ_inner_eq hW hK hK28 hFSA hGSB hSA0 hSB0 hGuard hi₀A
      ha_spec.1 a ha_spec.2 0 bs (by omega) hbs_get' acc hacc_len hacc_bnd hacc_eq
    have hshift_eq : ∀ c m, partialMulZ K nA nB nOut F G (i₀ + 1) 0 c m =
        partialMulZ K nA nB nOut F G i₀ nB c m := by
      intro c m
      unfold partialMulZ
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hjB : j < nB := mem_range.mp hj
      have heqv : partialPairOk nOut (i₀ + 1) 0 i j ↔ partialPairOk nOut i₀ nB i j := by
        unfold partialPairOk; omega
      simp [heqv]
    have has_rest : ∀ i < as.length,
        (∀ r < K, |F ((i₀ + 1 + i) * K + r)| < (2 ^ (W - 1) : ℤ)) ∧
        as.getD i 0 = encZ W K (fun r => F ((i₀ + 1 + i) * K + r)) := fun i hi => by
      have h := has_get (i + 1) (Nat.succ_lt_succ hi)
      simpa only [List.getD_cons_succ, show i₀ + (i + 1) = i₀ + 1 + i by omega] using h
    have hbnd' : ∀ c < nOut, InBounds W K (partialMulZ K nA nB nOut F G (i₀ + 1) 0 c) :=
      fun c hc m hm => by rw [hshift_eq c m]; exact hinner.2.1 c hc m hm
    have heq' : ∀ c < nOut,
        (chunkMulZ_inner W K nOut (biasFast W K) (biasFast W (2 * K)) i₀ a 0 bs acc).getD c 0 =
          encZ W K (partialMulZ K nA nB nOut F G (i₀ + 1) 0 c) := fun c hc => by
      rw [hinner.2.2 c hc]
      exact congrArg (encZ W K) (funext fun m => (hshift_eq c m).symm)
    exact ih (i₀ + 1) (by omega) has_rest _ hinner.1 hbnd' heq'

theorem chunkMulZ_eq {W K nOut : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as bs : List ℕ} {F G : ℕ → ℤ} {SA SB : ℕ → ℕ}
    (has : ∀ i < as.length,
      (∀ r < K, |F (i * K + r)| < (2 ^ (W - 1) : ℤ)) ∧
      as.getD i 0 = encZ W K (fun r => F (i * K + r)))
    (hbs : ∀ j < bs.length,
      (∀ s < K, |G (j * K + s)| < (2 ^ (W - 1) : ℤ)) ∧
      bs.getD j 0 = encZ W K (fun s => G (j * K + s)))
    (hFSA : ∀ x < as.length * K, |F x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < bs.length * K, |G y| ≤ (SB y : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → G y = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, bs.length * K ≤ y → SB y = 0)
    (hGuard : ∀ m < nOut * K, (fullConvN SA SB m : ℤ) < 2 ^ (W - 1)) :
    ∀ c < nOut, (chunkMulZ W K nOut as bs).getD c 0 =
      encZ W K (fun m => fullConvZ F G (c * K + m)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have hinit_zero : ∀ c m, partialMulZ K as.length bs.length nOut F G 0 0 c m = 0 := by
    intro c m
    unfold partialMulZ partialPairOk
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    simp
  have hinit_bnd : ∀ c < nOut, InBounds W K (partialMulZ K as.length bs.length nOut F G 0 0 c) :=
    fun c _ m _ => by
      rw [hinit_zero c m]
      have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
      exact ⟨by linarith, hpos⟩
  have hinit_eq : ∀ c < nOut, (List.replicate nOut (biasFast W K)).getD c 0 =
      encZ W K (partialMulZ K as.length bs.length nOut F G 0 0 c) := by
    intro c hc
    rw [biasFast_eq (by omega) hK28', bias_eq W K (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hc, ↓reduceIte, Option.getD_some]
    rw [encZ]
    refine pack_congr W K fun m _ => ?_
    rw [hinit_zero c m, zero_add]
    exact (Int.toNat_natCast (2 ^ (W - 1))).symm
  have hout := chunkMulZ_outer_eq hW hK hK28 hFSA hGSB hSA0 hSB0 hGuard 0 as bs
    (Nat.zero_add _) rfl (by simpa only [Nat.zero_add] using has) hbs
    (List.replicate nOut (biasFast W K)) (List.length_replicate ..) hinit_bnd hinit_eq
  intro c hc
  change (chunkMulZ_outer W K nOut (biasFast W K) (biasFast W (2 * K)) 0 as bs
    (List.replicate nOut (biasFast W K))).getD c 0 = _
  rw [hout.2 c hc, encZ, encZ]
  refine pack_congr W K fun m hm => ?_
  have heq : partialMulZ K as.length bs.length nOut F G as.length 0 c m = fullConvZ F G (c * K + m) := by
    rw [fullConvZ_chunk hK hF0 hG0 c m hm]
    unfold partialMulZ partialPairOk
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have hiA : i < as.length := mem_range.mp hi
    by_cases h1 : i + j = c
    · have hp : (i < as.length ∨ i = as.length ∧ j < 0) ∧ i + j < nOut := ⟨Or.inl hiA, by omega⟩
      rw [if_pos hp]
    · by_cases h2 : i + j + 1 = c
      · have hp : (i < as.length ∨ i = as.length ∧ j < 0) ∧ i + j < nOut := ⟨Or.inl hiA, by omega⟩
        rw [if_pos hp]
      · simp only [h1, h2, ↓reduceIte, add_zero, ite_self]
  rw [heq]

/-! ## Chunked Vector Negacyclic Multiplication (`chunkNegConv`) -/

def listVecAddAtZ (b idx : ℕ) (val : List ℕ) (xs : List (List ℕ)) : List (List ℕ) :=
  if idx < xs.length then xs.set idx (listAddZ b (xs.getD idx []) val) else xs

theorem listVecAddAtZ_len (b idx : ℕ) (val : List ℕ) (xs : List (List ℕ)) :
    (listVecAddAtZ b idx val xs).length = xs.length := by
  unfold listVecAddAtZ
  split_ifs <;> simp

theorem listVecAddAtZ_getD (b idx : ℕ) (val : List ℕ) (xs : List (List ℕ)) (c : ℕ) :
    (listVecAddAtZ b idx val xs).getD c [] =
      if idx < xs.length ∧ c = idx then listAddZ b (xs.getD idx []) val else xs.getD c [] := by
  unfold listVecAddAtZ
  by_cases hi : idx < xs.length
  · rw [if_pos hi]
    by_cases hci : c = idx
    · subst hci
      simp only [hi, and_self, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_self hi,
        Option.getD_some]
    · simp only [hi, hci, and_false, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm hci)]
  · rw [if_neg hi, if_neg (by intro h; exact hi h.1)]


/-! ## Upper-Triangular Chunked 1D Squaring (`chunkSqZ`) -/

def chunkSqZ_diag (W K nOut bK b2K idx a : ℕ) (acc : List ℕ) : List ℕ :=
  if 2 * idx < nOut then
    let sp := splitChunkZ W K (sqZ bK b2K a)
    let acc1 := listAddAtZ bK (2 * idx) sp.1 acc
    if 2 * idx + 1 < nOut then listAddAtZ bK (2 * idx + 1) sp.2 acc1 else acc1
  else acc

theorem chunkSqZ_diag_len (W K nOut bK b2K idx a : ℕ) (acc : List ℕ) :
    (chunkSqZ_diag W K nOut bK b2K idx a acc).length = acc.length := by
  unfold chunkSqZ_diag
  split_ifs <;> simp [listAddAtZ_len]

def chunkSqZ_off (W K nOut bK b2K i a : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], acc => acc
  | j, b :: bs, acc =>
    let acc' :=
      if i + j < nOut then
        let sp := splitChunkZ W K (mulZ bK b2K a b)
        let acc1 := listAddAtZ bK (i + j) sp.1 acc
        let acc2 := listAddAtZ bK (i + j) sp.1 acc1
        if i + j + 1 < nOut then
          let acc3 := listAddAtZ bK (i + j + 1) sp.2 acc2
          listAddAtZ bK (i + j + 1) sp.2 acc3
        else acc2
      else acc
    chunkSqZ_off W K nOut bK b2K i a (j + 1) bs acc'

theorem chunkSqZ_off_len (W K nOut bK b2K i a j₀ : ℕ) (bs acc : List ℕ) :
    (chunkSqZ_off W K nOut bK b2K i a j₀ bs acc).length = acc.length := by
  induction bs generalizing j₀ acc with
  | nil => simp [chunkSqZ_off]
  | cons b bs ih =>
    dsimp only [chunkSqZ_off]
    rw [ih]
    split_ifs <;> simp [listAddAtZ_len]

def chunkSqZ_outer (W K nOut bK b2K : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], acc => acc
  | i, a :: as, acc =>
    let acc1 := chunkSqZ_diag W K nOut bK b2K i a acc
    let acc2 := chunkSqZ_off W K nOut bK b2K i a (i + 1) as acc1
    chunkSqZ_outer W K nOut bK b2K (i + 1) as acc2

theorem chunkSqZ_outer_len (W K nOut bK b2K i₀ : ℕ) (as acc : List ℕ) :
    (chunkSqZ_outer W K nOut bK b2K i₀ as acc).length = acc.length := by
  induction as generalizing i₀ acc with
  | nil => simp [chunkSqZ_outer]
  | cons a as ih =>
    dsimp only [chunkSqZ_outer]
    rw [ih, chunkSqZ_off_len, chunkSqZ_diag_len]

def chunkSqZ (W K nOut : ℕ) (as : List ℕ) : List ℕ :=
  let bK := biasFast W K
  let b2K := biasFast W (2 * K)
  chunkSqZ_outer W K nOut bK b2K 0 as (List.replicate nOut bK)

theorem chunkSqZ_len (W K nOut : ℕ) (as : List ℕ) :
    (chunkSqZ W K nOut as).length = nOut := by
  unfold chunkSqZ
  rw [chunkSqZ_outer_len, List.length_replicate]

def upperMult (i j : ℕ) : ℤ :=
  if i = j then 1 else if i < j then 2 else 0

def sqPairWeight (i₀ j₀ i j : ℕ) : ℤ :=
  if i < i₀ then upperMult i j
  else if i = i₀ ∧ i₀ ≤ j ∧ j < j₀ then upperMult i j
  else 0

theorem sqPairWeight_le_upper (i₀ j₀ i j : ℕ) :
    0 ≤ sqPairWeight i₀ j₀ i j ∧ sqPairWeight i₀ j₀ i j ≤ upperMult i j := by
  unfold sqPairWeight upperMult
  split_ifs <;> omega

private theorem sqPairWeight_step {i₀ j₀ : ℕ} (hj₀ : i₀ ≤ j₀) (i j : ℕ) :
    sqPairWeight i₀ (j₀ + 1) i j =
      sqPairWeight i₀ j₀ i j + if i = i₀ ∧ j = j₀ then upperMult i₀ j₀ else 0 := by
  unfold sqPairWeight
  split_ifs <;> simp_all <;> omega

theorem sum_sqPairWeight_step {nA i₀ j₀ : ℕ} (hi₀ : i₀ < nA) (hj₀ : i₀ ≤ j₀) (hj₀n : j₀ < nA)
    (T : ℕ → ℕ → ℤ) :
    ∑ i ∈ range nA, ∑ j ∈ range nA, sqPairWeight i₀ (j₀ + 1) i j * T i j =
      (∑ i ∈ range nA, ∑ j ∈ range nA, sqPairWeight i₀ j₀ i j * T i j) +
      upperMult i₀ j₀ * T i₀ j₀ := by
  have h1 : (∑ i ∈ range nA, ∑ j ∈ range nA, sqPairWeight i₀ (j₀ + 1) i j * T i j) =
      ∑ i ∈ range nA, ∑ j ∈ range nA,
        (sqPairWeight i₀ j₀ i j * T i j + (if i = i₀ ∧ j = j₀ then upperMult i₀ j₀ * T i₀ j₀ else 0)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sqPairWeight_step hj₀ i j, add_mul]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; rfl
    · simp
  rw [h1]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (mem_range.mpr hj₀n) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by simp [hi]
  · intro h; exact absurd (mem_range.mpr hi₀) h


end Ap2PowCoordEngine
end
