import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1A
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.BpAll
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0B1s0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0B2s0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0S34Base
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0S34s0A
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0S34s0B
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0S34s0C
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0S34s0D
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0S34s0E
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0S34s0F

noncomputable section
namespace Ap2PowK0Ends0
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1A Ap2PowBpAll Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

private theorem getD_singleton_zero {α : Type*} (x d : α) : ([x] : List α).getD 0 d = x := rfl
private theorem getD_pair_zero {α : Type*} (a b d : α) : ([a, b] : List α).getD 0 d = a := rfl
private theorem getD_pair_one {α : Type*} (a b d : α) : ([a, b] : List α).getD 1 d = b := rfl
private theorem getD_triple_0 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 0 d = a := rfl
private theorem getD_triple_1 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 1 d = b := rfl
private theorem getD_triple_2 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 2 d = c := rfl
private theorem getD_quad_0 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 0 d = a := rfl
private theorem getD_quad_1 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 1 d = b := rfl
private theorem getD_quad_2 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 2 d = c := rfl
private theorem getD_quad_3 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 3 d = e := rfl
private theorem getD_5_0 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 0 d = a0 := rfl
private theorem getD_5_1 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 1 d = a1 := rfl
private theorem getD_5_2 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 2 d = a2 := rfl
private theorem getD_5_3 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 3 d = a3 := rfl
private theorem getD_5_4 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 4 d = a4 := rfl
private theorem getD_6_0 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 0 d = a0 := rfl
private theorem getD_6_1 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 1 d = a1 := rfl
private theorem getD_6_2 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 2 d = a2 := rfl
private theorem getD_6_3 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 3 d = a3 := rfl
private theorem getD_6_4 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 4 d = a4 := rfl
private theorem getD_6_5 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 5 d = a5 := rfl
private theorem getD_7_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 0 d = a0 := rfl
private theorem getD_7_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 1 d = a1 := rfl
private theorem getD_7_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 2 d = a2 := rfl
private theorem getD_7_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 3 d = a3 := rfl
private theorem getD_7_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 4 d = a4 := rfl
private theorem getD_7_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 5 d = a5 := rfl
private theorem getD_7_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 6 d = a6 := rfl
private theorem getD_8_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 0 d = a0 := rfl
private theorem getD_8_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 1 d = a1 := rfl
private theorem getD_8_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 2 d = a2 := rfl
private theorem getD_8_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 3 d = a3 := rfl
private theorem getD_8_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 4 d = a4 := rfl
private theorem getD_8_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 5 d = a5 := rfl
private theorem getD_8_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 6 d = a6 := rfl
private theorem getD_8_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 7 d = a7 := rfl
private theorem sum_map_range_two (f : ℕ → ℕ) : ((List.range 2).map f).sum = f 0 + f 1 := by simp [List.range_succ]
private theorem map_range_getD {α : Type*} (n c : ℕ) (f : ℕ → α) (d : α) (hc : c < n) :
    ((List.range n).map f).getD c d = f c := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]

section
open Ap2PowMomentLaw Ap2PowIntPoly Ap2PowGroupFFT Ap2PowCoordTransform

private theorem coarsenTruncChunkZ_comp2 {r1 Kout2 lim1 lim2 c : ℕ}
    (hr1 : 1 ≤ r1) (hK28 : 2 ^ (r1 + 1) * Kout2 < 2 ^ 28)
    (hlim : 4 * lim2 ≤ lim1)
    {f : ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B) (hSB : ((2 ^ (r1 + 2) : ℕ) : ℤ) * B < (2 ^ 43 : ℤ))
    (hf : ∀ j < 2 ^ (r1 + 2) * Kout2, |f j| ≤ B) :
    Ap2PowCoordEngine.coarsenTruncChunkZ 2 44 Kout2 lim2 c
      (Ap2PowCoordEngine.coarsenTruncChunkZ r1 44 (4 * Kout2) lim1 c (encZ 44 (2 ^ (r1 + 2) * Kout2) f)) =
    Ap2PowCoordEngine.coarsenTruncChunkZ (r1 + 2) 44 Kout2 lim2 c (encZ 44 (2 ^ (r1 + 2) * Kout2) f) := by
  unfold Ap2PowCoordEngine.coarsenTruncChunkZ
  dsimp only
  rw [Ap2PowSignedOps.applyCoarsenPlan_eq, Ap2PowSignedOps.applyCoarsenPlan_eq, Ap2PowSignedOps.applyCoarsenPlan_eq]
  have hr1_pow : 2 ^ (r1 + 2) * Kout2 = 2 ^ r1 * (4 * Kout2) := by rw [pow_add]; ring
  have hK28_1 : 2 ^ (r1 - 1) * (4 * Kout2) < 2 ^ 28 := by
    have heq : 2 ^ (r1 - 1) * (4 * Kout2) = 2 ^ (r1 + 1) * Kout2 := by
      rw [show r1 + 1 = (r1 - 1) + 2 by omega, pow_add]; ring
    omega
  have hSB1 : ((2 ^ r1 : ℕ) : ℤ) * B < (2 ^ 43 : ℤ) := by
    have hle : ((2 ^ r1 : ℕ) : ℤ) ≤ ((2 ^ (r1 + 2) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right hle hB) hSB
  have hf1 : ∀ j < 2 ^ r1 * (4 * Kout2), |f j| ≤ B := fun j hj => hf j (hr1_pow ▸ hj)
  have h1 := Ap2PowSignedOps.coarsenTruncChunkZ_eq (r := r1) (W := 44) (Kout := 4 * Kout2)
    (M := min (4 * Kout2) (lim1 - c * (4 * Kout2))) hr1 (by decide) (Nat.min_le_left _ _) hK28_1 hB hSB1 hf1
  rw [← hr1_pow] at h1
  rw [h1]
  let M1 := min (4 * Kout2) (lim1 - c * (4 * Kout2))
  let M2 := min Kout2 (lim2 - c * Kout2)
  let g : ℕ → ℤ := fun i => if i < M1 then ∑ t ∈ range (2 ^ r1), f (2 ^ r1 * i + t) else 0
  have hB2_nn : (0 : ℤ) ≤ ((2 ^ r1 : ℕ) : ℤ) * B := mul_nonneg (Int.natCast_nonneg _) hB
  have hSB2 : ((2 ^ 2 : ℕ) : ℤ) * (((2 ^ r1 : ℕ) : ℤ) * B) < (2 ^ 43 : ℤ) := by
    have heq : ((2 ^ 2 : ℕ) : ℤ) * (((2 ^ r1 : ℕ) : ℤ) * B) = ((2 ^ (r1 + 2) : ℕ) : ℤ) * B := by
      push_cast; rw [pow_add]; ring
    rw [heq]; exact hSB
  have hg_le : ∀ i < 2 ^ 2 * Kout2, |g i| ≤ ((2 ^ r1 : ℕ) : ℤ) * B := by
    intro i hi
    dsimp only [g]
    split_ifs with him
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ t ∈ range (2 ^ r1), |f (2 ^ r1 * i + t)| ≤ B := by
        intro t ht
        have ht' := Finset.mem_range.mp ht
        refine hf _ ?_
        rw [hr1_pow]
        have : 2 ^ r1 * i + t < 2 ^ r1 * (i + 1) := by rw [Nat.mul_succ]; omega
        have hi4 : i + 1 ≤ 4 * Kout2 := by change i < 4 * Kout2 at hi; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ hi4)
      calc ∑ t ∈ range (2 ^ r1), |f (2 ^ r1 * i + t)|
          ≤ ∑ _ ∈ range (2 ^ r1), B := Finset.sum_le_sum hterm
        _ = ((2 ^ r1 : ℕ) : ℤ) * B := by simp [mul_comm]
    · rw [abs_zero]; exact hB2_nn
  have hK28_2 : 2 ^ (2 - 1) * Kout2 < 2 ^ 28 := by
    have hle : 2 ^ (2 - 1) * Kout2 ≤ 2 ^ (r1 + 1) * Kout2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have h2 := Ap2PowSignedOps.coarsenTruncChunkZ_eq (r := 2) (W := 44) (Kout := Kout2)
    (M := M2) (by decide) (by decide) (Nat.min_le_left _ _) hK28_2 hB2_nn hSB2 hg_le
  rw [show (2 ^ 2 : ℕ) = 4 from rfl] at h2
  rw [show Ap2PowSignedOps.coarsenTruncChunkZ 2 44 Kout2 (min Kout2 (lim2 - c * Kout2))
        (encZ 44 (4 * Kout2) fun i => if i < min (4 * Kout2) (lim1 - c * (4 * Kout2)) then ∑ k ∈ range (2 ^ r1), f (2 ^ r1 * i + k) else 0) =
      encZ 44 Kout2 fun i => if i < M2 then ∑ k ∈ range (2 ^ 2), g (2 ^ 2 * i + k) else 0 from h2]
  have hK28_3 : 2 ^ ((r1 + 2) - 1) * Kout2 < 2 ^ 28 := by
    simpa [Nat.add_sub_cancel] using hK28
  have h3 := Ap2PowSignedOps.coarsenTruncChunkZ_eq (r := r1 + 2) (W := 44) (Kout := Kout2)
    (M := M2) (by omega) (by decide) (Nat.min_le_left _ _) hK28_3 hB hSB hf
  rw [h3]
  unfold encZ
  refine pack_congr 44 Kout2 fun j hj => ?_
  dsimp only
  congr 2
  by_cases hjM : j < M2
  · simp only [hjM, ↓reduceIte]
    have hj_lim : j < lim2 - c * Kout2 := lt_of_lt_of_le hjM (Nat.min_le_right _ _)
    have hsplit : ∀ m : ℕ, (∑ v ∈ range m, ∑ t ∈ range (2 ^ r1), f (2 ^ (r1 + 2) * j + (2 ^ r1 * v + t))) =
        ∑ u ∈ range (2 ^ r1 * m), f (2 ^ (r1 + 2) * j + u) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
    have hs4 : 2 ^ r1 * 4 = 2 ^ (r1 + 2) := by rw [pow_add]; ring
    have hc4 : c * (4 * Kout2) = 4 * (c * Kout2) := by ring
    have hsum_eq : (∑ v ∈ range (2 ^ 2), g (2 ^ 2 * j + v)) =
        ∑ v ∈ range 4, ∑ t ∈ range (2 ^ r1), f (2 ^ (r1 + 2) * j + (2 ^ r1 * v + t)) := by
      rw [show (2 ^ 2 : ℕ) = 4 from rfl]
      apply Finset.sum_congr rfl
      intro v hv
      have hv4 : v < 4 := Finset.mem_range.mp hv
      have hv_M1 : 4 * j + v < M1 := by
        dsimp only [M1]
        refine lt_min (by omega) ?_
        omega
      dsimp only [g]
      simp only [hv_M1, ↓reduceIte]
      apply Finset.sum_congr rfl
      intro t _
      have ha : 2 ^ r1 * (4 * j + v) + t = 2 ^ (r1 + 2) * j + (2 ^ r1 * v + t) := by
        rw [pow_add]; ring
      rw [ha]
    rw [hsum_eq, hsplit 4, hs4]
  · simp only [hjM, ↓reduceIte]

private theorem b4_chunk_co16_of_co4_0 {k σ c : ℕ} (hk : k ≤ 4)
    (hc : c < nChunks (Kchunk k / 16) (limStage k 6))
    (hS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28)
    {b4 : List ℕ} (hb4 : BlockStage0 k σ 4 b4) :
    Ap2PowCoordEngine.coarsenTruncChunkZ 2 44 (Kchunk k / 16) (limStage k 6) c
      (Ap2PowCoordEngine.coarsenTruncChunkZ 2 44 (Kchunk k / 4) (limStage k 5) c (b4.getD c 0)) =
    Ap2PowCoordEngine.coarsenTruncChunkZ 4 44 (Kchunk k / 16) (limStage k 6) c (b4.getD c 0) := by
  have hp : 2 ^ (2 + 1) * (Kchunk k / 16) < 2 ^ 28 ∧ 4 * limStage k 6 ≤ limStage k 5 ∧
      nChunks (Kchunk k / 16) (limStage k 6) ≤ nOutStage k 4 ∧
      4 * (Kchunk k / 16) = Kchunk k / 4 ∧ 2 ^ 4 * (Kchunk k / 16) = KStage k 4 ∧
      ((2 ^ 4 : ℕ) : ℤ) * (2 ^ 28 : ℤ) < (2 ^ 43 : ℤ) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp with ⟨hK28, hlim, hn46, h4K, h16K, hSB⟩
  let F : ℕ → ℤ := fun i => truncFnZ (limS k 4) (fwdBlock k σ 0 (resStageFn k 4) 0) (c * (2 ^ 4 * (Kchunk k / 16)) + i)
  have hb : b4.getD c 0 = encZ 44 (2 ^ 4 * (Kchunk k / 16)) F := by
    have hc4 : c < nOutStage k 4 := lt_of_lt_of_le hc hn46
    simpa only [F, h16K] using hb4.2 c hc4
  have hF : ∀ j < 2 ^ 4 * (Kchunk k / 16), |F j| ≤ (2 ^ 28 : ℤ) := fun j _ =>
    (stage_entry_lt28 hk (by decide) (by decide) (Nat.zero_le k) hS4 0 (by decide) (limS k 4) _ le_rfl).le
  rw [hb]
  have hc' := coarsenTruncChunkZ_comp2 (r1 := 2) (Kout2 := Kchunk k / 16) (lim1 := limStage k 5) (lim2 := limStage k 6) (c := c)
    (by decide) hK28 hlim (by norm_num) hSB hF
  rw [h4K] at hc'; exact hc'

private theorem b4_chunk_co64_of_co16_0 {k σ c : ℕ} (hk : k ≤ 4)
    (hc : c < nChunks (Kchunk k / 64) (limStage k 7))
    (hS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28)
    {b4 : List ℕ} (hb4 : BlockStage0 k σ 4 b4) :
    Ap2PowCoordEngine.coarsenTruncChunkZ 2 44 (Kchunk k / 64) (limStage k 7) c
      (Ap2PowCoordEngine.coarsenTruncChunkZ 4 44 (Kchunk k / 16) (limStage k 6) c (b4.getD c 0)) =
    Ap2PowCoordEngine.coarsenTruncChunkZ 6 44 (Kchunk k / 64) (limStage k 7) c (b4.getD c 0) := by
  have hp : 2 ^ (4 + 1) * (Kchunk k / 64) < 2 ^ 28 ∧ 4 * limStage k 7 ≤ limStage k 6 ∧
      nChunks (Kchunk k / 64) (limStage k 7) ≤ nOutStage k 4 ∧
      4 * (Kchunk k / 64) = Kchunk k / 16 ∧ 2 ^ 6 * (Kchunk k / 64) = KStage k 4 ∧
      ((2 ^ 6 : ℕ) : ℤ) * (2 ^ 28 : ℤ) < (2 ^ 43 : ℤ) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp with ⟨hK28, hlim, hn47, h4K, h64K, hSB⟩
  let F : ℕ → ℤ := fun i => truncFnZ (limS k 4) (fwdBlock k σ 0 (resStageFn k 4) 0) (c * (2 ^ 6 * (Kchunk k / 64)) + i)
  have hb : b4.getD c 0 = encZ 44 (2 ^ 6 * (Kchunk k / 64)) F := by
    have hc4 : c < nOutStage k 4 := lt_of_lt_of_le hc hn47
    simpa only [F, h64K] using hb4.2 c hc4
  have hF : ∀ j < 2 ^ 6 * (Kchunk k / 64), |F j| ≤ (2 ^ 28 : ℤ) := fun j _ =>
    (stage_entry_lt28 hk (by decide) (by decide) (Nat.zero_le k) hS4 0 (by decide) (limS k 4) _ le_rfl).le
  rw [hb]
  have hc' := coarsenTruncChunkZ_comp2 (r1 := 4) (Kout2 := Kchunk k / 64) (lim1 := limStage k 6) (lim2 := limStage k 7) (c := c)
    (by decide) hK28 hlim (by norm_num) hSB hF
  rw [h4K] at hc'; exact hc'

private theorem b4_co256_of_co64_0 {k : ℕ} (hk : k ≤ 4)
    (hS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28)
    {b4 : List ℕ} (hb4 : BlockStage0 k 0 4 b4) :
    Ap2PowCoordEngine.coarsenTruncChunkZ 2 44 (Kchunk k / 256) (limStage k 8) 0
      (Ap2PowCoordEngine.coarsenTruncChunkZ 6 44 (Kchunk k / 64) (limStage k 7) 0 (b4.getD 0 0)) =
    Ap2PowCoordEngine.coarsenTruncChunkZ 8 44 (Kchunk k / 256) (limStage k 8) 0 (b4.getD 0 0) := by
  have hp : 2 ^ (6 + 1) * (Kchunk k / 256) < 2 ^ 28 ∧ 4 * limStage k 8 ≤ limStage k 7 ∧
      0 < nOutStage k 4 ∧
      4 * (Kchunk k / 256) = Kchunk k / 64 ∧ 2 ^ 8 * (Kchunk k / 256) = KStage k 4 ∧
      ((2 ^ 8 : ℕ) : ℤ) * (2 ^ 28 : ℤ) < (2 ^ 43 : ℤ) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp with ⟨hK28, hlim, h0, h4K, h256K, hSB⟩
  let F : ℕ → ℤ := fun i => truncFnZ (limS k 4) (fwdBlock k 0 0 (resStageFn k 4) 0) (0 * (2 ^ 8 * (Kchunk k / 256)) + i)
  have hb0 : b4.getD 0 0 = encZ 44 (2 ^ 8 * (Kchunk k / 256)) F := by
    simpa only [F, h256K] using hb4.2 0 h0
  have hF : ∀ j < 2 ^ 8 * (Kchunk k / 256), |F j| ≤ (2 ^ 28 : ℤ) := fun j _ =>
    (stage_entry_lt28 hk (by decide) (by decide) (Nat.zero_le k) hS4 0 (by decide) (limS k 4) _ le_rfl).le
  rw [hb0]
  have hc' := coarsenTruncChunkZ_comp2 (r1 := 6) (Kout2 := Kchunk k / 256) (lim1 := limStage k 7) (lim2 := limStage k 8) (c := 0)
    (by decide) hK28 hlim (by norm_num) hSB hF
  rw [h4K] at hc'; exact hc'
end

private theorem isEmpty_cons {α : Type*} (a : α) (as : List α) : (a :: as).isEmpty = false := rfl

private theorem add_add_zero_eq {a b c d z : ℕ} (hz : z = 0) (h1 : a = c) (h2 : b = d) :
    a + b = c + (d + z) := by rw [hz, h1, h2, Nat.add_zero]

private theorem list_append2_len {α : Type*} (pre : List α) (x8 x9 : α) :
    (pre ++ [x8, x9]).length = pre.length + 2 := by simp

private theorem list_append2_getD_lt {α : Type*} (pre : List α) (x8 x9 d : α) {c : ℕ}
    (hc : c < pre.length) : (pre ++ [x8, x9]).getD c d = pre.getD c d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hc]

private theorem list_append2_getD_0 {α : Type*} (pre : List α) (x8 x9 d : α) {n : ℕ}
    (hlen : pre.length = n) : (pre ++ [x8, x9]).getD n d = x8 := by
  simp [List.getD_eq_getElem?_getD, hlen]

private theorem list_append2_getD_1 {α : Type*} (pre : List α) (x8 x9 d : α) {n : ℕ}
    (hlen : pre.length = n) : (pre ++ [x8, x9]).getD (n + 1) d = x9 := by
  simp [List.getD_eq_getElem?_getD, hlen]

private theorem truncChunksZ_append2 (W K lim : ℕ) (pre : List ℕ) (x8 x9 : ℕ)
    (hpre : pre.length = 8) (hnot8 : ¬ (8 * K < lim)) (hnot9 : ¬ (9 * K < lim)) :
    truncChunksZ W K lim (pre ++ [x8, x9]) = truncChunksZ W K lim pre := by
  have hfull : (pre ++ [x8, x9]).length = 10 := by simp [hpre]
  unfold truncChunksZ
  rw [hfull, hpre, show List.range 10 = List.range 8 ++ [8, 9] by decide]
  rw [List.zip_append (by rw [hpre, List.length_range])]
  rw [List.filterMap_append]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, List.filterMap_nil,
    hnot8, hnot9, ite_false, List.append_nil]

private theorem coarsenTruncListZ_append2 (r W Kout lim : ℕ) (pre : List ℕ) (x8 x9 : ℕ)
    (hpre : pre.length = 8) (hn : nChunks Kout lim = 4) :
    coarsenTruncListZ r W Kout lim (pre ++ [x8, x9]) = coarsenTruncListZ r W Kout lim pre := by
  have hfull : (pre ++ [x8, x9]).length = 10 := by simp [hpre]
  unfold coarsenTruncListZ
  rw [hpre, hfull, hn, show min 10 4 = 4 from rfl, show min 8 4 = 4 from rfl]
  refine List.map_congr_left fun c hc => ?_
  have hc' : c < 4 := List.mem_range.mp hc
  rw [list_append2_getD_lt pre x8 x9 0 (by omega)]

section
open Ap2PowDilate Ap2PowMomentLaw

private theorem packed_of_lt (w n x : ℕ) (hx : x < 2 ^ (w * n)) :
    packed w n (fun i => (x >>> (w * i)) % 2 ^ w) = x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.mul_zero, pow_zero] at hx
    have h0 : x = 0 := by omega
    subst h0; simp [packed, word]
  | succ n ih =>
    have hpow : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by rw [Nat.mul_succ, pow_add, Nat.mul_comm]
    have hdiv : x / 2 ^ w < 2 ^ (w * n) := Nat.div_lt_of_lt_mul (hpow ▸ hx)
    have h1 : x = x % 2 ^ w + 2 ^ w * (x / 2 ^ w) := (Nat.mod_add_div x (2 ^ w)).symm
    have hsp := Ap2PowWords.split (2 ^ w) 1 n (fun i => (x >>> (w * i)) % 2 ^ w)
    rw [show 1 + n = n + 1 by omega] at hsp
    change word (2 ^ w) (n + 1) _ = x
    rw [hsp]
    have hhead : word (2 ^ w) 1 (fun i => (x >>> (w * i)) % 2 ^ w) = x % 2 ^ w := by simp [word]
    have htail : word (2 ^ w) n (fun i => (x >>> (w * (1 + i))) % 2 ^ w) = x / 2 ^ w := by
      have heq : (fun i => (x >>> (w * (1 + i))) % 2 ^ w) = (fun i => ((x / 2 ^ w) >>> (w * i)) % 2 ^ w) := by
        funext i
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
          show w * (1 + i) = w + w * i by ring]
      rw [heq]; exact ih (x / 2 ^ w) hdiv
    rw [hhead, htail, pow_one]; exact h1.symm

private def compact480to240_chunks (d m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, z =>
    let piece := z % (1 <<< (480 * m))
    compactFast d 480 240 piece + (compact480to240_chunks d m n (z >>> (480 * m)) <<< (240 * m))

private theorem compact480to240_chunks_eq (d m n : ℕ) (hm : m ≤ 2 ^ d) (f : ℕ → ℕ)
    (hf : Fits 240 (n * m) f) :
    compact480to240_chunks d m n (packed 480 (n * m) f) = packed 240 (n * m) f := by
  induction n generalizing f with
  | zero => simp [compact480to240_chunks, packed, word]
  | succ n ih =>
    have hnm : (n + 1) * m = m + n * m := by ring
    have hf1 : Fits 240 m f := fun i hi => hf i (by omega)
    have hf1_480 : Fits 480 m f := fun i hi => lt_trans (hf1 i hi) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 240 < 480))
    have hf2 : Fits 240 (n * m) (fun i => f (m + i)) := fun i hi => hf (m + i) (by omega)
    have hsp480 := Ap2PowWords.split (2 ^ 480) m (n * m) f
    have hsp240 := Ap2PowWords.split (2 ^ 240) m (n * m) f
    have hlt : word (2 ^ 480) m f < (2 ^ 480) ^ m := by
      rw [← pow_mul]; exact packed_lt 480 m f hf1_480
    have hmod : packed 480 (m + n * m) f % (1 <<< (480 * m)) = packed 480 m f := by
      change word (2 ^ 480) (m + n * m) f % (1 <<< (480 * m)) = word (2 ^ 480) m f
      rw [hsp480, Nat.one_shiftLeft, pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : packed 480 (m + n * m) f >>> (480 * m) = packed 480 (n * m) (fun i => f (m + i)) := by
      rw [Nat.shiftRight_eq_div_pow]
      change word (2 ^ 480) (m + n * m) f / 2 ^ (480 * m) = _
      rw [hsp480, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos 480)),
        Nat.div_eq_of_lt hlt, Nat.zero_add]
    rw [hnm, compact480to240_chunks]
    change compactFast d 480 240 (packed 480 (m + n * m) f % (1 <<< (480 * m))) +
        compact480to240_chunks d m n (packed 480 (m + n * m) f >>> (480 * m)) <<< (240 * m) =
      packed 240 (m + n * m) f
    rw [hmod, hdiv, compactFast_eq _ _ _ _ (by decide), compact_n (by decide) (by decide) hm f hf1, ih _ hf2]
    rw [Nat.shiftLeft_eq]
    change word (2 ^ 240) m f + word (2 ^ 240) (n * m) (fun i => f (m + i)) * 2 ^ (240 * m) = word (2 ^ 240) (m + n * m) f
    rw [hsp240, pow_mul, Nat.mul_comm ((2 ^ 240) ^ m)]

private def fold4OneCompact8 (dc M z : ℕ) : ℕ × ℕ :=
  let m := (M + 7) / 8
  let (c8, d8) := foldFast (2 * M) z
  let h4 := oddsFast 240 M c8
  let y4 := evensFast 240 M c8 + h4
  let d4 := evensFast 240 M d8 + oddsFast 240 M d8 + 8 * h4
  let z240 := compact480to240_chunks dc m 8 (y4 + (d4 <<< 60))
  let o := onesFast 240 M
  let m60 := (o <<< 60) - o
  (z240 &&& m60, (z240 >>> 60) &&& m60)

private theorem fold4OneCompact8_eq_foldB {d dc M : ℕ}
    (hMd : M ≤ 2 ^ d) (hM26 : 8 * M < 2 ^ 28) (hm : (M + 7) / 8 ≤ 2 ^ dc)
    (win : ℕ) (hwin : win < 2 ^ (30 * (16 * M))) :
    fold4OneCompact8 dc M win = foldB 4 d M win := by
  let g : ℕ → ℕ := fun j => (win >>> (30 * j)) % 2 ^ 30
  have hg : Fits 30 (16 * M) g := fun j _ => Nat.mod_lt _ (by decide)
  have hpack : packed 30 (16 * M) g = win := packed_of_lt 30 (16 * M) win hwin
  rw [← hpack]
  have hfb := foldB_eq (b := 4) (d := d) (M := M) (by decide) hMd hM26 g hg
  rw [show (2 ^ 4 : ℕ) = 16 from rfl] at hfb
  rw [hfb]
  have hM28 : M < 2 ^ 28 := by omega
  have hff : foldFast (2 * M) (packed 30 (16 * M) g) =
      (packed 240 (2 * M) (cnt8 g), packed 240 (2 * M) (delta8 g)) := by
    have h := foldFast_eq (nb := 2 * M) (by omega) g (by simpa only [show 2 * (2 * (2 * (2 * M))) = 16 * M by ring] using hg)
    simpa only [show 2 * (2 * (2 * (2 * M))) = 16 * M by ring] using h
  have hfitc : Fits 240 (2 * M) (cnt8 g) := fun j hj => by
    have h0 := hg (8 * j) (by omega); have h1 := hg (8 * j + 1) (by omega)
    have h2 := hg (8 * j + 2) (by omega); have h3 := hg (8 * j + 3) (by omega)
    have h4 := hg (8 * j + 4) (by omega); have h5 := hg (8 * j + 5) (by omega)
    have h6 := hg (8 * j + 6) (by omega); have h7 := hg (8 * j + 7) (by omega)
    unfold cnt8; refine lt_of_lt_of_le ?_ (by norm_num : 8 * 2 ^ 30 ≤ 2 ^ 240); omega
  have hfitd : Fits 240 (2 * M) (delta8 g) := fun j hj => by
    have h1 := hg (8 * j + 1) (by omega); have h2 := hg (8 * j + 2) (by omega)
    have h3 := hg (8 * j + 3) (by omega); have h4 := hg (8 * j + 4) (by omega)
    have h5 := hg (8 * j + 5) (by omega); have h6 := hg (8 * j + 6) (by omega)
    have h7 := hg (8 * j + 7) (by omega)
    unfold delta8; refine lt_of_lt_of_le ?_ (by norm_num : 28 * 2 ^ 30 ≤ 2 ^ 240); omega
  let c16 : ℕ → ℕ := fun t => ∑ r ∈ range 16, g (16 * t + r)
  let d16 : ℕ → ℕ := fun t => ∑ r ∈ range 16, r * g (16 * t + r)
  have hc16_lt : Fits 60 M c16 := fun t ht => by
    have hle : c16 t ≤ ∑ _ ∈ range 16, (2 ^ 30 - 1) := Finset.sum_le_sum fun r hr => by
      have := hg (16 * t + r) (by have := Finset.mem_range.mp hr; omega); omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact lt_of_le_of_lt hle (by decide)
  have hd16_lt : Fits 60 M d16 := fun t ht => by
    have hle : d16 t ≤ ∑ _ ∈ range 16, (15 * 2 ^ 30) := Finset.sum_le_sum fun r hr => by
      have hr' := Finset.mem_range.mp hr
      have hgr := hg (16 * t + r) (by omega)
      exact Nat.mul_le_mul (by omega) hgr.le
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact lt_of_le_of_lt hle (by decide)
  have hcomb_lt : Fits 240 M (fun t => c16 t + d16 t * 2 ^ 60) := fun t ht => by
    have hc := hc16_lt t ht; have hd := hd16_lt t ht
    refine lt_of_lt_of_le ?_ (by norm_num : 2 ^ 60 + 2 ^ 60 * 2 ^ 60 ≤ 2 ^ 240)
    nlinarith
  let m := (M + 7) / 8
  have hMle : M ≤ 8 * m := by omega
  let combPad : ℕ → ℕ := fun t => if t < M then c16 t + d16 t * 2 ^ 60 else 0
  have hcombPad_lt : Fits 240 (8 * m) combPad := fun t _ => by
    dsimp only [combPad]; split_ifs with ht
    · exact hcomb_lt t ht
    · exact Nat.two_pow_pos _
  unfold fold4OneCompact8
  rw [hff]; dsimp only
  rw [evensFast_eq (by decide) hM28, oddsFast_eq (by decide) hM28,
    evensFast_eq (by decide) hM28, oddsFast_eq (by decide) hM28,
    evens_eq (by decide) _ hfitc, odds_eq (by decide) _ hfitc,
    evens_eq (by decide) _ hfitd, odds_eq (by decide) _ hfitd]
  rw [scale_pack, pack_add, pack_add, pack_add]
  have hy4 : packed 480 M (fun t => cnt8 g (2 * t) + cnt8 g (2 * t + 1)) = packed 480 M c16 :=
    pack_congr 480 M fun t _ => by simp only [c16, Finset.sum_range_succ, Finset.sum_range_zero, cnt8]; ring_nf
  have hd4 : packed 480 M (fun t => delta8 g (2 * t) + delta8 g (2 * t + 1) + 8 * cnt8 g (2 * t + 1)) = packed 480 M d16 :=
    pack_congr 480 M fun t _ => by simp only [d16, Finset.sum_range_succ, Finset.sum_range_zero, cnt8, delta8]; ring_nf
  rw [hy4, hd4, Nat.shiftLeft_eq, Nat.mul_comm (packed 480 M d16), scale_pack, pack_add]
  have hz_pack : packed 480 M (fun t => c16 t + 2 ^ 60 * d16 t) = packed 480 (8 * m) combPad := by
    rw [show packed 480 M (fun t => c16 t + 2 ^ 60 * d16 t) = packed 480 M (fun t => c16 t + d16 t * 2 ^ 60) from
      pack_congr 480 M fun t _ => by ring]
    exact (padded 480 M (8 * m) (fun t => c16 t + d16 t * 2 ^ 60) hMle).symm
  rw [hz_pack, compact480to240_chunks_eq dc m 8 hm combPad hcombPad_lt,
    padded 240 M (8 * m) (fun t => c16 t + d16 t * 2 ^ 60) hMle]
  have hm1 : (packed 240 M (fun t => c16 t + d16 t * 2 ^ 60)) &&& ((onesFast 240 M <<< 60) - onesFast 240 M) = packed 240 M c16 := by
    have hs := sliceFast_eq (w := 240) (n := M) (s := 0) (k := 60) (x := packed 240 M (fun t => c16 t + d16 t * 2 ^ 60)) (by decide) hM28
    unfold sliceFast at hs; dsimp only at hs; rw [Nat.shiftRight_zero] at hs
    rw [hs, slice_eq (by decide) 0 60 _ hcomb_lt (by decide)]
    exact pack_congr 240 M fun t ht => by
      rw [Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc16_lt t ht)]
  have hm2 : ((packed 240 M (fun t => c16 t + d16 t * 2 ^ 60)) >>> 60) &&& ((onesFast 240 M <<< 60) - onesFast 240 M) = packed 240 M d16 := by
    have hs := sliceFast_eq (w := 240) (n := M) (s := 60) (k := 60) (x := packed 240 M (fun t => c16 t + d16 t * 2 ^ 60)) (by decide) hM28
    unfold sliceFast at hs; dsimp only at hs
    rw [hs, slice_eq (by decide) 60 60 _ hcomb_lt (by decide)]
    exact pack_congr 240 M fun t ht => by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (hc16_lt t ht), Nat.zero_add, Nat.mod_eq_of_lt (hd16_lt t ht)]
  exact Prod.ext hm1 hm2

private def evalStageMom44SideSplitFast (k dc p : ℕ) (isHi : Bool) (low0F low1F winU : ℕ) : ℕ :=
  let s := stageStride p
  let N := NGrid k
  let W0F := stageW0 k p false
  let W0T := stageW0 k p true
  let AF := stageA k p false
  let AT := stageA k p true
  let delta := W0T - W0F
  let step := 16
  let len := step * (N - 1)
  let d := dGrid k
  let ones := onesFast 240 N
  if !isHi then
    let winF := winU % (1 <<< (30 * len))
    let (cntWF, delWF) := fold4OneCompact8 dc (N - 1) winF
    let c0F := (prefixW 240 (N - 1) cntWF) <<< 240
    let d0F := (prefixW 240 (N - 1) delWF) <<< 240
    let c1F := (prefixW 240 (N - 1) (fast d 240 cntWF)) <<< 240
    (AF * low0F + s * low1F) * ones + (AF + s * W0F) * c0F + s * d0F + (s * step) * c1F
  else
    let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
    let winT := (winU >>> (30 * delta)) % (1 <<< (30 * len))
    let (cntWT, delWT) := fold4OneCompact8 dc (N - 1) winT
    let c0T := (prefixW 240 (N - 1) cntWT) <<< 240
    let d0T := (prefixW 240 (N - 1) delWT) <<< 240
    let c1T := (prefixW 240 (N - 1) (fast d 240 cntWT)) <<< 240
    (AT * low0T + s * low1T) * ones + (AT + s * W0T) * c0T + s * d0T + (s * step) * c1T

private theorem evalStageMom44SideSplitFast_eq {k dc p : ℕ}
    (hk : k = 0 ∨ k = 1) (hp : p = 2 ∨ p = 3 ∨ p = 4)
    (hdc : (NGrid k - 1 + 7) / 8 ≤ 2 ^ dc)
    (isHi : Bool) (low0F low1F winU : ℕ) :
    evalStageMom44SideSplitFast k dc p isHi low0F low1F winU =
    evalStageMom44SideSplit k p isHi low0F low1F winU := by
  have hmod : ws k % stageStride p = 0 := by rcases hk with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> decide
  have hstep : ws k / stageStride p = 16 := by rcases hk with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> decide
  have hMd : NGrid k - 1 ≤ 2 ^ dGrid k := by rcases hk with rfl | rfl <;> decide
  have hM26 : 8 * (NGrid k - 1) < 2 ^ 28 := by rcases hk with rfl | rfl <;> decide
  have hb4 : (if (16 : ℕ) = 1 then 0 else if 16 = 2 then 1 else if 16 = 4 then 2 else if 16 = 8 then 3 else 4) = 4 := rfl
  unfold evalStageMom44SideSplitFast evalStageMom44SideSplit
  dsimp only
  simp only [hmod, ↓reduceIte, hstep, hb4]
  cases isHi
  · simp only [Bool.not_false, ↓reduceIte]
    rw [fold4OneCompact8_eq_foldB hMd hM26 hdc _ (by rw [Nat.one_shiftLeft]; exact Nat.mod_lt _ (Nat.two_pow_pos _))]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [fold4OneCompact8_eq_foldB hMd hM26 hdc _ (by rw [Nat.one_shiftLeft]; exact Nat.mod_lt _ (Nat.two_pow_pos _))]
end

private def streamChunk2TailLit (K W0 len c x : ℕ) : List ℕ :=
  let r := if c = W0 / K then lowSumsRem44 K W0 x else (0, 0)
  let seg := extractWinSeg44to30 K W0 len c x
  [r.1, r.2, seg]

private theorem streamChunk2TailLit_get0 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunk2TailLit K W0 len c x).getD 0 0 = (lowSumsRem44 K W0 x).1 := by
  unfold streamChunk2TailLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]

private theorem streamChunk2TailLit_get1 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunk2TailLit K W0 len c x).getD 1 0 = (lowSumsRem44 K W0 x).2 := by
  unfold streamChunk2TailLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private theorem streamChunk2TailLit_get2 (K W0 len c x : ℕ) :
    (streamChunk2TailLit K W0 len c x).getD 2 0 = extractWinSeg44to30 K W0 len c x := by
  unfold streamChunk2TailLit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private def streamChunk2Tail (k c x : ℕ) : List ℕ :=
  streamChunk2TailLit (KStage k 2) (stageW0 k 2 false) (evalStageMom44PairSplitLen k 2) c x

private theorem hlt28_0 :
    ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS 0 p, stageFn 0 p m < 2 ^ 28 :=
  fun p hp m hm => (scalar_bounds_all 0 (by decide)).stage_lt p (by clear hm; revert p hp; decide) m hm

private noncomputable def b2_c8 : ℕ :=
  truncChunkZ 44 (Kchunk 0) (limStage 0 2) 8 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 8)

private noncomputable def b2_c9 : ℕ :=
  truncChunkZ 44 (Kchunk 0) (limStage 0 2) 9 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 9)

private noncomputable def b2_full : List ℕ :=
  Ap2PowK0B2s0.b2_pre ++ [b2_c8, b2_c9]

private theorem b2_full_def : b2_full = Ap2PowK0B2s0.b2_pre ++ [b2_c8, b2_c9] := rfl

private theorem b2_full_len : b2_full.length = 10 := by
  rw [b2_full_def, list_append2_len, Ap2PowK0B2s0.b2_pre_len]

private theorem b2_trunc3_eq :
    truncChunksZ 44 (Kchunk 0) (limStage 0 3) b2_full =
    truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre := by
  rw [b2_full_def]
  exact truncChunksZ_append2 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre b2_c8 b2_c9 Ap2PowK0B2s0.b2_pre_len (by decide) (by decide)

private theorem b2_trunc4_eq :
    truncChunksZ 44 (Kchunk 0) (limStage 0 4) b2_full =
    truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre := by
  rw [b2_full_def]
  exact truncChunksZ_append2 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre b2_c8 b2_c9 Ap2PowK0B2s0.b2_pre_len (by decide) (by decide)

private theorem b2_co16_eq :
    coarsenTruncListZ 4 44 (Kchunk 0 / 16) (limStage 0 6) b2_full =
    coarsenTruncListZ 4 44 (Kchunk 0 / 16) (limStage 0 6) Ap2PowK0B2s0.b2_pre := by
  rw [b2_full_def]
  exact coarsenTruncListZ_append2 4 44 (Kchunk 0 / 16) (limStage 0 6) Ap2PowK0B2s0.b2_pre b2_c8 b2_c9 Ap2PowK0B2s0.b2_pre_len (by decide)

private noncomputable def b3_full : List ℕ :=
  [truncChunkZ 44 (Kchunk 0) (limStage 0 3) 0 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 0), truncChunkZ 44 (Kchunk 0) (limStage 0 3) 1 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 1), truncChunkZ 44 (Kchunk 0) (limStage 0 3) 2 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 2), truncChunkZ 44 (Kchunk 0) (limStage 0 3) 3 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 3), truncChunkZ 44 (Kchunk 0) (limStage 0 3) 4 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 4), truncChunkZ 44 (Kchunk 0) (limStage 0 3) 5 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 5), truncChunkZ 44 (Kchunk 0) (limStage 0 3) 6 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 6), truncChunkZ 44 (Kchunk 0) (limStage 0 3) 7 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 7)]

private noncomputable def b4_full : List ℕ :=
  [truncChunkZ 44 (Kchunk 0) (limStage 0 4) 0 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 0), truncChunkZ 44 (Kchunk 0) (limStage 0 4) 1 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 1), truncChunkZ 44 (Kchunk 0) (limStage 0 4) 2 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 2), truncChunkZ 44 (Kchunk 0) (limStage 0 4) 3 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 3), truncChunkZ 44 (Kchunk 0) (limStage 0 4) 4 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 4), truncChunkZ 44 (Kchunk 0) (limStage 0 4) 5 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 5), truncChunkZ 44 (Kchunk 0) (limStage 0 4) 6 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 6)]

private theorem b2_full_getD_8 : b2_full.getD 8 0 = b2_c8 := by
  rw [b2_full_def]
  exact list_append2_getD_0 Ap2PowK0B2s0.b2_pre b2_c8 b2_c9 0 Ap2PowK0B2s0.b2_pre_len

private theorem b2_full_getD_9 : b2_full.getD 9 0 = b2_c9 := by
  rw [b2_full_def]
  exact list_append2_getD_1 Ap2PowK0B2s0.b2_pre b2_c8 b2_c9 0 Ap2PowK0B2s0.b2_pre_len

private theorem b2_sound : BlockStage0 0 0 2 b2_full := by
  have hsupp := atom_logBin_supp 0 (by decide)
  have hbd := scalar_bounds_all 0 (by decide)
  refine stage2_1D_chunks_sound (by decide) hsupp hbd Ap2PowK0B1s0.b1_sound (by rw [b2_full_len]; decide) fun c hc => by
    have hn : nOutStage 0 2 = 10 := by decide
    if h8 : c < 8 then
      have hlt : c < Ap2PowK0B2s0.b2_pre.length := by rw [Ap2PowK0B2s0.b2_pre_len]; exact h8
      rw [b2_full_def, list_append2_getD_lt Ap2PowK0B2s0.b2_pre b2_c8 b2_c9 0 hlt]
      exact Ap2PowK0B2s0.b2_pre_getD c h8
    else if h8e : c = 8 then
      subst h8e
      exact b2_full_getD_8
    else
      have hc9 : c = 9 := by omega
      subst hc9
      exact b2_full_getD_9

private theorem b3_sound : BlockStage0 0 0 3 b3_full := by
  have hsupp := atom_logBin_supp 0 (by decide)
  have hbd := scalar_bounds_all 0 (by decide)
  refine stage3_1D_chunks_sound (by decide) hsupp hbd Ap2PowK0B1s0.b1_sound b2_sound (by change 8 = nOutStage 0 3; decide) fun c hc => ?_
  have hn : nOutStage 0 3 = 8 := by decide
  rw [b2_trunc3_eq]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold b3_full; exact getD_8_0 _ _ _ _ _ _ _ _ _
  · unfold b3_full; exact getD_8_1 _ _ _ _ _ _ _ _ _
  · unfold b3_full; exact getD_8_2 _ _ _ _ _ _ _ _ _
  · unfold b3_full; exact getD_8_3 _ _ _ _ _ _ _ _ _
  · unfold b3_full; exact getD_8_4 _ _ _ _ _ _ _ _ _
  · unfold b3_full; exact getD_8_5 _ _ _ _ _ _ _ _ _
  · unfold b3_full; exact getD_8_6 _ _ _ _ _ _ _ _ _
  · unfold b3_full; exact getD_8_7 _ _ _ _ _ _ _ _ _

private theorem b4_sound : BlockStage0 0 0 4 b4_full := by
  have hsupp := atom_logBin_supp 0 (by decide)
  have hbd := scalar_bounds_all 0 (by decide)
  refine stage4_1D_chunks_sound (by decide) hsupp hbd b2_sound (by change 7 = nOutStage 0 4; decide) fun c hc => ?_
  have hn : nOutStage 0 4 = 7 := by decide
  rw [b2_trunc4_eq]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold b4_full; exact getD_7_0 _ _ _ _ _ _ _ _
  · unfold b4_full; exact getD_7_1 _ _ _ _ _ _ _ _
  · unfold b4_full; exact getD_7_2 _ _ _ _ _ _ _ _
  · unfold b4_full; exact getD_7_3 _ _ _ _ _ _ _ _
  · unfold b4_full; exact getD_7_4 _ _ _ _ _ _ _ _
  · unfold b4_full; exact getD_7_5 _ _ _ _ _ _ _ _
  · unfold b4_full; exact getD_7_6 _ _ _ _ _ _ _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m1_raw : {xs : List ℕ // xs = stageMomP1FromPre 0 Ap2PowK0S34.s0_p1_part} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m1 : List ℕ := m1_raw.1

private theorem m1_eq : m1 = stageMomP1FromPre 0 Ap2PowK0S34.s0_p1_part := by
  exact m1_raw.2

private theorem m1_emp : m1.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [m1_eq, stageMomP1FromPre_len]; decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b1_4_0_raw : {xs : List ℕ // xs = cond m1.isEmpty [] ([coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 0 (Ap2PowK0B1s0.b1.getD 0 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b1_4_0 : List ℕ := b1_4_0_raw.1

private theorem b1_4_0_eq : b1_4_0 = [coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 0 (Ap2PowK0B1s0.b1.getD 0 0)] := by
  refine b1_4_0_raw.2.trans ?_
  rw [m1_emp]; rfl

private theorem b1_4_0_emp : b1_4_0.isEmpty = false := by
  rw [show b1_4_0 = b1_4_0_raw.1 from rfl, b1_4_0_raw.2, m1_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b2_8_raw : {xs : List ℕ // xs = cond b1_4_0.isEmpty [] ((let x := b2_c8; streamChunk2TailLit 10485760 85607071 10947442 8 x))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b2_8 : List ℕ := b2_8_raw.1

private theorem b2_8_eq : b2_8 = (let x := b2_c8; streamChunk2Tail 0 8 x) := by
  refine b2_8_raw.2.trans ?_
  rw [b1_4_0_emp, cond_false_eq]
  unfold streamChunk2Tail
  rw [show KStage 0 2 = 10485760 by decide, show stageW0 0 2 false = 85607071 by decide, show evalStageMom44PairSplitLen 0 2 = 10947442 by decide]

private theorem b2_8_emp : b2_8.isEmpty = false := by
  rw [show b2_8 = b2_8_raw.1 from rfl, b2_8_raw.2, b1_4_0_emp, cond_false_eq]; unfold streamChunk2TailLit; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b1_4_1_raw : {xs : List ℕ // xs = cond b2_8.isEmpty [] ([coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 1 (Ap2PowK0B1s0.b1.getD 1 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b1_4_1 : List ℕ := b1_4_1_raw.1

private theorem b1_4_1_eq : b1_4_1 = [coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 1 (Ap2PowK0B1s0.b1.getD 1 0)] := by
  refine b1_4_1_raw.2.trans ?_
  rw [b2_8_emp]; rfl

private theorem b1_4_1_emp : b1_4_1.isEmpty = false := by
  rw [show b1_4_1 = b1_4_1_raw.1 from rfl, b1_4_1_raw.2, b2_8_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b2_9_raw : {xs : List ℕ // xs = cond b1_4_1.isEmpty [] ((let x := b2_c9; streamChunk2TailLit 10485760 85607071 10947442 9 x))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b2_9 : List ℕ := b2_9_raw.1

private theorem b2_9_eq : b2_9 = (let x := b2_c9; streamChunk2Tail 0 9 x) := by
  refine b2_9_raw.2.trans ?_
  rw [b1_4_1_emp, cond_false_eq]
  unfold streamChunk2Tail
  rw [show KStage 0 2 = 10485760 by decide, show stageW0 0 2 false = 85607071 by decide, show evalStageMom44PairSplitLen 0 2 = 10947442 by decide]

private theorem b2_9_emp : b2_9.isEmpty = false := by
  rw [show b2_9 = b2_9_raw.1 from rfl, b2_9_raw.2, b1_4_1_emp, cond_false_eq]; unfold streamChunk2TailLit; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m2_F_raw : {xs : List ℕ // xs = cond b2_9.isEmpty [] ((let low := lowSumsRange44to30FromPre (10485760) (85607071) Ap2PowK0S34.s0_p2_part (b2_8.getD 0 0) (b2_8.getD 1 0)
 let winU := b2_8.getD 2 0 + b2_9.getD 2 0
 [evalStageMom44SideSplitFast 0 17 2 false low.1 low.2 winU]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m2_F : List ℕ := m2_F_raw.1

private theorem m2_F_eq : m2_F = (let low := lowSumsRange44to30FromPre (KStage 0 2) (stageW0 0 2 false) Ap2PowK0S34.s0_p2_part (b2_8.getD 0 0) (b2_8.getD 1 0)
 let winU := b2_8.getD 2 0 + b2_9.getD 2 0
 [evalStageMom44SideSplit 0 2 false low.1 low.2 winU]) := by
  refine m2_F_raw.2.trans ?_
  rw [b2_9_emp, cond_false_eq]
  rw [show KStage 0 2 = 10485760 by decide, show stageW0 0 2 false = 85607071 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (Or.inl rfl) (by decide) (by decide)]

private theorem m2_F_emp : m2_F.isEmpty = false := by
  rw [show m2_F = m2_F_raw.1 from rfl, m2_F_raw.2, b2_9_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m2_T_raw : {xs : List ℕ // xs = cond m2_F.isEmpty [] ((let low := lowSumsRange44to30FromPre (10485760) (85607071) Ap2PowK0S34.s0_p2_part (b2_8.getD 0 0) (b2_8.getD 1 0)
 let winU := b2_8.getD 2 0 + b2_9.getD 2 0
 [evalStageMom44SideSplitFast 0 17 2 true low.1 low.2 winU]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m2_T : List ℕ := m2_T_raw.1

private theorem m2_T_eq : m2_T = (let low := lowSumsRange44to30FromPre (KStage 0 2) (stageW0 0 2 false) Ap2PowK0S34.s0_p2_part (b2_8.getD 0 0) (b2_8.getD 1 0)
 let winU := b2_8.getD 2 0 + b2_9.getD 2 0
 [evalStageMom44SideSplit 0 2 true low.1 low.2 winU]) := by
  refine m2_T_raw.2.trans ?_
  rw [m2_F_emp, cond_false_eq]
  rw [show KStage 0 2 = 10485760 by decide, show stageW0 0 2 false = 85607071 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (Or.inl rfl) (by decide) (by decide)]

private theorem m2_T_emp : m2_T.isEmpty = false := by
  rw [show m2_T = m2_T_raw.1 from rfl, m2_T_raw.2, m2_F_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b1_4_2_raw : {xs : List ℕ // xs = cond m2_T.isEmpty [] ([coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 2 (Ap2PowK0B1s0.b1.getD 2 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b1_4_2 : List ℕ := b1_4_2_raw.1

private theorem b1_4_2_eq : b1_4_2 = [coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 2 (Ap2PowK0B1s0.b1.getD 2 0)] := by
  refine b1_4_2_raw.2.trans ?_
  rw [m2_T_emp]; rfl

private theorem b1_4_2_emp : b1_4_2.isEmpty = false := by
  rw [show b1_4_2 = b1_4_2_raw.1 from rfl, b1_4_2_raw.2, m2_T_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m3_F_raw : {xs : List ℕ // xs = cond b1_4_2.isEmpty [] ((let low := lowSumsRange44to30FromPre (10485760) (70464158) [Ap2PowK0S34.s0_b3_bun_0.getD 0 [], Ap2PowK0S34.s0_b3_bun_1.getD 0 [], Ap2PowK0S34.s0_b3_mom_2, Ap2PowK0S34.s0_b3_mom_3, Ap2PowK0S34.s0_b3_mom_4, Ap2PowK0S34.s0_b3_mom_5] (Ap2PowK0S34.s0_b3_mom_6.getD 2 0) (Ap2PowK0S34.s0_b3_mom_6.getD 3 0)
 let winU := Ap2PowK0S34.s0_b3_mom_6.getD 4 0 + Ap2PowK0S34.s0_b3_mom_7.getD 4 0
 [evalStageMom44SideSplitFast 0 17 3 false low.1 low.2 winU]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m3_F : List ℕ := m3_F_raw.1

private theorem m3_F_eq : m3_F = (let low := lowSumsRange44to30FromPre (KStage 0 3) (stageW0 0 3 false) [Ap2PowK0S34.s0_b3_bun_0.getD 0 [], Ap2PowK0S34.s0_b3_bun_1.getD 0 [], Ap2PowK0S34.s0_b3_mom_2, Ap2PowK0S34.s0_b3_mom_3, Ap2PowK0S34.s0_b3_mom_4, Ap2PowK0S34.s0_b3_mom_5] (Ap2PowK0S34.s0_b3_mom_6.getD 2 0) (Ap2PowK0S34.s0_b3_mom_6.getD 3 0)
 let winU := Ap2PowK0S34.s0_b3_mom_6.getD 4 0 + Ap2PowK0S34.s0_b3_mom_7.getD 4 0
 [evalStageMom44SideSplit 0 3 false low.1 low.2 winU]) := by
  refine m3_F_raw.2.trans ?_
  rw [b1_4_2_emp, cond_false_eq]
  rw [show KStage 0 3 = 10485760 by decide, show stageW0 0 3 false = 70464158 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (Or.inl rfl) (by decide) (by decide)]

private theorem m3_F_emp : m3_F.isEmpty = false := by
  rw [show m3_F = m3_F_raw.1 from rfl, m3_F_raw.2, b1_4_2_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m3_T_raw : {xs : List ℕ // xs = cond m3_F.isEmpty [] ((let low := lowSumsRange44to30FromPre (10485760) (70464158) [Ap2PowK0S34.s0_b3_bun_0.getD 0 [], Ap2PowK0S34.s0_b3_bun_1.getD 0 [], Ap2PowK0S34.s0_b3_mom_2, Ap2PowK0S34.s0_b3_mom_3, Ap2PowK0S34.s0_b3_mom_4, Ap2PowK0S34.s0_b3_mom_5] (Ap2PowK0S34.s0_b3_mom_6.getD 2 0) (Ap2PowK0S34.s0_b3_mom_6.getD 3 0)
 let winU := Ap2PowK0S34.s0_b3_mom_6.getD 4 0 + Ap2PowK0S34.s0_b3_mom_7.getD 4 0
 [evalStageMom44SideSplitFast 0 17 3 true low.1 low.2 winU]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m3_T : List ℕ := m3_T_raw.1

private theorem m3_T_eq : m3_T = (let low := lowSumsRange44to30FromPre (KStage 0 3) (stageW0 0 3 false) [Ap2PowK0S34.s0_b3_bun_0.getD 0 [], Ap2PowK0S34.s0_b3_bun_1.getD 0 [], Ap2PowK0S34.s0_b3_mom_2, Ap2PowK0S34.s0_b3_mom_3, Ap2PowK0S34.s0_b3_mom_4, Ap2PowK0S34.s0_b3_mom_5] (Ap2PowK0S34.s0_b3_mom_6.getD 2 0) (Ap2PowK0S34.s0_b3_mom_6.getD 3 0)
 let winU := Ap2PowK0S34.s0_b3_mom_6.getD 4 0 + Ap2PowK0S34.s0_b3_mom_7.getD 4 0
 [evalStageMom44SideSplit 0 3 true low.1 low.2 winU]) := by
  refine m3_T_raw.2.trans ?_
  rw [m3_F_emp, cond_false_eq]
  rw [show KStage 0 3 = 10485760 by decide, show stageW0 0 3 false = 70464158 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (Or.inl rfl) (by decide) (by decide)]

private theorem m3_T_emp : m3_T.isEmpty = false := by
  rw [show m3_T = m3_T_raw.1 from rfl, m3_T_raw.2, m3_F_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b1_4_3_raw : {xs : List ℕ // xs = cond m3_T.isEmpty [] ([coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 3 (Ap2PowK0B1s0.b1.getD 3 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b1_4_3 : List ℕ := b1_4_3_raw.1

private theorem b1_4_3_eq : b1_4_3 = [coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 3 (Ap2PowK0B1s0.b1.getD 3 0)] := by
  refine b1_4_3_raw.2.trans ?_
  rw [m3_T_emp]; rfl

private theorem b1_4_3_emp : b1_4_3.isEmpty = false := by
  rw [show b1_4_3 = b1_4_3_raw.1 from rfl, b1_4_3_raw.2, m3_T_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m4_F_raw : {xs : List ℕ // xs = cond b1_4_3.isEmpty [] ((let low := lowSumsRange44to30FromPre (10485760) (55321245) [Ap2PowK0S34.s0_b4_bun_0.getD 0 [], Ap2PowK0S34.s0_b4_bun_1.getD 0 [], Ap2PowK0S34.s0_b4_bun_2.getD 0 [], Ap2PowK0S34.s0_b4_bun_3.getD 0 [], Ap2PowK0S34.s0_b4_bun_4.getD 0 []] (Ap2PowK0S34.s0_b4_mom_5.getD 2 0) (Ap2PowK0S34.s0_b4_mom_5.getD 3 0)
 let winU := Ap2PowK0S34.s0_b4_mom_5.getD 4 0 + Ap2PowK0S34.s0_b4_mom_6.getD 4 0
 [evalStageMom44SideSplitFast 0 17 4 false low.1 low.2 winU]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m4_F : List ℕ := m4_F_raw.1

private theorem m4_F_eq : m4_F = (let low := lowSumsRange44to30FromPre (KStage 0 4) (stageW0 0 4 false) [Ap2PowK0S34.s0_b4_bun_0.getD 0 [], Ap2PowK0S34.s0_b4_bun_1.getD 0 [], Ap2PowK0S34.s0_b4_bun_2.getD 0 [], Ap2PowK0S34.s0_b4_bun_3.getD 0 [], Ap2PowK0S34.s0_b4_bun_4.getD 0 []] (Ap2PowK0S34.s0_b4_mom_5.getD 2 0) (Ap2PowK0S34.s0_b4_mom_5.getD 3 0)
 let winU := Ap2PowK0S34.s0_b4_mom_5.getD 4 0 + Ap2PowK0S34.s0_b4_mom_6.getD 4 0
 [evalStageMom44SideSplit 0 4 false low.1 low.2 winU]) := by
  refine m4_F_raw.2.trans ?_
  rw [b1_4_3_emp, cond_false_eq]
  rw [show KStage 0 4 = 10485760 by decide, show stageW0 0 4 false = 55321245 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (Or.inl rfl) (by decide) (by decide)]

private theorem m4_F_emp : m4_F.isEmpty = false := by
  rw [show m4_F = m4_F_raw.1 from rfl, m4_F_raw.2, b1_4_3_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m4_T_raw : {xs : List ℕ // xs = cond m4_F.isEmpty [] ((let low := lowSumsRange44to30FromPre (10485760) (55321245) [Ap2PowK0S34.s0_b4_bun_0.getD 0 [], Ap2PowK0S34.s0_b4_bun_1.getD 0 [], Ap2PowK0S34.s0_b4_bun_2.getD 0 [], Ap2PowK0S34.s0_b4_bun_3.getD 0 [], Ap2PowK0S34.s0_b4_bun_4.getD 0 []] (Ap2PowK0S34.s0_b4_mom_5.getD 2 0) (Ap2PowK0S34.s0_b4_mom_5.getD 3 0)
 let winU := Ap2PowK0S34.s0_b4_mom_5.getD 4 0 + Ap2PowK0S34.s0_b4_mom_6.getD 4 0
 [evalStageMom44SideSplitFast 0 17 4 true low.1 low.2 winU]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m4_T : List ℕ := m4_T_raw.1

private theorem m4_T_eq : m4_T = (let low := lowSumsRange44to30FromPre (KStage 0 4) (stageW0 0 4 false) [Ap2PowK0S34.s0_b4_bun_0.getD 0 [], Ap2PowK0S34.s0_b4_bun_1.getD 0 [], Ap2PowK0S34.s0_b4_bun_2.getD 0 [], Ap2PowK0S34.s0_b4_bun_3.getD 0 [], Ap2PowK0S34.s0_b4_bun_4.getD 0 []] (Ap2PowK0S34.s0_b4_mom_5.getD 2 0) (Ap2PowK0S34.s0_b4_mom_5.getD 3 0)
 let winU := Ap2PowK0S34.s0_b4_mom_5.getD 4 0 + Ap2PowK0S34.s0_b4_mom_6.getD 4 0
 [evalStageMom44SideSplit 0 4 true low.1 low.2 winU]) := by
  refine m4_T_raw.2.trans ?_
  rw [m4_F_emp, cond_false_eq]
  rw [show KStage 0 4 = 10485760 by decide, show stageW0 0 4 false = 55321245 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (Or.inl rfl) (by decide) (by decide)]

private theorem m4_T_emp : m4_T.isEmpty = false := by
  rw [show m4_T = m4_T_raw.1 from rfl, m4_T_raw.2, m4_F_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b1_4_4_raw : {xs : List ℕ // xs = cond m4_T.isEmpty [] ([coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 4 (Ap2PowK0B1s0.b1.getD 4 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b1_4_4 : List ℕ := b1_4_4_raw.1

private theorem b1_4_4_eq : b1_4_4 = [coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 4 (Ap2PowK0B1s0.b1.getD 4 0)] := by
  refine b1_4_4_raw.2.trans ?_
  rw [m4_T_emp]; rfl

private theorem b1_4_4_emp : b1_4_4.isEmpty = false := by
  rw [show b1_4_4 = b1_4_4_raw.1 from rfl, b1_4_4_raw.2, m4_T_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b2_16_0_raw : {xs : List ℕ // xs = cond b1_4_4.isEmpty [] ([coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 0 (Ap2PowK0B2s0.b2_pre.getD 0 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b2_16_0 : List ℕ := b2_16_0_raw.1

private theorem b2_16_0_eq : b2_16_0 = [coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 0 (Ap2PowK0B2s0.b2_pre.getD 0 0)] := by
  refine b2_16_0_raw.2.trans ?_
  rw [b1_4_4_emp]; rfl

private theorem b2_16_0_emp : b2_16_0.isEmpty = false := by
  rw [show b2_16_0 = b2_16_0_raw.1 from rfl, b2_16_0_raw.2, b1_4_4_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b5_st_raw : {xs : List ℕ // xs = cond b2_16_0.isEmpty [] ((let b5 := runStage5_0_of_co 0 [b1_4_0.getD 0 0, b1_4_1.getD 0 0, b1_4_2.getD 0 0, b1_4_3.getD 0 0, b1_4_4.getD 0 0] [(Ap2PowK0S34.s0_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_2.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_3.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_4.getD 1 []).getD 0 0]
 let K5 := 2621440; let W05 := 10044582; let len5 := 2736863
 let rem := lowSumsRem44 K5 W05 (b5.getD 3 0)
 let low := lowSumsRange44to30FromPre K5 W05 [[(lowSumsChunk44 (2621440) (b5.getD 0 0)).1, (lowSumsChunk44 (2621440) (b5.getD 0 0)).2], [(lowSumsChunk44 (2621440) (b5.getD 1 0)).1, (lowSumsChunk44 (2621440) (b5.getD 1 0)).2], [(lowSumsChunk44 (2621440) (b5.getD 2 0)).1, (lowSumsChunk44 (2621440) (b5.getD 2 0)).2]] rem.1 rem.2
 let winU := extractWinSeg44to30 K5 W05 len5 3 (b5.getD 3 0) + extractWinSeg44to30 K5 W05 len5 4 (b5.getD 4 0)
 [low.1, low.2, winU]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b5_st : List ℕ := b5_st_raw.1

private theorem b5_st_eq : b5_st = (let b5 := runStage5_0_of_co 0 [b1_4_0.getD 0 0, b1_4_1.getD 0 0, b1_4_2.getD 0 0, b1_4_3.getD 0 0, b1_4_4.getD 0 0] [(Ap2PowK0S34.s0_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_2.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_3.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_4.getD 1 []).getD 0 0]
 let K5 := KStage 0 5; let W05 := stageW0 0 5 false; let len5 := evalStageMom44PairSplitLen 0 5
 let rem := lowSumsRem44 K5 W05 (b5.getD 3 0)
 let low := lowSumsRange44to30FromPre K5 W05 [[(lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).2]] rem.1 rem.2
 let winU := extractWinSeg44to30 K5 W05 len5 3 (b5.getD 3 0) + extractWinSeg44to30 K5 W05 len5 4 (b5.getD 4 0)
 [low.1, low.2, winU]) := by
  refine b5_st_raw.2.trans ?_
  rw [b2_16_0_emp, cond_false_eq]
  rw [show KStage 0 5 = 2621440 by decide, show stageW0 0 5 false = 10044582 by decide, show evalStageMom44PairSplitLen 0 5 = 2736863 by decide]

private theorem b5_st_emp : b5_st.isEmpty = false := by
  rw [show b5_st = b5_st_raw.1 from rfl, b5_st_raw.2, b2_16_0_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m5_F_raw : {xs : List ℕ // xs = cond b5_st.isEmpty [] ([evalStageMom44SideSplit 0 5 false (b5_st.getD 0 0) (b5_st.getD 1 0) (b5_st.getD 2 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m5_F : List ℕ := m5_F_raw.1

private theorem m5_F_eq : m5_F = [evalStageMom44SideSplit 0 5 false (b5_st.getD 0 0) (b5_st.getD 1 0) (b5_st.getD 2 0)] := by
  refine m5_F_raw.2.trans ?_
  rw [b5_st_emp]; rfl

private theorem m5_F_emp : m5_F.isEmpty = false := by
  rw [show m5_F = m5_F_raw.1 from rfl, m5_F_raw.2, b5_st_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m5_T_raw : {xs : List ℕ // xs = cond m5_F.isEmpty [] ([evalStageMom44SideSplit 0 5 true (b5_st.getD 0 0) (b5_st.getD 1 0) (b5_st.getD 2 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m5_T : List ℕ := m5_T_raw.1

private theorem m5_T_eq : m5_T = [evalStageMom44SideSplit 0 5 true (b5_st.getD 0 0) (b5_st.getD 1 0) (b5_st.getD 2 0)] := by
  refine m5_T_raw.2.trans ?_
  rw [m5_F_emp]; rfl

private theorem m5_T_emp : m5_T.isEmpty = false := by
  rw [show m5_T = m5_T_raw.1 from rfl, m5_T_raw.2, m5_F_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b2_16_1_raw : {xs : List ℕ // xs = cond m5_T.isEmpty [] ([coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 1 (Ap2PowK0B2s0.b2_pre.getD 1 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b2_16_1 : List ℕ := b2_16_1_raw.1

private theorem b2_16_1_eq : b2_16_1 = [coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 1 (Ap2PowK0B2s0.b2_pre.getD 1 0)] := by
  refine b2_16_1_raw.2.trans ?_
  rw [m5_T_emp]; rfl

private theorem b2_16_1_emp : b2_16_1.isEmpty = false := by
  rw [show b2_16_1 = b2_16_1_raw.1 from rfl, b2_16_1_raw.2, m5_T_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b2_16_2_raw : {xs : List ℕ // xs = cond b2_16_1.isEmpty [] ([coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 2 (Ap2PowK0B2s0.b2_pre.getD 2 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b2_16_2 : List ℕ := b2_16_2_raw.1

private theorem b2_16_2_eq : b2_16_2 = [coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 2 (Ap2PowK0B2s0.b2_pre.getD 2 0)] := by
  refine b2_16_2_raw.2.trans ?_
  rw [b2_16_1_emp]; rfl

private theorem b2_16_2_emp : b2_16_2.isEmpty = false := by
  rw [show b2_16_2 = b2_16_2_raw.1 from rfl, b2_16_2_raw.2, b2_16_1_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b2_16_3_raw : {xs : List ℕ // xs = cond b2_16_2.isEmpty [] ([coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 3 (Ap2PowK0B2s0.b2_pre.getD 3 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b2_16_3 : List ℕ := b2_16_3_raw.1

private theorem b2_16_3_eq : b2_16_3 = [coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 3 (Ap2PowK0B2s0.b2_pre.getD 3 0)] := by
  refine b2_16_3_raw.2.trans ?_
  rw [b2_16_2_emp]; rfl

private theorem b2_16_3_emp : b2_16_3.isEmpty = false := by
  rw [show b2_16_3 = b2_16_3_raw.1 from rfl, b2_16_3_raw.2, b2_16_2_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b6_st_raw : {xs : List ℕ // xs = cond b2_16_3.isEmpty [] ((let b6 := runStage6_0_of_co 0 [b2_16_0.getD 0 0, b2_16_1.getD 0 0, b2_16_2.getD 0 0, b2_16_3.getD 0 0] [(Ap2PowK0S34.s0_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_2.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_3.getD 2 []).getD 0 0]
 let K6 := 655360; let W06 := 1564712; let len6 := 684218
 let rem := lowSumsRem44 K6 W06 (b6.getD 2 0)
 let low := lowSumsRange44to30FromPre K6 W06 [[(lowSumsChunk44 (655360) (b6.getD 0 0)).1, (lowSumsChunk44 (655360) (b6.getD 0 0)).2], [(lowSumsChunk44 (655360) (b6.getD 1 0)).1, (lowSumsChunk44 (655360) (b6.getD 1 0)).2]] rem.1 rem.2
 let winU := extractWinSeg44to30 K6 W06 len6 2 (b6.getD 2 0) + extractWinSeg44to30 K6 W06 len6 3 (b6.getD 3 0)
 [low.1, low.2, winU]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b6_st : List ℕ := b6_st_raw.1

private theorem b6_st_eq : b6_st = (let b6 := runStage6_0_of_co 0 [b2_16_0.getD 0 0, b2_16_1.getD 0 0, b2_16_2.getD 0 0, b2_16_3.getD 0 0] [(Ap2PowK0S34.s0_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_2.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_3.getD 2 []).getD 0 0]
 let K6 := KStage 0 6; let W06 := stageW0 0 6 false; let len6 := evalStageMom44PairSplitLen 0 6
 let rem := lowSumsRem44 K6 W06 (b6.getD 2 0)
 let low := lowSumsRange44to30FromPre K6 W06 [[(lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).2]] rem.1 rem.2
 let winU := extractWinSeg44to30 K6 W06 len6 2 (b6.getD 2 0) + extractWinSeg44to30 K6 W06 len6 3 (b6.getD 3 0)
 [low.1, low.2, winU]) := by
  refine b6_st_raw.2.trans ?_
  rw [b2_16_3_emp, cond_false_eq]
  rw [show KStage 0 6 = 655360 by decide, show stageW0 0 6 false = 1564712 by decide, show evalStageMom44PairSplitLen 0 6 = 684218 by decide]

private theorem b6_st_emp : b6_st.isEmpty = false := by
  rw [show b6_st = b6_st_raw.1 from rfl, b6_st_raw.2, b2_16_3_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m6_F_raw : {xs : List ℕ // xs = cond b6_st.isEmpty [] ([evalStageMom44SideSplit 0 6 false (b6_st.getD 0 0) (b6_st.getD 1 0) (b6_st.getD 2 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m6_F : List ℕ := m6_F_raw.1

private theorem m6_F_eq : m6_F = [evalStageMom44SideSplit 0 6 false (b6_st.getD 0 0) (b6_st.getD 1 0) (b6_st.getD 2 0)] := by
  refine m6_F_raw.2.trans ?_
  rw [b6_st_emp]; rfl

private theorem m6_F_emp : m6_F.isEmpty = false := by
  rw [show m6_F = m6_F_raw.1 from rfl, m6_F_raw.2, b6_st_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m6_T_raw : {xs : List ℕ // xs = cond m6_F.isEmpty [] ([evalStageMom44SideSplit 0 6 true (b6_st.getD 0 0) (b6_st.getD 1 0) (b6_st.getD 2 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m6_T : List ℕ := m6_T_raw.1

private theorem m6_T_eq : m6_T = [evalStageMom44SideSplit 0 6 true (b6_st.getD 0 0) (b6_st.getD 1 0) (b6_st.getD 2 0)] := by
  refine m6_T_raw.2.trans ?_
  rw [m6_F_emp]; rfl

private theorem m6_T_emp : m6_T.isEmpty = false := by
  rw [show m6_T = m6_T_raw.1 from rfl, m6_T_raw.2, m6_F_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b7_st_raw : {xs : List ℕ // xs = cond m6_T.isEmpty [] ((let b7 := runStage7_0_of_co 0 [(Ap2PowK0S34.s0_b3_bun_0.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b3_bun_1.getD 1 []).getD 0 0] [(Ap2PowK0S34.s0_b4_bun_0.getD 3 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 3 []).getD 0 0]
 let K7 := 163840; let W07 := 154569; let len7 := 171056
 let rem := lowSumsRem44 K7 W07 (b7.getD 0 0)
 let low := lowSumsRange44to30FromPre K7 W07 [] rem.1 rem.2
 let winU := extractWinSeg44to30 K7 W07 len7 0 (b7.getD 0 0) + extractWinSeg44to30 K7 W07 len7 1 (b7.getD 1 0)
 [low.1, low.2, winU]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b7_st : List ℕ := b7_st_raw.1

private theorem b7_st_eq : b7_st = (let b7 := runStage7_0_of_co 0 [(Ap2PowK0S34.s0_b3_bun_0.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b3_bun_1.getD 1 []).getD 0 0] [(Ap2PowK0S34.s0_b4_bun_0.getD 3 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 3 []).getD 0 0]
 let K7 := KStage 0 7; let W07 := stageW0 0 7 false; let len7 := evalStageMom44PairSplitLen 0 7
 let rem := lowSumsRem44 K7 W07 (b7.getD 0 0)
 let low := lowSumsRange44to30FromPre K7 W07 [] rem.1 rem.2
 let winU := extractWinSeg44to30 K7 W07 len7 0 (b7.getD 0 0) + extractWinSeg44to30 K7 W07 len7 1 (b7.getD 1 0)
 [low.1, low.2, winU]) := by
  refine b7_st_raw.2.trans ?_
  rw [m6_T_emp, cond_false_eq]
  rw [show KStage 0 7 = 163840 by decide, show stageW0 0 7 false = 154569 by decide, show evalStageMom44PairSplitLen 0 7 = 171056 by decide]

private theorem b7_st_emp : b7_st.isEmpty = false := by
  rw [show b7_st = b7_st_raw.1 from rfl, b7_st_raw.2, m6_T_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m7_F_raw : {xs : List ℕ // xs = cond b7_st.isEmpty [] ([evalStageMom44SideSplit 0 7 false (b7_st.getD 0 0) (b7_st.getD 1 0) (b7_st.getD 2 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m7_F : List ℕ := m7_F_raw.1

private theorem m7_F_eq : m7_F = [evalStageMom44SideSplit 0 7 false (b7_st.getD 0 0) (b7_st.getD 1 0) (b7_st.getD 2 0)] := by
  refine m7_F_raw.2.trans ?_
  rw [b7_st_emp]; rfl

private theorem m7_F_emp : m7_F.isEmpty = false := by
  rw [show m7_F = m7_F_raw.1 from rfl, m7_F_raw.2, b7_st_emp, cond_false_eq]; exact isEmpty_cons _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def m7_T_raw : {xs : List ℕ // xs = cond m7_F.isEmpty [] ([evalStageMom44SideSplit 0 7 true (b7_st.getD 0 0) (b7_st.getD 1 0) (b7_st.getD 2 0)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def m7_T : List ℕ := m7_T_raw.1

private theorem m7_T_eq : m7_T = [evalStageMom44SideSplit 0 7 true (b7_st.getD 0 0) (b7_st.getD 1 0) (b7_st.getD 2 0)] := by
  refine m7_T_raw.2.trans ?_
  rw [m7_F_emp]; rfl

private theorem m7_T_emp : m7_T.isEmpty = false := by
  rw [show m7_T = m7_T_raw.1 from rfl, m7_T_raw.2, m7_F_emp, cond_false_eq]; exact isEmpty_cons _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p00_val_raw : {xs : List (ℕ × ℕ) // xs = cond m7_T.isEmpty []
    [combineStageMoms0 bp0.1 (m1.getD 0 0, m1.getD 1 0) (m2_F.getD 0 0, m2_T.getD 0 0) (m3_F.getD 0 0, m3_T.getD 0 0) (m4_F.getD 0 0, m4_T.getD 0 0) (m5_F.getD 0 0, m5_T.getD 0 0) (m6_F.getD 0 0, m6_T.getD 0 0) (m7_F.getD 0 0, m7_T.getD 0 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p00_val : List (ℕ × ℕ) := p00_val_raw.1

theorem p00_val_emp : p00_val.isEmpty = false := by
  rw [show p00_val = p00_val_raw.1 from rfl, p00_val_raw.2, m7_T_emp, cond_false_eq]; rfl

theorem p00_sound : PairSoundAt 0 0 0 p00_val := by
  have hsupp := atom_logBin_supp 0 (by decide)
  have hbd := scalar_bounds_all 0 (by decide)
  have hb1_4 : [b1_4_0.getD 0 0, b1_4_1.getD 0 0, b1_4_2.getD 0 0, b1_4_3.getD 0 0, b1_4_4.getD 0 0] = coarsenTruncListZ 2 44 (Kchunk 0 / 4) (limStage 0 5) Ap2PowK0B1s0.b1 := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [Ap2PowK0B1s0.b1_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 0 / 4) (limStage 0 5) = 5 := by decide
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · rw [getD_5_0, b1_4_0_eq]
      exact getD_singleton_zero _ _
    · rw [getD_5_1, b1_4_1_eq]
      exact getD_singleton_zero _ _
    · rw [getD_5_2, b1_4_2_eq]
      exact getD_singleton_zero _ _
    · rw [getD_5_3, b1_4_3_eq]
      exact getD_singleton_zero _ _
    · rw [getD_5_4, b1_4_4_eq]
      exact getD_singleton_zero _ _
  have hb2_16_pre : [b2_16_0.getD 0 0, b2_16_1.getD 0 0, b2_16_2.getD 0 0, b2_16_3.getD 0 0] = coarsenTruncListZ 4 44 (Kchunk 0 / 16) (limStage 0 6) Ap2PowK0B2s0.b2_pre := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [Ap2PowK0B2s0.b2_pre_len]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 0 / 16) (limStage 0 6) = 4 := by decide
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [getD_quad_0, b2_16_0_eq]
      exact getD_singleton_zero _ _
    · rw [getD_quad_1, b2_16_1_eq]
      exact getD_singleton_zero _ _
    · rw [getD_quad_2, b2_16_2_eq]
      exact getD_singleton_zero _ _
    · rw [getD_quad_3, b2_16_3_eq]
      exact getD_singleton_zero _ _
  have h40_eq : b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 0 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 0) := by unfold b4_full; exact getD_7_0 _ _ _ _ _ _ _ _
  have h41_eq : b4_full.getD 1 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 1 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 1) := by unfold b4_full; exact getD_7_1 _ _ _ _ _ _ _ _
  have h42_eq : b4_full.getD 2 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 2 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 2) := by unfold b4_full; exact getD_7_2 _ _ _ _ _ _ _ _
  have h43_eq : b4_full.getD 3 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 3 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 3) := by unfold b4_full; exact getD_7_3 _ _ _ _ _ _ _ _
  have h44_eq : b4_full.getD 4 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 4 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 4) := by unfold b4_full; exact getD_7_4 _ _ _ _ _ _ _ _
  have h30_eq : b3_full.getD 0 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 0 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 0) := by unfold b3_full; exact getD_8_0 _ _ _ _ _ _ _ _ _
  have h31_eq : b3_full.getD 1 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 1 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 1) := by unfold b3_full; exact getD_8_1 _ _ _ _ _ _ _ _ _
  have hb4_4 : [(Ap2PowK0S34.s0_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_2.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_3.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_4.getD 1 []).getD 0 0] = coarsenTruncListZ 2 44 (Kchunk 0 / 4) (limStage 0 5) b4_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [b4_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 0 / 4) (limStage 0 5) = 5 := by decide
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · rw [getD_5_0, Ap2PowK0S34.s0_b4_bun_0_eq, ← h40_eq]; dsimp only
      rw [getD_5_1]; exact getD_singleton_zero _ _
    · rw [getD_5_1, Ap2PowK0S34.s0_b4_bun_1_eq, ← h41_eq]; dsimp only
      rw [getD_quad_1]; exact getD_singleton_zero _ _
    · rw [getD_5_2, Ap2PowK0S34.s0_b4_bun_2_eq, ← h42_eq]; dsimp only
      rw [getD_triple_1]; exact getD_singleton_zero _ _
    · rw [getD_5_3, Ap2PowK0S34.s0_b4_bun_3_eq, ← h43_eq]; dsimp only
      rw [getD_triple_1]; exact getD_singleton_zero _ _
    · rw [getD_5_4, Ap2PowK0S34.s0_b4_bun_4_eq, ← h44_eq]; dsimp only
      rw [getD_pair_one]; exact getD_singleton_zero _ _
  have hb4_16 : [(Ap2PowK0S34.s0_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_2.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_3.getD 2 []).getD 0 0] = coarsenTruncListZ 4 44 (Kchunk 0 / 16) (limStage 0 6) b4_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [b4_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 0 / 16) (limStage 0 6) = 4 := by decide
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [getD_quad_0, Ap2PowK0S34.s0_b4_bun_0_eq, ← h40_eq]; dsimp only
      rw [getD_5_2, getD_singleton_zero]
      exact b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_0 4 (by decide)) b4_sound
    · rw [getD_quad_1, Ap2PowK0S34.s0_b4_bun_1_eq, ← h41_eq]; dsimp only
      rw [getD_quad_2, getD_singleton_zero]
      exact b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_0 4 (by decide)) b4_sound
    · rw [getD_quad_2, Ap2PowK0S34.s0_b4_bun_2_eq, ← h42_eq]; dsimp only
      rw [getD_triple_2, getD_singleton_zero]
      exact b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_0 4 (by decide)) b4_sound
    · rw [getD_quad_3, Ap2PowK0S34.s0_b4_bun_3_eq, ← h43_eq]; dsimp only
      rw [getD_triple_2, getD_singleton_zero]
      exact b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_0 4 (by decide)) b4_sound
  have hb3_64 : [(Ap2PowK0S34.s0_b3_bun_0.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b3_bun_1.getD 1 []).getD 0 0] = coarsenTruncListZ 6 44 (Kchunk 0 / 64) (limStage 0 7) b3_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [b3_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 0 / 64) (limStage 0 7) = 2 := by decide
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_pair_zero, Ap2PowK0S34.s0_b3_bun_0_eq, ← h30_eq]; dsimp only
      rw [getD_pair_one]; exact getD_singleton_zero _ _
    · rw [getD_pair_one, Ap2PowK0S34.s0_b3_bun_1_eq, ← h31_eq]; dsimp only
      rw [getD_pair_one]; exact getD_singleton_zero _ _
  have hb4_64 : [(Ap2PowK0S34.s0_b4_bun_0.getD 3 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 3 []).getD 0 0] = coarsenTruncListZ 6 44 (Kchunk 0 / 64) (limStage 0 7) b4_full := by
    refine coarsenTruncListZ_eq_of_chunks (by rw [b4_sound.1]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 0 / 64) (limStage 0 7) = 2 := by decide
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_pair_zero, Ap2PowK0S34.s0_b4_bun_0_eq, ← h40_eq]; dsimp only
      rw [getD_5_3, getD_singleton_zero]
      rw [b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_0 4 (by decide)) b4_sound]
      exact b4_chunk_co64_of_co16_0 (by decide) (by decide) (hlt28_0 4 (by decide)) b4_sound
    · rw [getD_pair_one, Ap2PowK0S34.s0_b4_bun_1_eq, ← h41_eq]; dsimp only
      rw [getD_quad_3, getD_singleton_zero]
      rw [b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_0 4 (by decide)) b4_sound]
      exact b4_chunk_co64_of_co16_0 (by decide) (by decide) (hlt28_0 4 (by decide)) b4_sound
  set b5 := runStage5_0_of_co 0 [b1_4_0.getD 0 0, b1_4_1.getD 0 0, b1_4_2.getD 0 0, b1_4_3.getD 0 0, b1_4_4.getD 0 0] [(Ap2PowK0S34.s0_b4_bun_0.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_2.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_3.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_4.getD 1 []).getD 0 0]
  set b6 := runStage6_0_of_co 0 [b2_16_0.getD 0 0, b2_16_1.getD 0 0, b2_16_2.getD 0 0, b2_16_3.getD 0 0] [(Ap2PowK0S34.s0_b4_bun_0.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_2.getD 2 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_3.getD 2 []).getD 0 0]
  set b7 := runStage7_0_of_co 0 [(Ap2PowK0S34.s0_b3_bun_0.getD 1 []).getD 0 0, (Ap2PowK0S34.s0_b3_bun_1.getD 1 []).getD 0 0] [(Ap2PowK0S34.s0_b4_bun_0.getD 3 []).getD 0 0, (Ap2PowK0S34.s0_b4_bun_1.getD 3 []).getD 0 0]
  have hb5 : BlockStage0 0 0 5 b5 := stage5_1D_of_co_sound (by decide) hsupp hbd Ap2PowK0B1s0.b1_sound b4_sound hb1_4 hb4_4
  have hb6 : BlockStage0 0 0 6 b6 := stage6_1D_of_co_sound (by decide) hsupp hbd b2_sound b4_sound (hb2_16_pre.trans b2_co16_eq.symm) hb4_16
  have hb7 : BlockStage0 0 0 7 b7 := stage7_1D_of_co_sound (by decide) hsupp hbd b3_sound b4_sound hb3_64 hb4_64
  have hpart1 : ∀ c < c1NumChunks 0,
      (Ap2PowK0S34.s0_p1_part.getD c []).getD 0 0 = (lowSumsChunk44 (KStage 0 1) (Ap2PowK0B1s0.b1.getD c 0)).1 ∧
      (Ap2PowK0S34.s0_p1_part.getD c []).getD 1 0 = (lowSumsChunk44 (KStage 0 1) (Ap2PowK0B1s0.b1.getD c 0)).2 := by
    intro c hc
    have hc7 : c < 7 := lt_of_lt_of_le hc (by decide)
    rw [Ap2PowK0S34.s0_p1_part_eq, map_range_getD 7 c _ _ hc7]
    exact ⟨rfl, rfl⟩
  have hm1 := stageMom0P1FromPre_sound (by decide) Ap2PowK0B1s0.b1_sound (hlt28_0 1 (by decide)) hpart1
  dsimp only at hm1
  have hm1_e : m1 = stageMomP1FromPre 0 Ap2PowK0S34.s0_p1_part := m1_eq
  rw [← hm1_e] at hm1
  have hpart2 : ∀ c < stageW0 0 2 false / KStage 0 2,
      (Ap2PowK0S34.s0_p2_part.getD c []).getD 0 0 = (lowSumsChunk44 (KStage 0 2) (b2_full.getD c 0)).1 ∧
      (Ap2PowK0S34.s0_p2_part.getD c []).getD 1 0 = (lowSumsChunk44 (KStage 0 2) (b2_full.getD c 0)).2 := by
    intro c hc
    have hc8 : c < 8 := lt_of_lt_of_le hc (by decide)
    have hpre : b2_full.getD c 0 = Ap2PowK0B2s0.b2_pre.getD c 0 := by
      rw [b2_full_def]
      exact list_append2_getD_lt Ap2PowK0B2s0.b2_pre b2_c8 b2_c9 0 (by rw [Ap2PowK0B2s0.b2_pre_len]; exact hc8)
    rw [Ap2PowK0S34.s0_p2_part_eq, map_range_getD 8 c _ _ hc8, hpre]
    exact ⟨rfl, rfl⟩
  have hrem2 : stageW0 0 2 false % KStage 0 2 ≠ 0 →
      b2_8.getD 0 0 = (lowSumsRem44 (KStage 0 2) (stageW0 0 2 false) (b2_full.getD (stageW0 0 2 false / KStage 0 2) 0)).1 ∧
      b2_8.getD 1 0 = (lowSumsRem44 (KStage 0 2) (stageW0 0 2 false) (b2_full.getD (stageW0 0 2 false / KStage 0 2) 0)).2 := by
    intro _
    have hdiv : stageW0 0 2 false / KStage 0 2 = 8 := by decide
    have h28 : b2_full.getD 8 0 = b2_c8 := b2_full_getD_8
    rw [hdiv, b2_8_eq, h28]
    generalize b2_c8 = cv28
    dsimp only
    unfold streamChunk2Tail
    rw [streamChunk2TailLit_get0 _ _ _ _ _ (by decide), streamChunk2TailLit_get1 _ _ _ _ _ (by decide)]
    exact ⟨rfl, rfl⟩
  have hwin2 : b2_8.getD 2 0 + b2_9.getD 2 0 =
      (if evalStageMom44PairSplitLen 0 2 = 0 then 0
       else
         let K := KStage 0 2
         let start := stageW0 0 2 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 0 2 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 0 2) (c0 + i) (b2_full.getD (c0 + i) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 0 2 ≠ 0 := by decide
    have hc0 : stageW0 0 2 false / KStage 0 2 = 8 := by decide
    have hc1 : (stageW0 0 2 false + evalStageMom44PairSplitLen 0 2 - 1) / KStage 0 2 = 9 := by decide
    have h28 : b2_full.getD 8 0 = b2_c8 := b2_full_getD_8
    have h29 : b2_full.getD 9 0 = b2_c9 := b2_full_getD_9
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (9 + 1 - 8 : ℕ) = 2 from rfl]
    rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]
    refine add_add_zero_eq rfl ?_ ?_
    · rw [b2_8_eq, show (8 + 0 : ℕ) = 8 from rfl, h28]; exact streamChunk2TailLit_get2 _ _ _ _ _
    · rw [b2_9_eq, show (8 + 1 : ℕ) = 9 from rfl, h29]; exact streamChunk2TailLit_get2 _ _ _ _ _
  have hm2 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) b2_sound (hlt28_0 2 (by decide)) hpart2 hrem2 hwin2
  dsimp only at hm2
  have hm2_F : m2_F.getD 0 0 =
      evalStageMom44SideSplit 0 2 false
        (lowSumsRange44to30FromPre (KStage 0 2) (stageW0 0 2 false) (Ap2PowK0S34.s0_p2_part) (b2_8.getD 0 0) (b2_8.getD 1 0)).1
        (lowSumsRange44to30FromPre (KStage 0 2) (stageW0 0 2 false) (Ap2PowK0S34.s0_p2_part) (b2_8.getD 0 0) (b2_8.getD 1 0)).2
        (b2_8.getD 2 0 + b2_9.getD 2 0) := by
    rw [m2_F_eq]; exact getD_singleton_zero _ _
  have hm2_T : m2_T.getD 0 0 =
      evalStageMom44SideSplit 0 2 true
        (lowSumsRange44to30FromPre (KStage 0 2) (stageW0 0 2 false) (Ap2PowK0S34.s0_p2_part) (b2_8.getD 0 0) (b2_8.getD 1 0)).1
        (lowSumsRange44to30FromPre (KStage 0 2) (stageW0 0 2 false) (Ap2PowK0S34.s0_p2_part) (b2_8.getD 0 0) (b2_8.getD 1 0)).2
        (b2_8.getD 2 0 + b2_9.getD 2 0) := by
    rw [m2_T_eq]; exact getD_singleton_zero _ _
  rw [← hm2_F, ← hm2_T] at hm2
  have hpart3 : ∀ c < stageW0 0 3 false / KStage 0 3,
      (([Ap2PowK0S34.s0_b3_bun_0.getD 0 [], Ap2PowK0S34.s0_b3_bun_1.getD 0 [], Ap2PowK0S34.s0_b3_mom_2, Ap2PowK0S34.s0_b3_mom_3, Ap2PowK0S34.s0_b3_mom_4, Ap2PowK0S34.s0_b3_mom_5] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 0 3) (b3_full.getD c 0)).1 ∧
      (([Ap2PowK0S34.s0_b3_bun_0.getD 0 [], Ap2PowK0S34.s0_b3_bun_1.getD 0 [], Ap2PowK0S34.s0_b3_mom_2, Ap2PowK0S34.s0_b3_mom_3, Ap2PowK0S34.s0_b3_mom_4, Ap2PowK0S34.s0_b3_mom_5] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 0 3) (b3_full.getD c 0)).2 := by
    intro c hc
    have hc6 : c < 6 := lt_of_lt_of_le hc (by decide)
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [getD_6_0, Ap2PowK0S34.s0_b3_bun_0_eq]
      have h30 : b3_full.getD 0 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 0 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 0) := by unfold b3_full; exact getD_8_0 _ _ _ _ _ _ _ _ _
      rw [h30]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 3) 0 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 0) = cv30; dsimp only; rw [getD_pair_zero]; unfold Ap2PowK0S34.streamChunk3Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_6_1, Ap2PowK0S34.s0_b3_bun_1_eq]
      have h31 : b3_full.getD 1 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 1 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 1) := by unfold b3_full; exact getD_8_1 _ _ _ _ _ _ _ _ _
      rw [h31]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 3) 1 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 1) = cv31; dsimp only; rw [getD_pair_zero]; unfold Ap2PowK0S34.streamChunk3Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_6_2, Ap2PowK0S34.s0_b3_mom_2_eq]
      have h32 : b3_full.getD 2 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 2 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 2) := by unfold b3_full; exact getD_8_2 _ _ _ _ _ _ _ _ _
      rw [h32]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 3) 2 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 2) = cv32; unfold Ap2PowK0S34.streamChunk3Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_6_3, Ap2PowK0S34.s0_b3_mom_3_eq]
      have h33 : b3_full.getD 3 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 3 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 3) := by unfold b3_full; exact getD_8_3 _ _ _ _ _ _ _ _ _
      rw [h33]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 3) 3 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 3) = cv33; unfold Ap2PowK0S34.streamChunk3Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_6_4, Ap2PowK0S34.s0_b3_mom_4_eq]
      have h34 : b3_full.getD 4 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 4 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 4) := by unfold b3_full; exact getD_8_4 _ _ _ _ _ _ _ _ _
      rw [h34]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 3) 4 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 4) = cv34; unfold Ap2PowK0S34.streamChunk3Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_6_5, Ap2PowK0S34.s0_b3_mom_5_eq]
      have h35 : b3_full.getD 5 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 5 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 5) := by unfold b3_full; exact getD_8_5 _ _ _ _ _ _ _ _ _
      rw [h35]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 3) 5 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 5) = cv35; unfold Ap2PowK0S34.streamChunk3Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hrem3 : stageW0 0 3 false % KStage 0 3 ≠ 0 →
      Ap2PowK0S34.s0_b3_mom_6.getD 2 0 = (lowSumsRem44 (KStage 0 3) (stageW0 0 3 false) (b3_full.getD (stageW0 0 3 false / KStage 0 3) 0)).1 ∧
      Ap2PowK0S34.s0_b3_mom_6.getD 3 0 = (lowSumsRem44 (KStage 0 3) (stageW0 0 3 false) (b3_full.getD (stageW0 0 3 false / KStage 0 3) 0)).2 := by
    intro _
    have hdiv : stageW0 0 3 false / KStage 0 3 = 6 := by decide
    have h36 : b3_full.getD 6 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 6 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 6) := by unfold b3_full; exact getD_8_6 _ _ _ _ _ _ _ _ _
    rw [hdiv, Ap2PowK0S34.s0_b3_mom_6_eq, h36]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 3) 6 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 6) = cv36; unfold Ap2PowK0S34.streamChunk3Mom
    rw [Ap2PowK0S34.streamChunkMomLit_get2 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get3 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hwin3 : Ap2PowK0S34.s0_b3_mom_6.getD 4 0 + Ap2PowK0S34.s0_b3_mom_7.getD 4 0 =
      (if evalStageMom44PairSplitLen 0 3 = 0 then 0
       else
         let K := KStage 0 3
         let start := stageW0 0 3 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 0 3 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 0 3) (c0 + i) (b3_full.getD (c0 + i) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 0 3 ≠ 0 := by decide
    have hc0 : stageW0 0 3 false / KStage 0 3 = 6 := by decide
    have hc1 : (stageW0 0 3 false + evalStageMom44PairSplitLen 0 3 - 1) / KStage 0 3 = 7 := by decide
    have h36 : b3_full.getD 6 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 6 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 6) := by unfold b3_full; exact getD_8_6 _ _ _ _ _ _ _ _ _
    have h37 : b3_full.getD 7 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 7 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 7) := by unfold b3_full; exact getD_8_7 _ _ _ _ _ _ _ _ _
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (7 + 1 - 6 : ℕ) = 2 from rfl]
    rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]
    refine add_add_zero_eq rfl ?_ ?_
    · rw [Ap2PowK0S34.s0_b3_mom_6_eq, show (6 + 0 : ℕ) = 6 from rfl, h36]; exact Ap2PowK0S34.streamChunkMomLit_get4 _ _ _ _ _
    · rw [Ap2PowK0S34.s0_b3_mom_7_eq, show (6 + 1 : ℕ) = 7 from rfl, h37]; exact Ap2PowK0S34.streamChunkMomLit_get4 _ _ _ _ _
  have hm3 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) b3_sound (hlt28_0 3 (by decide)) hpart3 hrem3 hwin3
  dsimp only at hm3
  have hm3_F : m3_F.getD 0 0 =
      evalStageMom44SideSplit 0 3 false
        (lowSumsRange44to30FromPre (KStage 0 3) (stageW0 0 3 false) ([Ap2PowK0S34.s0_b3_bun_0.getD 0 [], Ap2PowK0S34.s0_b3_bun_1.getD 0 [], Ap2PowK0S34.s0_b3_mom_2, Ap2PowK0S34.s0_b3_mom_3, Ap2PowK0S34.s0_b3_mom_4, Ap2PowK0S34.s0_b3_mom_5]) (Ap2PowK0S34.s0_b3_mom_6.getD 2 0) (Ap2PowK0S34.s0_b3_mom_6.getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 0 3) (stageW0 0 3 false) ([Ap2PowK0S34.s0_b3_bun_0.getD 0 [], Ap2PowK0S34.s0_b3_bun_1.getD 0 [], Ap2PowK0S34.s0_b3_mom_2, Ap2PowK0S34.s0_b3_mom_3, Ap2PowK0S34.s0_b3_mom_4, Ap2PowK0S34.s0_b3_mom_5]) (Ap2PowK0S34.s0_b3_mom_6.getD 2 0) (Ap2PowK0S34.s0_b3_mom_6.getD 3 0)).2
        (Ap2PowK0S34.s0_b3_mom_6.getD 4 0 + Ap2PowK0S34.s0_b3_mom_7.getD 4 0) := by
    rw [m3_F_eq]; exact getD_singleton_zero _ _
  have hm3_T : m3_T.getD 0 0 =
      evalStageMom44SideSplit 0 3 true
        (lowSumsRange44to30FromPre (KStage 0 3) (stageW0 0 3 false) ([Ap2PowK0S34.s0_b3_bun_0.getD 0 [], Ap2PowK0S34.s0_b3_bun_1.getD 0 [], Ap2PowK0S34.s0_b3_mom_2, Ap2PowK0S34.s0_b3_mom_3, Ap2PowK0S34.s0_b3_mom_4, Ap2PowK0S34.s0_b3_mom_5]) (Ap2PowK0S34.s0_b3_mom_6.getD 2 0) (Ap2PowK0S34.s0_b3_mom_6.getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 0 3) (stageW0 0 3 false) ([Ap2PowK0S34.s0_b3_bun_0.getD 0 [], Ap2PowK0S34.s0_b3_bun_1.getD 0 [], Ap2PowK0S34.s0_b3_mom_2, Ap2PowK0S34.s0_b3_mom_3, Ap2PowK0S34.s0_b3_mom_4, Ap2PowK0S34.s0_b3_mom_5]) (Ap2PowK0S34.s0_b3_mom_6.getD 2 0) (Ap2PowK0S34.s0_b3_mom_6.getD 3 0)).2
        (Ap2PowK0S34.s0_b3_mom_6.getD 4 0 + Ap2PowK0S34.s0_b3_mom_7.getD 4 0) := by
    rw [m3_T_eq]; exact getD_singleton_zero _ _
  rw [← hm3_F, ← hm3_T] at hm3
  have hpart4 : ∀ c < stageW0 0 4 false / KStage 0 4,
      (([Ap2PowK0S34.s0_b4_bun_0.getD 0 [], Ap2PowK0S34.s0_b4_bun_1.getD 0 [], Ap2PowK0S34.s0_b4_bun_2.getD 0 [], Ap2PowK0S34.s0_b4_bun_3.getD 0 [], Ap2PowK0S34.s0_b4_bun_4.getD 0 []] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 0 4) (b4_full.getD c 0)).1 ∧
      (([Ap2PowK0S34.s0_b4_bun_0.getD 0 [], Ap2PowK0S34.s0_b4_bun_1.getD 0 [], Ap2PowK0S34.s0_b4_bun_2.getD 0 [], Ap2PowK0S34.s0_b4_bun_3.getD 0 [], Ap2PowK0S34.s0_b4_bun_4.getD 0 []] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 0 4) (b4_full.getD c 0)).2 := by
    intro c hc
    have hc5 : c < 5 := lt_of_lt_of_le hc (by decide)
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · rw [getD_5_0, Ap2PowK0S34.s0_b4_bun_0_eq]
      have h40 : b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 0 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 0) := by unfold b4_full; exact getD_7_0 _ _ _ _ _ _ _ _
      rw [h40]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 4) 0 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 0) = cv40; dsimp only; rw [getD_5_0]; unfold Ap2PowK0S34.streamChunk4Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_5_1, Ap2PowK0S34.s0_b4_bun_1_eq]
      have h41 : b4_full.getD 1 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 1 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 1) := by unfold b4_full; exact getD_7_1 _ _ _ _ _ _ _ _
      rw [h41]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 4) 1 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 1) = cv41; dsimp only; rw [getD_quad_0]; unfold Ap2PowK0S34.streamChunk4Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_5_2, Ap2PowK0S34.s0_b4_bun_2_eq]
      have h42 : b4_full.getD 2 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 2 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 2) := by unfold b4_full; exact getD_7_2 _ _ _ _ _ _ _ _
      rw [h42]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 4) 2 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 2) = cv42; dsimp only; rw [getD_triple_0]; unfold Ap2PowK0S34.streamChunk4Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_5_3, Ap2PowK0S34.s0_b4_bun_3_eq]
      have h43 : b4_full.getD 3 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 3 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 3) := by unfold b4_full; exact getD_7_3 _ _ _ _ _ _ _ _
      rw [h43]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 4) 3 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 3) = cv43; dsimp only; rw [getD_triple_0]; unfold Ap2PowK0S34.streamChunk4Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
    · rw [getD_5_4, Ap2PowK0S34.s0_b4_bun_4_eq]
      have h44 : b4_full.getD 4 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 4 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 4) := by unfold b4_full; exact getD_7_4 _ _ _ _ _ _ _ _
      rw [h44]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 4) 4 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 4) = cv44; dsimp only; rw [getD_pair_zero]; unfold Ap2PowK0S34.streamChunk4Mom
      rw [Ap2PowK0S34.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hrem4 : stageW0 0 4 false % KStage 0 4 ≠ 0 →
      Ap2PowK0S34.s0_b4_mom_5.getD 2 0 = (lowSumsRem44 (KStage 0 4) (stageW0 0 4 false) (b4_full.getD (stageW0 0 4 false / KStage 0 4) 0)).1 ∧
      Ap2PowK0S34.s0_b4_mom_5.getD 3 0 = (lowSumsRem44 (KStage 0 4) (stageW0 0 4 false) (b4_full.getD (stageW0 0 4 false / KStage 0 4) 0)).2 := by
    intro _
    have hdiv : stageW0 0 4 false / KStage 0 4 = 5 := by decide
    have h45 : b4_full.getD 5 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 5 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 5) := by unfold b4_full; exact getD_7_5 _ _ _ _ _ _ _ _
    rw [hdiv, Ap2PowK0S34.s0_b4_mom_5_eq, h45]; generalize truncChunkZ 44 (Kchunk 0) (limStage 0 4) 5 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 5) = cv45; unfold Ap2PowK0S34.streamChunk4Mom
    rw [Ap2PowK0S34.streamChunkMomLit_get2 _ _ _ _ _ (by decide), Ap2PowK0S34.streamChunkMomLit_get3 _ _ _ _ _ (by decide)]; exact ⟨rfl, rfl⟩
  have hwin4 : Ap2PowK0S34.s0_b4_mom_5.getD 4 0 + Ap2PowK0S34.s0_b4_mom_6.getD 4 0 =
      (if evalStageMom44PairSplitLen 0 4 = 0 then 0
       else
         let K := KStage 0 4
         let start := stageW0 0 4 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 0 4 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 0 4) (c0 + i) (b4_full.getD (c0 + i) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 0 4 ≠ 0 := by decide
    have hc0 : stageW0 0 4 false / KStage 0 4 = 5 := by decide
    have hc1 : (stageW0 0 4 false + evalStageMom44PairSplitLen 0 4 - 1) / KStage 0 4 = 6 := by decide
    have h45 : b4_full.getD 5 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 5 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 5) := by unfold b4_full; exact getD_7_5 _ _ _ _ _ _ _ _
    have h46 : b4_full.getD 6 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 6 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 6) := by unfold b4_full; exact getD_7_6 _ _ _ _ _ _ _ _
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (6 + 1 - 5 : ℕ) = 2 from rfl]
    rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]
    refine add_add_zero_eq rfl ?_ ?_
    · rw [Ap2PowK0S34.s0_b4_mom_5_eq, show (5 + 0 : ℕ) = 5 from rfl, h45]; exact Ap2PowK0S34.streamChunkMomLit_get4 _ _ _ _ _
    · rw [Ap2PowK0S34.s0_b4_mom_6_eq, show (5 + 1 : ℕ) = 6 from rfl, h46]; exact Ap2PowK0S34.streamChunkMomLit_get4 _ _ _ _ _
  have hm4 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) b4_sound (hlt28_0 4 (by decide)) hpart4 hrem4 hwin4
  dsimp only at hm4
  have hm4_F : m4_F.getD 0 0 =
      evalStageMom44SideSplit 0 4 false
        (lowSumsRange44to30FromPre (KStage 0 4) (stageW0 0 4 false) ([Ap2PowK0S34.s0_b4_bun_0.getD 0 [], Ap2PowK0S34.s0_b4_bun_1.getD 0 [], Ap2PowK0S34.s0_b4_bun_2.getD 0 [], Ap2PowK0S34.s0_b4_bun_3.getD 0 [], Ap2PowK0S34.s0_b4_bun_4.getD 0 []]) (Ap2PowK0S34.s0_b4_mom_5.getD 2 0) (Ap2PowK0S34.s0_b4_mom_5.getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 0 4) (stageW0 0 4 false) ([Ap2PowK0S34.s0_b4_bun_0.getD 0 [], Ap2PowK0S34.s0_b4_bun_1.getD 0 [], Ap2PowK0S34.s0_b4_bun_2.getD 0 [], Ap2PowK0S34.s0_b4_bun_3.getD 0 [], Ap2PowK0S34.s0_b4_bun_4.getD 0 []]) (Ap2PowK0S34.s0_b4_mom_5.getD 2 0) (Ap2PowK0S34.s0_b4_mom_5.getD 3 0)).2
        (Ap2PowK0S34.s0_b4_mom_5.getD 4 0 + Ap2PowK0S34.s0_b4_mom_6.getD 4 0) := by
    rw [m4_F_eq]; exact getD_singleton_zero _ _
  have hm4_T : m4_T.getD 0 0 =
      evalStageMom44SideSplit 0 4 true
        (lowSumsRange44to30FromPre (KStage 0 4) (stageW0 0 4 false) ([Ap2PowK0S34.s0_b4_bun_0.getD 0 [], Ap2PowK0S34.s0_b4_bun_1.getD 0 [], Ap2PowK0S34.s0_b4_bun_2.getD 0 [], Ap2PowK0S34.s0_b4_bun_3.getD 0 [], Ap2PowK0S34.s0_b4_bun_4.getD 0 []]) (Ap2PowK0S34.s0_b4_mom_5.getD 2 0) (Ap2PowK0S34.s0_b4_mom_5.getD 3 0)).1
        (lowSumsRange44to30FromPre (KStage 0 4) (stageW0 0 4 false) ([Ap2PowK0S34.s0_b4_bun_0.getD 0 [], Ap2PowK0S34.s0_b4_bun_1.getD 0 [], Ap2PowK0S34.s0_b4_bun_2.getD 0 [], Ap2PowK0S34.s0_b4_bun_3.getD 0 [], Ap2PowK0S34.s0_b4_bun_4.getD 0 []]) (Ap2PowK0S34.s0_b4_mom_5.getD 2 0) (Ap2PowK0S34.s0_b4_mom_5.getD 3 0)).2
        (Ap2PowK0S34.s0_b4_mom_5.getD 4 0 + Ap2PowK0S34.s0_b4_mom_6.getD 4 0) := by
    rw [m4_T_eq]; exact getD_singleton_zero _ _
  rw [← hm4_F, ← hm4_T] at hm4
  have hpart5 : ∀ c < stageW0 0 5 false / KStage 0 5,
      (([[(lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).2]] : List (List ℕ)).getD c []).getD 0 0 =
        (lowSumsChunk44 (KStage 0 5) (b5.getD c 0)).1 ∧
      (([[(lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).2]] : List (List ℕ)).getD c []).getD 1 0 =
        (lowSumsChunk44 (KStage 0 5) (b5.getD c 0)).2 := by
    intro c hc
    have hc3 : c < 3 := lt_of_lt_of_le hc (by decide)
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · rw [getD_triple_0, getD_pair_zero, getD_pair_one]; exact ⟨rfl, rfl⟩
    · rw [getD_triple_1, getD_pair_zero, getD_pair_one]; exact ⟨rfl, rfl⟩
    · rw [getD_triple_2, getD_pair_zero, getD_pair_one]; exact ⟨rfl, rfl⟩
  have hrem5 : stageW0 0 5 false % KStage 0 5 ≠ 0 →
      (lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).1 =
        (lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD (stageW0 0 5 false / KStage 0 5) 0)).1 ∧
      (lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).2 =
        (lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD (stageW0 0 5 false / KStage 0 5) 0)).2 := by
    intro _; have hdiv : stageW0 0 5 false / KStage 0 5 = 3 := by decide
    rw [hdiv]; exact ⟨rfl, rfl⟩
  have hwin5 : extractWinSeg44to30 (KStage 0 5) (stageW0 0 5 false) (evalStageMom44PairSplitLen 0 5) 3 (b5.getD 3 0) +
      extractWinSeg44to30 (KStage 0 5) (stageW0 0 5 false) (evalStageMom44PairSplitLen 0 5) 4 (b5.getD 4 0) =
      (if evalStageMom44PairSplitLen 0 5 = 0 then 0
       else
         let K := KStage 0 5
         let start := stageW0 0 5 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 0 5 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 0 5) (c0 + i) (b5.getD (c0 + i) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 0 5 ≠ 0 := by decide
    have hc0 : stageW0 0 5 false / KStage 0 5 = 3 := by decide
    have hc1 : (stageW0 0 5 false + evalStageMom44PairSplitLen 0 5 - 1) / KStage 0 5 = 4 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (4 + 1 - 3 : ℕ) = 2 from rfl]
    rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]
    refine add_add_zero_eq rfl ?_ ?_
    · rw [show (3 + 0 : ℕ) = 3 from rfl]
    · rw [show (3 + 1 : ℕ) = 4 from rfl]
  have hm5 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) hb5 (hlt28_0 5 (by decide)) hpart5 hrem5 hwin5
  dsimp only at hm5
  have hb5_0 : b5_st.getD 0 0 =
      (lowSumsRange44to30FromPre (KStage 0 5) (stageW0 0 5 false) ([[(lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).2]]) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).1) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).2)).1 := by
    rw [b5_st_eq]; dsimp only [b5]; exact getD_triple_0 _ _ _ _
  have hb5_1 : b5_st.getD 1 0 =
      (lowSumsRange44to30FromPre (KStage 0 5) (stageW0 0 5 false) ([[(lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).2]]) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).1) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).2)).2 := by
    rw [b5_st_eq]; dsimp only [b5]; exact getD_triple_1 _ _ _ _
  have hb5_2 : b5_st.getD 2 0 = (extractWinSeg44to30 (KStage 0 5) (stageW0 0 5 false) (evalStageMom44PairSplitLen 0 5) 3 (b5.getD 3 0) + extractWinSeg44to30 (KStage 0 5) (stageW0 0 5 false) (evalStageMom44PairSplitLen 0 5) 4 (b5.getD 4 0)) := by
    rw [b5_st_eq]; dsimp only [b5]; exact getD_triple_2 _ _ _ _
  have hm5_F : m5_F.getD 0 0 =
      evalStageMom44SideSplit 0 5 false
        (lowSumsRange44to30FromPre (KStage 0 5) (stageW0 0 5 false) ([[(lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).2]]) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).1) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 0 5) (stageW0 0 5 false) ([[(lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).2]]) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).1) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).2)).2
        (extractWinSeg44to30 (KStage 0 5) (stageW0 0 5 false) (evalStageMom44PairSplitLen 0 5) 3 (b5.getD 3 0) + extractWinSeg44to30 (KStage 0 5) (stageW0 0 5 false) (evalStageMom44PairSplitLen 0 5) 4 (b5.getD 4 0)) := by
    rw [m5_F_eq, getD_singleton_zero, hb5_0, hb5_1, hb5_2]
  have hm5_T : m5_T.getD 0 0 =
      evalStageMom44SideSplit 0 5 true
        (lowSumsRange44to30FromPre (KStage 0 5) (stageW0 0 5 false) ([[(lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).2]]) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).1) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 0 5) (stageW0 0 5 false) ([[(lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 1 0)).2], [(lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).1, (lowSumsChunk44 (KStage 0 5) (b5.getD 2 0)).2]]) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).1) ((lowSumsRem44 (KStage 0 5) (stageW0 0 5 false) (b5.getD 3 0)).2)).2
        (extractWinSeg44to30 (KStage 0 5) (stageW0 0 5 false) (evalStageMom44PairSplitLen 0 5) 3 (b5.getD 3 0) + extractWinSeg44to30 (KStage 0 5) (stageW0 0 5 false) (evalStageMom44PairSplitLen 0 5) 4 (b5.getD 4 0)) := by
    rw [m5_T_eq, getD_singleton_zero, hb5_0, hb5_1, hb5_2]
  rw [← hm5_F, ← hm5_T] at hm5
  have hpart6 : ∀ c < stageW0 0 6 false / KStage 0 6,
      (([[(lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).2]] : List (List ℕ)).getD c []).getD 0 0 =
        (lowSumsChunk44 (KStage 0 6) (b6.getD c 0)).1 ∧
      (([[(lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).2]] : List (List ℕ)).getD c []).getD 1 0 =
        (lowSumsChunk44 (KStage 0 6) (b6.getD c 0)).2 := by
    intro c hc
    have hc2 : c < 2 := lt_of_lt_of_le hc (by decide)
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_pair_zero, getD_pair_zero, getD_pair_one]; exact ⟨rfl, rfl⟩
    · rw [getD_pair_one, getD_pair_zero, getD_pair_one]; exact ⟨rfl, rfl⟩
  have hrem6 : stageW0 0 6 false % KStage 0 6 ≠ 0 →
      (lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).1 =
        (lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD (stageW0 0 6 false / KStage 0 6) 0)).1 ∧
      (lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).2 =
        (lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD (stageW0 0 6 false / KStage 0 6) 0)).2 := by
    intro _; have hdiv : stageW0 0 6 false / KStage 0 6 = 2 := by decide
    rw [hdiv]; exact ⟨rfl, rfl⟩
  have hwin6 : extractWinSeg44to30 (KStage 0 6) (stageW0 0 6 false) (evalStageMom44PairSplitLen 0 6) 2 (b6.getD 2 0) +
      extractWinSeg44to30 (KStage 0 6) (stageW0 0 6 false) (evalStageMom44PairSplitLen 0 6) 3 (b6.getD 3 0) =
      (if evalStageMom44PairSplitLen 0 6 = 0 then 0
       else
         let K := KStage 0 6
         let start := stageW0 0 6 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 0 6 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 0 6) (c0 + i) (b6.getD (c0 + i) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 0 6 ≠ 0 := by decide
    have hc0 : stageW0 0 6 false / KStage 0 6 = 2 := by decide
    have hc1 : (stageW0 0 6 false + evalStageMom44PairSplitLen 0 6 - 1) / KStage 0 6 = 3 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (3 + 1 - 2 : ℕ) = 2 from rfl]
    rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]
    refine add_add_zero_eq rfl ?_ ?_
    · rw [show (2 + 0 : ℕ) = 2 from rfl]
    · rw [show (2 + 1 : ℕ) = 3 from rfl]
  have hm6 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) hb6 (hlt28_0 6 (by decide)) hpart6 hrem6 hwin6
  dsimp only at hm6
  have hb6_0 : b6_st.getD 0 0 =
      (lowSumsRange44to30FromPre (KStage 0 6) (stageW0 0 6 false) ([[(lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).2]]) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).1) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).2)).1 := by
    rw [b6_st_eq]; dsimp only [b6]; exact getD_triple_0 _ _ _ _
  have hb6_1 : b6_st.getD 1 0 =
      (lowSumsRange44to30FromPre (KStage 0 6) (stageW0 0 6 false) ([[(lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).2]]) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).1) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).2)).2 := by
    rw [b6_st_eq]; dsimp only [b6]; exact getD_triple_1 _ _ _ _
  have hb6_2 : b6_st.getD 2 0 = (extractWinSeg44to30 (KStage 0 6) (stageW0 0 6 false) (evalStageMom44PairSplitLen 0 6) 2 (b6.getD 2 0) + extractWinSeg44to30 (KStage 0 6) (stageW0 0 6 false) (evalStageMom44PairSplitLen 0 6) 3 (b6.getD 3 0)) := by
    rw [b6_st_eq]; dsimp only [b6]; exact getD_triple_2 _ _ _ _
  have hm6_F : m6_F.getD 0 0 =
      evalStageMom44SideSplit 0 6 false
        (lowSumsRange44to30FromPre (KStage 0 6) (stageW0 0 6 false) ([[(lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).2]]) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).1) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 0 6) (stageW0 0 6 false) ([[(lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).2]]) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).1) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).2)).2
        (extractWinSeg44to30 (KStage 0 6) (stageW0 0 6 false) (evalStageMom44PairSplitLen 0 6) 2 (b6.getD 2 0) + extractWinSeg44to30 (KStage 0 6) (stageW0 0 6 false) (evalStageMom44PairSplitLen 0 6) 3 (b6.getD 3 0)) := by
    rw [m6_F_eq, getD_singleton_zero, hb6_0, hb6_1, hb6_2]
  have hm6_T : m6_T.getD 0 0 =
      evalStageMom44SideSplit 0 6 true
        (lowSumsRange44to30FromPre (KStage 0 6) (stageW0 0 6 false) ([[(lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).2]]) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).1) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 0 6) (stageW0 0 6 false) ([[(lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 0 0)).2], [(lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).1, (lowSumsChunk44 (KStage 0 6) (b6.getD 1 0)).2]]) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).1) ((lowSumsRem44 (KStage 0 6) (stageW0 0 6 false) (b6.getD 2 0)).2)).2
        (extractWinSeg44to30 (KStage 0 6) (stageW0 0 6 false) (evalStageMom44PairSplitLen 0 6) 2 (b6.getD 2 0) + extractWinSeg44to30 (KStage 0 6) (stageW0 0 6 false) (evalStageMom44PairSplitLen 0 6) 3 (b6.getD 3 0)) := by
    rw [m6_T_eq, getD_singleton_zero, hb6_0, hb6_1, hb6_2]
  rw [← hm6_F, ← hm6_T] at hm6
  have hpart7 : ∀ c < stageW0 0 7 false / KStage 0 7,
      (([] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 0 7) (b7.getD c 0)).1 ∧
      (([] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 0 7) (b7.getD c 0)).2 := by
    intro c hc; (have hdiv0 : stageW0 0 7 false / KStage 0 7 = 0 := by decide); omega
  have hrem7 : stageW0 0 7 false % KStage 0 7 ≠ 0 →
      (lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).1 =
        (lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD (stageW0 0 7 false / KStage 0 7) 0)).1 ∧
      (lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).2 =
        (lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD (stageW0 0 7 false / KStage 0 7) 0)).2 := by
    intro _; have hdiv0 : stageW0 0 7 false / KStage 0 7 = 0 := by decide
    rw [hdiv0]; exact ⟨rfl, rfl⟩
  have hwin7 : extractWinSeg44to30 (KStage 0 7) (stageW0 0 7 false) (evalStageMom44PairSplitLen 0 7) 0 (b7.getD 0 0) +
      extractWinSeg44to30 (KStage 0 7) (stageW0 0 7 false) (evalStageMom44PairSplitLen 0 7) 1 (b7.getD 1 0) =
      (if evalStageMom44PairSplitLen 0 7 = 0 then 0
       else
         let K := KStage 0 7
         let start := stageW0 0 7 false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen 0 7 - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen 0 7) (c0 + i) (b7.getD (c0 + i) 0)).sum) := by
    have hlen0 : evalStageMom44PairSplitLen 0 7 ≠ 0 := by decide
    have hc0 : stageW0 0 7 false / KStage 0 7 = 0 := by decide
    have hc1 : (stageW0 0 7 false + evalStageMom44PairSplitLen 0 7 - 1) / KStage 0 7 = 1 := by decide
    rw [if_neg hlen0]; dsimp only
    rw [hc0, hc1, show (1 + 1 - 0 : ℕ) = 2 from rfl]
    rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]
    refine add_add_zero_eq rfl ?_ ?_
    · rw [show (0 + 0 : ℕ) = 0 from rfl]
    · rw [show (0 + 1 : ℕ) = 1 from rfl]
  have hm7 := stageMom0SideSplitPre_sound (by decide) (by decide) (by decide) hb7 (hlt28_0 7 (by decide)) hpart7 hrem7 hwin7
  dsimp only at hm7
  have hb7_0 : b7_st.getD 0 0 =
      (lowSumsRange44to30FromPre (KStage 0 7) (stageW0 0 7 false) ([]) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).1) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).2)).1 := by
    rw [b7_st_eq]; dsimp only [b7]; exact getD_triple_0 _ _ _ _
  have hb7_1 : b7_st.getD 1 0 =
      (lowSumsRange44to30FromPre (KStage 0 7) (stageW0 0 7 false) ([]) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).1) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).2)).2 := by
    rw [b7_st_eq]; dsimp only [b7]; exact getD_triple_1 _ _ _ _
  have hb7_2 : b7_st.getD 2 0 = (extractWinSeg44to30 (KStage 0 7) (stageW0 0 7 false) (evalStageMom44PairSplitLen 0 7) 0 (b7.getD 0 0) + extractWinSeg44to30 (KStage 0 7) (stageW0 0 7 false) (evalStageMom44PairSplitLen 0 7) 1 (b7.getD 1 0)) := by
    rw [b7_st_eq]; dsimp only [b7]; exact getD_triple_2 _ _ _ _
  have hm7_F : m7_F.getD 0 0 =
      evalStageMom44SideSplit 0 7 false
        (lowSumsRange44to30FromPre (KStage 0 7) (stageW0 0 7 false) ([]) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).1) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 0 7) (stageW0 0 7 false) ([]) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).1) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).2)).2
        (extractWinSeg44to30 (KStage 0 7) (stageW0 0 7 false) (evalStageMom44PairSplitLen 0 7) 0 (b7.getD 0 0) + extractWinSeg44to30 (KStage 0 7) (stageW0 0 7 false) (evalStageMom44PairSplitLen 0 7) 1 (b7.getD 1 0)) := by
    rw [m7_F_eq, getD_singleton_zero, hb7_0, hb7_1, hb7_2]
  have hm7_T : m7_T.getD 0 0 =
      evalStageMom44SideSplit 0 7 true
        (lowSumsRange44to30FromPre (KStage 0 7) (stageW0 0 7 false) ([]) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).1) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).2)).1
        (lowSumsRange44to30FromPre (KStage 0 7) (stageW0 0 7 false) ([]) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).1) ((lowSumsRem44 (KStage 0 7) (stageW0 0 7 false) (b7.getD 0 0)).2)).2
        (extractWinSeg44to30 (KStage 0 7) (stageW0 0 7 false) (evalStageMom44PairSplitLen 0 7) 0 (b7.getD 0 0) + extractWinSeg44to30 (KStage 0 7) (stageW0 0 7 false) (evalStageMom44PairSplitLen 0 7) 1 (b7.getD 1 0)) := by
    rw [m7_T_eq, getD_singleton_zero, hb7_0, hb7_1, hb7_2]
  rw [← hm7_F, ← hm7_T] at hm7
  have hp := combineStageMoms0_sound (by decide) hsupp hm1 hm2 hm3 hm4 hm5 hm6 hm7 hlt28_0
  rw [show p00_val = p00_val_raw.1 from rfl, p00_val_raw.2, m7_T_emp, cond_false_eq, bp0.2]
  exact hp

def s8_0_0 : ℕ :=
  s8FromB4_of_co 0 ((Ap2PowK0S34.s0_b4_bun_0.getD 4 []).getD 0 0)

theorem s8_0_0_eq :
    s8_0_0 = Ap2PowMomentLaw.packed 96 (nOutStage 0 8 * KStage 0 8) (fun i => truncFn (limStage 0 8) (stageFn 0 8) i) := by
  have hsupp := atom_logBin_supp 0 (by decide)
  have hbd := scalar_bounds_all 0 (by decide)
  have hb4 := b4_sound
  have h40 : b4_full.getD 0 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 0 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 0) := by unfold b4_full; exact getD_7_0 _ _ _ _ _ _ _ _
  have hco : (Ap2PowK0S34.s0_b4_bun_0.getD 4 []).getD 0 0 =
      coarsenTruncChunkZ 8 44 (Kchunk 0 / 256) (limStage 0 8) 0 (b4_full.getD 0 0) := by
    rw [Ap2PowK0S34.s0_b4_bun_0_eq, ← h40]; dsimp only
    rw [getD_5_4, getD_singleton_zero]
    rw [b4_chunk_co16_of_co4_0 (by decide) (by decide) (hlt28_0 4 (by decide)) hb4]
    rw [b4_chunk_co64_of_co16_0 (by decide) (by decide) (hlt28_0 4 (by decide)) hb4]
    exact b4_co256_of_co64_0 (by decide) (hlt28_0 4 (by decide)) hb4
  exact s8FromB4_of_co_sound (by decide) hsupp hbd hb4 hco

end Ap2PowK0Ends0
end
