import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.BpAll
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T2B1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T2B2s1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T2S4s1

noncomputable section
namespace Ap2PowK2T2Ends1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1A Ap2PowBpAll Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

private theorem getD_cons_zero {α : Type*} (a : α) (xs : List α) (d : α) : (a :: xs).getD 0 d = a := rfl
private theorem getD_cons_succ {α : Type*} (a : α) (xs : List α) (n : ℕ) (d : α) : (a :: xs).getD (n + 1) d = xs.getD n d := rfl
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
private theorem getD_pent_0 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 0 d = a := rfl
private theorem getD_pent_1 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 1 d = b := rfl
private theorem getD_pent_2 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 2 d = c := rfl
private theorem getD_pent_3 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 3 d = e := rfl
private theorem getD_pent_4 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 4 d = f := rfl
private theorem sum_map_range_one (f : ℕ → ℕ) : ((List.range 1).map f).sum = f 0 := by simp
private theorem sum_map_range_two (f : ℕ → ℕ) : ((List.range 2).map f).sum = f 0 + f 1 := by simp [List.range_succ]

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

private theorem coarsenTruncVecChunkZ_comp2 {r1 Kout2 lim1 lim2 c d : ℕ}
    (hr1 : 1 ≤ r1) (hK28 : 2 ^ (r1 + 1) * Kout2 < 2 ^ 28)
    (hlim : 4 * lim2 ≤ lim1)
    {row : List ℕ} {F : ℕ → ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B)
    (hSB : ((2 ^ (r1 + 2) : ℕ) : ℤ) * B < (2 ^ 43 : ℤ))
    (hrow : EncList 44 (2 ^ (r1 + 2) * Kout2) d row F)
    (hF : ∀ u < d, ∀ j < 2 ^ (r1 + 2) * Kout2, |F u j| ≤ B) :
    coarsenTruncVecChunkZ 2 44 Kout2 lim2 c (coarsenTruncVecChunkZ r1 44 (4 * Kout2) lim1 c row) =
    coarsenTruncVecChunkZ (r1 + 2) 44 Kout2 lim2 c row := by
  unfold coarsenTruncVecChunkZ
  dsimp only
  simp only [map_range_getD_eq_map 0]
  rw [List.map_map]
  refine List.ext_getElem (by simp) fun u hu1 hu2 => ?_
  simp only [List.getElem_map, Function.comp_apply]
  have hlen : u < row.length := by simp only [List.length_map] at hu2; exact hu2
  have hud : u < d := hrow.1 ▸ hlen
  have hu_get : row[u] = row.getD u 0 := by
    simp [List.getD_eq_getElem?_getD, hlen]
  rw [hu_get, (hrow.2 u hud).2]
  exact coarsenTruncChunkZ_comp2 hr1 hK28 hlim hB hSB (hF u hud)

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

private theorem b4_chunk_co16_of_co4_pos {k σ t c : ℕ} (hk : k ≤ 4) (ht : t ≤ k)
    (hc : c < nChunks (Kchunk k / 16) (limStage k 6)) (hdim_eq : coordDim t = 2 ^ (t - 1))
    (hS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28)
    {b4 : List (List ℕ)} (hb4 : BlockStagePos k σ t 4 b4) :
    coarsenTruncVecChunkZ 2 44 (Kchunk k / 16) (limStage k 6) c
      (coarsenTruncVecChunkZ 2 44 (Kchunk k / 4) (limStage k 5) c (b4.getD c [])) =
    coarsenTruncVecChunkZ 4 44 (Kchunk k / 16) (limStage k 6) c (b4.getD c []) := by
  have hp : 2 ^ (2 + 1) * (Kchunk k / 16) < 2 ^ 28 ∧ 4 * limStage k 6 ≤ limStage k 5 ∧
      nChunks (Kchunk k / 16) (limStage k 6) ≤ nOutStage k 4 ∧
      4 * (Kchunk k / 16) = Kchunk k / 4 ∧ 2 ^ 4 * (Kchunk k / 16) = KStage k 4 ∧
      ((2 ^ 4 : ℕ) : ℤ) * (2 ^ 28 : ℤ) < (2 ^ 43 : ℤ) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp with ⟨hK28, hlim, hn46, h4K, h16K, hSB⟩
  let F : ℕ → ℕ → ℤ := fun u i => truncFnZ (limS k 4) (fwdBlock k σ t (resStageFn k 4) u) (c * (2 ^ 4 * (Kchunk k / 16)) + i)
  have hrow : EncList 44 (2 ^ 4 * (Kchunk k / 16)) (2 ^ (t - 1)) (b4.getD c []) F := by
    have hc4 : c < nOutStage k 4 := lt_of_lt_of_le hc hn46
    simpa only [F, h16K, hdim_eq] using hb4.2 c hc4
  have hF : ∀ u < 2 ^ (t - 1), ∀ j < 2 ^ 4 * (Kchunk k / 16), |F u j| ≤ (2 ^ 28 : ℤ) := fun u hu j _ =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hS4 u (hdim_eq ▸ hu) (limS k 4) _ le_rfl).le
  have hc' := coarsenTruncVecChunkZ_comp2 (r1 := 2) (Kout2 := Kchunk k / 16) (lim1 := limStage k 5) (lim2 := limStage k 6) (c := c) (d := 2 ^ (t - 1))
    (by decide) hK28 hlim (by norm_num) hSB hrow hF
  rw [h4K] at hc'; exact hc'

private theorem b4_chunk_co64_of_co16_pos {k σ t c : ℕ} (hk : k ≤ 4) (ht : t ≤ k)
    (hc : c < nChunks (Kchunk k / 64) (limStage k 7)) (hdim_eq : coordDim t = 2 ^ (t - 1))
    (hS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28)
    {b4 : List (List ℕ)} (hb4 : BlockStagePos k σ t 4 b4) :
    coarsenTruncVecChunkZ 2 44 (Kchunk k / 64) (limStage k 7) c
      (coarsenTruncVecChunkZ 4 44 (Kchunk k / 16) (limStage k 6) c (b4.getD c [])) =
    coarsenTruncVecChunkZ 6 44 (Kchunk k / 64) (limStage k 7) c (b4.getD c []) := by
  have hp : 2 ^ (4 + 1) * (Kchunk k / 64) < 2 ^ 28 ∧ 4 * limStage k 7 ≤ limStage k 6 ∧
      nChunks (Kchunk k / 64) (limStage k 7) ≤ nOutStage k 4 ∧
      4 * (Kchunk k / 64) = Kchunk k / 16 ∧ 2 ^ 6 * (Kchunk k / 64) = KStage k 4 ∧
      ((2 ^ 6 : ℕ) : ℤ) * (2 ^ 28 : ℤ) < (2 ^ 43 : ℤ) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp with ⟨hK28, hlim, hn47, h4K, h64K, hSB⟩
  let F : ℕ → ℕ → ℤ := fun u i => truncFnZ (limS k 4) (fwdBlock k σ t (resStageFn k 4) u) (c * (2 ^ 6 * (Kchunk k / 64)) + i)
  have hrow : EncList 44 (2 ^ 6 * (Kchunk k / 64)) (2 ^ (t - 1)) (b4.getD c []) F := by
    have hc4 : c < nOutStage k 4 := lt_of_lt_of_le hc hn47
    simpa only [F, h64K, hdim_eq] using hb4.2 c hc4
  have hF : ∀ u < 2 ^ (t - 1), ∀ j < 2 ^ 6 * (Kchunk k / 64), |F u j| ≤ (2 ^ 28 : ℤ) := fun u hu j _ =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hS4 u (hdim_eq ▸ hu) (limS k 4) _ le_rfl).le
  have hc' := coarsenTruncVecChunkZ_comp2 (r1 := 4) (Kout2 := Kchunk k / 64) (lim1 := limStage k 6) (lim2 := limStage k 7) (c := c) (d := 2 ^ (t - 1))
    (by decide) hK28 hlim (by norm_num) hSB hrow hF
  rw [h4K] at hc'; exact hc'
end

private def streamChunkMomLit (K W0 len c x : ℕ) : List ℕ :=
  let s := if c < W0 / K then lowSumsChunk44 K x else (0, 0)
  let r := if c = W0 / K then lowSumsRem44 K W0 x else (0, 0)
  let seg := extractWinSeg44to30 K W0 len c x
  [s.1, s.2, r.1, r.2, seg]

private theorem streamChunkMomLit_get0 (K W0 len c x : ℕ) (h : c < W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 0 0 = (lowSumsChunk44 K x).1 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]

private theorem streamChunkMomLit_get1 (K W0 len c x : ℕ) (h : c < W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 1 0 = (lowSumsChunk44 K x).2 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private theorem streamChunkMomLit_get2 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 2 0 = (lowSumsRem44 K W0 x).1 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private theorem streamChunkMomLit_get3 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 3 0 = (lowSumsRem44 K W0 x).2 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private theorem streamChunkMomLit_get4 (K W0 len c x : ℕ) :
    (streamChunkMomLit K W0 len c x).getD 4 0 = extractWinSeg44to30 K W0 len c x := by
  unfold streamChunkMomLit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private def streamChunk3Mom (k c x : ℕ) : List ℕ :=
  streamChunkMomLit (KStage k 3) (stageW0 k 3 false) (evalStageMom44PairSplitLen k 3) c x

private def streamChunk4Mom (k c x : ℕ) : List ℕ :=
  streamChunkMomLit (KStage k 4) (stageW0 k 4 false) (evalStageMom44PairSplitLen k 4) c x

private theorem hlt28_2 :
    ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS 2 p, stageFn 2 p m < 2 ^ 28 :=
  fun p hp m hm => (scalar_bounds_all 2 (by decide)).stage_lt p (by clear hm; revert p hp; decide) m hm


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s3_row_0_raw : {xs : List (List ℕ) // xs = [(chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s3_row_0 : List (List ℕ) := s3_row_0_raw.1

private theorem s3_row_0_eq : s3_row_0.getD 0 [] = (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 0) := by
  rw [show s3_row_0 = s3_row_0_raw.1 from rfl, s3_row_0_raw.2]; exact getD_singleton_zero _ _

private theorem s3_row_0_emp : s3_row_0.isEmpty = false := by
  rw [show s3_row_0 = s3_row_0_raw.1 from rfl, s3_row_0_raw.2]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s3_c64_0_raw : {xs : List (List ℕ) // xs = cond s3_row_0.isEmpty [] [coarsenTruncVecChunkZ 6 44 (Kchunk 2 / 64) (limStage 2 7) 0 (s3_row_0.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s3_c64_0 : List (List ℕ) := s3_c64_0_raw.1

private theorem s3_c64_0_eq : s3_c64_0.getD 0 [] = coarsenTruncVecChunkZ 6 44 (Kchunk 2 / 64) (limStage 2 7) 0 (s3_row_0.getD 0 []) := by
  rw [show s3_c64_0 = s3_c64_0_raw.1 from rfl, s3_c64_0_raw.2, s3_row_0_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s3_c64_0_emp : s3_c64_0.isEmpty = false := by
  rw [show s3_c64_0 = s3_c64_0_raw.1 from rfl, s3_c64_0_raw.2, s3_row_0_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s3_mom0_0_raw : {xs : List (List ℕ) // xs = cond s3_c64_0.isEmpty [] [streamChunkMomLit 10485760 17616030 2622963 0 ((s3_row_0.getD 0 []).getD 0 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s3_mom0_0 : List (List ℕ) := s3_mom0_0_raw.1

private theorem s3_mom0_0_eq : s3_mom0_0.getD 0 [] = streamChunkMomLit 10485760 17616030 2622963 0 ((s3_row_0.getD 0 []).getD 0 0) := by
  rw [show s3_mom0_0 = s3_mom0_0_raw.1 from rfl, s3_mom0_0_raw.2, s3_c64_0_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s3_mom0_0_emp : s3_mom0_0.isEmpty = false := by
  rw [show s3_mom0_0 = s3_mom0_0_raw.1 from rfl, s3_mom0_0_raw.2, s3_c64_0_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s3_mom1_0_raw : {xs : List (List ℕ) // xs = cond s3_mom0_0.isEmpty [] [streamChunkMomLit 10485760 17616030 2622963 0 ((s3_row_0.getD 0 []).getD 1 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s3_mom1_0 : List (List ℕ) := s3_mom1_0_raw.1

private theorem s3_mom1_0_eq : s3_mom1_0.getD 0 [] = streamChunkMomLit 10485760 17616030 2622963 0 ((s3_row_0.getD 0 []).getD 1 0) := by
  rw [show s3_mom1_0 = s3_mom1_0_raw.1 from rfl, s3_mom1_0_raw.2, s3_mom0_0_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s3_mom1_0_emp : s3_mom1_0.isEmpty = false := by
  rw [show s3_mom1_0 = s3_mom1_0_raw.1 from rfl, s3_mom1_0_raw.2, s3_mom0_0_emp, cond_false_eq]; rfl

private noncomputable def k2_s1_t2_s3_bun_0 : List (List ℕ) :=
  [s3_mom0_0.getD 0 [], s3_mom1_0.getD 0 [], s3_c64_0.getD 0 []]

private theorem k2_s1_t2_s3_bun_0_eq : k2_s1_t2_s3_bun_0 = (let row := (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 0); [streamChunk3Mom 2 0 (row.getD 0 0), streamChunk3Mom 2 0 (row.getD 1 0), coarsenTruncVecChunkZ 6 44 (Kchunk 2 / 64) (limStage 2 7) 0 row]) := by
  unfold k2_s1_t2_s3_bun_0
  rw [s3_mom0_0_eq, s3_mom1_0_eq, s3_c64_0_eq, s3_row_0_eq]
  dsimp only
  unfold streamChunk3Mom
  rw [show KStage 2 3 = 10485760 by decide, show stageW0 2 3 false = 17616030 by decide, show evalStageMom44PairSplitLen 2 3 = 2622963 by decide]

private theorem k2_s1_t2_s3_bun_0_emp : k2_s1_t2_s3_bun_0.isEmpty = false := by
  rw [show k2_s1_t2_s3_bun_0 = _ from rfl]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s3_row_1_raw : {xs : List (List ℕ) // xs = cond s3_mom1_0.isEmpty [] [(chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s3_row_1 : List (List ℕ) := s3_row_1_raw.1

private theorem s3_row_1_eq : s3_row_1.getD 0 [] = (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1) := by
  rw [show s3_row_1 = s3_row_1_raw.1 from rfl, s3_row_1_raw.2, s3_mom1_0_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s3_row_1_emp : s3_row_1.isEmpty = false := by
  rw [show s3_row_1 = s3_row_1_raw.1 from rfl, s3_row_1_raw.2, s3_mom1_0_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s3_mom0_1_raw : {xs : List (List ℕ) // xs = cond s3_row_1.isEmpty [] [streamChunkMomLit 10485760 17616030 2622963 1 ((s3_row_1.getD 0 []).getD 0 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s3_mom0_1 : List (List ℕ) := s3_mom0_1_raw.1

private theorem s3_mom0_1_eq : s3_mom0_1.getD 0 [] = streamChunkMomLit 10485760 17616030 2622963 1 ((s3_row_1.getD 0 []).getD 0 0) := by
  rw [show s3_mom0_1 = s3_mom0_1_raw.1 from rfl, s3_mom0_1_raw.2, s3_row_1_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s3_mom0_1_emp : s3_mom0_1.isEmpty = false := by
  rw [show s3_mom0_1 = s3_mom0_1_raw.1 from rfl, s3_mom0_1_raw.2, s3_row_1_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s3_mom1_1_raw : {xs : List (List ℕ) // xs = cond s3_mom0_1.isEmpty [] [streamChunkMomLit 10485760 17616030 2622963 1 ((s3_row_1.getD 0 []).getD 1 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s3_mom1_1 : List (List ℕ) := s3_mom1_1_raw.1

private theorem s3_mom1_1_eq : s3_mom1_1.getD 0 [] = streamChunkMomLit 10485760 17616030 2622963 1 ((s3_row_1.getD 0 []).getD 1 0) := by
  rw [show s3_mom1_1 = s3_mom1_1_raw.1 from rfl, s3_mom1_1_raw.2, s3_mom0_1_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s3_mom1_1_emp : s3_mom1_1.isEmpty = false := by
  rw [show s3_mom1_1 = s3_mom1_1_raw.1 from rfl, s3_mom1_1_raw.2, s3_mom0_1_emp, cond_false_eq]; rfl

private noncomputable def k2_s1_t2_s3_mom_1 : List (List ℕ) :=
  [s3_mom0_1.getD 0 [], s3_mom1_1.getD 0 []]

private theorem k2_s1_t2_s3_mom_1_eq : k2_s1_t2_s3_mom_1 = (let row := (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1); [streamChunk3Mom 2 1 (row.getD 0 0), streamChunk3Mom 2 1 (row.getD 1 0)]) := by
  unfold k2_s1_t2_s3_mom_1
  rw [s3_mom0_1_eq, s3_mom1_1_eq, s3_row_1_eq]
  dsimp only
  unfold streamChunk3Mom
  rw [show KStage 2 3 = 10485760 by decide, show stageW0 2 3 false = 17616030 by decide, show evalStageMom44PairSplitLen 2 3 = 2622963 by decide]

private theorem k2_s1_t2_s3_mom_1_emp : k2_s1_t2_s3_mom_1.isEmpty = false := by
  rw [show k2_s1_t2_s3_mom_1 = _ from rfl]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_m1_raw : {xs : List ℕ // xs = cond s3_mom1_1.isEmpty [] (stageMomPosRange 2 1 0 2 Ap2PowK2T2B1.b1_s1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_m1 : List ℕ := k2_s1_t2_m1_raw.1

private theorem k2_s1_t2_m1_eq : k2_s1_t2_m1 = stageMomPosRange 2 1 0 2 Ap2PowK2T2B1.b1_s1 := by
  refine k2_s1_t2_m1_raw.2.trans ?_
  rw [s3_mom1_1_emp]; rfl

private theorem k2_s1_t2_m1_emp : k2_s1_t2_m1.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k2_s1_t2_m1_eq, stageMomPosRange_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_m2_0_raw : {xs : List ℕ // xs = cond k2_s1_t2_m1.isEmpty [] (
  let b2 := Ap2PowK2T2B2s1.b2
  let l0 := lowSumsRange44to30 10485760 21401759 (b2.map fun r => r.getD 0 0)
  let w0 := extractWinSeg44to30 10485760 21401759 2622962 2 ((b2.getD 2 []).getD 0 0)
  [evalStageMom44SideSplitFast 2 15 2 false l0.1 l0.2 w0, evalStageMom44SideSplitFast 2 15 2 true l0.1 l0.2 w0])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_m2_0 : List ℕ := k2_s1_t2_m2_0_raw.1

private theorem k2_s1_t2_m2_0_eq : k2_s1_t2_m2_0 = (
  let b2 := Ap2PowK2T2B2s1.b2
  let l0 := lowSumsRange44to30 (KStage 2 2) (stageW0 2 2 false) (b2.map fun r => r.getD 0 0)
  let w0 := extractWinSeg44to30 (KStage 2 2) (stageW0 2 2 false) (evalStageMom44PairSplitLen 2 2) 2 ((b2.getD 2 []).getD 0 0)
  [evalStageMom44SideSplit 2 2 false l0.1 l0.2 w0, evalStageMom44SideSplit 2 2 true l0.1 l0.2 w0]) := by
  refine k2_s1_t2_m2_0_raw.2.trans ?_
  rw [k2_s1_t2_m1_emp, cond_false_eq]
  rw [show KStage 2 2 = 10485760 by decide, show stageW0 2 2 false = 21401759 by decide, show evalStageMom44PairSplitLen 2 2 = 2622962 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem k2_s1_t2_m2_0_emp : k2_s1_t2_m2_0.isEmpty = false := by
  rw [show k2_s1_t2_m2_0 = k2_s1_t2_m2_0_raw.1 from rfl, k2_s1_t2_m2_0_raw.2, k2_s1_t2_m1_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_m2_1_raw : {xs : List ℕ // xs = cond k2_s1_t2_m2_0.isEmpty [] (
  let b2 := Ap2PowK2T2B2s1.b2
  let l1 := lowSumsRange44to30 10485760 21401759 (b2.map fun r => r.getD 1 0)
  let w1 := extractWinSeg44to30 10485760 21401759 2622962 2 ((b2.getD 2 []).getD 1 0)
  [evalStageMom44SideSplitFast 2 15 2 false l1.1 l1.2 w1, evalStageMom44SideSplitFast 2 15 2 true l1.1 l1.2 w1])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_m2_1 : List ℕ := k2_s1_t2_m2_1_raw.1

private theorem k2_s1_t2_m2_1_eq : k2_s1_t2_m2_1 = (
  let b2 := Ap2PowK2T2B2s1.b2
  let l1 := lowSumsRange44to30 (KStage 2 2) (stageW0 2 2 false) (b2.map fun r => r.getD 1 0)
  let w1 := extractWinSeg44to30 (KStage 2 2) (stageW0 2 2 false) (evalStageMom44PairSplitLen 2 2) 2 ((b2.getD 2 []).getD 1 0)
  [evalStageMom44SideSplit 2 2 false l1.1 l1.2 w1, evalStageMom44SideSplit 2 2 true l1.1 l1.2 w1]) := by
  refine k2_s1_t2_m2_1_raw.2.trans ?_
  rw [k2_s1_t2_m2_0_emp, cond_false_eq]
  rw [show KStage 2 2 = 10485760 by decide, show stageW0 2 2 false = 21401759 by decide, show evalStageMom44PairSplitLen 2 2 = 2622962 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem k2_s1_t2_m2_1_emp : k2_s1_t2_m2_1.isEmpty = false := by
  rw [show k2_s1_t2_m2_1 = k2_s1_t2_m2_1_raw.1 from rfl, k2_s1_t2_m2_1_raw.2, k2_s1_t2_m2_0_emp, cond_false_eq]; dsimp only; rfl

private noncomputable def k2_s1_t2_m2 : List ℕ :=
  [k2_s1_t2_m2_0.getD 0 0, k2_s1_t2_m2_0.getD 1 0, k2_s1_t2_m2_1.getD 0 0, k2_s1_t2_m2_1.getD 1 0]

private theorem k2_s1_t2_m2_eq : k2_s1_t2_m2 = stageMomPosRange 2 2 0 2 Ap2PowK2T2B2s1.b2 := by
  have hch : ∀ u,
      (let b2 := Ap2PowK2T2B2s1.b2
       let l := lowSumsRange44to30 (KStage 2 2) (stageW0 2 2 false) (b2.map fun r => r.getD u 0)
       let w := extractWinSeg44to30 (KStage 2 2) (stageW0 2 2 false) (evalStageMom44PairSplitLen 2 2) 2 ((b2.getD 2 []).getD u 0)
       (evalStageMom44SideSplit 2 2 false l.1 l.2 w, evalStageMom44SideSplit 2 2 true l.1 l.2 w)) =
      evalStageMom44Pair 2 2 (Ap2PowK2T2B2s1.b2.map fun r => r.getD u 0) := by
    intro u
    have hlen : 2 < Ap2PowK2T2B2s1.b2.length := by rw [Ap2PowK2T2B2s1.b2_sound.1]; decide
    have hcol : (Ap2PowK2T2B2s1.b2.map fun r => r.getD u 0).getD 2 0 = (Ap2PowK2T2B2s1.b2.getD 2 []).getD u 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
    have hwin : extractWinSeg44to30 (KStage 2 2) (stageW0 2 2 false) (evalStageMom44PairSplitLen 2 2) 2 ((Ap2PowK2T2B2s1.b2.getD 2 []).getD u 0) =
        extractWin44to30 (dChunk 2 2) (KStage 2 2) (stageW0 2 2 false) (evalStageMom44PairSplitLen 2 2) (Ap2PowK2T2B2s1.b2.map fun r => r.getD u 0) := by
      rw [extractWin44to30_eq_sum_segs, if_neg (by decide : evalStageMom44PairSplitLen 2 2 ≠ 0)]
      dsimp only
      rw [show stageW0 2 2 false / KStage 2 2 = 2 by decide,
          show (stageW0 2 2 false + evalStageMom44PairSplitLen 2 2 - 1) / KStage 2 2 = 2 by decide,
          show (2 + 1 - 2 : ℕ) = 1 from rfl, sum_map_range_one, Nat.add_zero, hcol]
    exact evalStageMom44SideSplit_pair_pre_eq (k := 2) (p := 2) (by decide) rfl hwin
  unfold k2_s1_t2_m2 stageMomPosRange
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, Nat.zero_add]
  rw [k2_s1_t2_m2_0_eq, k2_s1_t2_m2_1_eq]
  dsimp only
  rw [getD_pair_zero, getD_pair_one, getD_pair_zero, getD_pair_one]
  have h0 := hch 0; have h1 := hch 1
  dsimp only at h0 h1
  rw [← h0, ← h1]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_m3_0_raw : {xs : List ℕ // xs = cond k2_s1_t2_m2_1.isEmpty [] (
  let l0 := lowSumsRange44to30FromPre (10485760) (17616030) [k2_s1_t2_s3_bun_0.getD 0 []] ((k2_s1_t2_s3_mom_1.getD 0 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 0 []).getD 3 0)
  let w0 := (k2_s1_t2_s3_mom_1.getD 0 []).getD 4 0
  [evalStageMom44SideSplitFast 2 15 3 false l0.1 l0.2 w0, evalStageMom44SideSplitFast 2 15 3 true l0.1 l0.2 w0])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_m3_0 : List ℕ := k2_s1_t2_m3_0_raw.1

private theorem k2_s1_t2_m3_0_eq : k2_s1_t2_m3_0 = (
  let l0 := lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 0 []] ((k2_s1_t2_s3_mom_1.getD 0 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 0 []).getD 3 0)
  let w0 := (k2_s1_t2_s3_mom_1.getD 0 []).getD 4 0
  [evalStageMom44SideSplit 2 3 false l0.1 l0.2 w0, evalStageMom44SideSplit 2 3 true l0.1 l0.2 w0]) := by
  refine k2_s1_t2_m3_0_raw.2.trans ?_
  rw [k2_s1_t2_m2_1_emp, cond_false_eq]
  rw [show KStage 2 3 = 10485760 by decide, show stageW0 2 3 false = 17616030 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem k2_s1_t2_m3_0_emp : k2_s1_t2_m3_0.isEmpty = false := by
  rw [show k2_s1_t2_m3_0 = k2_s1_t2_m3_0_raw.1 from rfl, k2_s1_t2_m3_0_raw.2, k2_s1_t2_m2_1_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_m3_1_raw : {xs : List ℕ // xs = cond k2_s1_t2_m3_0.isEmpty [] (
  let l1 := lowSumsRange44to30FromPre (10485760) (17616030) [k2_s1_t2_s3_bun_0.getD 1 []] ((k2_s1_t2_s3_mom_1.getD 1 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 1 []).getD 3 0)
  let w1 := (k2_s1_t2_s3_mom_1.getD 1 []).getD 4 0
  [evalStageMom44SideSplitFast 2 15 3 false l1.1 l1.2 w1, evalStageMom44SideSplitFast 2 15 3 true l1.1 l1.2 w1])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_m3_1 : List ℕ := k2_s1_t2_m3_1_raw.1

private theorem k2_s1_t2_m3_1_eq : k2_s1_t2_m3_1 = (
  let l1 := lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 1 []] ((k2_s1_t2_s3_mom_1.getD 1 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 1 []).getD 3 0)
  let w1 := (k2_s1_t2_s3_mom_1.getD 1 []).getD 4 0
  [evalStageMom44SideSplit 2 3 false l1.1 l1.2 w1, evalStageMom44SideSplit 2 3 true l1.1 l1.2 w1]) := by
  refine k2_s1_t2_m3_1_raw.2.trans ?_
  rw [k2_s1_t2_m3_0_emp, cond_false_eq]
  rw [show KStage 2 3 = 10485760 by decide, show stageW0 2 3 false = 17616030 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem k2_s1_t2_m3_1_emp : k2_s1_t2_m3_1.isEmpty = false := by
  rw [show k2_s1_t2_m3_1 = k2_s1_t2_m3_1_raw.1 from rfl, k2_s1_t2_m3_1_raw.2, k2_s1_t2_m3_0_emp, cond_false_eq]; dsimp only; rfl

private noncomputable def k2_s1_t2_m3 : List ℕ :=
  [k2_s1_t2_m3_0.getD 0 0, k2_s1_t2_m3_0.getD 1 0, k2_s1_t2_m3_1.getD 0 0, k2_s1_t2_m3_1.getD 1 0]

private theorem k2_s1_t2_m3_eq : k2_s1_t2_m3 = (let l0 := lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 0 []] ((k2_s1_t2_s3_mom_1.getD 0 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 0 []).getD 3 0)
 let w0 := (k2_s1_t2_s3_mom_1.getD 0 []).getD 4 0
 let l1 := lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 1 []] ((k2_s1_t2_s3_mom_1.getD 1 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 1 []).getD 3 0)
 let w1 := (k2_s1_t2_s3_mom_1.getD 1 []).getD 4 0
 [evalStageMom44SideSplit 2 3 false l0.1 l0.2 w0, evalStageMom44SideSplit 2 3 true l0.1 l0.2 w0, evalStageMom44SideSplit 2 3 false l1.1 l1.2 w1, evalStageMom44SideSplit 2 3 true l1.1 l1.2 w1]) := by
  unfold k2_s1_t2_m3
  rw [k2_s1_t2_m3_0_eq, k2_s1_t2_m3_1_eq]
  dsimp only
  rw [getD_pair_zero, getD_pair_one, getD_pair_zero, getD_pair_one]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_b1_4_1_raw : {xs : List (List ℕ) // xs = cond k2_s1_t2_m3_1.isEmpty [] ([coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 1 (Ap2PowK2T2B1.b1_s1.getD 1 [])])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_b1_4_1 : List (List ℕ) := k2_s1_t2_b1_4_1_raw.1

private theorem k2_s1_t2_b1_4_1_eq : k2_s1_t2_b1_4_1 = [coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 1 (Ap2PowK2T2B1.b1_s1.getD 1 [])] := by
  refine k2_s1_t2_b1_4_1_raw.2.trans ?_
  rw [k2_s1_t2_m3_1_emp]; rfl

private theorem k2_s1_t2_b1_4_1_emp : k2_s1_t2_b1_4_1.isEmpty = false := by
  rw [k2_s1_t2_b1_4_1_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_m4_0_raw : {xs : List ℕ // xs = cond k2_s1_t2_b1_4_1.isEmpty [] (
  let l0 := lowSumsRange44to30FromPre (10485760) (13830301) [Ap2PowK2T2S4s1.s4_bun_0.getD 0 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 3 0)
  let w0 := (Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 4 0
  [evalStageMom44SideSplitFast 2 15 4 false l0.1 l0.2 w0, evalStageMom44SideSplitFast 2 15 4 true l0.1 l0.2 w0])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_m4_0 : List ℕ := k2_s1_t2_m4_0_raw.1

private theorem k2_s1_t2_m4_0_eq : k2_s1_t2_m4_0 = (
  let l0 := lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 0 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 3 0)
  let w0 := (Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 4 0
  [evalStageMom44SideSplit 2 4 false l0.1 l0.2 w0, evalStageMom44SideSplit 2 4 true l0.1 l0.2 w0]) := by
  refine k2_s1_t2_m4_0_raw.2.trans ?_
  rw [k2_s1_t2_b1_4_1_emp, cond_false_eq]
  rw [show KStage 2 4 = 10485760 by decide, show stageW0 2 4 false = 13830301 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem k2_s1_t2_m4_0_emp : k2_s1_t2_m4_0.isEmpty = false := by
  rw [show k2_s1_t2_m4_0 = k2_s1_t2_m4_0_raw.1 from rfl, k2_s1_t2_m4_0_raw.2, k2_s1_t2_b1_4_1_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_m4_1_raw : {xs : List ℕ // xs = cond k2_s1_t2_m4_0.isEmpty [] (
  let l1 := lowSumsRange44to30FromPre (10485760) (13830301) [Ap2PowK2T2S4s1.s4_bun_0.getD 1 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 3 0)
  let w1 := (Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 4 0
  [evalStageMom44SideSplitFast 2 15 4 false l1.1 l1.2 w1, evalStageMom44SideSplitFast 2 15 4 true l1.1 l1.2 w1])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_m4_1 : List ℕ := k2_s1_t2_m4_1_raw.1

private theorem k2_s1_t2_m4_1_eq : k2_s1_t2_m4_1 = (
  let l1 := lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 1 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 3 0)
  let w1 := (Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 4 0
  [evalStageMom44SideSplit 2 4 false l1.1 l1.2 w1, evalStageMom44SideSplit 2 4 true l1.1 l1.2 w1]) := by
  refine k2_s1_t2_m4_1_raw.2.trans ?_
  rw [k2_s1_t2_m4_0_emp, cond_false_eq]
  rw [show KStage 2 4 = 10485760 by decide, show stageW0 2 4 false = 13830301 by decide]
  dsimp only
  rw [evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide), evalStageMom44SideSplitFast_eq (by decide) (by decide) (by decide)]

private theorem k2_s1_t2_m4_1_emp : k2_s1_t2_m4_1.isEmpty = false := by
  rw [show k2_s1_t2_m4_1 = k2_s1_t2_m4_1_raw.1 from rfl, k2_s1_t2_m4_1_raw.2, k2_s1_t2_m4_0_emp, cond_false_eq]; dsimp only; rfl

private noncomputable def k2_s1_t2_m4 : List ℕ :=
  [k2_s1_t2_m4_0.getD 0 0, k2_s1_t2_m4_0.getD 1 0, k2_s1_t2_m4_1.getD 0 0, k2_s1_t2_m4_1.getD 1 0]

private theorem k2_s1_t2_m4_eq : k2_s1_t2_m4 = (let l0 := lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 0 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 3 0)
 let w0 := (Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 4 0
 let l1 := lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 1 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 3 0)
 let w1 := (Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 4 0
 [evalStageMom44SideSplit 2 4 false l0.1 l0.2 w0, evalStageMom44SideSplit 2 4 true l0.1 l0.2 w0, evalStageMom44SideSplit 2 4 false l1.1 l1.2 w1, evalStageMom44SideSplit 2 4 true l1.1 l1.2 w1]) := by
  unfold k2_s1_t2_m4
  rw [k2_s1_t2_m4_0_eq, k2_s1_t2_m4_1_eq]
  dsimp only
  rw [getD_pair_zero, getD_pair_one, getD_pair_zero, getD_pair_one]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_b2_16_0_raw : {xs : List (List ℕ) // xs = cond k2_s1_t2_m4_1.isEmpty [] ([coarsenTruncVecChunkZ 4 44 (Kchunk 2 / 16) (limStage 2 6) 0 (Ap2PowK2T2B2s1.b2.getD 0 [])])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_b2_16_0 : List (List ℕ) := k2_s1_t2_b2_16_0_raw.1

private theorem k2_s1_t2_b2_16_0_eq : k2_s1_t2_b2_16_0 = [coarsenTruncVecChunkZ 4 44 (Kchunk 2 / 16) (limStage 2 6) 0 (Ap2PowK2T2B2s1.b2.getD 0 [])] := by
  refine k2_s1_t2_b2_16_0_raw.2.trans ?_
  rw [k2_s1_t2_m4_1_emp]; rfl

private theorem k2_s1_t2_b2_16_0_emp : k2_s1_t2_b2_16_0.isEmpty = false := by
  rw [k2_s1_t2_b2_16_0_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_b5_raw : {xs : List (List ℕ) // xs = cond k2_s1_t2_b2_16_0.isEmpty [] (runStage5_pos_of_co 2 2 [Ap2PowK2T2B2s1.b1_4_0.getD 0 [], k2_s1_t2_b1_4_1.getD 0 []] [Ap2PowK2T2S4s1.s4_bun_0.getD 2 [], Ap2PowK2T2S4s1.s4_bun_1.getD 2 []])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_b5 : List (List ℕ) := k2_s1_t2_b5_raw.1

private theorem k2_s1_t2_b5_eq : k2_s1_t2_b5 = runStage5_pos_of_co 2 2 [Ap2PowK2T2B2s1.b1_4_0.getD 0 [], k2_s1_t2_b1_4_1.getD 0 []] [Ap2PowK2T2S4s1.s4_bun_0.getD 2 [], Ap2PowK2T2S4s1.s4_bun_1.getD 2 []] := by
  refine k2_s1_t2_b5_raw.2.trans ?_
  rw [k2_s1_t2_b2_16_0_emp]; rfl

private theorem k2_s1_t2_b5_emp : k2_s1_t2_b5.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k2_s1_t2_b5_eq]; unfold runStage5_pos_of_co bindB; rw [truncVecZ_len, chunkNegConv_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_m5_raw : {xs : List ℕ // xs = cond k2_s1_t2_b5.isEmpty [] ((let b5 := k2_s1_t2_b5
 let K5 := 2621440; let W05 := 2511142; let len5 := 655743
 let x00 := (b5.getD 0 []).getD 0 0; let x01 := (b5.getD 1 []).getD 0 0
 let r0 := lowSumsRem44 K5 W05 x00
 let l0 := lowSumsRange44to30FromPre K5 W05 [] r0.1 r0.2
 let w0 := extractWinSeg44to30 K5 W05 len5 0 x00 + extractWinSeg44to30 K5 W05 len5 1 x01
 let x10 := (b5.getD 0 []).getD 1 0; let x11 := (b5.getD 1 []).getD 1 0
 let r1 := lowSumsRem44 K5 W05 x10
 let l1 := lowSumsRange44to30FromPre K5 W05 [] r1.1 r1.2
 let w1 := extractWinSeg44to30 K5 W05 len5 0 x10 + extractWinSeg44to30 K5 W05 len5 1 x11
 [evalStageMom44SideSplit 2 5 false l0.1 l0.2 w0, evalStageMom44SideSplit 2 5 true l0.1 l0.2 w0, evalStageMom44SideSplit 2 5 false l1.1 l1.2 w1, evalStageMom44SideSplit 2 5 true l1.1 l1.2 w1]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_m5 : List ℕ := k2_s1_t2_m5_raw.1

private theorem k2_s1_t2_m5_eq : k2_s1_t2_m5 = (let b5 := runStage5_pos_of_co 2 2 [Ap2PowK2T2B2s1.b1_4_0.getD 0 [], k2_s1_t2_b1_4_1.getD 0 []] [Ap2PowK2T2S4s1.s4_bun_0.getD 2 [], Ap2PowK2T2S4s1.s4_bun_1.getD 2 []]
 let K5 := KStage 2 5; let W05 := stageW0 2 5 false; let len5 := evalStageMom44PairSplitLen 2 5
 let x00 := (b5.getD 0 []).getD 0 0; let x01 := (b5.getD 1 []).getD 0 0
 let r0 := lowSumsRem44 K5 W05 x00
 let l0 := lowSumsRange44to30FromPre K5 W05 [] r0.1 r0.2
 let w0 := extractWinSeg44to30 K5 W05 len5 0 x00 + extractWinSeg44to30 K5 W05 len5 1 x01
 let x10 := (b5.getD 0 []).getD 1 0; let x11 := (b5.getD 1 []).getD 1 0
 let r1 := lowSumsRem44 K5 W05 x10
 let l1 := lowSumsRange44to30FromPre K5 W05 [] r1.1 r1.2
 let w1 := extractWinSeg44to30 K5 W05 len5 0 x10 + extractWinSeg44to30 K5 W05 len5 1 x11
 [evalStageMom44SideSplit 2 5 false l0.1 l0.2 w0, evalStageMom44SideSplit 2 5 true l0.1 l0.2 w0, evalStageMom44SideSplit 2 5 false l1.1 l1.2 w1, evalStageMom44SideSplit 2 5 true l1.1 l1.2 w1]) := by
  refine k2_s1_t2_m5_raw.2.trans ?_
  rw [k2_s1_t2_b5_emp, cond_false_eq, k2_s1_t2_b5_eq]
  rw [show KStage 2 5 = 2621440 by decide, show stageW0 2 5 false = 2511142 by decide, show evalStageMom44PairSplitLen 2 5 = 655743 by decide]

private theorem k2_s1_t2_m5_emp : k2_s1_t2_m5.isEmpty = false := by
  rw [show k2_s1_t2_m5 = k2_s1_t2_m5_raw.1 from rfl, k2_s1_t2_m5_raw.2, k2_s1_t2_b5_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_m6_raw : {xs : List ℕ // xs = cond k2_s1_t2_m5.isEmpty [] (stageMomPosRange 2 6 0 2 (runStage6_pos_of_co 2 2 [k2_s1_t2_b2_16_0.getD 0 []] [Ap2PowK2T2S4s1.s4_bun_0.getD 3 []]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_m6 : List ℕ := k2_s1_t2_m6_raw.1

private theorem k2_s1_t2_m6_eq : k2_s1_t2_m6 = stageMomPosRange 2 6 0 2 (runStage6_pos_of_co 2 2 [k2_s1_t2_b2_16_0.getD 0 []] [Ap2PowK2T2S4s1.s4_bun_0.getD 3 []]) := by
  refine k2_s1_t2_m6_raw.2.trans ?_
  rw [k2_s1_t2_m5_emp]; rfl

private theorem k2_s1_t2_m6_emp : k2_s1_t2_m6.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k2_s1_t2_m6_eq, stageMomPosRange_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k2_s1_t2_m7_raw : {xs : List ℕ // xs = cond k2_s1_t2_m6.isEmpty [] (stageMomPosRange 2 7 0 2 (runStage7_pos_of_co 2 2 [k2_s1_t2_s3_bun_0.getD 2 []] [Ap2PowK2T2S4s1.s4_bun_0.getD 4 []]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k2_s1_t2_m7 : List ℕ := k2_s1_t2_m7_raw.1

private theorem k2_s1_t2_m7_eq : k2_s1_t2_m7 = stageMomPosRange 2 7 0 2 (runStage7_pos_of_co 2 2 [k2_s1_t2_s3_bun_0.getD 2 []] [Ap2PowK2T2S4s1.s4_bun_0.getD 4 []]) := by
  refine k2_s1_t2_m7_raw.2.trans ?_
  rw [k2_s1_t2_m6_emp]; rfl

private theorem k2_s1_t2_m7_emp : k2_s1_t2_m7.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k2_s1_t2_m7_eq, stageMomPosRange_len]; decide

private noncomputable def k2_s1_t2_b3_full : List (List ℕ) :=
  [(chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 0), (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1)]

private noncomputable def k2_s1_t2_b4_full : List (List ℕ) :=
  [(chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 0), (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1)]

private theorem k2_s1_t2_b3_sound : BlockStagePos 2 1 2 3 k2_s1_t2_b3_full := by
  have hsupp := atom_logBin_supp 2 (by decide)
  have hbd := scalar_bounds_all 2 (by decide)
  have hb1 := Ap2PowK2T2B1.b1_s1_sound
  have hb2 := Ap2PowK2T2B2s1.b2_sound
  refine stage3Vec_chunks_sound (by decide) (by decide) (by decide) hsupp hbd hb1 hb2 rfl fun c hc => ?_
  have hn3 : nOutStage 2 3 = 2 := by decide
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · unfold k2_s1_t2_b3_full; exact getD_pair_zero _ _ _
  · unfold k2_s1_t2_b3_full; exact getD_pair_one _ _ _

private theorem k2_s1_t2_b4_sound : BlockStagePos 2 1 2 4 k2_s1_t2_b4_full := by
  have hsupp := atom_logBin_supp 2 (by decide)
  have hbd := scalar_bounds_all 2 (by decide)
  have hb1 := Ap2PowK2T2B1.b1_s1_sound
  have hb2 := Ap2PowK2T2B2s1.b2_sound
  refine stage4Vec_chunks_sound (by decide) (by decide) (by decide) hsupp hbd hb2 rfl fun c hc => ?_
  have hn4 : nOutStage 2 4 = 2 := by decide
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · unfold k2_s1_t2_b4_full; exact getD_pair_zero _ _ _
  · unfold k2_s1_t2_b4_full; exact getD_pair_one _ _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p12_val_raw : {xs : List (ℕ × ℕ) // xs = cond k2_s1_t2_m7.isEmpty []
    (combineFlatMomsPos 2 bp2.1 k2_s1_t2_m1 k2_s1_t2_m2 k2_s1_t2_m3 k2_s1_t2_m4 k2_s1_t2_m5 k2_s1_t2_m6 k2_s1_t2_m7)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p12_val : List (ℕ × ℕ) := p12_val_raw.1

theorem p12_val_emp : p12_val.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [show p12_val = p12_val_raw.1 from rfl, p12_val_raw.2, k2_s1_t2_m7_emp, cond_false_eq]
  simp only [combineFlatMomsPos, List.length_map, List.length_range]; exact Nat.two_pow_pos _

theorem p12_sound : PairSoundAt 2 1 2 p12_val := by
  have hsupp := atom_logBin_supp 2 (by decide)
  have hbd := scalar_bounds_all 2 (by decide)
  have hb1 := Ap2PowK2T2B1.b1_s1_sound
  have hb2 := Ap2PowK2T2B2s1.b2_sound
  have hb3 := k2_s1_t2_b3_sound
  have hb4 := k2_s1_t2_b4_sound
  have hb1_4_eq : [Ap2PowK2T2B2s1.b1_4_0.getD 0 [], k2_s1_t2_b1_4_1.getD 0 []] = coarsenTruncVecZ 2 44 (Kchunk 2 / 4) (limStage 2 5) Ap2PowK2T2B1.b1_s1 := by
    refine coarsenTruncVecZ_eq_of_chunks (by rw [hb1.1]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 2 / 4) (limStage 2 5) = 2 := by decide
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_cons_zero, Ap2PowK2T2B2s1.b1_4_0_eq]
      exact getD_singleton_zero _ _
    · rw [getD_cons_succ, getD_cons_zero, k2_s1_t2_b1_4_1_eq]
      exact getD_singleton_zero _ _
  have hb2_16_eq : [k2_s1_t2_b2_16_0.getD 0 []] = coarsenTruncVecZ 4 44 (Kchunk 2 / 16) (limStage 2 6) Ap2PowK2T2B2s1.b2 := by
    refine coarsenTruncVecZ_eq_of_chunks (by rw [hb2.1]; decide) (by simp; decide) fun c hc => ?_
    have hc0 : c = 0 := by (have : nChunks (Kchunk 2 / 16) (limStage 2 6) = 1 := by decide); omega
    subst hc0
    rw [getD_cons_zero, k2_s1_t2_b2_16_0_eq]
    exact getD_singleton_zero _ _
  have hb4_c0 : k2_s1_t2_b4_full.getD 0 [] = (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 0) := by unfold k2_s1_t2_b4_full; exact getD_pair_zero _ _ _
  have hb4_c1 : k2_s1_t2_b4_full.getD 1 [] = (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1) := by unfold k2_s1_t2_b4_full; exact getD_pair_one _ _ _
  have hb3_c0 : k2_s1_t2_b3_full.getD 0 [] = (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 0) := by unfold k2_s1_t2_b3_full; exact getD_pair_zero _ _ _
  have hb4_4_eq : [Ap2PowK2T2S4s1.s4_bun_0.getD 2 [], Ap2PowK2T2S4s1.s4_bun_1.getD 2 []] = coarsenTruncVecZ 2 44 (Kchunk 2 / 4) (limStage 2 5) k2_s1_t2_b4_full := by
    refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide) (by simp; decide) fun c hc => ?_
    have hn : nChunks (Kchunk 2 / 4) (limStage 2 5) = 2 := by decide
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [getD_pair_zero, Ap2PowK2T2S4s1.s4_bun_0_eq, ← hb4_c0]; dsimp only
      rw [getD_pent_2]
    · rw [getD_pair_one, Ap2PowK2T2S4s1.s4_bun_1_eq, ← hb4_c1]; dsimp only
      rw [getD_triple_2]
  have hb4_16_eq : [Ap2PowK2T2S4s1.s4_bun_0.getD 3 []] = coarsenTruncVecZ 4 44 (Kchunk 2 / 16) (limStage 2 6) k2_s1_t2_b4_full := by
    refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide) (by simp; decide) fun c hc => ?_
    have hc0 : c = 0 := by (have : nChunks (Kchunk 2 / 16) (limStage 2 6) = 1 := by decide); omega
    subst hc0
    rw [getD_singleton_zero, Ap2PowK2T2S4s1.s4_bun_0_eq, ← hb4_c0]; dsimp only
    rw [getD_pent_3]
    exact b4_chunk_co16_of_co4_pos (by decide) (by decide) (by decide) (by decide) (hlt28_2 4 (by decide)) hb4
  have hb4_64_eq : [Ap2PowK2T2S4s1.s4_bun_0.getD 4 []] = coarsenTruncVecZ 6 44 (Kchunk 2 / 64) (limStage 2 7) k2_s1_t2_b4_full := by
    refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide) (by simp; decide) fun c hc => ?_
    have hc0 : c = 0 := by (have : nChunks (Kchunk 2 / 64) (limStage 2 7) = 1 := by decide); omega
    subst hc0
    rw [getD_singleton_zero, Ap2PowK2T2S4s1.s4_bun_0_eq, ← hb4_c0]; dsimp only
    rw [getD_pent_4]
    rw [b4_chunk_co16_of_co4_pos (by decide) (by decide) (by decide) (by decide) (hlt28_2 4 (by decide)) hb4]
    exact b4_chunk_co64_of_co16_pos (by decide) (by decide) (by decide) (by decide) (hlt28_2 4 (by decide)) hb4
  have hb3_64_eq : [k2_s1_t2_s3_bun_0.getD 2 []] = coarsenTruncVecZ 6 44 (Kchunk 2 / 64) (limStage 2 7) k2_s1_t2_b3_full := by
    refine coarsenTruncVecZ_eq_of_chunks (by rw [hb3.1]; decide) (by simp; decide) fun c hc => ?_
    have hc0 : c = 0 := by (have : nChunks (Kchunk 2 / 64) (limStage 2 7) = 1 := by decide); omega
    subst hc0
    rw [getD_singleton_zero, k2_s1_t2_s3_bun_0_eq, ← hb3_c0]; dsimp only
    rw [getD_triple_2]
  have hb5 := stage5Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd hb1 hb4 hb1_4_eq hb4_4_eq
  have hb6 := stage6Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd hb2 hb4 hb2_16_eq hb4_16_eq
  have hb7 := stage7Vec_of_co_sound (by decide) (by decide) (by decide) hsupp hbd hb3 hb4 hb3_64_eq hb4_64_eq
  have hm1_raw := stageMomPosRange_sound (k := 2) (σ := 1) (t := 2) (p := 1) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 2) (by decide) hb1 (hlt28_2 1 (by decide))
  have hm1 : ∀ u < 2 ^ (2 - 1), StageMomPosChSound 2 1 2 1 u (k2_s1_t2_m1.getD (2 * u) 0, k2_s1_t2_m1.getD (2 * u + 1) 0) := by
    intro u hu; rw [k2_s1_t2_m1_eq]; simpa only [Nat.zero_add] using hm1_raw u hu
  have hm2_raw := stageMomPosRange_sound (k := 2) (σ := 1) (t := 2) (p := 2) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 2) (by decide) hb2 (hlt28_2 2 (by decide))
  have hm2 : ∀ u < 2 ^ (2 - 1), StageMomPosChSound 2 1 2 2 u (k2_s1_t2_m2.getD (2 * u) 0, k2_s1_t2_m2.getD (2 * u + 1) 0) := by
    intro u hu; rw [k2_s1_t2_m2_eq]; simpa only [Nat.zero_add] using hm2_raw u hu
  have hm6_raw := stageMomPosRange_sound (k := 2) (σ := 1) (t := 2) (p := 6) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 2) (by decide) hb6 (hlt28_2 6 (by decide))
  have hm6 : ∀ u < 2 ^ (2 - 1), StageMomPosChSound 2 1 2 6 u (k2_s1_t2_m6.getD (2 * u) 0, k2_s1_t2_m6.getD (2 * u + 1) 0) := by
    intro u hu; rw [k2_s1_t2_m6_eq]; simpa only [Nat.zero_add] using hm6_raw u hu
  have hm7_raw := stageMomPosRange_sound (k := 2) (σ := 1) (t := 2) (p := 7) (by decide) (by decide) (by decide) (by decide) (u0 := 0) (len := 2) (by decide) hb7 (hlt28_2 7 (by decide))
  have hm7 : ∀ u < 2 ^ (2 - 1), StageMomPosChSound 2 1 2 7 u (k2_s1_t2_m7.getD (2 * u) 0, k2_s1_t2_m7.getD (2 * u + 1) 0) := by
    intro u hu; rw [k2_s1_t2_m7_eq]; simpa only [Nat.zero_add] using hm7_raw u hu
  have hm3 : ∀ u < 2 ^ (2 - 1), StageMomPosChSound 2 1 2 3 u (k2_s1_t2_m3.getD (2 * u) 0, k2_s1_t2_m3.getD (2 * u + 1) 0) := by
    intro u hu
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · have hpart : ∀ c < stageW0 2 3 false / KStage 2 3,
          (([k2_s1_t2_s3_bun_0.getD 0 []] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 2 3) ((k2_s1_t2_b3_full.getD c []).getD 0 0)).1 ∧
          (([k2_s1_t2_s3_bun_0.getD 0 []] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 2 3) ((k2_s1_t2_b3_full.getD c []).getD 0 0)).2 := by
        intro c hc
        have hc0 : c = 0 := by (have : stageW0 2 3 false / KStage 2 3 = 1 := by decide); omega
        subst hc0
        rw [getD_singleton_zero, k2_s1_t2_s3_bun_0_eq]
        have h0 : k2_s1_t2_b3_full.getD 0 [] = (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 0) := by unfold k2_s1_t2_b3_full; exact getD_pair_zero _ _ _
        rw [h0]; generalize (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 0) = row0
        dsimp only; rw [getD_triple_0]
        unfold streamChunk3Mom
        rw [streamChunkMomLit_get0 _ _ _ _ _ (by decide), streamChunkMomLit_get1 _ _ _ _ _ (by decide)]
        exact ⟨rfl, rfl⟩
      have hrem : stageW0 2 3 false % KStage 2 3 ≠ 0 →
          (k2_s1_t2_s3_mom_1.getD 0 []).getD 2 0 = (lowSumsRem44 (KStage 2 3) (stageW0 2 3 false) ((k2_s1_t2_b3_full.getD (stageW0 2 3 false / KStage 2 3) []).getD 0 0)).1 ∧
          (k2_s1_t2_s3_mom_1.getD 0 []).getD 3 0 = (lowSumsRem44 (KStage 2 3) (stageW0 2 3 false) ((k2_s1_t2_b3_full.getD (stageW0 2 3 false / KStage 2 3) []).getD 0 0)).2 := by
        intro _; have hdiv : stageW0 2 3 false / KStage 2 3 = 1 := by decide
        have h1 : k2_s1_t2_b3_full.getD 1 [] = (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1) := by unfold k2_s1_t2_b3_full; exact getD_pair_one _ _ _
        rw [hdiv, k2_s1_t2_s3_mom_1_eq]; dsimp only; rw [getD_pair_zero, h1]
        generalize (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1) = row1
        unfold streamChunk3Mom
        rw [streamChunkMomLit_get2 _ _ _ _ _ (by decide), streamChunkMomLit_get3 _ _ _ _ _ (by decide)]
        exact ⟨rfl, rfl⟩
      have hwin : (k2_s1_t2_s3_mom_1.getD 0 []).getD 4 0 =
          (if evalStageMom44PairSplitLen 2 3 = 0 then 0
           else
             let K := KStage 2 3
             let start := stageW0 2 3 false
             let c0 := start / K
             let c1 := (start + evalStageMom44PairSplitLen 2 3 - 1) / K
             ((List.range (c1 + 1 - c0)).map fun i =>
               extractWinSeg44to30 K start (evalStageMom44PairSplitLen 2 3) (c0 + i) ((k2_s1_t2_b3_full.getD (c0 + i) []).getD 0 0)).sum) := by
        have hlen0 : evalStageMom44PairSplitLen 2 3 ≠ 0 := by decide
        have hc0 : stageW0 2 3 false / KStage 2 3 = 1 := by decide
        have hc1 : (stageW0 2 3 false + evalStageMom44PairSplitLen 2 3 - 1) / KStage 2 3 = 1 := by decide
        rw [if_neg hlen0]; dsimp only
        rw [hc0, hc1, show (1 + 1 - 1 : ℕ) = 1 from rfl, sum_map_range_one]
        rw [Nat.add_zero]
        have h1 : k2_s1_t2_b3_full.getD 1 [] = (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1) := by unfold k2_s1_t2_b3_full; exact getD_pair_one _ _ _
        rw [k2_s1_t2_s3_mom_1_eq]; dsimp only; rw [getD_pair_zero, h1]
        generalize (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1) = row1
        rw [streamChunk3Mom, streamChunkMomLit_get4]
      have hms := stageMomPosChSideSplitPre_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide : 0 < 2 ^ (2 - 1)) hb3 (hlt28_2 3 (by decide)) hpart hrem hwin
      dsimp only at hms
      have hmF : k2_s1_t2_m3.getD 0 0 =
          evalStageMom44SideSplit 2 3 false
            (lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 0 []] ((k2_s1_t2_s3_mom_1.getD 0 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 0 []).getD 3 0)).1
            (lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 0 []] ((k2_s1_t2_s3_mom_1.getD 0 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 0 []).getD 3 0)).2
            ((k2_s1_t2_s3_mom_1.getD 0 []).getD 4 0) := by
        rw [k2_s1_t2_m3_eq]; exact getD_quad_0 _ _ _ _ _
      have hmT : k2_s1_t2_m3.getD 1 0 =
          evalStageMom44SideSplit 2 3 true
            (lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 0 []] ((k2_s1_t2_s3_mom_1.getD 0 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 0 []).getD 3 0)).1
            (lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 0 []] ((k2_s1_t2_s3_mom_1.getD 0 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 0 []).getD 3 0)).2
            ((k2_s1_t2_s3_mom_1.getD 0 []).getD 4 0) := by
        rw [k2_s1_t2_m3_eq]; exact getD_quad_1 _ _ _ _ _
      rw [show (2 * 0 : ℕ) = 0 from rfl, show (2 * 0 + 1 : ℕ) = 1 from rfl]
      rw [← hmF, ← hmT] at hms; exact hms
    · have hpart : ∀ c < stageW0 2 3 false / KStage 2 3,
          (([k2_s1_t2_s3_bun_0.getD 1 []] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 2 3) ((k2_s1_t2_b3_full.getD c []).getD 1 0)).1 ∧
          (([k2_s1_t2_s3_bun_0.getD 1 []] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 2 3) ((k2_s1_t2_b3_full.getD c []).getD 1 0)).2 := by
        intro c hc
        have hc0 : c = 0 := by (have : stageW0 2 3 false / KStage 2 3 = 1 := by decide); omega
        subst hc0
        rw [getD_singleton_zero, k2_s1_t2_s3_bun_0_eq]
        have h0 : k2_s1_t2_b3_full.getD 0 [] = (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 0) := by unfold k2_s1_t2_b3_full; exact getD_pair_zero _ _ _
        rw [h0]; generalize (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 0) = row0
        dsimp only; rw [getD_triple_1]
        unfold streamChunk3Mom
        rw [streamChunkMomLit_get0 _ _ _ _ _ (by decide), streamChunkMomLit_get1 _ _ _ _ _ (by decide)]
        exact ⟨rfl, rfl⟩
      have hrem : stageW0 2 3 false % KStage 2 3 ≠ 0 →
          (k2_s1_t2_s3_mom_1.getD 1 []).getD 2 0 = (lowSumsRem44 (KStage 2 3) (stageW0 2 3 false) ((k2_s1_t2_b3_full.getD (stageW0 2 3 false / KStage 2 3) []).getD 1 0)).1 ∧
          (k2_s1_t2_s3_mom_1.getD 1 []).getD 3 0 = (lowSumsRem44 (KStage 2 3) (stageW0 2 3 false) ((k2_s1_t2_b3_full.getD (stageW0 2 3 false / KStage 2 3) []).getD 1 0)).2 := by
        intro _; have hdiv : stageW0 2 3 false / KStage 2 3 = 1 := by decide
        have h1 : k2_s1_t2_b3_full.getD 1 [] = (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1) := by unfold k2_s1_t2_b3_full; exact getD_pair_one _ _ _
        rw [hdiv, k2_s1_t2_s3_mom_1_eq]; dsimp only; rw [getD_pair_one, h1]
        generalize (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1) = row1
        unfold streamChunk3Mom
        rw [streamChunkMomLit_get2 _ _ _ _ _ (by decide), streamChunkMomLit_get3 _ _ _ _ _ (by decide)]
        exact ⟨rfl, rfl⟩
      have hwin : (k2_s1_t2_s3_mom_1.getD 1 []).getD 4 0 =
          (if evalStageMom44PairSplitLen 2 3 = 0 then 0
           else
             let K := KStage 2 3
             let start := stageW0 2 3 false
             let c0 := start / K
             let c1 := (start + evalStageMom44PairSplitLen 2 3 - 1) / K
             ((List.range (c1 + 1 - c0)).map fun i =>
               extractWinSeg44to30 K start (evalStageMom44PairSplitLen 2 3) (c0 + i) ((k2_s1_t2_b3_full.getD (c0 + i) []).getD 1 0)).sum) := by
        have hlen0 : evalStageMom44PairSplitLen 2 3 ≠ 0 := by decide
        have hc0 : stageW0 2 3 false / KStage 2 3 = 1 := by decide
        have hc1 : (stageW0 2 3 false + evalStageMom44PairSplitLen 2 3 - 1) / KStage 2 3 = 1 := by decide
        rw [if_neg hlen0]; dsimp only
        rw [hc0, hc1, show (1 + 1 - 1 : ℕ) = 1 from rfl, sum_map_range_one]
        rw [Nat.add_zero]
        have h1 : k2_s1_t2_b3_full.getD 1 [] = (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1) := by unfold k2_s1_t2_b3_full; exact getD_pair_one _ _ _
        rw [k2_s1_t2_s3_mom_1_eq]; dsimp only; rw [getD_pair_one, h1]
        generalize (chunkNegConvAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 3) Ap2PowK2T2B2s1.b2) Ap2PowK2T2B1.b1_s1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1) = row1
        rw [streamChunk3Mom, streamChunkMomLit_get4]
      have hms := stageMomPosChSideSplitPre_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide : 1 < 2 ^ (2 - 1)) hb3 (hlt28_2 3 (by decide)) hpart hrem hwin
      dsimp only at hms
      have hmF : k2_s1_t2_m3.getD 2 0 =
          evalStageMom44SideSplit 2 3 false
            (lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 1 []] ((k2_s1_t2_s3_mom_1.getD 1 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 1 []).getD 3 0)).1
            (lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 1 []] ((k2_s1_t2_s3_mom_1.getD 1 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 1 []).getD 3 0)).2
            ((k2_s1_t2_s3_mom_1.getD 1 []).getD 4 0) := by
        rw [k2_s1_t2_m3_eq]; exact getD_quad_2 _ _ _ _ _
      have hmT : k2_s1_t2_m3.getD 3 0 =
          evalStageMom44SideSplit 2 3 true
            (lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 1 []] ((k2_s1_t2_s3_mom_1.getD 1 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 1 []).getD 3 0)).1
            (lowSumsRange44to30FromPre (KStage 2 3) (stageW0 2 3 false) [k2_s1_t2_s3_bun_0.getD 1 []] ((k2_s1_t2_s3_mom_1.getD 1 []).getD 2 0) ((k2_s1_t2_s3_mom_1.getD 1 []).getD 3 0)).2
            ((k2_s1_t2_s3_mom_1.getD 1 []).getD 4 0) := by
        rw [k2_s1_t2_m3_eq]; exact getD_quad_3 _ _ _ _ _
      rw [show (2 * 1 : ℕ) = 2 from rfl, show (2 * 1 + 1 : ℕ) = 3 from rfl]
      rw [← hmF, ← hmT] at hms; exact hms
  have hm4 : ∀ u < 2 ^ (2 - 1), StageMomPosChSound 2 1 2 4 u (k2_s1_t2_m4.getD (2 * u) 0, k2_s1_t2_m4.getD (2 * u + 1) 0) := by
    intro u hu
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · have hpart : ∀ c < stageW0 2 4 false / KStage 2 4,
          (([Ap2PowK2T2S4s1.s4_bun_0.getD 0 []] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 2 4) ((k2_s1_t2_b4_full.getD c []).getD 0 0)).1 ∧
          (([Ap2PowK2T2S4s1.s4_bun_0.getD 0 []] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 2 4) ((k2_s1_t2_b4_full.getD c []).getD 0 0)).2 := by
        intro c hc
        have hc0 : c = 0 := by (have : stageW0 2 4 false / KStage 2 4 = 1 := by decide); omega
        subst hc0
        rw [getD_singleton_zero, Ap2PowK2T2S4s1.s4_bun_0_eq]
        have h0 : k2_s1_t2_b4_full.getD 0 [] = (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 0) := by unfold k2_s1_t2_b4_full; exact getD_pair_zero _ _ _
        rw [h0]; generalize (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 0) = row0
        dsimp only; rw [getD_pent_0]
        unfold Ap2PowK2T2B2s1.streamChunk4Mom
        rw [Ap2PowK2T2B2s1.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK2T2B2s1.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]
        exact ⟨rfl, rfl⟩
      have hrem : stageW0 2 4 false % KStage 2 4 ≠ 0 →
          (Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 2 0 = (lowSumsRem44 (KStage 2 4) (stageW0 2 4 false) ((k2_s1_t2_b4_full.getD (stageW0 2 4 false / KStage 2 4) []).getD 0 0)).1 ∧
          (Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 3 0 = (lowSumsRem44 (KStage 2 4) (stageW0 2 4 false) ((k2_s1_t2_b4_full.getD (stageW0 2 4 false / KStage 2 4) []).getD 0 0)).2 := by
        intro _; have hdiv : stageW0 2 4 false / KStage 2 4 = 1 := by decide
        have h1 : k2_s1_t2_b4_full.getD 1 [] = (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1) := by unfold k2_s1_t2_b4_full; exact getD_pair_one _ _ _
        rw [hdiv, Ap2PowK2T2S4s1.s4_bun_1_eq]; dsimp only; rw [getD_triple_0, h1]
        generalize (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1) = row1
        unfold Ap2PowK2T2B2s1.streamChunk4Mom
        rw [Ap2PowK2T2B2s1.streamChunkMomLit_get2 _ _ _ _ _ (by decide), Ap2PowK2T2B2s1.streamChunkMomLit_get3 _ _ _ _ _ (by decide)]
        exact ⟨rfl, rfl⟩
      have hwin : (Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 4 0 =
          (if evalStageMom44PairSplitLen 2 4 = 0 then 0
           else
             let K := KStage 2 4
             let start := stageW0 2 4 false
             let c0 := start / K
             let c1 := (start + evalStageMom44PairSplitLen 2 4 - 1) / K
             ((List.range (c1 + 1 - c0)).map fun i =>
               extractWinSeg44to30 K start (evalStageMom44PairSplitLen 2 4) (c0 + i) ((k2_s1_t2_b4_full.getD (c0 + i) []).getD 0 0)).sum) := by
        have hlen0 : evalStageMom44PairSplitLen 2 4 ≠ 0 := by decide
        have hc0 : stageW0 2 4 false / KStage 2 4 = 1 := by decide
        have hc1 : (stageW0 2 4 false + evalStageMom44PairSplitLen 2 4 - 1) / KStage 2 4 = 1 := by decide
        rw [if_neg hlen0]; dsimp only
        rw [hc0, hc1, show (1 + 1 - 1 : ℕ) = 1 from rfl, sum_map_range_one]
        rw [Nat.add_zero]
        have h1 : k2_s1_t2_b4_full.getD 1 [] = (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1) := by unfold k2_s1_t2_b4_full; exact getD_pair_one _ _ _
        rw [Ap2PowK2T2S4s1.s4_bun_1_eq]; dsimp only; rw [getD_triple_0, h1]
        generalize (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1) = row1
        rw [Ap2PowK2T2B2s1.streamChunk4Mom, Ap2PowK2T2B2s1.streamChunkMomLit_get4]
      have hms := stageMomPosChSideSplitPre_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide : 0 < 2 ^ (2 - 1)) hb4 (hlt28_2 4 (by decide)) hpart hrem hwin
      dsimp only at hms
      have hmF : k2_s1_t2_m4.getD 0 0 =
          evalStageMom44SideSplit 2 4 false
            (lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 0 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 3 0)).1
            (lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 0 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 3 0)).2
            ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 4 0) := by
        rw [k2_s1_t2_m4_eq]; exact getD_quad_0 _ _ _ _ _
      have hmT : k2_s1_t2_m4.getD 1 0 =
          evalStageMom44SideSplit 2 4 true
            (lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 0 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 3 0)).1
            (lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 0 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 3 0)).2
            ((Ap2PowK2T2S4s1.s4_bun_1.getD 0 []).getD 4 0) := by
        rw [k2_s1_t2_m4_eq]; exact getD_quad_1 _ _ _ _ _
      rw [show (2 * 0 : ℕ) = 0 from rfl, show (2 * 0 + 1 : ℕ) = 1 from rfl]
      rw [← hmF, ← hmT] at hms; exact hms
    · have hpart : ∀ c < stageW0 2 4 false / KStage 2 4,
          (([Ap2PowK2T2S4s1.s4_bun_0.getD 1 []] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 2 4) ((k2_s1_t2_b4_full.getD c []).getD 1 0)).1 ∧
          (([Ap2PowK2T2S4s1.s4_bun_0.getD 1 []] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 2 4) ((k2_s1_t2_b4_full.getD c []).getD 1 0)).2 := by
        intro c hc
        have hc0 : c = 0 := by (have : stageW0 2 4 false / KStage 2 4 = 1 := by decide); omega
        subst hc0
        rw [getD_singleton_zero, Ap2PowK2T2S4s1.s4_bun_0_eq]
        have h0 : k2_s1_t2_b4_full.getD 0 [] = (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 0) := by unfold k2_s1_t2_b4_full; exact getD_pair_zero _ _ _
        rw [h0]; generalize (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 0) = row0
        dsimp only; rw [getD_pent_1]
        unfold Ap2PowK2T2B2s1.streamChunk4Mom
        rw [Ap2PowK2T2B2s1.streamChunkMomLit_get0 _ _ _ _ _ (by decide), Ap2PowK2T2B2s1.streamChunkMomLit_get1 _ _ _ _ _ (by decide)]
        exact ⟨rfl, rfl⟩
      have hrem : stageW0 2 4 false % KStage 2 4 ≠ 0 →
          (Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 2 0 = (lowSumsRem44 (KStage 2 4) (stageW0 2 4 false) ((k2_s1_t2_b4_full.getD (stageW0 2 4 false / KStage 2 4) []).getD 1 0)).1 ∧
          (Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 3 0 = (lowSumsRem44 (KStage 2 4) (stageW0 2 4 false) ((k2_s1_t2_b4_full.getD (stageW0 2 4 false / KStage 2 4) []).getD 1 0)).2 := by
        intro _; have hdiv : stageW0 2 4 false / KStage 2 4 = 1 := by decide
        have h1 : k2_s1_t2_b4_full.getD 1 [] = (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1) := by unfold k2_s1_t2_b4_full; exact getD_pair_one _ _ _
        rw [hdiv, Ap2PowK2T2S4s1.s4_bun_1_eq]; dsimp only; rw [getD_triple_1, h1]
        generalize (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1) = row1
        unfold Ap2PowK2T2B2s1.streamChunk4Mom
        rw [Ap2PowK2T2B2s1.streamChunkMomLit_get2 _ _ _ _ _ (by decide), Ap2PowK2T2B2s1.streamChunkMomLit_get3 _ _ _ _ _ (by decide)]
        exact ⟨rfl, rfl⟩
      have hwin : (Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 4 0 =
          (if evalStageMom44PairSplitLen 2 4 = 0 then 0
           else
             let K := KStage 2 4
             let start := stageW0 2 4 false
             let c0 := start / K
             let c1 := (start + evalStageMom44PairSplitLen 2 4 - 1) / K
             ((List.range (c1 + 1 - c0)).map fun i =>
               extractWinSeg44to30 K start (evalStageMom44PairSplitLen 2 4) (c0 + i) ((k2_s1_t2_b4_full.getD (c0 + i) []).getD 1 0)).sum) := by
        have hlen0 : evalStageMom44PairSplitLen 2 4 ≠ 0 := by decide
        have hc0 : stageW0 2 4 false / KStage 2 4 = 1 := by decide
        have hc1 : (stageW0 2 4 false + evalStageMom44PairSplitLen 2 4 - 1) / KStage 2 4 = 1 := by decide
        rw [if_neg hlen0]; dsimp only
        rw [hc0, hc1, show (1 + 1 - 1 : ℕ) = 1 from rfl, sum_map_range_one]
        rw [Nat.add_zero]
        have h1 : k2_s1_t2_b4_full.getD 1 [] = (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1) := by unfold k2_s1_t2_b4_full; exact getD_pair_one _ _ _
        rw [Ap2PowK2T2S4s1.s4_bun_1_eq]; dsimp only; rw [getD_triple_1, h1]
        generalize (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1) = row1
        rw [Ap2PowK2T2B2s1.streamChunk4Mom, Ap2PowK2T2B2s1.streamChunkMomLit_get4]
      have hms := stageMomPosChSideSplitPre_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide : 1 < 2 ^ (2 - 1)) hb4 (hlt28_2 4 (by decide)) hpart hrem hwin
      dsimp only at hms
      have hmF : k2_s1_t2_m4.getD 2 0 =
          evalStageMom44SideSplit 2 4 false
            (lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 1 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 3 0)).1
            (lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 1 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 3 0)).2
            ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 4 0) := by
        rw [k2_s1_t2_m4_eq]; exact getD_quad_2 _ _ _ _ _
      have hmT : k2_s1_t2_m4.getD 3 0 =
          evalStageMom44SideSplit 2 4 true
            (lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 1 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 3 0)).1
            (lowSumsRange44to30FromPre (KStage 2 4) (stageW0 2 4 false) [Ap2PowK2T2S4s1.s4_bun_0.getD 1 []] ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 2 0) ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 3 0)).2
            ((Ap2PowK2T2S4s1.s4_bun_1.getD 1 []).getD 4 0) := by
        rw [k2_s1_t2_m4_eq]; exact getD_quad_3 _ _ _ _ _
      rw [show (2 * 1 : ℕ) = 2 from rfl, show (2 * 1 + 1 : ℕ) = 3 from rfl]
      rw [← hmF, ← hmT] at hms; exact hms
  set b5 := runStage5_pos_of_co 2 2 [Ap2PowK2T2B2s1.b1_4_0.getD 0 [], k2_s1_t2_b1_4_1.getD 0 []] [Ap2PowK2T2S4s1.s4_bun_0.getD 2 [], Ap2PowK2T2S4s1.s4_bun_1.getD 2 []]
  have hm5 : ∀ u < 2 ^ (2 - 1), StageMomPosChSound 2 1 2 5 u (k2_s1_t2_m5.getD (2 * u) 0, k2_s1_t2_m5.getD (2 * u + 1) 0) := by
    intro u hu
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · have hpart5 : ∀ c < stageW0 2 5 false / KStage 2 5,
          ((([] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 2 5) ((b5.getD c []).getD 0 0)).1 ∧
           (([] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 2 5) ((b5.getD c []).getD 0 0)).2) := by
        intro c hc; (have hdiv0 : stageW0 2 5 false / KStage 2 5 = 0 := by decide); omega
      have hrem5 : stageW0 2 5 false % KStage 2 5 ≠ 0 →
          (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 0 0)).1 =
            (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD (stageW0 2 5 false / KStage 2 5) []).getD 0 0)).1 ∧
          (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 0 0)).2 =
            (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD (stageW0 2 5 false / KStage 2 5) []).getD 0 0)).2 := by
        intro _; have hdiv0 : stageW0 2 5 false / KStage 2 5 = 0 := by decide
        rw [hdiv0]; exact ⟨rfl, rfl⟩
      have hwin5 : extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 0 ((b5.getD 0 []).getD 0 0) +
          extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 1 ((b5.getD 1 []).getD 0 0) =
          (if evalStageMom44PairSplitLen 2 5 = 0 then 0
           else
             let K := KStage 2 5
             let start := stageW0 2 5 false
             let c0 := start / K
             let c1 := (start + evalStageMom44PairSplitLen 2 5 - 1) / K
             ((List.range (c1 + 1 - c0)).map fun i =>
               extractWinSeg44to30 K start (evalStageMom44PairSplitLen 2 5) (c0 + i) ((b5.getD (c0 + i) []).getD 0 0)).sum) := by
        have hlen0 : evalStageMom44PairSplitLen 2 5 ≠ 0 := by decide
        have hc0 : stageW0 2 5 false / KStage 2 5 = 0 := by decide
        have hc1 : (stageW0 2 5 false + evalStageMom44PairSplitLen 2 5 - 1) / KStage 2 5 = 1 := by decide
        rw [if_neg hlen0]; dsimp only
        rw [hc0, hc1, show (1 + 1 - 0 : ℕ) = 2 from rfl, sum_map_range_two]
      have hms := stageMomPosChSideSplitPre_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide : 0 < 2 ^ (2 - 1)) hb5 (hlt28_2 5 (by decide)) hpart5 hrem5 hwin5
      dsimp only at hms
      have hmF : k2_s1_t2_m5.getD 0 0 =
          evalStageMom44SideSplit 2 5 false
            (lowSumsRange44to30FromPre (KStage 2 5) (stageW0 2 5 false) [] (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 0 0)).1 (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 0 0)).2).1
            (lowSumsRange44to30FromPre (KStage 2 5) (stageW0 2 5 false) [] (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 0 0)).1 (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 0 0)).2).2
            (extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 0 ((b5.getD 0 []).getD 0 0) +
             extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 1 ((b5.getD 1 []).getD 0 0)) := by
        rw [k2_s1_t2_m5_eq]; dsimp only [b5]; exact getD_quad_0 _ _ _ _ _
      have hmT : k2_s1_t2_m5.getD 1 0 =
          evalStageMom44SideSplit 2 5 true
            (lowSumsRange44to30FromPre (KStage 2 5) (stageW0 2 5 false) [] (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 0 0)).1 (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 0 0)).2).1
            (lowSumsRange44to30FromPre (KStage 2 5) (stageW0 2 5 false) [] (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 0 0)).1 (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 0 0)).2).2
            (extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 0 ((b5.getD 0 []).getD 0 0) +
             extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 1 ((b5.getD 1 []).getD 0 0)) := by
        rw [k2_s1_t2_m5_eq]; dsimp only [b5]; exact getD_quad_1 _ _ _ _ _
      rw [show (2 * 0 : ℕ) = 0 from rfl, show (2 * 0 + 1 : ℕ) = 1 from rfl]
      rw [← hmF, ← hmT] at hms; exact hms
    · have hpart5 : ∀ c < stageW0 2 5 false / KStage 2 5,
          ((([] : List (List ℕ)).getD c []).getD 0 0 = (lowSumsChunk44 (KStage 2 5) ((b5.getD c []).getD 1 0)).1 ∧
           (([] : List (List ℕ)).getD c []).getD 1 0 = (lowSumsChunk44 (KStage 2 5) ((b5.getD c []).getD 1 0)).2) := by
        intro c hc; (have hdiv0 : stageW0 2 5 false / KStage 2 5 = 0 := by decide); omega
      have hrem5 : stageW0 2 5 false % KStage 2 5 ≠ 0 →
          (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 1 0)).1 =
            (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD (stageW0 2 5 false / KStage 2 5) []).getD 1 0)).1 ∧
          (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 1 0)).2 =
            (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD (stageW0 2 5 false / KStage 2 5) []).getD 1 0)).2 := by
        intro _; have hdiv0 : stageW0 2 5 false / KStage 2 5 = 0 := by decide
        rw [hdiv0]; exact ⟨rfl, rfl⟩
      have hwin5 : extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 0 ((b5.getD 0 []).getD 1 0) +
          extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 1 ((b5.getD 1 []).getD 1 0) =
          (if evalStageMom44PairSplitLen 2 5 = 0 then 0
           else
             let K := KStage 2 5
             let start := stageW0 2 5 false
             let c0 := start / K
             let c1 := (start + evalStageMom44PairSplitLen 2 5 - 1) / K
             ((List.range (c1 + 1 - c0)).map fun i =>
               extractWinSeg44to30 K start (evalStageMom44PairSplitLen 2 5) (c0 + i) ((b5.getD (c0 + i) []).getD 1 0)).sum) := by
        have hlen0 : evalStageMom44PairSplitLen 2 5 ≠ 0 := by decide
        have hc0 : stageW0 2 5 false / KStage 2 5 = 0 := by decide
        have hc1 : (stageW0 2 5 false + evalStageMom44PairSplitLen 2 5 - 1) / KStage 2 5 = 1 := by decide
        rw [if_neg hlen0]; dsimp only
        rw [hc0, hc1, show (1 + 1 - 0 : ℕ) = 2 from rfl, sum_map_range_two]
      have hms := stageMomPosChSideSplitPre_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide : 1 < 2 ^ (2 - 1)) hb5 (hlt28_2 5 (by decide)) hpart5 hrem5 hwin5
      dsimp only at hms
      have hmF : k2_s1_t2_m5.getD 2 0 =
          evalStageMom44SideSplit 2 5 false
            (lowSumsRange44to30FromPre (KStage 2 5) (stageW0 2 5 false) [] (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 1 0)).1 (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 1 0)).2).1
            (lowSumsRange44to30FromPre (KStage 2 5) (stageW0 2 5 false) [] (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 1 0)).1 (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 1 0)).2).2
            (extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 0 ((b5.getD 0 []).getD 1 0) +
             extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 1 ((b5.getD 1 []).getD 1 0)) := by
        rw [k2_s1_t2_m5_eq]; dsimp only [b5]; exact getD_quad_2 _ _ _ _ _
      have hmT : k2_s1_t2_m5.getD 3 0 =
          evalStageMom44SideSplit 2 5 true
            (lowSumsRange44to30FromPre (KStage 2 5) (stageW0 2 5 false) [] (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 1 0)).1 (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 1 0)).2).1
            (lowSumsRange44to30FromPre (KStage 2 5) (stageW0 2 5 false) [] (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 1 0)).1 (lowSumsRem44 (KStage 2 5) (stageW0 2 5 false) ((b5.getD 0 []).getD 1 0)).2).2
            (extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 0 ((b5.getD 0 []).getD 1 0) +
             extractWinSeg44to30 (KStage 2 5) (stageW0 2 5 false) (evalStageMom44PairSplitLen 2 5) 1 ((b5.getD 1 []).getD 1 0)) := by
        rw [k2_s1_t2_m5_eq]; dsimp only [b5]; exact getD_quad_3 _ _ _ _ _
      rw [show (2 * 1 : ℕ) = 2 from rfl, show (2 * 1 + 1 : ℕ) = 3 from rfl]
      rw [← hmF, ← hmT] at hms; exact hms
  have hp := combineFlatMomsPos_sound (by decide) (by decide) (by decide) hsupp hm1 hm2 hm3 hm4 hm5 hm6 hm7 hlt28_2
  rw [show p12_val = p12_val_raw.1 from rfl, p12_val_raw.2, k2_s1_t2_m7_emp, cond_false_eq, bp2.2]
  exact hp


end Ap2PowK2T2Ends1
end
