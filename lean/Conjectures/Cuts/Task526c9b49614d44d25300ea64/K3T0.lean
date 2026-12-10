import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1B
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.BpAll
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4

noncomputable section
namespace Ap2PowK3T0
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowBpAll Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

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

private theorem coarsenTruncListZ_getD_eq {r W Kout lim c : ℕ} {xs : List ℕ}
    (hc : c < min xs.length (nChunks Kout lim)) :
    (coarsenTruncListZ r W Kout lim xs).getD c 0 =
      Ap2PowCoordEngine.coarsenTruncChunkZ r W Kout lim c (xs.getD c 0) := by
  unfold coarsenTruncListZ Ap2PowCoordEngine.coarsenTruncChunkZ
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some]

private theorem coarsenTruncVecZ_getD_eq {r W Kout lim c : ℕ} {xs : List (List ℕ)}
    (hc : c < min xs.length (nChunks Kout lim)) :
    (coarsenTruncVecZ r W Kout lim xs).getD c [] =
      coarsenTruncVecChunkZ r W Kout lim c (xs.getD c []) := by
  unfold coarsenTruncVecZ coarsenTruncVecChunkZ
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some]

private theorem coarsenTruncListZ_comp2 {r1 Kout2 lim1 lim2 : ℕ}
    (hr1 : 1 ≤ r1) (hK28 : 2 ^ (r1 + 1) * Kout2 < 2 ^ 28)
    (hlim : 4 * lim2 ≤ lim1)
    (hn : nChunks Kout2 lim2 ≤ nChunks (4 * Kout2) lim1)
    {xs : List ℕ} (hxs_len : nChunks (4 * Kout2) lim1 ≤ xs.length)
    {F : ℕ → ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B)
    (hSB : ((2 ^ (r1 + 2) : ℕ) : ℤ) * B < (2 ^ 43 : ℤ))
    (hxs : ∀ c < nChunks Kout2 lim2, xs.getD c 0 = encZ 44 (2 ^ (r1 + 2) * Kout2) (F c))
    (hF : ∀ c < nChunks Kout2 lim2, ∀ j < 2 ^ (r1 + 2) * Kout2, |F c j| ≤ B) :
    coarsenTruncListZ 2 44 Kout2 lim2 (coarsenTruncListZ r1 44 (4 * Kout2) lim1 xs) =
    coarsenTruncListZ (r1 + 2) 44 Kout2 lim2 xs := by
  set ys := coarsenTruncListZ 2 44 Kout2 lim2 (coarsenTruncListZ r1 44 (4 * Kout2) lim1 xs)
  set zs := coarsenTruncListZ (r1 + 2) 44 Kout2 lim2 xs
  have hc1_len : (coarsenTruncListZ r1 44 (4 * Kout2) lim1 xs).length = nChunks (4 * Kout2) lim1 := by
    rw [coarsenTruncListZ_len, min_eq_right hxs_len]
  have hle_c1 : nChunks Kout2 lim2 ≤ (coarsenTruncListZ r1 44 (4 * Kout2) lim1 xs).length := hc1_len ▸ hn
  have hle_xs : nChunks Kout2 lim2 ≤ xs.length := le_trans hn hxs_len
  have hylen : ys.length = nChunks Kout2 lim2 := by dsimp only [ys]; rw [coarsenTruncListZ_len, min_eq_right hle_c1]
  have hzlen : zs.length = nChunks Kout2 lim2 := by dsimp only [zs]; rw [coarsenTruncListZ_len, min_eq_right hle_xs]
  refine List.ext_getElem (hylen.trans hzlen.symm) fun c h1 h2 => ?_
  have hc : c < nChunks Kout2 lim2 := hylen ▸ h1
  have h1' : ys[c]'h1 = ys.getD c 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  have h2' : zs[c]'h2 = zs.getD c 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [h1', h2']
  dsimp only [ys, zs]
  rw [coarsenTruncListZ_getD_eq (r := 2) (W := 44) (Kout := Kout2) (lim := lim2) (c := c)
        (xs := coarsenTruncListZ r1 44 (4 * Kout2) lim1 xs) (lt_min (lt_of_lt_of_le hc hle_c1) hc)]
  rw [coarsenTruncListZ_getD_eq (r := r1) (W := 44) (Kout := 4 * Kout2) (lim := lim1) (c := c)
        (xs := xs) (lt_min (lt_of_lt_of_le (lt_of_lt_of_le hc hn) hxs_len) (lt_of_lt_of_le hc hn))]
  rw [coarsenTruncListZ_getD_eq (r := r1 + 2) (W := 44) (Kout := Kout2) (lim := lim2) (c := c)
        (xs := xs) (lt_min (lt_of_lt_of_le hc hle_xs) hc)]
  rw [hxs c hc]
  exact coarsenTruncChunkZ_comp2 hr1 hK28 hlim hB hSB (hF c hc)

private theorem coarsenTruncVecZ_comp2 {r1 Kout2 lim1 lim2 d : ℕ}
    (hr1 : 1 ≤ r1) (hK28 : 2 ^ (r1 + 1) * Kout2 < 2 ^ 28)
    (hlim : 4 * lim2 ≤ lim1)
    (hn : nChunks Kout2 lim2 ≤ nChunks (4 * Kout2) lim1)
    {xs : List (List ℕ)} (hxs_len : nChunks (4 * Kout2) lim1 ≤ xs.length)
    {F : ℕ → ℕ → ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B)
    (hSB : ((2 ^ (r1 + 2) : ℕ) : ℤ) * B < (2 ^ 43 : ℤ))
    (hxs : ∀ c < nChunks Kout2 lim2, EncList 44 (2 ^ (r1 + 2) * Kout2) d (xs.getD c []) (F c))
    (hF : ∀ c < nChunks Kout2 lim2, ∀ u < d, ∀ j < 2 ^ (r1 + 2) * Kout2, |F c u j| ≤ B) :
    coarsenTruncVecZ 2 44 Kout2 lim2 (coarsenTruncVecZ r1 44 (4 * Kout2) lim1 xs) =
    coarsenTruncVecZ (r1 + 2) 44 Kout2 lim2 xs := by
  set ys := coarsenTruncVecZ 2 44 Kout2 lim2 (coarsenTruncVecZ r1 44 (4 * Kout2) lim1 xs)
  set zs := coarsenTruncVecZ (r1 + 2) 44 Kout2 lim2 xs
  have hc1_len : (coarsenTruncVecZ r1 44 (4 * Kout2) lim1 xs).length = nChunks (4 * Kout2) lim1 := by
    rw [coarsenTruncVecZ_len, min_eq_right hxs_len]
  have hle_c1 : nChunks Kout2 lim2 ≤ (coarsenTruncVecZ r1 44 (4 * Kout2) lim1 xs).length := hc1_len ▸ hn
  have hle_xs : nChunks Kout2 lim2 ≤ xs.length := le_trans hn hxs_len
  have hylen : ys.length = nChunks Kout2 lim2 := by dsimp only [ys]; rw [coarsenTruncVecZ_len, min_eq_right hle_c1]
  have hzlen : zs.length = nChunks Kout2 lim2 := by dsimp only [zs]; rw [coarsenTruncVecZ_len, min_eq_right hle_xs]
  refine List.ext_getElem (hylen.trans hzlen.symm) fun c h1 h2 => ?_
  have hc : c < nChunks Kout2 lim2 := hylen ▸ h1
  have h1' : ys[c]'h1 = ys.getD c [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  have h2' : zs[c]'h2 = zs.getD c [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [h1', h2']
  dsimp only [ys, zs]
  rw [coarsenTruncVecZ_getD_eq (r := 2) (W := 44) (Kout := Kout2) (lim := lim2) (c := c)
        (xs := coarsenTruncVecZ r1 44 (4 * Kout2) lim1 xs) (lt_min (lt_of_lt_of_le hc hle_c1) hc)]
  rw [coarsenTruncVecZ_getD_eq (r := r1) (W := 44) (Kout := 4 * Kout2) (lim := lim1) (c := c)
        (xs := xs) (lt_min (lt_of_lt_of_le (lt_of_lt_of_le hc hn) hxs_len) (lt_of_lt_of_le hc hn))]
  rw [coarsenTruncVecZ_getD_eq (r := r1 + 2) (W := 44) (Kout := Kout2) (lim := lim2) (c := c)
        (xs := xs) (lt_min (lt_of_lt_of_le hc hle_xs) hc)]
  exact coarsenTruncVecChunkZ_comp2 hr1 hK28 hlim hB hSB (hxs c hc) (hF c hc)

private theorem b4_co16_of_co4_0 {k σ : ℕ} (hk : k ≤ 4)
    (hS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28)
    {b4 : List ℕ} (hb4 : BlockStage0 k σ 4 b4) :
    coarsenTruncListZ 2 44 (Kchunk k / 16) (limStage k 6)
      (coarsenTruncListZ 2 44 (Kchunk k / 4) (limStage k 5) b4) =
    coarsenTruncListZ 4 44 (Kchunk k / 16) (limStage k 6) b4 := by
  have hp : 2 ^ (2 + 1) * (Kchunk k / 16) < 2 ^ 28 ∧ 4 * limStage k 6 ≤ limStage k 5 ∧
      nChunks (Kchunk k / 16) (limStage k 6) ≤ nChunks (Kchunk k / 4) (limStage k 5) ∧
      nChunks (Kchunk k / 4) (limStage k 5) ≤ nOutStage k 4 ∧
      nChunks (Kchunk k / 16) (limStage k 6) ≤ nOutStage k 4 ∧
      4 * (Kchunk k / 16) = Kchunk k / 4 ∧ 2 ^ 4 * (Kchunk k / 16) = KStage k 4 ∧
      ((2 ^ 4 : ℕ) : ℤ) * (2 ^ 28 : ℤ) < (2 ^ 43 : ℤ) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp with ⟨hK28, hlim, hn56, hn45, hn46, h4K, h16K, hSB⟩
  have hlen : nChunks (4 * (Kchunk k / 16)) (limStage k 5) ≤ b4.length := by rw [h4K, hb4.1]; exact hn45
  let F : ℕ → ℕ → ℤ := fun c i => truncFnZ (limS k 4) (fwdBlock k σ 0 (resStageFn k 4) 0) (c * (2 ^ 4 * (Kchunk k / 16)) + i)
  have hxs : ∀ c < nChunks (Kchunk k / 16) (limStage k 6), b4.getD c 0 = encZ 44 (2 ^ 4 * (Kchunk k / 16)) (F c) := fun c hc => by
    have hc4 : c < nOutStage k 4 := lt_of_lt_of_le hc hn46
    simpa only [F, h16K] using hb4.2 c hc4
  have hF : ∀ c < nChunks (Kchunk k / 16) (limStage k 6), ∀ j < 2 ^ 4 * (Kchunk k / 16), |F c j| ≤ (2 ^ 28 : ℤ) := fun c _ j _ =>
    (stage_entry_lt28 hk (by decide) (by decide) (Nat.zero_le k) hS4 0 (by decide) (limS k 4) _ le_rfl).le
  have hc := coarsenTruncListZ_comp2 (r1 := 2) (Kout2 := Kchunk k / 16) (lim1 := limStage k 5) (lim2 := limStage k 6)
    (by decide) hK28 hlim (h4K ▸ hn56) hlen (by norm_num) hSB hxs hF
  rw [h4K] at hc; exact hc

private theorem b4_co64_of_co16_0 {k σ : ℕ} (hk : k ≤ 4)
    (hS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28)
    {b4 : List ℕ} (hb4 : BlockStage0 k σ 4 b4) :
    coarsenTruncListZ 2 44 (Kchunk k / 64) (limStage k 7)
      (coarsenTruncListZ 4 44 (Kchunk k / 16) (limStage k 6) b4) =
    coarsenTruncListZ 6 44 (Kchunk k / 64) (limStage k 7) b4 := by
  have hp : 2 ^ (4 + 1) * (Kchunk k / 64) < 2 ^ 28 ∧ 4 * limStage k 7 ≤ limStage k 6 ∧
      nChunks (Kchunk k / 64) (limStage k 7) ≤ nChunks (Kchunk k / 16) (limStage k 6) ∧
      nChunks (Kchunk k / 16) (limStage k 6) ≤ nOutStage k 4 ∧
      nChunks (Kchunk k / 64) (limStage k 7) ≤ nOutStage k 4 ∧
      4 * (Kchunk k / 64) = Kchunk k / 16 ∧ 2 ^ 6 * (Kchunk k / 64) = KStage k 4 ∧
      ((2 ^ 6 : ℕ) : ℤ) * (2 ^ 28 : ℤ) < (2 ^ 43 : ℤ) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp with ⟨hK28, hlim, hn67, hn46, hn47, h4K, h64K, hSB⟩
  have hlen : nChunks (4 * (Kchunk k / 64)) (limStage k 6) ≤ b4.length := by rw [h4K, hb4.1]; exact hn46
  let F : ℕ → ℕ → ℤ := fun c i => truncFnZ (limS k 4) (fwdBlock k σ 0 (resStageFn k 4) 0) (c * (2 ^ 6 * (Kchunk k / 64)) + i)
  have hxs : ∀ c < nChunks (Kchunk k / 64) (limStage k 7), b4.getD c 0 = encZ 44 (2 ^ 6 * (Kchunk k / 64)) (F c) := fun c hc => by
    have hc4 : c < nOutStage k 4 := lt_of_lt_of_le hc hn47
    simpa only [F, h64K] using hb4.2 c hc4
  have hF : ∀ c < nChunks (Kchunk k / 64) (limStage k 7), ∀ j < 2 ^ 6 * (Kchunk k / 64), |F c j| ≤ (2 ^ 28 : ℤ) := fun c _ j _ =>
    (stage_entry_lt28 hk (by decide) (by decide) (Nat.zero_le k) hS4 0 (by decide) (limS k 4) _ le_rfl).le
  have hc := coarsenTruncListZ_comp2 (r1 := 4) (Kout2 := Kchunk k / 64) (lim1 := limStage k 6) (lim2 := limStage k 7)
    (by decide) hK28 hlim (h4K ▸ hn67) hlen (by norm_num) hSB hxs hF
  rw [h4K] at hc; exact hc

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
  have hc := coarsenTruncChunkZ_comp2 (r1 := 6) (Kout2 := Kchunk k / 256) (lim1 := limStage k 7) (lim2 := limStage k 8) (c := 0)
    (by decide) hK28 hlim (by norm_num) hSB hF
  rw [h4K] at hc; exact hc

private theorem b4_co16_of_co4_pos {k σ t : ℕ} (hk : k ≤ 4) (ht : t ≤ k) (hdim_eq : coordDim t = 2 ^ (t - 1))
    (hS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28)
    {b4 : List (List ℕ)} (hb4 : BlockStagePos k σ t 4 b4) :
    coarsenTruncVecZ 2 44 (Kchunk k / 16) (limStage k 6)
      (coarsenTruncVecZ 2 44 (Kchunk k / 4) (limStage k 5) b4) =
    coarsenTruncVecZ 4 44 (Kchunk k / 16) (limStage k 6) b4 := by
  have hp : 2 ^ (2 + 1) * (Kchunk k / 16) < 2 ^ 28 ∧ 4 * limStage k 6 ≤ limStage k 5 ∧
      nChunks (Kchunk k / 16) (limStage k 6) ≤ nChunks (Kchunk k / 4) (limStage k 5) ∧
      nChunks (Kchunk k / 4) (limStage k 5) ≤ nOutStage k 4 ∧
      nChunks (Kchunk k / 16) (limStage k 6) ≤ nOutStage k 4 ∧
      4 * (Kchunk k / 16) = Kchunk k / 4 ∧ 2 ^ 4 * (Kchunk k / 16) = KStage k 4 ∧
      ((2 ^ 4 : ℕ) : ℤ) * (2 ^ 28 : ℤ) < (2 ^ 43 : ℤ) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp with ⟨hK28, hlim, hn56, hn45, hn46, h4K, h16K, hSB⟩
  have hlen : nChunks (4 * (Kchunk k / 16)) (limStage k 5) ≤ b4.length := by rw [h4K, hb4.1]; exact hn45
  let F : ℕ → ℕ → ℕ → ℤ := fun c u i => truncFnZ (limS k 4) (fwdBlock k σ t (resStageFn k 4) u) (c * (2 ^ 4 * (Kchunk k / 16)) + i)
  have hxs : ∀ c < nChunks (Kchunk k / 16) (limStage k 6), EncList 44 (2 ^ 4 * (Kchunk k / 16)) (2 ^ (t - 1)) (b4.getD c []) (F c) := fun c hc => by
    have hc4 : c < nOutStage k 4 := lt_of_lt_of_le hc hn46
    simpa only [F, h16K, hdim_eq] using hb4.2 c hc4
  have hF : ∀ c < nChunks (Kchunk k / 16) (limStage k 6), ∀ u < 2 ^ (t - 1), ∀ j < 2 ^ 4 * (Kchunk k / 16), |F c u j| ≤ (2 ^ 28 : ℤ) := fun c _ u hu j _ =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hS4 u (hdim_eq ▸ hu) (limS k 4) _ le_rfl).le
  have hc := coarsenTruncVecZ_comp2 (r1 := 2) (Kout2 := Kchunk k / 16) (lim1 := limStage k 5) (lim2 := limStage k 6) (d := 2 ^ (t - 1))
    (by decide) hK28 hlim (h4K ▸ hn56) hlen (by norm_num) hSB hxs hF
  rw [h4K] at hc; exact hc

private theorem b4_co64_of_co16_pos {k σ t : ℕ} (hk : k ≤ 4) (ht : t ≤ k) (hdim_eq : coordDim t = 2 ^ (t - 1))
    (hS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28)
    {b4 : List (List ℕ)} (hb4 : BlockStagePos k σ t 4 b4) :
    coarsenTruncVecZ 2 44 (Kchunk k / 64) (limStage k 7)
      (coarsenTruncVecZ 4 44 (Kchunk k / 16) (limStage k 6) b4) =
    coarsenTruncVecZ 6 44 (Kchunk k / 64) (limStage k 7) b4 := by
  have hp : 2 ^ (4 + 1) * (Kchunk k / 64) < 2 ^ 28 ∧ 4 * limStage k 7 ≤ limStage k 6 ∧
      nChunks (Kchunk k / 64) (limStage k 7) ≤ nChunks (Kchunk k / 16) (limStage k 6) ∧
      nChunks (Kchunk k / 16) (limStage k 6) ≤ nOutStage k 4 ∧
      nChunks (Kchunk k / 64) (limStage k 7) ≤ nOutStage k 4 ∧
      4 * (Kchunk k / 64) = Kchunk k / 16 ∧ 2 ^ 6 * (Kchunk k / 64) = KStage k 4 ∧
      ((2 ^ 6 : ℕ) : ℤ) * (2 ^ 28 : ℤ) < (2 ^ 43 : ℤ) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp with ⟨hK28, hlim, hn67, hn46, hn47, h4K, h64K, hSB⟩
  have hlen : nChunks (4 * (Kchunk k / 64)) (limStage k 6) ≤ b4.length := by rw [h4K, hb4.1]; exact hn46
  let F : ℕ → ℕ → ℕ → ℤ := fun c u i => truncFnZ (limS k 4) (fwdBlock k σ t (resStageFn k 4) u) (c * (2 ^ 6 * (Kchunk k / 64)) + i)
  have hxs : ∀ c < nChunks (Kchunk k / 64) (limStage k 7), EncList 44 (2 ^ 6 * (Kchunk k / 64)) (2 ^ (t - 1)) (b4.getD c []) (F c) := fun c hc => by
    have hc4 : c < nOutStage k 4 := lt_of_lt_of_le hc hn47
    simpa only [F, h64K, hdim_eq] using hb4.2 c hc4
  have hF : ∀ c < nChunks (Kchunk k / 64) (limStage k 7), ∀ u < 2 ^ (t - 1), ∀ j < 2 ^ 6 * (Kchunk k / 64), |F c u j| ≤ (2 ^ 28 : ℤ) := fun c _ u hu j _ =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hS4 u (hdim_eq ▸ hu) (limS k 4) _ le_rfl).le
  have hc := coarsenTruncVecZ_comp2 (r1 := 4) (Kout2 := Kchunk k / 64) (lim1 := limStage k 6) (lim2 := limStage k 7) (d := 2 ^ (t - 1))
    (by decide) hK28 hlim (h4K ▸ hn67) hlen (by norm_num) hSB hxs hF
  rw [h4K] at hc; exact hc
end

private theorem hlt28_3 :
    ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS 3 p, stageFn 3 p m < 2 ^ 28 :=
  fun p hp m hm => (scalar_bounds_all 3 (by decide)).stage_lt p (by clear hm; revert p hp; decide) m hm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s0_t0_b1_raw : {xs : List ℕ // xs = mkB1_0 3 0 c1_3.1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s0_t0_b1 : List ℕ := k3_s0_t0_b1_raw.1

private theorem k3_s0_t0_b1_eq : k3_s0_t0_b1 = mkB1_0 3 0 c1_3.1 := by
  exact k3_s0_t0_b1_raw.2

private theorem k3_s0_t0_b1_emp : k3_s0_t0_b1.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have h := (mkB1_0_sound (k := 3) (σ := 0) (by decide) (atom_logBin_supp 3 (by decide)) hrow hfit hget).1
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s0_t0_b1_eq, h]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s0_t0_b2_raw : {xs : List ℕ // xs = cond k3_s0_t0_b1.isEmpty [] (runStage2_0_trim 3 k3_s0_t0_b1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s0_t0_b2 : List ℕ := k3_s0_t0_b2_raw.1

private theorem k3_s0_t0_b2_eq : k3_s0_t0_b2 = runStage2_0_trim 3 k3_s0_t0_b1 := by
  refine k3_s0_t0_b2_raw.2.trans ?_
  rw [k3_s0_t0_b1_emp]; rfl

private theorem k3_s0_t0_b2_emp : k3_s0_t0_b2.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hb1 : BlockStage0 3 0 1 k3_s0_t0_b1 := by
    rw [k3_s0_t0_b1_eq]
    exact mkB1_0_sound (by decide) (atom_logBin_supp 3 (by decide)) hrow hfit hget
  have hb2 := (stage2_0_trim_sound (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide)) hb1).1
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s0_t0_b2_eq, hb2]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s0_t0_s4_co4_raw : {xs : List ℕ // xs = cond k3_s0_t0_b2.isEmpty []
    (coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) (runStage4_0_trim 3 k3_s0_t0_b2))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s0_t0_s4_co4 : List ℕ := k3_s0_t0_s4_co4_raw.1

private theorem k3_s0_t0_s4_co4_eq : k3_s0_t0_s4_co4 = coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) (runStage4_0_trim 3 k3_s0_t0_b2) := by
  refine k3_s0_t0_s4_co4_raw.2.trans ?_
  rw [k3_s0_t0_b2_emp]; rfl

private theorem k3_s0_t0_s4_co4_emp : k3_s0_t0_s4_co4.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hsupp := atom_logBin_supp 3 (by decide)
  have hbd := scalar_bounds_all 3 (by decide)
  have hb1 : BlockStage0 3 0 1 k3_s0_t0_b1 := by
    rw [k3_s0_t0_b1_eq]; exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 3 0 2 k3_s0_t0_b2 := by
    rw [k3_s0_t0_b2_eq]; exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hb4 := (stage4_0_trim_sound (by decide) hsupp hbd hb2).1
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s0_t0_s4_co4_eq, coarsenTruncListZ_len, hb4]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s0_t0_s3_raw : {xs : List (List ℕ) // xs = cond k3_s0_t0_s4_co4.isEmpty [] (stage3Out0 3 k3_s0_t0_b1 k3_s0_t0_b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s0_t0_s3 : List (List ℕ) := k3_s0_t0_s3_raw.1

private theorem k3_s0_t0_s3_eq : k3_s0_t0_s3 = stage3Out0 3 k3_s0_t0_b1 k3_s0_t0_b2 := by
  refine k3_s0_t0_s3_raw.2.trans ?_
  rw [k3_s0_t0_s4_co4_emp]; rfl

private theorem k3_s0_t0_s3_emp : k3_s0_t0_s3.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s0_t0_s3_eq, stage3Out0_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s0_t0_s4_co16_raw : {xs : List ℕ // xs = cond k3_s0_t0_s3.isEmpty []
    (coarsenTruncListZ 2 44 (Kchunk 3 / 16) (limStage 3 6) k3_s0_t0_s4_co4)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s0_t0_s4_co16 : List ℕ := k3_s0_t0_s4_co16_raw.1

private theorem k3_s0_t0_s4_co16_eq : k3_s0_t0_s4_co16 = coarsenTruncListZ 2 44 (Kchunk 3 / 16) (limStage 3 6) k3_s0_t0_s4_co4 := by
  refine k3_s0_t0_s4_co16_raw.2.trans ?_
  rw [k3_s0_t0_s3_emp]; rfl

private theorem k3_s0_t0_s4_co16_emp : k3_s0_t0_s4_co16.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hsupp := atom_logBin_supp 3 (by decide)
  have hbd := scalar_bounds_all 3 (by decide)
  have hb1 : BlockStage0 3 0 1 k3_s0_t0_b1 := by
    rw [k3_s0_t0_b1_eq]; exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 3 0 2 k3_s0_t0_b2 := by
    rw [k3_s0_t0_b2_eq]; exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hb4 := (stage4_0_trim_sound (by decide) hsupp hbd hb2).1
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s0_t0_s4_co16_eq, coarsenTruncListZ_len, k3_s0_t0_s4_co4_eq, coarsenTruncListZ_len, hb4]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s0_t0_s4_m4_raw : {xs : List ℕ // xs = cond k3_s0_t0_s4_co16.isEmpty []
    (bindF (stageMom0 3 4 (runStage4_0_trim 3 k3_s0_t0_b2)) fun m4p => [m4p.1, m4p.2])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s0_t0_s4_m4 : List ℕ := k3_s0_t0_s4_m4_raw.1

private theorem k3_s0_t0_s4_m4_eq : k3_s0_t0_s4_m4 =
    bindF (stageMom0 3 4 (runStage4_0_trim 3 k3_s0_t0_b2)) fun m4p => [m4p.1, m4p.2] := by
  refine k3_s0_t0_s4_m4_raw.2.trans ?_
  rw [k3_s0_t0_s4_co16_emp]; rfl

private theorem k3_s0_t0_s4_m4_emp : k3_s0_t0_s4_m4.isEmpty = false := by
  rw [k3_s0_t0_s4_m4_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s0_t0_s4_co64_raw : {xs : List ℕ // xs = cond k3_s0_t0_s4_m4.isEmpty []
    (coarsenTruncListZ 2 44 (Kchunk 3 / 64) (limStage 3 7) k3_s0_t0_s4_co16)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s0_t0_s4_co64 : List ℕ := k3_s0_t0_s4_co64_raw.1

private theorem k3_s0_t0_s4_co64_eq : k3_s0_t0_s4_co64 = coarsenTruncListZ 2 44 (Kchunk 3 / 64) (limStage 3 7) k3_s0_t0_s4_co16 := by
  refine k3_s0_t0_s4_co64_raw.2.trans ?_
  rw [k3_s0_t0_s4_m4_emp]; rfl

private theorem k3_s0_t0_s4_co64_emp : k3_s0_t0_s4_co64.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hsupp := atom_logBin_supp 3 (by decide)
  have hbd := scalar_bounds_all 3 (by decide)
  have hb1 : BlockStage0 3 0 1 k3_s0_t0_b1 := by
    rw [k3_s0_t0_b1_eq]; exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 3 0 2 k3_s0_t0_b2 := by
    rw [k3_s0_t0_b2_eq]; exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hb4 := (stage4_0_trim_sound (by decide) hsupp hbd hb2).1
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s0_t0_s4_co64_eq, coarsenTruncListZ_len, k3_s0_t0_s4_co16_eq, coarsenTruncListZ_len, k3_s0_t0_s4_co4_eq, coarsenTruncListZ_len, hb4]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s0_t0_s4_co256_raw : {xs : List ℕ // xs = cond k3_s0_t0_s4_co64.isEmpty []
    [coarsenTruncChunkZ 2 44 (Kchunk 3 / 256) (limStage 3 8) 0 (k3_s0_t0_s4_co64.getD 0 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s0_t0_s4_co256 : List ℕ := k3_s0_t0_s4_co256_raw.1

private theorem k3_s0_t0_s4_co256_eq : k3_s0_t0_s4_co256 =
    [coarsenTruncChunkZ 2 44 (Kchunk 3 / 256) (limStage 3 8) 0 (k3_s0_t0_s4_co64.getD 0 0)] := by
  refine k3_s0_t0_s4_co256_raw.2.trans ?_
  rw [k3_s0_t0_s4_co64_emp]; rfl

private theorem k3_s0_t0_s4_co256_emp : k3_s0_t0_s4_co256.isEmpty = false := by
  rw [k3_s0_t0_s4_co256_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s0_t0_m5_raw : {xs : List ℕ // xs = cond k3_s0_t0_s4_co256.isEmpty []
    (let b1_4 := coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) k3_s0_t0_b1
     bindF (stageMom0 3 5 (runStage5_0_of_co 3 b1_4 k3_s0_t0_s4_co4)) fun m5p => [m5p.1, m5p.2])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s0_t0_m5 : List ℕ := k3_s0_t0_m5_raw.1

private theorem k3_s0_t0_m5_eq : k3_s0_t0_m5 =
    bindF (stageMom0 3 5 (runStage5_0_of_co 3 (coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) k3_s0_t0_b1) k3_s0_t0_s4_co4))
      fun m5p => [m5p.1, m5p.2] := by
  refine k3_s0_t0_m5_raw.2.trans ?_
  rw [k3_s0_t0_s4_co256_emp]; rfl

private theorem k3_s0_t0_m5_emp : k3_s0_t0_m5.isEmpty = false := by
  rw [k3_s0_t0_m5_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p00_val_raw :
    {xs : List (ℕ × ℕ) //
      xs = cond k3_s0_t0_m5.isEmpty []
        (let m3 := k3_s0_t0_s3.getD 0 []
         let b2_16 := coarsenTruncListZ 4 44 (Kchunk 3 / 16) (limStage 3 6) k3_s0_t0_b2
         let b6 := runStage6_0_of_co 3 b2_16 k3_s0_t0_s4_co16
         let b7 := runStage7_0_of_co 3 (k3_s0_t0_s3.getD 1 []) k3_s0_t0_s4_co64
         [combineStageMoms0 bp3.1 (stageMom0 3 1 k3_s0_t0_b1) (stageMom0 3 2 k3_s0_t0_b2)
           (m3.getD 0 0, m3.getD 1 0) (k3_s0_t0_s4_m4.getD 0 0, k3_s0_t0_s4_m4.getD 1 0)
           (k3_s0_t0_m5.getD 0 0, k3_s0_t0_m5.getD 1 0) (stageMom0 3 6 b6) (stageMom0 3 7 b7)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p00_val : List (ℕ × ℕ) := p00_val_raw.1

theorem p00_val_emp : p00_val.isEmpty = false := by
  rw [show p00_val = p00_val_raw.1 from rfl, p00_val_raw.2, k3_s0_t0_m5_emp, cond_false_eq]; rfl

theorem p00_sound : PairSoundAt 3 0 0 p00_val := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hsupp := atom_logBin_supp 3 (by decide)
  have hbd := scalar_bounds_all 3 (by decide)
  have hb1 : BlockStage0 3 0 1 k3_s0_t0_b1 := by
    rw [k3_s0_t0_b1_eq]; exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 3 0 2 k3_s0_t0_b2 := by
    rw [k3_s0_t0_b2_eq]; exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hs3 := stage3Out0_sound (by decide) hsupp hbd hb1 hb2
  rw [← k3_s0_t0_s3_eq] at hs3
  have hb4 := stage4_0_trim_sound (by decide) hsupp hbd hb2
  have hb4_16_eq : k3_s0_t0_s4_co16 = coarsenTruncListZ 4 44 (Kchunk 3 / 16) (limStage 3 6) (runStage4_0_trim 3 k3_s0_t0_b2) := by
    rw [k3_s0_t0_s4_co16_eq, k3_s0_t0_s4_co4_eq]
    exact b4_co16_of_co4_0 (by decide) (hlt28_3 4 (by decide)) hb4
  have hb4_64_eq : k3_s0_t0_s4_co64 = coarsenTruncListZ 6 44 (Kchunk 3 / 64) (limStage 3 7) (runStage4_0_trim 3 k3_s0_t0_b2) := by
    rw [k3_s0_t0_s4_co64_eq, hb4_16_eq]
    exact b4_co64_of_co16_0 (by decide) (hlt28_3 4 (by decide)) hb4
  have hb5 := stage5_1D_of_co_sound (by decide) hsupp hbd hb1 hb4 rfl k3_s0_t0_s4_co4_eq
  have hb6 := stage6_1D_of_co_sound (by decide) hsupp hbd hb2 hb4 rfl hb4_16_eq
  have hb7 := stage7_1D_of_co_sound (by decide) hsupp hbd hs3.2.1 hb4 hs3.2.2 hb4_64_eq
  have hm1 := stageMom0_sound (by decide) (by decide) hb1 (hlt28_3 1 (by decide))
  have hm2 := stageMom0_sound (by decide) (by decide) hb2 (hlt28_3 2 (by decide))
  have hm4 := stageMom0_sound (by decide) (by decide) hb4 (hlt28_3 4 (by decide))
  have hm4' : (k3_s0_t0_s4_m4.getD 0 0, k3_s0_t0_s4_m4.getD 1 0) = stageMom0 3 4 (runStage4_0_trim 3 k3_s0_t0_b2) := by
    rw [k3_s0_t0_s4_m4_eq]; unfold bindF
    generalize stageMom0 3 4 (runStage4_0_trim 3 k3_s0_t0_b2) = p; cases p; rfl
  rw [← hm4'] at hm4
  have hm5 := stageMom0_sound (by decide) (by decide) hb5 (hlt28_3 5 (by decide))
  have hm5' : (k3_s0_t0_m5.getD 0 0, k3_s0_t0_m5.getD 1 0) =
      stageMom0 3 5 (runStage5_0_of_co 3 (coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) k3_s0_t0_b1) k3_s0_t0_s4_co4) := by
    rw [k3_s0_t0_m5_eq]; unfold bindF
    generalize stageMom0 3 5 (runStage5_0_of_co 3 (coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) k3_s0_t0_b1) k3_s0_t0_s4_co4) = p; cases p; rfl
  rw [← hm5'] at hm5
  have hm6 := stageMom0_sound (by decide) (by decide) hb6 (hlt28_3 6 (by decide))
  have hm7 := stageMom0_sound (by decide) (by decide) hb7 (hlt28_3 7 (by decide))
  have hp := combineStageMoms0_sound (by decide) hsupp hm1 hm2 hs3.1 hm4 hm5 hm6 hm7 hlt28_3
  rw [show p00_val = p00_val_raw.1 from rfl, p00_val_raw.2, k3_s0_t0_m5_emp, cond_false_eq, bp3.2]
  exact hp

def s8_0_3 : ℕ :=
  s8FromB4_of_co 3 (k3_s0_t0_s4_co256.getD 0 0)

theorem s8_0_3_eq :
    s8_0_3 = Ap2PowMomentLaw.packed 96 (nOutStage 3 8 * KStage 3 8) (fun i => truncFn (limStage 3 8) (stageFn 3 8) i) := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hsupp := atom_logBin_supp 3 (by decide)
  have hbd := scalar_bounds_all 3 (by decide)
  have hb1 : BlockStage0 3 0 1 k3_s0_t0_b1 := by
    rw [k3_s0_t0_b1_eq]
    exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 3 0 2 k3_s0_t0_b2 := by
    rw [k3_s0_t0_b2_eq]
    exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hb4 := stage4_0_trim_sound (by decide) hsupp hbd hb2
  have hco16 : k3_s0_t0_s4_co16 = coarsenTruncListZ 4 44 (Kchunk 3 / 16) (limStage 3 6) (runStage4_0_trim 3 k3_s0_t0_b2) := by
    rw [k3_s0_t0_s4_co16_eq, k3_s0_t0_s4_co4_eq]
    exact b4_co16_of_co4_0 (by decide) (hlt28_3 4 (by decide)) hb4
  have hco64 : k3_s0_t0_s4_co64 = coarsenTruncListZ 6 44 (Kchunk 3 / 64) (limStage 3 7) (runStage4_0_trim 3 k3_s0_t0_b2) := by
    rw [k3_s0_t0_s4_co64_eq, hco16]
    exact b4_co64_of_co16_0 (by decide) (hlt28_3 4 (by decide)) hb4
  have hco64_0 : k3_s0_t0_s4_co64.getD 0 0 =
      coarsenTruncChunkZ 6 44 (Kchunk 3 / 64) (limStage 3 7) 0 ((runStage4_0_trim 3 k3_s0_t0_b2).getD 0 0) := by
    rw [hco64]
    exact coarsenTruncListZ_getD_eq (r := 6) (W := 44) (Kout := Kchunk 3 / 64) (lim := limStage 3 7) (c := 0)
      (xs := runStage4_0_trim 3 k3_s0_t0_b2) (by rw [hb4.1]; decide)
  have hco : k3_s0_t0_s4_co256.getD 0 0 =
      coarsenTruncChunkZ 8 44 (Kchunk 3 / 256) (limStage 3 8) 0 ((runStage4_0_trim 3 k3_s0_t0_b2).getD 0 0) := by
    rw [k3_s0_t0_s4_co256_eq, show ([coarsenTruncChunkZ 2 44 (Kchunk 3 / 256) (limStage 3 8) 0 (k3_s0_t0_s4_co64.getD 0 0)] : List ℕ).getD 0 0 = coarsenTruncChunkZ 2 44 (Kchunk 3 / 256) (limStage 3 8) 0 (k3_s0_t0_s4_co64.getD 0 0) from rfl, hco64_0]
    exact b4_co256_of_co64_0 (by decide) (hlt28_3 4 (by decide)) hb4
  exact s8FromB4_of_co_sound (by decide) hsupp hbd hb4 hco


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s1_t0_b1_raw : {xs : List ℕ // xs = cond p00_val.isEmpty [] (mkB1_0 3 1 c1_3.1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s1_t0_b1 : List ℕ := k3_s1_t0_b1_raw.1

private theorem k3_s1_t0_b1_eq : k3_s1_t0_b1 = mkB1_0 3 1 c1_3.1 := by
  refine k3_s1_t0_b1_raw.2.trans ?_
  rw [p00_val_emp]; rfl

private theorem k3_s1_t0_b1_emp : k3_s1_t0_b1.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have h := (mkB1_0_sound (k := 3) (σ := 1) (by decide) (atom_logBin_supp 3 (by decide)) hrow hfit hget).1
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s1_t0_b1_eq, h]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s1_t0_b2_raw : {xs : List ℕ // xs = cond k3_s1_t0_b1.isEmpty [] (runStage2_0_trim 3 k3_s1_t0_b1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s1_t0_b2 : List ℕ := k3_s1_t0_b2_raw.1

private theorem k3_s1_t0_b2_eq : k3_s1_t0_b2 = runStage2_0_trim 3 k3_s1_t0_b1 := by
  refine k3_s1_t0_b2_raw.2.trans ?_
  rw [k3_s1_t0_b1_emp]; rfl

private theorem k3_s1_t0_b2_emp : k3_s1_t0_b2.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hb1 : BlockStage0 3 1 1 k3_s1_t0_b1 := by
    rw [k3_s1_t0_b1_eq]
    exact mkB1_0_sound (by decide) (atom_logBin_supp 3 (by decide)) hrow hfit hget
  have hb2 := (stage2_0_trim_sound (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide)) hb1).1
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s1_t0_b2_eq, hb2]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s1_t0_s4_co4_raw : {xs : List ℕ // xs = cond k3_s1_t0_b2.isEmpty []
    (coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) (runStage4_0_trim 3 k3_s1_t0_b2))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s1_t0_s4_co4 : List ℕ := k3_s1_t0_s4_co4_raw.1

private theorem k3_s1_t0_s4_co4_eq : k3_s1_t0_s4_co4 = coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) (runStage4_0_trim 3 k3_s1_t0_b2) := by
  refine k3_s1_t0_s4_co4_raw.2.trans ?_
  rw [k3_s1_t0_b2_emp]; rfl

private theorem k3_s1_t0_s4_co4_emp : k3_s1_t0_s4_co4.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hsupp := atom_logBin_supp 3 (by decide)
  have hbd := scalar_bounds_all 3 (by decide)
  have hb1 : BlockStage0 3 1 1 k3_s1_t0_b1 := by
    rw [k3_s1_t0_b1_eq]; exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 3 1 2 k3_s1_t0_b2 := by
    rw [k3_s1_t0_b2_eq]; exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hb4 := (stage4_0_trim_sound (by decide) hsupp hbd hb2).1
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s1_t0_s4_co4_eq, coarsenTruncListZ_len, hb4]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s1_t0_s3_raw : {xs : List (List ℕ) // xs = cond k3_s1_t0_s4_co4.isEmpty [] (stage3Out0 3 k3_s1_t0_b1 k3_s1_t0_b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s1_t0_s3 : List (List ℕ) := k3_s1_t0_s3_raw.1

private theorem k3_s1_t0_s3_eq : k3_s1_t0_s3 = stage3Out0 3 k3_s1_t0_b1 k3_s1_t0_b2 := by
  refine k3_s1_t0_s3_raw.2.trans ?_
  rw [k3_s1_t0_s4_co4_emp]; rfl

private theorem k3_s1_t0_s3_emp : k3_s1_t0_s3.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s1_t0_s3_eq, stage3Out0_len]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s1_t0_s4_co16_raw : {xs : List ℕ // xs = cond k3_s1_t0_s3.isEmpty []
    (coarsenTruncListZ 2 44 (Kchunk 3 / 16) (limStage 3 6) k3_s1_t0_s4_co4)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s1_t0_s4_co16 : List ℕ := k3_s1_t0_s4_co16_raw.1

private theorem k3_s1_t0_s4_co16_eq : k3_s1_t0_s4_co16 = coarsenTruncListZ 2 44 (Kchunk 3 / 16) (limStage 3 6) k3_s1_t0_s4_co4 := by
  refine k3_s1_t0_s4_co16_raw.2.trans ?_
  rw [k3_s1_t0_s3_emp]; rfl

private theorem k3_s1_t0_s4_co16_emp : k3_s1_t0_s4_co16.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hsupp := atom_logBin_supp 3 (by decide)
  have hbd := scalar_bounds_all 3 (by decide)
  have hb1 : BlockStage0 3 1 1 k3_s1_t0_b1 := by
    rw [k3_s1_t0_b1_eq]; exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 3 1 2 k3_s1_t0_b2 := by
    rw [k3_s1_t0_b2_eq]; exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hb4 := (stage4_0_trim_sound (by decide) hsupp hbd hb2).1
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s1_t0_s4_co16_eq, coarsenTruncListZ_len, k3_s1_t0_s4_co4_eq, coarsenTruncListZ_len, hb4]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s1_t0_s4_m4_raw : {xs : List ℕ // xs = cond k3_s1_t0_s4_co16.isEmpty []
    (bindF (stageMom0 3 4 (runStage4_0_trim 3 k3_s1_t0_b2)) fun m4p => [m4p.1, m4p.2])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s1_t0_s4_m4 : List ℕ := k3_s1_t0_s4_m4_raw.1

private theorem k3_s1_t0_s4_m4_eq : k3_s1_t0_s4_m4 =
    bindF (stageMom0 3 4 (runStage4_0_trim 3 k3_s1_t0_b2)) fun m4p => [m4p.1, m4p.2] := by
  refine k3_s1_t0_s4_m4_raw.2.trans ?_
  rw [k3_s1_t0_s4_co16_emp]; rfl

private theorem k3_s1_t0_s4_m4_emp : k3_s1_t0_s4_m4.isEmpty = false := by
  rw [k3_s1_t0_s4_m4_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s1_t0_s4_co64_raw : {xs : List ℕ // xs = cond k3_s1_t0_s4_m4.isEmpty []
    (coarsenTruncListZ 2 44 (Kchunk 3 / 64) (limStage 3 7) k3_s1_t0_s4_co16)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s1_t0_s4_co64 : List ℕ := k3_s1_t0_s4_co64_raw.1

private theorem k3_s1_t0_s4_co64_eq : k3_s1_t0_s4_co64 = coarsenTruncListZ 2 44 (Kchunk 3 / 64) (limStage 3 7) k3_s1_t0_s4_co16 := by
  refine k3_s1_t0_s4_co64_raw.2.trans ?_
  rw [k3_s1_t0_s4_m4_emp]; rfl

private theorem k3_s1_t0_s4_co64_emp : k3_s1_t0_s4_co64.isEmpty = false := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hsupp := atom_logBin_supp 3 (by decide)
  have hbd := scalar_bounds_all 3 (by decide)
  have hb1 : BlockStage0 3 1 1 k3_s1_t0_b1 := by
    rw [k3_s1_t0_b1_eq]; exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 3 1 2 k3_s1_t0_b2 := by
    rw [k3_s1_t0_b2_eq]; exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hb4 := (stage4_0_trim_sound (by decide) hsupp hbd hb2).1
  refine isEmpty_false_of_len_pos ?_
  rw [k3_s1_t0_s4_co64_eq, coarsenTruncListZ_len, k3_s1_t0_s4_co16_eq, coarsenTruncListZ_len, k3_s1_t0_s4_co4_eq, coarsenTruncListZ_len, hb4]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def k3_s1_t0_m5_raw : {xs : List ℕ // xs = cond k3_s1_t0_s4_co64.isEmpty []
    (let b1_4 := coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) k3_s1_t0_b1
     bindF (stageMom0 3 5 (runStage5_0_of_co 3 b1_4 k3_s1_t0_s4_co4)) fun m5p => [m5p.1, m5p.2])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def k3_s1_t0_m5 : List ℕ := k3_s1_t0_m5_raw.1

private theorem k3_s1_t0_m5_eq : k3_s1_t0_m5 =
    bindF (stageMom0 3 5 (runStage5_0_of_co 3 (coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) k3_s1_t0_b1) k3_s1_t0_s4_co4))
      fun m5p => [m5p.1, m5p.2] := by
  refine k3_s1_t0_m5_raw.2.trans ?_
  rw [k3_s1_t0_s4_co64_emp]; rfl

private theorem k3_s1_t0_m5_emp : k3_s1_t0_m5.isEmpty = false := by
  rw [k3_s1_t0_m5_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def p10_val_raw :
    {xs : List (ℕ × ℕ) //
      xs = cond k3_s1_t0_m5.isEmpty []
        (let m3 := k3_s1_t0_s3.getD 0 []
         let b2_16 := coarsenTruncListZ 4 44 (Kchunk 3 / 16) (limStage 3 6) k3_s1_t0_b2
         let b6 := runStage6_0_of_co 3 b2_16 k3_s1_t0_s4_co16
         let b7 := runStage7_0_of_co 3 (k3_s1_t0_s3.getD 1 []) k3_s1_t0_s4_co64
         [combineStageMoms0 bp3.1 (stageMom0 3 1 k3_s1_t0_b1) (stageMom0 3 2 k3_s1_t0_b2)
           (m3.getD 0 0, m3.getD 1 0) (k3_s1_t0_s4_m4.getD 0 0, k3_s1_t0_s4_m4.getD 1 0)
           (k3_s1_t0_m5.getD 0 0, k3_s1_t0_m5.getD 1 0) (stageMom0 3 6 b6) (stageMom0 3 7 b7)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def p10_val : List (ℕ × ℕ) := p10_val_raw.1

theorem p10_val_emp : p10_val.isEmpty = false := by
  rw [show p10_val = p10_val_raw.1 from rfl, p10_val_raw.2, k3_s1_t0_m5_emp, cond_false_eq]; rfl

theorem p10_sound : PairSoundAt 3 1 0 p10_val := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  have hsupp := atom_logBin_supp 3 (by decide)
  have hbd := scalar_bounds_all 3 (by decide)
  have hb1 : BlockStage0 3 1 1 k3_s1_t0_b1 := by
    rw [k3_s1_t0_b1_eq]; exact mkB1_0_sound (by decide) hsupp hrow hfit hget
  have hb2 : BlockStage0 3 1 2 k3_s1_t0_b2 := by
    rw [k3_s1_t0_b2_eq]; exact stage2_0_trim_sound (by decide) hsupp hbd hb1
  have hs3 := stage3Out0_sound (by decide) hsupp hbd hb1 hb2
  rw [← k3_s1_t0_s3_eq] at hs3
  have hb4 := stage4_0_trim_sound (by decide) hsupp hbd hb2
  have hb4_16_eq : k3_s1_t0_s4_co16 = coarsenTruncListZ 4 44 (Kchunk 3 / 16) (limStage 3 6) (runStage4_0_trim 3 k3_s1_t0_b2) := by
    rw [k3_s1_t0_s4_co16_eq, k3_s1_t0_s4_co4_eq]
    exact b4_co16_of_co4_0 (by decide) (hlt28_3 4 (by decide)) hb4
  have hb4_64_eq : k3_s1_t0_s4_co64 = coarsenTruncListZ 6 44 (Kchunk 3 / 64) (limStage 3 7) (runStage4_0_trim 3 k3_s1_t0_b2) := by
    rw [k3_s1_t0_s4_co64_eq, hb4_16_eq]
    exact b4_co64_of_co16_0 (by decide) (hlt28_3 4 (by decide)) hb4
  have hb5 := stage5_1D_of_co_sound (by decide) hsupp hbd hb1 hb4 rfl k3_s1_t0_s4_co4_eq
  have hb6 := stage6_1D_of_co_sound (by decide) hsupp hbd hb2 hb4 rfl hb4_16_eq
  have hb7 := stage7_1D_of_co_sound (by decide) hsupp hbd hs3.2.1 hb4 hs3.2.2 hb4_64_eq
  have hm1 := stageMom0_sound (by decide) (by decide) hb1 (hlt28_3 1 (by decide))
  have hm2 := stageMom0_sound (by decide) (by decide) hb2 (hlt28_3 2 (by decide))
  have hm4 := stageMom0_sound (by decide) (by decide) hb4 (hlt28_3 4 (by decide))
  have hm4' : (k3_s1_t0_s4_m4.getD 0 0, k3_s1_t0_s4_m4.getD 1 0) = stageMom0 3 4 (runStage4_0_trim 3 k3_s1_t0_b2) := by
    rw [k3_s1_t0_s4_m4_eq]; unfold bindF
    generalize stageMom0 3 4 (runStage4_0_trim 3 k3_s1_t0_b2) = p; cases p; rfl
  rw [← hm4'] at hm4
  have hm5 := stageMom0_sound (by decide) (by decide) hb5 (hlt28_3 5 (by decide))
  have hm5' : (k3_s1_t0_m5.getD 0 0, k3_s1_t0_m5.getD 1 0) =
      stageMom0 3 5 (runStage5_0_of_co 3 (coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) k3_s1_t0_b1) k3_s1_t0_s4_co4) := by
    rw [k3_s1_t0_m5_eq]; unfold bindF
    generalize stageMom0 3 5 (runStage5_0_of_co 3 (coarsenTruncListZ 2 44 (Kchunk 3 / 4) (limStage 3 5) k3_s1_t0_b1) k3_s1_t0_s4_co4) = p; cases p; rfl
  rw [← hm5'] at hm5
  have hm6 := stageMom0_sound (by decide) (by decide) hb6 (hlt28_3 6 (by decide))
  have hm7 := stageMom0_sound (by decide) (by decide) hb7 (hlt28_3 7 (by decide))
  have hp := combineStageMoms0_sound (by decide) hsupp hm1 hm2 hs3.1 hm4 hm5 hm6 hm7 hlt28_3
  rw [show p10_val = p10_val_raw.1 from rfl, p10_val_raw.2, k3_s1_t0_m5_emp, cond_false_eq, bp3.2]
  exact hp


end Ap2PowK3T0
end
