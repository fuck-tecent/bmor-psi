import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB04

section
namespace Ap2PowCoordEngine
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse

theorem stage3Vec_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 b2 : List (List ℕ)}
    (hb1 : BlockStagePos k σ t 1 b1) (hb2 : BlockStagePos k σ t 2 b2) :
    BlockStagePos k σ t 3 (runStage3_pos k t b1 b2) := by
  unfold runStage3_pos bindB
  dsimp only
  have c3d := coord_params_ok k hk 3 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK3_eq : KStage k 3 = Kchunk k := by simp [KStage, stageStride]
  rw [hK3_eq] at c3d
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4, nOutStage k 3 ≤ nOutStage k 2 ∧ limStage k 3 ≤ limStage k 2 := by decide
  obtain ⟨hn32, hl32⟩ := hn_le k hk
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb1_enc : ∀ c < c1NumChunks k, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b1.getD c [])
      (fun u r => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * Kchunk k + r)) := fun c hc => by
    have h := hb1.2 c (by simpa only [nOutStage, ↓reduceIte] using hc); rwa [hK1_eq, hdim] at h
  have hb1_0 : ∀ x, c1NumChunks k * Kchunk k ≤ x → ∀ u < 2 ^ (t - 1),
      truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) x = 0 :=
    fun x hx u _ => by simp [truncFnZ, limS, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hb1_SA : ∀ x < c1NumChunks k * Kchunk k,
      ∑ u ∈ range (2 ^ (t - 1)), |truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) x| ≤
        (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x : ℤ) := fun x _ => by
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht (limS k 1) x
    simpa only [hdim, limS, ↓reduceIte] using this
  have hSA1_0 : ∀ x, c1NumChunks k * Kchunk k ≤ x → truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by omega : ¬ (x < c1NumChunks k * Kchunk k))]
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hb2_enc : ∀ c < nOutStage k 2, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b2.getD c [])
      (fun u i => truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u) (c * Kchunk k + i)) := fun c hc => by
    have h := hb2.2 c hc; simpa only [hK2_eq, hdim, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb2_3_pt := preTruncZ_vec_sound (d := t - 1) c3d.2.2.2.1 (by omega)
    (hle_n := by rw [← c3d.2.2.2.2.2 (by decide), hb2_len]; exact hn32)
    (hb2_len ▸ hb2_enc)
  rw [← c3d.2.2.2.2.2 (by decide)] at hb2_3_pt
  have hb2_3_0 : ∀ x, nOutStage k 3 * Kchunk k ≤ x → ∀ u < 2 ^ (t - 1),
      truncFnZ (limStage k 3) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u)) x = 0 :=
    fun x hx u _ => hb2_3_pt.2.2 u x hx
  have hb2_3_SA : ∀ x < nOutStage k 3 * Kchunk k,
      ∑ u ∈ range (2 ^ (t - 1)),
        |truncFnZ (limStage k 3) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u)) x| ≤
        (truncFn (limStage k 3) (stageFn k 2) x : ℤ) := fun x _ => by
    have htr : ∀ u, truncFnZ (limStage k 3) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u)) x =
        truncFnZ (limStage k 3) (fwdBlock k σ t (resStageFn k 2) u) x := fun u => by
      unfold truncFnZ
      by_cases h1 : x < limStage k 3
      · simp [h1, h1.trans_le hl32]
      · simp [h1]
    simp_rw [htr]
    have := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht (limStage k 3) x
    simpa only [hdim] using this
  have hSA2_3_0 : ∀ x, nOutStage k 3 * Kchunk k ≤ x → truncFn (limStage k 3) (stageFn k 2) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c3d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 3))]
  have hconv3 : ∀ u < 2 ^ (t - 1), ∀ m < limStage k 3, fwdBlock k σ t (resStageFn k 3) u m =
      fullNegConv (t - 1)
        (fun u1 => truncFnZ (limStage k 3) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u1)))
        (fun u2 => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u2)) u m := by
    intro u hu m hm
    have h := runBlock_conv_pair (σ := σ) (t := t) (p := 3) (r1 := 2) (r2 := 1) hk ht hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (resStage_trunc_ge hl32) (fun w x _ => resStage1_trunc_eq hk hSupp w x) u (hdim ▸ hu) m hm
    simp only [if_neg ht0] at h
    rw [h]; unfold fullNegConv negMulZ
    refine Finset.sum_congr rfl fun x hx => congrArg₂ (· - ·) ?_ ?_ <;>
    · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
      split_ifs
      · exact congrArg₂ (· * ·) rfl (by simp [truncFnZ, show m - x < limStage k 3 by omega])
      · rfl
  have hb3_step := stage_mulVec_gen (σ := σ) (t := t) (p := 3) (d := t - 1)
    c3d.2.2.2.1 c3d.2.2.1 (c3d.2.2.2.2.2 (by decide))
    (hb2_3_pt.1 ▸ hb2_3_pt.2.1) (hb1_len ▸ hb1_enc) (hb2_3_pt.1 ▸ hb2_3_SA) (fun x hx => hb1_SA x (hb1_len ▸ hx))
    (hb2_3_pt.1 ▸ hb2_3_0) (hb1_len ▸ hb1_0) (hb2_3_pt.1 ▸ hSA2_3_0) (fun x hx => hSA1_0 x (hb1_len ▸ hx))
    (fun _ _ => truncBlk_lt43 hlimS2 (limStage k 3) _ (by simpa [limS] using hl32))
    (fun _ _ => truncBlk_lt43 hlimS1 (c1NumChunks k * Kchunk k) _ (by simp [limS]))
    hconv3 (fun m hm => by
      have h := hb.raw_guard_lt 3 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK3_eq] using hm) (hraw_le 3 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨hb3_step.1, fun c hc => by rw [hK3_eq, hdim]; exact hb3_step.2.1 c hc⟩

theorem stage4Vec_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b2 : List (List ℕ)} (hb2 : BlockStagePos k σ t 2 b2) :
    BlockStagePos k σ t 4 (runStage4_pos k t b2) := by
  unfold runStage4_pos bindB
  dsimp only
  have c4d := coord_params_ok k hk 4 (by decide)
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  rw [hK4_eq] at c4d
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4, nOutStage k 4 ≤ nOutStage k 2 ∧ limStage k 4 ≤ limStage k 2 := by decide
  obtain ⟨hn42, hl42⟩ := hn_le k hk
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hb2_enc : ∀ c < nOutStage k 2, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b2.getD c [])
      (fun u i => truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u) (c * Kchunk k + i)) := fun c hc => by
    have h := hb2.2 c hc; simpa only [hK2_eq, hdim, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb2_4_pt := preTruncZ_vec_sound (d := t - 1) c4d.2.2.2.1 (by omega)
    (hle_n := by rw [← c4d.2.2.2.2.2 (by decide), hb2_len]; exact hn42)
    (hb2_len ▸ hb2_enc)
  rw [← c4d.2.2.2.2.2 (by decide)] at hb2_4_pt
  have hb2_4_0 : ∀ x, nOutStage k 4 * Kchunk k ≤ x → ∀ u < 2 ^ (t - 1),
      truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u)) x = 0 :=
    fun x hx u _ => hb2_4_pt.2.2 u x hx
  have hb2_4_SA : ∀ x < nOutStage k 4 * Kchunk k,
      ∑ u ∈ range (2 ^ (t - 1)),
        |truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u)) x| ≤
        (truncFn (limStage k 4) (stageFn k 2) x : ℤ) := fun x _ => by
    have htr : ∀ u, truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u)) x =
        truncFnZ (limStage k 4) (fwdBlock k σ t (resStageFn k 2) u) x := fun u => by
      unfold truncFnZ
      by_cases h1 : x < limStage k 4
      · simp [h1, h1.trans_le hl42]
      · simp [h1]
    simp_rw [htr]
    have := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht (limStage k 4) x
    simpa only [hdim] using this
  have hSA2_4_0 : ∀ x, nOutStage k 4 * Kchunk k ≤ x → truncFn (limStage k 4) (stageFn k 2) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c4d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 4))]
  have hconv4 : ∀ u < 2 ^ (t - 1), ∀ m < limStage k 4, fwdBlock k σ t (resStageFn k 4) u m =
      fullNegConv (t - 1)
        (fun u1 => truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u1)))
        (fun u2 => truncFnZ (limStage k 4) (truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u2))) u m := by
    intro u hu m hm
    have h := runBlock_conv_pair (σ := σ) (t := t) (p := 4) (r1 := 2) (r2 := 2) hk ht hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (resStage_trunc_ge hl42) (resStage_trunc_ge hl42) u (hdim ▸ hu) m hm
    simp only [if_neg ht0] at h
    exact h
  have hb4_step := stage_sqVec_gen (σ := σ) (t := t) (p := 4) (d := t - 1)
    c4d.2.2.2.1 c4d.2.2.1 (c4d.2.2.2.2.2 (by decide))
    (hb2_4_pt.1 ▸ hb2_4_pt.2.1) (hb2_4_pt.1 ▸ hb2_4_SA) (hb2_4_pt.1 ▸ hb2_4_0) (hb2_4_pt.1 ▸ hSA2_4_0)
    (fun _ _ => truncBlk_lt43 hlimS2 (limStage k 4) _ (by simpa [limS] using hl42))
    hconv4 (fun m hm => by
      have h := hb.raw_guard_lt 4 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK4_eq] using hm) (hraw_le 4 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨hb4_step.1, fun c hc => by rw [hK4_eq, hdim]; exact hb4_step.2.1 c hc⟩

theorem stage567Vec_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 b2 b3 b4 : List (List ℕ)}
    (hb1 : BlockStagePos k σ t 1 b1) (hb2 : BlockStagePos k σ t 2 b2)
    (hb3 : BlockStagePos k σ t 3 b3) (hb4 : BlockStagePos k σ t 4 b4) :
    BlockStagePos k σ t 5 (runStages567_pos k t b1 b2 b3 b4).1 ∧
    BlockStagePos k σ t 6 (runStages567_pos k t b1 b2 b3 b4).2.1 ∧
    BlockStagePos k σ t 7 (runStages567_pos k t b1 b2 b3 b4).2.2 := by
  unfold runStages567_pos bindB
  dsimp only
  have c1d := coord_params_ok k hk 1 (by decide)
  have c5d := coord_params_ok k hk 5 (by decide)
  have c6d := coord_params_ok k hk 6 (by decide)
  have c7d := coord_params_ok k hk 7 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK3_eq : KStage k 3 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  have hK5_eq : KStage k 5 = Kchunk k / 4 := by simp [KStage, stageStride]
  have hK6_eq : KStage k 6 = Kchunk k / 16 := by simp [KStage, stageStride]
  have hK7_eq : KStage k 7 = Kchunk k / 64 := by simp [KStage, stageStride]
  rw [hK1_eq] at c1d; rw [hK5_eq] at c5d; rw [hK6_eq] at c6d; rw [hK7_eq] at c7d
  have hdvd64 : 64 ∣ Kchunk k := coord_K_dvd64 k hk
  have hdvd256 : 256 ∣ jBase k := coord_jB_dvd256 k hk
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hlimS3 : ∀ m < limS k 3, stageFn k 3 m < 2 ^ 28 := fun m hm => hb.stage_lt 3 (by decide) m hm
  have hlimS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4,
      nOutStage k 5 ≤ nOutStage k 4 ∧
      nOutStage k 5 ≤ c1NumChunks k ∧
      nOutStage k 6 ≤ nOutStage k 5 ∧
      nOutStage k 6 ≤ nOutStage k 2 ∧
      nOutStage k 7 ≤ nOutStage k 6 ∧
      nOutStage k 7 ≤ nOutStage k 3 ∧
      limStage k 5 * 4 ≤ limStage k 4 ∧
      limStage k 5 * 4 ≤ c1NumChunks k * Kchunk k ∧
      4 * limStage k 6 ≤ limStage k 5 ∧
      limStage k 6 * 16 ≤ limStage k 4 ∧
      limStage k 6 * 16 ≤ limStage k 2 ∧
      4 * limStage k 7 ≤ limStage k 6 ∧
      limStage k 7 * 64 ≤ limStage k 4 ∧
      limStage k 7 * 64 ≤ limStage k 3 := by decide
  obtain ⟨hn54, hn51, hn65, hn62, hn76, hn73,
    hl54, hl51, hl65, hl64, hl62, hl76, hl74, hl73⟩ := hn_le k hk
  let F1 := fun u x => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) x
  let F2 := fun u x => truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u) x
  let F3 := fun u x => truncFnZ (limStage k 3) (fwdBlock k σ t (resStageFn k 3) u) x
  let F4 := fun u x => truncFnZ (limStage k 4) (fwdBlock k σ t (resStageFn k 4) u) x
  have hF1_le : ∀ u < 2 ^ (t - 1), ∀ x, |F1 u x| ≤ (2 ^ 28 : ℤ) := fun u hu x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hlimS1 u (hdim ▸ hu) (limS k 1) x le_rfl).le
  have hF2_le : ∀ u < 2 ^ (t - 1), ∀ x, |F2 u x| ≤ (2 ^ 28 : ℤ) := fun u hu x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hlimS2 u (hdim ▸ hu) (limS k 2) x le_rfl).le
  have hF3_le : ∀ u < 2 ^ (t - 1), ∀ x, |F3 u x| ≤ (2 ^ 28 : ℤ) := fun u hu x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hlimS3 u (hdim ▸ hu) (limS k 3) x le_rfl).le
  have hF4_le : ∀ u < 2 ^ (t - 1), ∀ x, |F4 u x| ≤ (2 ^ 28 : ℤ) := fun u hu x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hlimS4 u (hdim ▸ hu) (limS k 4) x le_rfl).le
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb1_xs : ∀ c < b1.length, EncList 44 (2 ^ 2 * (Kchunk k / 4)) (2 ^ (t - 1)) (b1.getD c [])
      (fun u j => F1 u (c * (2 ^ 2 * (Kchunk k / 4)) + j)) := fun c hc => by
    have h := hb1.2 c (hb1.1 ▸ hc)
    rw [show (2 ^ 2 : ℕ) * (Kchunk k / 4) = Kchunk k by omega, ← hK1_eq, ← hdim]
    exact h
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hb2_xs : ∀ c < b2.length, EncList 44 (2 ^ 4 * (Kchunk k / 16)) (2 ^ (t - 1)) (b2.getD c [])
      (fun u j => F2 u (c * (2 ^ 4 * (Kchunk k / 16)) + j)) := fun c hc => by
    have h := hb2.2 c (hb2_len ▸ hc)
    rw [show (2 ^ 4 : ℕ) * (Kchunk k / 16) = Kchunk k by omega]
    simpa only [hK2_eq, hdim, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb3_len : b3.length = nOutStage k 3 := hb3.1
  have hb3_xs : ∀ c < b3.length, EncList 44 (2 ^ 6 * (Kchunk k / 64)) (2 ^ (t - 1)) (b3.getD c [])
      (fun u j => F3 u (c * (2 ^ 6 * (Kchunk k / 64)) + j)) := fun c hc => by
    have h := hb3.2 c (hb3_len ▸ hc)
    rw [show (2 ^ 6 : ℕ) * (Kchunk k / 64) = Kchunk k by omega]
    simpa only [hK3_eq, hdim, limS, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_len : b4.length = nOutStage k 4 := hb4.1
  have hb4_xs : ∀ c < b4.length, EncList 44 (2 ^ 2 * (Kchunk k / 4)) (2 ^ (t - 1)) (b4.getD c [])
      (fun u j => F4 u (c * (2 ^ 2 * (Kchunk k / 4)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 2 : ℕ) * (Kchunk k / 4) = Kchunk k by omega]
    simpa only [hK4_eq, hdim, limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_xs16 : ∀ c < b4.length, EncList 44 (2 ^ 4 * (Kchunk k / 16)) (2 ^ (t - 1)) (b4.getD c [])
      (fun u j => F4 u (c * (2 ^ 4 * (Kchunk k / 16)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 4 : ℕ) * (Kchunk k / 16) = Kchunk k by omega]
    simpa only [hK4_eq, hdim, limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_xs64 : ∀ c < b4.length, EncList 44 (2 ^ 6 * (Kchunk k / 64)) (2 ^ (t - 1)) (b4.getD c [])
      (fun u j => F4 u (c * (2 ^ 6 * (Kchunk k / 64)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 6 : ℕ) * (Kchunk k / 64) = Kchunk k by omega]
    simpa only [hK4_eq, hdim, limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have mk_vec_0 : ∀ {K lim : ℕ} {xs : List (List ℕ)} {G : ℕ → ℕ → ℤ},
      xs.length = nChunks K lim ∧
      (∀ c < nChunks K lim, EncList 44 K (2 ^ (t - 1)) (xs.getD c []) (fun u i => G u (c * K + i))) ∧
      (∀ u x, nChunks K lim * K ≤ x → G u x = 0) →
      xs.length = nChunks K lim ∧
      (∀ c < xs.length, EncList 44 K (2 ^ (t - 1)) (xs.getD c []) (fun u i => G u (c * K + i))) ∧
      (∀ x, xs.length * K ≤ x → ∀ u < 2 ^ (t - 1), G u x = 0) := by
    intro K lim xs G ⟨hl, hget, h0⟩
    exact ⟨hl, fun c hc => hget c (hl ▸ hc), fun x hx u _ => h0 u x (hl ▸ hx)⟩
  have hb4_4_tr := coarsenTruncVecZ_sound (r := 2) (d := t - 1) (Kout := Kchunk k / 4) (lim := limStage k 5)
    (by decide) c5d.2.2.2.1 (by omega)
    (hle_n := by rw [← c5d.2.2.2.2.2 (by decide), hb4_len]; exact hn54)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF4_le u hu x) hb4_xs
  have hb4_16_tr := coarsenTruncVecZ_sound (r := 4) (d := t - 1) (Kout := Kchunk k / 16) (lim := limStage k 6)
    (by decide) c6d.2.2.2.1 (by omega)
    (hle_n := by rw [← c6d.2.2.2.2.2 (by decide), hb4_len]; exact hn65.trans hn54)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF4_le u hu x) hb4_xs16
  have hb4_64_tr := coarsenTruncVecZ_sound (r := 6) (d := t - 1) (Kout := Kchunk k / 64) (lim := limStage k 7)
    (by decide) c7d.2.2.2.1 (by omega)
    (hle_n := by rw [← c7d.2.2.2.2.2 (by decide), hb4_len]; exact hn76.trans (hn65.trans hn54))
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF4_le u hu x) hb4_xs64
  rw [show (2 ^ 2 : ℕ) = 4 from rfl] at hb4_4_tr
  rw [show (2 ^ 4 : ℕ) = 16 from rfl] at hb4_16_tr
  rw [show (2 ^ 6 : ℕ) = 64 from rfl] at hb4_64_tr
  have hb1_4_tr := coarsenTruncVecZ_sound (r := 2) (d := t - 1) (Kout := Kchunk k / 4) (lim := limStage k 5)
    (by decide) c5d.2.2.2.1 (by omega)
    (hle_n := by rw [← c5d.2.2.2.2.2 (by decide), hb1_len]; exact hn51)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF1_le u hu x) hb1_xs
  have hb2_16_tr := coarsenTruncVecZ_sound (r := 4) (d := t - 1) (Kout := Kchunk k / 16) (lim := limStage k 6)
    (by decide) c6d.2.2.2.1 (by omega)
    (hle_n := by rw [← c6d.2.2.2.2.2 (by decide), hb2_len]; exact hn62)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF2_le u hu x) hb2_xs
  have hb3_64_tr := coarsenTruncVecZ_sound (r := 6) (d := t - 1) (Kout := Kchunk k / 64) (lim := limStage k 7)
    (by decide) c7d.2.2.2.1 (by omega)
    (hle_n := by rw [← c7d.2.2.2.2.2 (by decide), hb3_len]; exact hn73)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF3_le u hu x) hb3_xs
  rw [show (2 ^ 2 : ℕ) = 4 from rfl] at hb1_4_tr
  rw [show (2 ^ 4 : ℕ) = 16 from rfl] at hb2_16_tr
  rw [show (2 ^ 6 : ℕ) = 64 from rfl] at hb3_64_tr
  have h4_4 := mk_vec_0 hb4_4_tr
  have h4_16 := mk_vec_0 hb4_16_tr
  have h4_64 := mk_vec_0 hb4_64_tr
  have h1_4 := mk_vec_0 hb1_4_tr
  have h2_16 := mk_vec_0 hb2_16_tr
  have h3_64 := mk_vec_0 hb3_64_tr
  rw [← c5d.2.2.2.2.2 (by decide)] at h4_4 h1_4
  rw [← c6d.2.2.2.2.2 (by decide)] at h4_16 h2_16
  rw [← c7d.2.2.2.2.2 (by decide)] at h4_64 h3_64
  -- Stage 5
  have hL5_SA : ∀ x < nOutStage k 5 * (Kchunk k / 4),
      ∑ u ∈ range (2 ^ (t - 1)), |truncFnZ (limStage k 5) (coarsenFnZ 4 (F4 u)) x| ≤
        (truncFn (limStage k 5) (coarsenFn 4 (limStage k 4) (stageFn k 4)) x : ℤ) := fun x _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 4) hk (by decide) (by decide) ht (lim := limStage k 4) (s := 4) (limStage k 5) x
    simpa only [hdim] using this
  have hR5_SA : ∀ y < nOutStage k 5 * (Kchunk k / 4),
      ∑ v ∈ range (2 ^ (t - 1)), |truncFnZ (limStage k 5) (coarsenFnZ 4 (F1 v)) y| ≤
        (truncFn (limStage k 5) (coarsenFn 4 (c1NumChunks k * Kchunk k) (stageFn k 1)) y : ℤ) := fun y _ => by
    dsimp only [F1]
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht (lim := limS k 1) (s := 4) (limStage k 5) y
    simpa only [hdim, limS, ↓reduceIte] using this
  have hSA5L_0 : ∀ x, nOutStage k 5 * (Kchunk k / 4) ≤ x → truncFn (limStage k 5) (coarsenFn 4 (limStage k 4) (stageFn k 4)) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c5d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 5))]
  have hSA5R_0 : ∀ y, nOutStage k 5 * (Kchunk k / 4) ≤ y → truncFn (limStage k 5) (coarsenFn 4 (c1NumChunks k * Kchunk k) (stageFn k 1)) y = 0 :=
    fun y hy => by simp [truncFn, if_neg (by have := c5d.2.2.2.2.1; simp [limS] at this; omega : ¬ (y < limStage k 5))]
  have hconv5 : ∀ u < 2 ^ (t - 1), ∀ m < limStage k 5, fwdBlock k σ t (resStageFn k 5) u m =
      fullNegConv (t - 1)
        (fun u1 => truncFnZ (limStage k 5) (coarsenFnZ 4 (F4 u1)))
        (fun u2 => truncFnZ (limStage k 5) (coarsenFnZ 4 (F1 u2))) u m := by
    intro u hu m hm
    have h := runBlock_conv_coarsen (σ := σ) (t := t) (r := 1) (s := 4) hk ht hSupp
      (by decide) (by decide) (by decide) (dvd_trans (by decide : 4 ∣ 256) hdvd256) rfl hl54 hl51 u (hdim ▸ hu) m hm
    simpa only [if_neg ht0] using h
  have hb5_step := stage_mulVec_gen (σ := σ) (t := t) (p := 5) (d := t - 1)
    c5d.2.2.2.1 c5d.2.2.1 (c5d.2.2.2.2.2 (by decide))
    h4_4.2.1 h1_4.2.1
    (h4_4.1 ▸ hL5_SA) (h1_4.1 ▸ hR5_SA)
    h4_4.2.2 h1_4.2.2
    (h4_4.1 ▸ hSA5L_0) (h1_4.1 ▸ hSA5R_0)
    (fun _ _ => coarsen_truncBlk_lt43 (by decide) hlimS4 (limStage k 4) (limStage k 5) _ (by simp [limS]))
    (fun _ _ => coarsen_truncBlk_lt43 (by decide) hlimS1 (c1NumChunks k * Kchunk k) (limStage k 5) _ (by simp [limS]))
    hconv5 (fun m hm => by
      have h := hb.raw_guard_lt 5 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK5_eq] using hm) (hraw_le 5 (by decide)))
      simpa only [stageRawFn] using h)
  -- Stage 6
  have hL6_SA : ∀ x < nOutStage k 6 * (Kchunk k / 16),
      ∑ u ∈ range (2 ^ (t - 1)), |truncFnZ (limStage k 6) (coarsenFnZ 16 (F4 u)) x| ≤
        (truncFn (limStage k 6) (coarsenFn 16 (limStage k 4) (stageFn k 4)) x : ℤ) := fun x _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 4) hk (by decide) (by decide) ht (lim := limStage k 4) (s := 16) (limStage k 6) x
    simpa only [hdim] using this
  have hR6_SA : ∀ y < nOutStage k 6 * (Kchunk k / 16),
      ∑ v ∈ range (2 ^ (t - 1)), |truncFnZ (limStage k 6) (coarsenFnZ 16 (F2 v)) y| ≤
        (truncFn (limStage k 6) (coarsenFn 16 (limStage k 2) (stageFn k 2)) y : ℤ) := fun y _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht (lim := limStage k 2) (s := 16) (limStage k 6) y
    simpa only [hdim] using this
  have hSA6L_0 : ∀ x, nOutStage k 6 * (Kchunk k / 16) ≤ x → truncFn (limStage k 6) (coarsenFn 16 (limStage k 4) (stageFn k 4)) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c6d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 6))]
  have hSA6R_0 : ∀ y, nOutStage k 6 * (Kchunk k / 16) ≤ y → truncFn (limStage k 6) (coarsenFn 16 (limStage k 2) (stageFn k 2)) y = 0 :=
    fun y hy => by simp [truncFn, if_neg (by have := c6d.2.2.2.2.1; simp [limS] at this; omega : ¬ (y < limStage k 6))]
  have hconv6 : ∀ u < 2 ^ (t - 1), ∀ m < limStage k 6, fwdBlock k σ t (resStageFn k 6) u m =
      fullNegConv (t - 1)
        (fun u1 => truncFnZ (limStage k 6) (coarsenFnZ 16 (F4 u1)))
        (fun u2 => truncFnZ (limStage k 6) (coarsenFnZ 16 (F2 u2))) u m := by
    intro u hu m hm
    have h := runBlock_conv_coarsen (σ := σ) (t := t) (r := 2) (s := 16) hk ht hSupp
      (by decide) (by decide) (by decide) (dvd_trans (by decide : 16 ∣ 256) hdvd256) rfl hl64 hl62 u (hdim ▸ hu) m hm
    simpa only [if_neg ht0, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb6_step := stage_mulVec_gen (σ := σ) (t := t) (p := 6) (d := t - 1)
    c6d.2.2.2.1 c6d.2.2.1 (c6d.2.2.2.2.2 (by decide))
    h4_16.2.1 h2_16.2.1
    (h4_16.1 ▸ hL6_SA) (h2_16.1 ▸ hR6_SA)
    h4_16.2.2 h2_16.2.2
    (h4_16.1 ▸ hSA6L_0) (h2_16.1 ▸ hSA6R_0)
    (fun _ _ => coarsen_truncBlk_lt43 (by decide) hlimS4 (limStage k 4) (limStage k 6) _ (by simp [limS]))
    (fun _ _ => coarsen_truncBlk_lt43 (by decide) hlimS2 (limStage k 2) (limStage k 6) _ (by simp [limS]))
    hconv6 (fun m hm => by
      have h := hb.raw_guard_lt 6 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK6_eq] using hm) (hraw_le 6 (by decide)))
      simpa only [stageRawFn] using h)
  -- Stage 7
  have hL7_SA : ∀ x < nOutStage k 7 * (Kchunk k / 64),
      ∑ u ∈ range (2 ^ (t - 1)), |truncFnZ (limStage k 7) (coarsenFnZ 64 (F4 u)) x| ≤
        (truncFn (limStage k 7) (coarsenFn 64 (limStage k 4) (stageFn k 4)) x : ℤ) := fun x _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 4) hk (by decide) (by decide) ht (lim := limStage k 4) (s := 64) (limStage k 7) x
    simpa only [hdim] using this
  have hR7_SA : ∀ y < nOutStage k 7 * (Kchunk k / 64),
      ∑ v ∈ range (2 ^ (t - 1)), |truncFnZ (limStage k 7) (coarsenFnZ 64 (F3 v)) y| ≤
        (truncFn (limStage k 7) (coarsenFn 64 (limStage k 3) (stageFn k 3)) y : ℤ) := fun y _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 3) hk (by decide) (by decide) ht (lim := limStage k 3) (s := 64) (limStage k 7) y
    simpa only [hdim] using this
  have hSA7L_0 : ∀ x, nOutStage k 7 * (Kchunk k / 64) ≤ x → truncFn (limStage k 7) (coarsenFn 64 (limStage k 4) (stageFn k 4)) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c7d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 7))]
  have hSA7R_0 : ∀ y, nOutStage k 7 * (Kchunk k / 64) ≤ y → truncFn (limStage k 7) (coarsenFn 64 (limStage k 3) (stageFn k 3)) y = 0 :=
    fun y hy => by simp [truncFn, if_neg (by have := c7d.2.2.2.2.1; simp [limS] at this; omega : ¬ (y < limStage k 7))]
  have hconv7 : ∀ u < 2 ^ (t - 1), ∀ m < limStage k 7, fwdBlock k σ t (resStageFn k 7) u m =
      fullNegConv (t - 1)
        (fun u1 => truncFnZ (limStage k 7) (coarsenFnZ 64 (F4 u1)))
        (fun u2 => truncFnZ (limStage k 7) (coarsenFnZ 64 (F3 u2))) u m := by
    intro u hu m hm
    have h := runBlock_conv_coarsen (σ := σ) (t := t) (r := 3) (s := 64) hk ht hSupp
      (by decide) (by decide) (by decide) (dvd_trans (by decide : 64 ∣ 256) hdvd256) rfl hl74 hl73 u (hdim ▸ hu) m hm
    simpa only [if_neg ht0, limS, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb7_step := stage_mulVec_gen (σ := σ) (t := t) (p := 7) (d := t - 1)
    c7d.2.2.2.1 c7d.2.2.1 (c7d.2.2.2.2.2 (by decide))
    h4_64.2.1 h3_64.2.1
    (h4_64.1 ▸ hL7_SA) (h3_64.1 ▸ hR7_SA)
    h4_64.2.2 h3_64.2.2
    (h4_64.1 ▸ hSA7L_0) (h3_64.1 ▸ hSA7R_0)
    (fun _ _ => coarsen_truncBlk_lt43 (by decide) hlimS4 (limStage k 4) (limStage k 7) _ (by simp [limS]))
    (fun _ _ => coarsen_truncBlk_lt43 (by decide) hlimS3 (limStage k 3) (limStage k 7) _ (by simp [limS]))
    hconv7 (fun m hm => by
      have h := hb.raw_guard_lt 7 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK7_eq] using hm) (hraw_le 7 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨⟨hb5_step.1, fun c hc => by rw [hK5_eq, hdim]; exact hb5_step.2.1 c hc⟩,
         ⟨hb6_step.1, fun c hc => by rw [hK6_eq, hdim]; exact hb6_step.2.1 c hc⟩,
         ⟨hb7_step.1, fun c hc => by rw [hK7_eq, hdim]; exact hb7_step.2.1 c hc⟩⟩

theorem runBlockPos_from_b1_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {b1 : List (List ℕ)} (hb1_len : b1.length = c1NumChunks k)
    (hb1_enc : ∀ c < c1NumChunks k, EncList 44 (Kchunk k) (2 ^ (t - 1)) (b1.getD c [])
      (fun u r => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) (c * Kchunk k + r)))
    (hb : ScalarBounds k) :
    BlockSoundPos k σ t (runBlockPos_from_b1 k t b1) := by
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hb1 : BlockStagePos k σ t 1 b1 := ⟨by simpa only [nOutStage, ↓reduceIte] using hb1_len, fun c hc => by
    have h := hb1_enc c (by simpa only [nOutStage, ↓reduceIte] using hc)
    rwa [hK1_eq, hdim]⟩
  unfold runBlockPos_from_b1
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b2 hb2_eq => ?_
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b3 hb3_eq => ?_
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b4 hb4_eq => ?_
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b567 hb567_eq => ?_
  have hb2 := hb2_eq ▸ stage2Vec_sound hk ht1 ht hSupp hb hb1
  have hb3 := hb3_eq ▸ stage3Vec_sound hk ht1 ht hSupp hb hb1 hb2
  have hb4 := hb4_eq ▸ stage4Vec_sound hk ht1 ht hSupp hb hb2
  have hb567 := stage567Vec_sound hk ht1 ht hSupp hb hb1 hb2 hb3 hb4
  rw [← hb567_eq] at hb567
  exact ⟨hb1, hb2, hb3, hb4, hb567.1, hb567.2.1, hb567.2.2⟩

theorem runBlockPos_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {c1 : List (List ℕ)}
    (hc1_row : ∀ c < c1NumChunks k, (c1.getD c []).length = 2 * 2 ^ k)
    (hc1_fit : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k, Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
      (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
        ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hc1_get : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k, (c1.getD c []).getD u 0 =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hb : ScalarBounds k) :
    BlockSoundPos k σ t (runBlockPos k σ t c1) := by
  unfold runBlockPos runBlockPos_44
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b1 hb1_eq => ?_
  have hb1 := hb1_eq ▸ mkB1_pos_sound (σ := σ) hk (by omega : t ≤ k) hSupp hc1_row hc1_fit hc1_get
  unfold runBlockPos_from_b1
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b2 hb2_eq => ?_
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b3 hb3_eq => ?_
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b4 hb4_eq => ?_
  refine bindB_apply _ _ (BlockSoundPos k σ t) fun b567 hb567_eq => ?_
  have hb2 := hb2_eq ▸ stage2Vec_sound hk ht1 ht hSupp hb hb1
  have hb3 := hb3_eq ▸ stage3Vec_sound hk ht1 ht hSupp hb hb1 hb2
  have hb4 := hb4_eq ▸ stage4Vec_sound hk ht1 ht hSupp hb hb2
  have hb567 := stage567Vec_sound hk ht1 ht hSupp hb hb1 hb2 hb3 hb4
  rw [← hb567_eq] at hb567
  exact ⟨hb1, hb2, hb3, hb4, hb567.1, hb567.2.1, hb567.2.2⟩


/-! ## Per-Chunk Accumulation Helpers & Scalar `(0, 0)` Bridge -/

private theorem convZ_symm (K : ℕ) (a b : ℕ → ℤ) (z : ℕ) : convZ K a b z = convZ K b a z := by
  unfold convZ
  have hs1 : ∀ (f g : ℕ → ℤ), (∑ r ∈ range (min K (z + 1)), if z - r < K then f r * g (z - r) else 0) =
      ∑ r ∈ range (z + 1), if r < K ∧ z - r < K then f r * g (z - r) else 0 := fun f g => by
    have h := (Finset.sum_range_add_sum_Ico (fun r => if r < K ∧ z - r < K then f r * g (z - r) else 0) (min_le_right K (z + 1))).symm
    have hz2 : ∑ r ∈ Finset.Ico (min K (z + 1)) (z + 1),
        (if r < K ∧ z - r < K then f r * g (z - r) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hlo := (Finset.mem_Ico.mp hr).1
        have hhi := (Finset.mem_Ico.mp hr).2
        rw [if_neg (by omega)]
    rw [h, hz2, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrK : r < K := (mem_range.mp hr).trans_le (min_le_left _ _)
    simp [hrK]
  rw [hs1 a b, hs1 b a]
  refine Finset.sum_bij (fun r _ => z - r) ?_ ?_ ?_ ?_
  · intro r hr; have := Nat.lt_succ_iff.mp (mem_range.mp hr); exact mem_range.mpr (by omega)
  · intro r1 hr1 r2 hr2 h
    have h1 := Nat.lt_succ_iff.mp (mem_range.mp hr1)
    have h2 := Nat.lt_succ_iff.mp (mem_range.mp hr2)
    omega
  · intro s hs
    have hs' := Nat.lt_succ_iff.mp (mem_range.mp hs)
    exact ⟨z - s, mem_range.mpr (by omega), by omega⟩
  · intro r hr
    have hr' := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [Nat.sub_sub_self hr']
    by_cases h1 : r < K <;> by_cases h2 : z - r < K <;> simp [h1, h2, mul_comm]

def chunkMulTermZ (W K bK b2K c : ℕ) (as bs : List ℕ) (i acc : ℕ) : ℕ :=
  let acc1 :=
    if i < as.length ∧ i ≤ c ∧ c - i < bs.length then
      let p := mulZ bK b2K (as.getD i 0) (bs.getD (c - i) 0)
      addZ bK acc (splitChunkZ W K p).1
    else acc
  if i < as.length ∧ 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < bs.length then
    let p := mulZ bK b2K (as.getD i 0) (bs.getD (c - 1 - i) 0)
    addZ bK acc1 (splitChunkZ W K p).2
  else acc1

def chunkMulRangeZ (W K bK b2K c : ℕ) (as bs : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | i0, cnt + 1, acc =>
    chunkMulRangeZ W K bK b2K c as bs (i0 + 1) cnt (chunkMulTermZ W K bK b2K c as bs i0 acc)

theorem chunkMulRangeZ_add (W K bK b2K c : ℕ) (as bs : List ℕ) (i0 a b acc : ℕ) :
    chunkMulRangeZ W K bK b2K c as bs i0 (a + b) acc =
      chunkMulRangeZ W K bK b2K c as bs (i0 + a) b (chunkMulRangeZ W K bK b2K c as bs i0 a acc) := by
  induction a generalizing i0 acc with
  | zero => simp [chunkMulRangeZ]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    dsimp only [chunkMulRangeZ]
    rw [ih (i0 + 1) (chunkMulTermZ W K bK b2K c as bs i0 acc), show i0 + (a + 1) = i0 + 1 + a by omega]

private def mulLo1DZ (K nA nB : ℕ) (F G : ℕ → ℤ) (c i m : ℕ) : ℤ :=
  if i < nA ∧ i ≤ c ∧ c - i < nB then
    convZ K (fun r => F (i * K + r)) (fun s => G ((c - i) * K + s)) m
  else 0

private def mulHi1DZ (K nA nB : ℕ) (F G : ℕ → ℤ) (c i m : ℕ) : ℤ :=
  if i < nA ∧ 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < nB then
    convZ K (fun r => F (i * K + r)) (fun s => G ((c - 1 - i) * K + s)) (K + m)
  else 0

private def partialMul1DZ (K nA nB : ℕ) (F G : ℕ → ℤ) (c i0 m : ℕ) : ℤ :=
  ∑ i ∈ range i0, (mulLo1DZ K nA nB F G c i m + mulHi1DZ K nA nB F G c i m)

private theorem mulChunk_collapse_SA {K nA nB : ℕ} (hK : 0 < K) {SA SB : ℕ → ℕ}
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0) (hSB0 : ∀ y, nB * K ≤ y → SB y = 0)
    (c m : ℕ) (hm : m < K) :
    (∑ i ∈ range nA,
      ((if i ≤ c ∧ c - i < nB then (convN K (fun r => SA (i * K + r)) (fun s => SB ((c - i) * K + s)) m : ℤ) else 0) +
       (if 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < nB then (convN K (fun r => SA (i * K + r)) (fun s => SB ((c - 1 - i) * K + s)) (K + m) : ℤ) else 0))) =
      (fullConvN SA SB (c * K + m) : ℤ) := by
  have hfc := fullConvZ_chunk (nA := nA) (nB := nB) hK (F := fun x => (SA x : ℤ)) (G := fun y => (SB y : ℤ))
    (fun x hx => by simp [hSA0 x hx]) (fun y hy => by simp [hSB0 y hy]) c m hm
  have hLHS : fullConvZ (fun x => (SA x : ℤ)) (fun y => (SB y : ℤ)) (c * K + m) = (fullConvN SA SB (c * K + m) : ℤ) := by
    unfold fullConvZ fullConvN; push_cast; rfl
  rw [hLHS] at hfc
  rw [hfc]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconv_eq : ∀ j z, convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SB (j * K + s) : ℤ)) z =
      (convN K (fun r => SA (i * K + r)) (fun s => SB (j * K + s)) z : ℤ) := fun j z => by
    unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h1 : i ≤ c ∧ c - i < nB
    · rw [if_pos h1, Finset.sum_eq_single (c - i)]
      · rw [if_pos (by omega), hconv_eq (c - i) m]
      · intro j _ hne; rw [if_neg (by omega)]
      · intro hn; exact absurd (mem_range.mpr h1.2) hn
    · rw [if_neg h1]; symm; apply Finset.sum_eq_zero; intro j hj
      have hjB := mem_range.mp hj; rw [if_neg (by omega)]
  · by_cases h2 : 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < nB
    · rw [if_pos h2, Finset.sum_eq_single (c - 1 - i)]
      · rw [if_pos (by omega), hconv_eq (c - 1 - i) (K + m)]
      · intro j _ hne; rw [if_neg (by omega)]
      · intro hn; exact absurd (mem_range.mpr h2.2.2) hn
    · rw [if_neg h2]; symm; apply Finset.sum_eq_zero; intro j hj
      have hjB := mem_range.mp hj; rw [if_neg (by omega)]

private theorem partialMul1DZ_bound {K nA nB : ℕ} (hK : 0 < K) {F G : ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hFA : ∀ x < nA * K, |F x| ≤ (SA x : ℤ)) (hGB : ∀ y < nB * K, |G y| ≤ (SB y : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0) (hSB0 : ∀ y, nB * K ≤ y → SB y = 0)
    (c i0 : ℕ) {m : ℕ} (hm : m < K) (δ : ℕ) (hδ : δ ≤ 1) :
    |partialMul1DZ K nA nB F G c i0 m + (δ : ℤ) * mulLo1DZ K nA nB F G c i0 m| ≤
      (fullConvN SA SB (c * K + m) : ℤ) := by
  let S_i : ℕ → ℤ := fun i =>
    (if i ≤ c ∧ c - i < nB then (convN K (fun r => SA (i * K + r)) (fun s => SB ((c - i) * K + s)) m : ℤ) else 0) +
    (if 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < nB then (convN K (fun r => SA (i * K + r)) (fun s => SB ((c - 1 - i) * K + s)) (K + m) : ℤ) else 0)
  have hSi_nn : ∀ i, 0 ≤ S_i i := fun i => by dsimp only [S_i]; positivity
  have hlo_le : ∀ i, |mulLo1DZ K nA nB F G c i m| ≤
      (if i < nA ∧ i ≤ c ∧ c - i < nB then (convN K (fun r => SA (i * K + r)) (fun s => SB ((c - i) * K + s)) m : ℤ) else 0) := by
    intro i; unfold mulLo1DZ; split_ifs with h
    · exact convZ_abs_le_convN K (fun r hr => hFA _ (by nlinarith)) (fun s hs => hGB _ (by nlinarith)) m
    · simp
  have hhi_le : ∀ i, |mulHi1DZ K nA nB F G c i m| ≤
      (if i < nA ∧ 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < nB then (convN K (fun r => SA (i * K + r)) (fun s => SB ((c - 1 - i) * K + s)) (K + m) : ℤ) else 0) := by
    intro i; unfold mulHi1DZ; split_ifs with h
    · exact convZ_abs_le_convN K (fun r hr => hFA _ (by nlinarith)) (fun s hs => hGB _ (by nlinarith)) (K + m)
    · simp
  have hterm_le : ∀ i ∈ range nA, |mulLo1DZ K nA nB F G c i m| + |mulHi1DZ K nA nB F G c i m| ≤ S_i i := by
    intro i hi; have hiA := mem_range.mp hi
    exact add_le_add (by simpa [hiA] using hlo_le i) (by simpa [hiA] using hhi_le i)
  have hpref : ∀ s ⊆ range nA, ∑ i ∈ s, (|mulLo1DZ K nA nB F G c i m| + |mulHi1DZ K nA nB F G c i m|) ≤ ∑ i ∈ range nA, S_i i := by
    intro s hs
    calc ∑ i ∈ s, (|mulLo1DZ K nA nB F G c i m| + |mulHi1DZ K nA nB F G c i m|)
        ≤ ∑ i ∈ s, S_i i := Finset.sum_le_sum fun i hi => hterm_le i (hs hi)
      _ ≤ ∑ i ∈ range nA, S_i i := Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => hSi_nn i
  have hcol : ∑ i ∈ range nA, S_i i = (fullConvN SA SB (c * K + m) : ℤ) :=
    mulChunk_collapse_SA hK hSA0 hSB0 c m hm
  rw [← hcol]
  have hp_eq : partialMul1DZ K nA nB F G c i0 m =
      ∑ i ∈ range (min i0 nA), (mulLo1DZ K nA nB F G c i m + mulHi1DZ K nA nB F G c i m) := by
    unfold partialMul1DZ
    by_cases hle : i0 ≤ nA
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle), ← Finset.sum_range_add_sum_Ico _ (le_of_not_ge hle)]
      have hz : ∑ i ∈ Finset.Ico nA i0, (mulLo1DZ K nA nB F G c i m + mulHi1DZ K nA nB F G c i m) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hge := (Finset.mem_Ico.mp hi).1
          simp [mulLo1DZ, mulHi1DZ, show ¬ i < nA by omega]
      rw [hz, add_zero]
  rw [hp_eq]
  by_cases hi0A : i0 < nA
  · have hmin : min i0 nA = i0 := min_eq_left hi0A.le
    rw [hmin]
    have hdisj : insert i0 (range i0) ⊆ range nA := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact mem_range.mpr hi0A
      · exact mem_range.mpr ((mem_range.mp hx').trans hi0A)
    calc |∑ i ∈ range i0, (mulLo1DZ K nA nB F G c i m + mulHi1DZ K nA nB F G c i m) + (δ : ℤ) * mulLo1DZ K nA nB F G c i0 m|
        ≤ |∑ i ∈ range i0, (mulLo1DZ K nA nB F G c i m + mulHi1DZ K nA nB F G c i m)| + |(δ : ℤ) * mulLo1DZ K nA nB F G c i0 m| := abs_add_le _ _
      _ ≤ ∑ i ∈ range i0, (|mulLo1DZ K nA nB F G c i m| + |mulHi1DZ K nA nB F G c i m|) + (|mulLo1DZ K nA nB F G c i0 m| + |mulHi1DZ K nA nB F G c i0 m|) := by
          refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_add_le _ _)) ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg δ)]
          have hδZ : (δ : ℤ) ≤ 1 := by exact_mod_cast hδ
          nlinarith [abs_nonneg (mulLo1DZ K nA nB F G c i0 m), abs_nonneg (mulHi1DZ K nA nB F G c i0 m)]
      _ = ∑ i ∈ insert i0 (range i0), (|mulLo1DZ K nA nB F G c i m| + |mulHi1DZ K nA nB F G c i m|) := by
          rw [Finset.sum_insert (Finset.notMem_range_self), add_comm]
      _ ≤ ∑ i ∈ range nA, S_i i := hpref _ hdisj
  · have hlo0 : mulLo1DZ K nA nB F G c i0 m = 0 := by simp [mulLo1DZ, show ¬ i0 < nA by omega]
    rw [hlo0, mul_zero, add_zero]
    calc |∑ i ∈ range (min i0 nA), (mulLo1DZ K nA nB F G c i m + mulHi1DZ K nA nB F G c i m)|
        ≤ ∑ i ∈ range (min i0 nA), (|mulLo1DZ K nA nB F G c i m| + |mulHi1DZ K nA nB F G c i m|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_add_le _ _)
      _ ≤ ∑ i ∈ range nA, S_i i := hpref _ (Finset.range_mono (min_le_right _ _))

theorem chunkMulRangeZ_eq {W K : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as bs : List ℕ} {F G : ℕ → ℤ} {SA SB : ℕ → ℕ}
    (has : ∀ i < as.length, (∀ r < K, |F (i * K + r)| < (2 ^ (W - 1) : ℤ)) ∧ as.getD i 0 = encZ W K (fun r => F (i * K + r)))
    (hbs : ∀ j < bs.length, (∀ s < K, |G (j * K + s)| < (2 ^ (W - 1) : ℤ)) ∧ bs.getD j 0 = encZ W K (fun s => G (j * K + s)))
    (hFA : ∀ x < as.length * K, |F x| ≤ (SA x : ℤ))
    (hGB : ∀ y < bs.length * K, |G y| ≤ (SB y : ℤ))
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, bs.length * K ≤ y → SB y = 0)
    {c : ℕ} (hGuard : ∀ m < (c + 1) * K, (fullConvN SA SB m : ℤ) < 2 ^ (W - 1))
    (i0 cnt acc : ℕ) (hacc : acc = encZ W K (partialMul1DZ K as.length bs.length F G c i0)) :
    chunkMulRangeZ W K (biasFast W K) (biasFast W (2 * K)) c as bs i0 cnt acc =
      encZ W K (partialMul1DZ K as.length bs.length F G c (i0 + cnt)) := by
  have hK28' : K < 2 ^ 28 := by omega
  induction cnt generalizing i0 acc with
  | zero => simpa [chunkMulRangeZ] using hacc
  | succ cnt ih =>
    dsimp only [chunkMulRangeZ]
    refine ih (i0 + 1) _ ?_ |>.trans (by rw [show i0 + 1 + cnt = i0 + (cnt + 1) by omega])
    have hacc_in : InBounds W K (partialMul1DZ K as.length bs.length F G c i0) := fun m hm => by
      have hbd := partialMul1DZ_bound hK hFA hGB hSA0 hSB0 c i0 hm 0 (by omega)
      simp only [Nat.cast_zero, zero_mul, add_zero] at hbd
      have hlt := hbd.trans_lt (hGuard (c * K + m) (by nlinarith))
      exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have h1_in : InBounds W K (fun m => partialMul1DZ K as.length bs.length F G c i0 m +
        mulLo1DZ K as.length bs.length F G c i0 m) := fun m hm => by
      have hbd := partialMul1DZ_bound hK hFA hGB hSA0 hSB0 c i0 hm 1 (by omega)
      simp only [Nat.cast_one, one_mul] at hbd
      have hlt := hbd.trans_lt (hGuard (c * K + m) (by nlinarith))
      exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have h2_in : InBounds W K (partialMul1DZ K as.length bs.length F G c (i0 + 1)) := fun m hm => by
      have hbd := partialMul1DZ_bound hK hFA hGB hSA0 hSB0 c (i0 + 1) hm 0 (by omega)
      simp only [Nat.cast_zero, zero_mul, add_zero] at hbd
      have hlt := hbd.trans_lt (hGuard (c * K + m) (by nlinarith))
      exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hlo_step : (if i0 < as.length ∧ i0 ≤ c ∧ c - i0 < bs.length then
          let p := mulZ (biasFast W K) (biasFast W (2 * K)) (as.getD i0 0) (bs.getD (c - i0) 0)
          addZ (biasFast W K) acc (splitChunkZ W K p).1
        else acc) =
        encZ W K (fun m => partialMul1DZ K as.length bs.length F G c i0 m +
          mulLo1DZ K as.length bs.length F G c i0 m) := by
      split_ifs with h1
      · rcases h1 with ⟨hiA, hic, hciB⟩
        have hFi : InBounds W K (fun r => F (i0 * K + r)) := fun r hr =>
          abs_lt.mp ((has i0 hiA).1 r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
        have hGj : InBounds W K (fun s => G ((c - i0) * K + s)) := fun s hs =>
          abs_lt.mp ((hbs (c - i0) hciB).1 s hs) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
        have hlo_in : InBounds W K (convZ K (fun r => F (i0 * K + r)) (fun s => G ((c - i0) * K + s))) := fun z hz => by
          have hb1 := convZ_abs_le_convN K (a := fun r => F (i0 * K + r)) (b := fun s => G ((c - i0) * K + s))
            (sa := fun r => SA (i0 * K + r)) (sb := fun s => SB ((c - i0) * K + s))
            (fun r hr => hFA _ (by nlinarith)) (fun s hs => hGB _ (by nlinarith)) z
          have hb2 : (convN K (fun r => SA (i0 * K + r)) (fun s => SB ((c - i0) * K + s)) z : ℤ) ≤
              (fullConvN SA SB ((i0 + (c - i0)) * K + z) : ℤ) := Int.ofNat_le.mpr (convN_piece_le_full K i0 (c - i0) z)
          have hlt : (fullConvN SA SB ((i0 + (c - i0)) * K + z) : ℤ) < 2 ^ (W - 1) := by
            rw [show i0 + (c - i0) = c by omega]; exact hGuard _ (by nlinarith)
          exact abs_lt.mp ((hb1.trans hb2).trans_lt hlt) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
        dsimp only
        rw [(has i0 hiA).2, (hbs (c - i0) hciB).2, biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28,
          mulZ_lo_eq hW (has i0 hiA).1 (hbs (c - i0) hciB).1 hlo_in, hacc]
        have hlo_eq : (fun m => partialMul1DZ K as.length bs.length F G c i0 m +
            convZ K (fun r => F (i0 * K + r)) (fun s => G ((c - i0) * K + s)) m) =
            (fun m => partialMul1DZ K as.length bs.length F G c i0 m + mulLo1DZ K as.length bs.length F G c i0 m) :=
          funext fun m => by simp [mulLo1DZ, hiA, hic, hciB]
        rw [← hlo_eq]
        exact addZ_eq hW hacc_in hlo_in (hlo_eq ▸ h1_in)
      · rw [hacc]
        exact congrArg (encZ W K) (funext fun m => by simp [mulLo1DZ, h1])
    unfold chunkMulTermZ
    dsimp only
    rw [hlo_step]
    split_ifs with h2
    · rcases h2 with ⟨hiA, hcpos, hic, hciB⟩
      have hFi : InBounds W K (fun r => F (i0 * K + r)) := fun r hr =>
        abs_lt.mp ((has i0 hiA).1 r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hGj : InBounds W K (fun s => G ((c - 1 - i0) * K + s)) := fun s hs =>
        abs_lt.mp ((hbs (c - 1 - i0) hciB).1 s hs) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hprod_in : InBounds W (2 * K) (convZ K (fun r => F (i0 * K + r)) (fun s => G ((c - 1 - i0) * K + s))) := fun z hz => by
        have hb1 := convZ_abs_le_convN K (a := fun r => F (i0 * K + r)) (b := fun s => G ((c - 1 - i0) * K + s))
          (sa := fun r => SA (i0 * K + r)) (sb := fun s => SB ((c - 1 - i0) * K + s))
          (fun r hr => hFA _ (by nlinarith)) (fun s hs => hGB _ (by nlinarith)) z
        have hb2 : (convN K (fun r => SA (i0 * K + r)) (fun s => SB ((c - 1 - i0) * K + s)) z : ℤ) ≤
            (fullConvN SA SB ((i0 + (c - 1 - i0)) * K + z) : ℤ) := Int.ofNat_le.mpr (convN_piece_le_full K i0 (c - 1 - i0) z)
        have hlt : (fullConvN SA SB ((i0 + (c - 1 - i0)) * K + z) : ℤ) < 2 ^ (W - 1) := by
          rw [show i0 + (c - 1 - i0) = c - 1 by omega]
          have hc1 : c - 1 + 2 = c + 1 := by omega
          exact hGuard _ (calc (c - 1) * K + z < (c - 1) * K + 2 * K := by omega
            _ = (c + 1) * K := by rw [← Nat.add_mul, hc1])
        exact abs_lt.mp ((hb1.trans hb2).trans_lt hlt) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      rw [(has i0 hiA).2, (hbs (c - 1 - i0) hciB).2, biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28,
        mulZ_eq hW hFi hGj hprod_in, splitChunkZ_eq hW hprod_in]
      dsimp only
      have hsum_eq : (fun m => (partialMul1DZ K as.length bs.length F G c i0 m + mulLo1DZ K as.length bs.length F G c i0 m) +
          convZ K (fun r => F (i0 * K + r)) (fun s => G ((c - 1 - i0) * K + s)) (K + m)) =
          partialMul1DZ K as.length bs.length F G c (i0 + 1) := funext fun m => by
        simp [partialMul1DZ, Finset.sum_range_succ, mulHi1DZ, hiA, hcpos, hic, hciB, add_assoc]
      rw [← hsum_eq]
      exact addZ_eq hW h1_in (fun m hm => hprod_in (K + m) (by omega)) (hsum_eq ▸ h2_in)
    · refine congrArg (encZ W K) (funext fun m => ?_)
      simp [partialMul1DZ, Finset.sum_range_succ, mulHi1DZ, h2]

theorem chunkMulRangeZ_range_eq {W K : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as bs : List ℕ} {F G : ℕ → ℤ} {SA SB : ℕ → ℕ}
    (has : ∀ i < as.length, (∀ r < K, |F (i * K + r)| < (2 ^ (W - 1) : ℤ)) ∧ as.getD i 0 = encZ W K (fun r => F (i * K + r)))
    (hbs : ∀ j < bs.length, (∀ s < K, |G (j * K + s)| < (2 ^ (W - 1) : ℤ)) ∧ bs.getD j 0 = encZ W K (fun s => G (j * K + s)))
    (hFA : ∀ x < as.length * K, |F x| ≤ (SA x : ℤ))
    (hGB : ∀ y < bs.length * K, |G y| ≤ (SB y : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → G y = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, bs.length * K ≤ y → SB y = 0)
    {c cnt : ℕ} (hcnt : min as.length (c + 1) ≤ cnt)
    (hGuard : ∀ m < (c + 1) * K, (fullConvN SA SB m : ℤ) < 2 ^ (W - 1)) :
    chunkMulRangeZ W K (biasFast W K) (biasFast W (2 * K)) c as bs 0 cnt (biasFast W K) =
      encZ W K (fun m => fullConvZ F G (c * K + m)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have h0_eq : biasFast W K = encZ W K (partialMul1DZ K as.length bs.length F G c 0) := by
    rw [biasFast_eq (by omega) hK28', bias_eq W K (by omega), encZ]
    refine pack_congr W K fun m _ => ?_
    simp only [partialMul1DZ, Finset.sum_range_zero, Int.zero_add, zero_add]
    exact (Int.toNat_natCast (2 ^ (W - 1))).symm
  rw [chunkMulRangeZ_eq hW hK hK28 has hbs hFA hGB hSA0 hSB0 hGuard 0 cnt _ h0_eq, Nat.zero_add]
  rw [encZ, encZ]
  refine pack_congr W K fun m hm => congrArg (fun z : ℤ => (z + 2 ^ (W - 1)).toNat) ?_
  have hfc := fullConvZ_chunk (nA := as.length) (nB := bs.length) hK hF0 hG0 c m hm
  rw [hfc]
  have hsplit : partialMul1DZ K as.length bs.length F G c cnt m =
      partialMul1DZ K as.length bs.length F G c (min as.length (c + 1)) m := by
    unfold partialMul1DZ
    rw [← Finset.sum_range_add_sum_Ico _ hcnt]
    have hz : ∑ i ∈ Finset.Ico (min as.length (c + 1)) cnt,
        (mulLo1DZ K as.length bs.length F G c i m + mulHi1DZ K as.length bs.length F G c i m) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hge := (Finset.mem_Ico.mp hi).1
        unfold mulLo1DZ mulHi1DZ
        rcases min_le_iff.mp hge with h | h
        · rw [if_neg (by omega), if_neg (by omega), add_zero]
        · rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [hz, add_zero]
  rw [hsplit]
  have hpadA : partialMul1DZ K as.length bs.length F G c (min as.length (c + 1)) m =
      partialMul1DZ K as.length bs.length F G c as.length m := by
    unfold partialMul1DZ
    rw [← Finset.sum_range_add_sum_Ico _ (min_le_left as.length (c + 1))]
    have hz : ∑ i ∈ Finset.Ico (min as.length (c + 1)) as.length,
        (mulLo1DZ K as.length bs.length F G c i m + mulHi1DZ K as.length bs.length F G c i m) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hge := (Finset.mem_Ico.mp hi).1
        have hiA := (Finset.mem_Ico.mp hi).2
        unfold mulLo1DZ mulHi1DZ
        rcases min_le_iff.mp hge with h | h
        · omega
        · rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [hz, add_zero]
  rw [hpadA]
  unfold partialMul1DZ
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiA := mem_range.mp hi
  simp only [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold mulLo1DZ
    by_cases h1 : i ≤ c ∧ c - i < bs.length
    · rw [if_pos ⟨hiA, h1⟩, Finset.sum_eq_single (c - i)]
      · rw [if_pos (by omega)]
      · intro j _ hne; rw [if_neg (by omega)]
      · intro hn; exact absurd (mem_range.mpr h1.2) hn
    · rw [if_neg (fun h => h1 h.2)]; symm; apply Finset.sum_eq_zero; intro j hj
      have hjB := mem_range.mp hj; rw [if_neg (by omega)]
  · unfold mulHi1DZ
    by_cases h2 : 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < bs.length
    · rw [if_pos ⟨hiA, h2⟩, Finset.sum_eq_single (c - 1 - i)]
      · rw [if_pos (by omega)]
      · intro j _ hne; rw [if_neg (by omega)]
      · intro hn; exact absurd (mem_range.mpr h2.2.2) hn
    · rw [if_neg (fun h => h2 h.2)]; symm; apply Finset.sum_eq_zero; intro j hj
      have hjB := mem_range.mp hj; rw [if_neg (by omega)]

def chunkSqTermZ (W K bK b2K c : ℕ) (as : List ℕ) (i acc : ℕ) : ℕ :=
  let acc1 :=
    if i < as.length ∧ 2 * i ≤ c ∧ c - i < as.length then
      let p := mulZ bK b2K (as.getD i 0) (as.getD (c - i) 0)
      let lo := (splitChunkZ W K p).1
      if 2 * i = c then addZ bK acc lo else addZ bK (addZ bK acc lo) lo
    else acc
  if i < as.length ∧ 0 < c ∧ 2 * i + 1 ≤ c ∧ c - 1 - i < as.length then
    let p := mulZ bK b2K (as.getD i 0) (as.getD (c - 1 - i) 0)
    let hi := (splitChunkZ W K p).2
    if 2 * i + 1 = c then addZ bK acc1 hi else addZ bK (addZ bK acc1 hi) hi
  else acc1

def chunkSqRangeZ (W K bK b2K c : ℕ) (as : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | i0, cnt + 1, acc =>
    chunkSqRangeZ W K bK b2K c as (i0 + 1) cnt (chunkSqTermZ W K bK b2K c as i0 acc)

def chunkSqAtZ (W K : ℕ) (as : List ℕ) (c : ℕ) : ℕ :=
  chunkSqRangeZ W K (biasFast W K) (biasFast W (2 * K)) c as 0 (min as.length (c / 2 + 1)) (biasFast W K)

theorem chunkSqRangeZ_add (W K bK b2K c : ℕ) (as : List ℕ) (i0 a b acc : ℕ) :
    chunkSqRangeZ W K bK b2K c as i0 (a + b) acc =
      chunkSqRangeZ W K bK b2K c as (i0 + a) b (chunkSqRangeZ W K bK b2K c as i0 a acc) := by
  induction a generalizing i0 acc with
  | zero => simp [chunkSqRangeZ]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    dsimp only [chunkSqRangeZ]
    rw [ih (i0 + 1) (chunkSqTermZ W K bK b2K c as i0 acc), show i0 + (a + 1) = i0 + 1 + a by omega]

private def sqLo1DSym (K nA : ℕ) (F : ℕ → ℤ) (c i m : ℕ) : ℤ :=
  if i < nA ∧ 2 * i ≤ c ∧ c - i < nA then
    (if 2 * i = c then 1 else 2) * convZ K (fun r => F (i * K + r)) (fun s => F ((c - i) * K + s)) m
  else 0

private def sqHi1DSym (K nA : ℕ) (F : ℕ → ℤ) (c i m : ℕ) : ℤ :=
  if i < nA ∧ 0 < c ∧ 2 * i + 1 ≤ c ∧ c - 1 - i < nA then
    (if 2 * i + 1 = c then 1 else 2) * convZ K (fun r => F (i * K + r)) (fun s => F ((c - 1 - i) * K + s)) (K + m)
  else 0

private def partialSq1DSym (K nA : ℕ) (F : ℕ → ℤ) (c i0 m : ℕ) : ℤ :=
  ∑ i ∈ range i0, (sqLo1DSym K nA F c i m + sqHi1DSym K nA F c i m)

theorem sum_upper_collapse_Z (n c : ℕ) (T : ℕ → ℕ → ℤ) (hTsym : ∀ i j, T i j = T j i) :
    (∑ i ∈ range n,
      if 2 * i ≤ c ∧ c - i < n then (if 2 * i = c then 1 else 2) * T i (c - i) else 0) =
    ∑ i ∈ range n, ∑ j ∈ range n, if i + j = c then T i j else 0 := by
  have h1 : (∑ i ∈ range n, if 2 * i ≤ c ∧ c - i < n then (if 2 * i = c then 1 else 2) * T i (c - i) else 0) =
      ∑ i ∈ range n, ∑ j ∈ range n, upperMult i j * (if i + j = c then T i j else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hc : i ≤ c ∧ c - i < n
    · have hsum : (∑ j ∈ range n, upperMult i j * (if i + j = c then T i j else 0)) =
          upperMult i (c - i) * T i (c - i) := by
        rw [Finset.sum_eq_single (c - i)]
        · rw [if_pos (by omega)]
        · intro j _ hne; rw [if_neg (by omega), mul_zero]
        · intro hn; exact absurd (mem_range.mpr hc.2) hn
      rw [hsum]
      unfold upperMult
      by_cases h2i : 2 * i ≤ c
      · rw [if_pos ⟨h2i, hc.2⟩]
        by_cases heq : 2 * i = c
        · rw [if_pos heq, if_pos (by omega)]
        · rw [if_neg heq, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg (fun h => h2i h.1), if_neg (by omega), if_neg (by omega), zero_mul]
    · rw [if_neg (fun h => hc ⟨by omega, h.2⟩)]
      symm; apply Finset.sum_eq_zero; intro j hj
      have hjN := mem_range.mp hj
      rw [if_neg (by omega), mul_zero]
  rw [h1]
  refine sum_upperMult_eq n (fun i j => if i + j = c then T i j else 0) fun i j => ?_
  rw [show j + i = i + j by omega]
  split_ifs
  · exact hTsym i j
  · rfl

private theorem partialSq1DSym_bound {K nA : ℕ} (hK : 0 < K) {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (hFA : ∀ x < nA * K, |F x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (c i0 : ℕ) {m : ℕ} (hm : m < K)
    (wLo wHi : ℤ) (hwLo0 : 0 ≤ wLo) (hwLo_le : wLo ≤ if 2 * i0 = c then 1 else 2)
    (hwHi0 : 0 ≤ wHi) (hwHi_le : wHi ≤ if 2 * i0 + 1 = c then 1 else 2) :
    |partialSq1DSym K nA F c i0 m +
      wLo * (if i0 < nA ∧ 2 * i0 ≤ c ∧ c - i0 < nA then convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s)) m else 0) +
      wHi * (if i0 < nA ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < nA then convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s)) (K + m) else 0)| ≤
      (fullConvN SA SA (c * K + m) : ℤ) := by
  let S_i : ℕ → ℤ := fun i =>
    (if 2 * i ≤ c ∧ c - i < nA then (if 2 * i = c then 1 else 2) * (convN K (fun r => SA (i * K + r)) (fun s => SA ((c - i) * K + s)) m : ℤ) else 0) +
    (if 0 < c ∧ 2 * i + 1 ≤ c ∧ c - 1 - i < nA then (if 2 * i + 1 = c then 1 else 2) * (convN K (fun r => SA (i * K + r)) (fun s => SA ((c - 1 - i) * K + s)) (K + m) : ℤ) else 0)
  have hSi_nn : ∀ i, 0 ≤ S_i i := fun i => by dsimp only [S_i]; refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity
  have hlo_le : ∀ i, |sqLo1DSym K nA F c i m| ≤
      (if i < nA ∧ 2 * i ≤ c ∧ c - i < nA then (if 2 * i = c then 1 else 2) * (convN K (fun r => SA (i * K + r)) (fun s => SA ((c - i) * K + s)) m : ℤ) else 0) := by
    intro i; unfold sqLo1DSym; split_ifs with h h2
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (convZ_abs_le_convN K (fun r hr => hFA _ (by nlinarith)) (fun s hs => hFA _ (by nlinarith)) m) (by positivity)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (convZ_abs_le_convN K (fun r hr => hFA _ (by nlinarith)) (fun s hs => hFA _ (by nlinarith)) m) (by positivity)
    · simp
  have hhi_le : ∀ i, |sqHi1DSym K nA F c i m| ≤
      (if i < nA ∧ 0 < c ∧ 2 * i + 1 ≤ c ∧ c - 1 - i < nA then (if 2 * i + 1 = c then 1 else 2) * (convN K (fun r => SA (i * K + r)) (fun s => SA ((c - 1 - i) * K + s)) (K + m) : ℤ) else 0) := by
    intro i; unfold sqHi1DSym; split_ifs with h h2
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (convZ_abs_le_convN K (fun r hr => hFA _ (by nlinarith)) (fun s hs => hFA _ (by nlinarith)) (K + m)) (by positivity)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (convZ_abs_le_convN K (fun r hr => hFA _ (by nlinarith)) (fun s hs => hFA _ (by nlinarith)) (K + m)) (by positivity)
    · simp
  have hcol : ∑ i ∈ range nA, S_i i = (fullConvN SA SA (c * K + m) : ℤ) := by
    have hfc := fullConvZ_chunk (nA := nA) (nB := nA) hK (F := fun x => (SA x : ℤ)) (G := fun y => (SA y : ℤ))
      (fun x hx => by simp [hSA0 x hx]) (fun y hy => by simp [hSA0 y hy]) c m hm
    have hLHS : fullConvZ (fun x => (SA x : ℤ)) (fun y => (SA y : ℤ)) (c * K + m) = (fullConvN SA SA (c * K + m) : ℤ) := by
      unfold fullConvZ fullConvN; push_cast; rfl
    rw [hLHS] at hfc; rw [hfc]
    simp_rw [S_i, Finset.sum_add_distrib]
    have hconv_eq : ∀ i j z, convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SA (j * K + s) : ℤ)) z =
        (convN K (fun r => SA (i * K + r)) (fun s => SA (j * K + s)) z : ℤ) := fun i j z => by
      unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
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
  have hp_eq : partialSq1DSym K nA F c i0 m =
      ∑ i ∈ range (min i0 nA), (sqLo1DSym K nA F c i m + sqHi1DSym K nA F c i m) := by
    unfold partialSq1DSym
    by_cases hle : i0 ≤ nA
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle), ← Finset.sum_range_add_sum_Ico _ (le_of_not_ge hle)]
      have hz : ∑ i ∈ Finset.Ico nA i0, (sqLo1DSym K nA F c i m + sqHi1DSym K nA F c i m) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hge := (Finset.mem_Ico.mp hi).1
          simp [sqLo1DSym, sqHi1DSym, show ¬ i < nA by omega]
      rw [hz, add_zero]
  rw [hp_eq]
  have hterm_le : ∀ i ∈ range nA, |sqLo1DSym K nA F c i m| + |sqHi1DSym K nA F c i m| ≤ S_i i := fun i hi => by
    have hiA := mem_range.mp hi
    exact add_le_add (by simpa [hiA] using hlo_le i) (by simpa [hiA] using hhi_le i)
  have hpref : ∀ s ⊆ range nA, ∑ i ∈ s, (|sqLo1DSym K nA F c i m| + |sqHi1DSym K nA F c i m|) ≤ ∑ i ∈ range nA, S_i i := fun s hs =>
    (Finset.sum_le_sum fun i hi => hterm_le i (hs hi)).trans (Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => hSi_nn i)
  by_cases hi0A : i0 < nA
  · rw [min_eq_left hi0A.le]
    have hdisj : insert i0 (range i0) ⊆ range nA := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact mem_range.mpr hi0A
      · exact mem_range.mpr ((mem_range.mp hx').trans hi0A)
    have hcur_le : |wLo * (if i0 < nA ∧ 2 * i0 ≤ c ∧ c - i0 < nA then convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s)) m else 0)| +
        |wHi * (if i0 < nA ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < nA then convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s)) (K + m) else 0)| ≤
        |sqLo1DSym K nA F c i0 m| + |sqHi1DSym K nA F c i0 m| := by
      refine add_le_add ?_ ?_
      · unfold sqLo1DSym; by_cases h : i0 < nA ∧ 2 * i0 ≤ c ∧ c - i0 < nA
        · have hite : |(if 2 * i0 = c then (1 : ℤ) else 2)| = if 2 * i0 = c then 1 else 2 :=
            abs_of_nonneg (by split_ifs <;> norm_num)
          rw [if_pos h, if_pos h, abs_mul, abs_mul, abs_of_nonneg hwLo0, hite]
          exact mul_le_mul_of_nonneg_right hwLo_le (abs_nonneg _)
        · rw [if_neg h, if_neg h, mul_zero, abs_zero]
      · unfold sqHi1DSym; by_cases h : i0 < nA ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < nA
        · have hite : |(if 2 * i0 + 1 = c then (1 : ℤ) else 2)| = if 2 * i0 + 1 = c then 1 else 2 :=
            abs_of_nonneg (by split_ifs <;> norm_num)
          rw [if_pos h, if_pos h, abs_mul, abs_mul, abs_of_nonneg hwHi0, hite]
          exact mul_le_mul_of_nonneg_right hwHi_le (abs_nonneg _)
        · rw [if_neg h, if_neg h, mul_zero, abs_zero]
    calc |∑ i ∈ range i0, (sqLo1DSym K nA F c i m + sqHi1DSym K nA F c i m) +
            wLo * (if i0 < nA ∧ 2 * i0 ≤ c ∧ c - i0 < nA then convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s)) m else 0) +
            wHi * (if i0 < nA ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < nA then convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s)) (K + m) else 0)|
        ≤ |∑ i ∈ range i0, (sqLo1DSym K nA F c i m + sqHi1DSym K nA F c i m)| +
            (|wLo * _| + |wHi * _|) := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans (by ring_nf; exact le_rfl))
      _ ≤ ∑ i ∈ range i0, (|sqLo1DSym K nA F c i m| + |sqHi1DSym K nA F c i m|) + (|sqLo1DSym K nA F c i0 m| + |sqHi1DSym K nA F c i0 m|) :=
          (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_add_le _ _)) hcur_le)
      _ = ∑ i ∈ insert i0 (range i0), (|sqLo1DSym K nA F c i m| + |sqHi1DSym K nA F c i m|) := by
          rw [Finset.sum_insert (Finset.notMem_range_self), add_comm]
      _ ≤ ∑ i ∈ range nA, S_i i := hpref _ hdisj
  · simp only [show ¬ i0 < nA by omega, false_and, ↓reduceIte, mul_zero, add_zero]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_add_le _ _)).trans
      (hpref _ (Finset.range_mono (min_le_right _ _)))

theorem chunkSqRangeZ_eq {W K : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as : List ℕ} {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (has : ∀ i < as.length, (∀ r < K, |F (i * K + r)| < (2 ^ (W - 1) : ℤ)) ∧ as.getD i 0 = encZ W K (fun r => F (i * K + r)))
    (hFA : ∀ x < as.length * K, |F x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    {c : ℕ} (hGuard : ∀ m < (c + 1) * K, (fullConvN SA SA m : ℤ) < 2 ^ (W - 1))
    (i0 cnt acc : ℕ) (hacc : acc = encZ W K (partialSq1DSym K as.length F c i0)) :
    chunkSqRangeZ W K (biasFast W K) (biasFast W (2 * K)) c as i0 cnt acc =
      encZ W K (partialSq1DSym K as.length F c (i0 + cnt)) := by
  have hK28' : K < 2 ^ 28 := by omega
  induction cnt generalizing i0 acc with
  | zero => simpa [chunkSqRangeZ] using hacc
  | succ cnt ih =>
    dsimp only [chunkSqRangeZ]
    refine ih (i0 + 1) _ ?_ |>.trans (by rw [show i0 + 1 + cnt = i0 + (cnt + 1) by omega])
    have mk_bnd : ∀ (wLo wHi : ℤ), 0 ≤ wLo → wLo ≤ (if 2 * i0 = c then 1 else 2) →
        0 ≤ wHi → wHi ≤ (if 2 * i0 + 1 = c then 1 else 2) →
        InBounds W K (fun m => partialSq1DSym K as.length F c i0 m +
          wLo * (if i0 < as.length ∧ 2 * i0 ≤ c ∧ c - i0 < as.length then convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s)) m else 0) +
          wHi * (if i0 < as.length ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < as.length then convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s)) (K + m) else 0)) :=
      fun wLo wHi hw1 hw2 hw3 hw4 m hm => by
        have hbd := partialSq1DSym_bound hK hFA hSA0 c i0 hm wLo wHi hw1 hw2 hw3 hw4
        have hlt := hbd.trans_lt (hGuard (c * K + m) (by nlinarith))
        exact abs_lt.mp hlt |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hacc_in : InBounds W K (partialSq1DSym K as.length F c i0) := by
      simpa using mk_bnd 0 0 (by omega) (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega)
    have h1_in := mk_bnd 1 0 (by omega) (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega)
    have hlo_fin_in := mk_bnd (if 2 * i0 = c then 1 else 2) 0 (by split_ifs <;> omega) le_rfl (by omega) (by split_ifs <;> omega)
    have hhi1_in := mk_bnd (if 2 * i0 = c then 1 else 2) 1 (by split_ifs <;> omega) le_rfl (by omega) (by split_ifs <;> omega)
    have hhi_fin_in : InBounds W K (partialSq1DSym K as.length F c (i0 + 1)) := by
      have hb := mk_bnd (if 2 * i0 = c then 1 else 2) (if 2 * i0 + 1 = c then 1 else 2)
        (by split_ifs <;> omega) le_rfl (by split_ifs <;> omega) le_rfl
      refine fun m hm => ?_
      have heq : partialSq1DSym K as.length F c (i0 + 1) m =
          partialSq1DSym K as.length F c i0 m +
            (if 2 * i0 = c then 1 else 2) * (if i0 < as.length ∧ 2 * i0 ≤ c ∧ c - i0 < as.length then
              convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s)) m else 0) +
            (if 2 * i0 + 1 = c then 1 else 2) * (if i0 < as.length ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < as.length then
              convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s)) (K + m) else 0) := by
        unfold partialSq1DSym sqLo1DSym sqHi1DSym
        rw [Finset.sum_range_succ]
        by_cases h1 : i0 < as.length ∧ 2 * i0 ≤ c ∧ c - i0 < as.length <;>
          by_cases h2 : i0 < as.length ∧ 0 < c ∧ 2 * i0 + 1 ≤ c ∧ c - 1 - i0 < as.length <;>
          simp [h1, h2, add_assoc]
      rw [heq]; exact hb m hm
    have hlo_step : (if i0 < as.length ∧ 2 * i0 ≤ c ∧ c - i0 < as.length then
          let p := mulZ (biasFast W K) (biasFast W (2 * K)) (as.getD i0 0) (as.getD (c - i0) 0)
          let lo := (splitChunkZ W K p).1
          if 2 * i0 = c then addZ (biasFast W K) acc lo else addZ (biasFast W K) (addZ (biasFast W K) acc lo) lo
        else acc) =
        encZ W K (fun m => partialSq1DSym K as.length F c i0 m + sqLo1DSym K as.length F c i0 m) := by
      split_ifs with h1 heq
      · rcases h1 with ⟨hiA, hic, hciA⟩
        have hlo_in : InBounds W K (convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s))) := fun z hz => by
          have hb1 := convZ_abs_le_convN K (a := fun r => F (i0 * K + r)) (b := fun s => F ((c - i0) * K + s))
            (sa := fun r => SA (i0 * K + r)) (sb := fun s => SA ((c - i0) * K + s))
            (fun r hr => hFA _ (by nlinarith)) (fun s hs => hFA _ (by nlinarith)) z
          have hb2 : (convN K (fun r => SA (i0 * K + r)) (fun s => SA ((c - i0) * K + s)) z : ℤ) ≤
              (fullConvN SA SA ((i0 + (c - i0)) * K + z) : ℤ) := Int.ofNat_le.mpr (convN_piece_le_full K i0 (c - i0) z)
          have hlt : (fullConvN SA SA ((i0 + (c - i0)) * K + z) : ℤ) < 2 ^ (W - 1) := by
            rw [show i0 + (c - i0) = c by omega]; exact hGuard _ (by nlinarith)
          exact abs_lt.mp ((hb1.trans hb2).trans_lt hlt) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
        dsimp only
        rw [(has i0 hiA).2, (has (c - i0) hciA).2, biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28,
          mulZ_lo_eq hW (has i0 hiA).1 (has (c - i0) hciA).1 hlo_in, hacc]
        have hfn : (fun m => partialSq1DSym K as.length F c i0 m + convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s)) m) =
            (fun m => partialSq1DSym K as.length F c i0 m + sqLo1DSym K as.length F c i0 m) :=
          funext fun m => by simp [sqLo1DSym, hiA, hic, hciA, heq]
        rw [← hfn]
        exact addZ_eq hW hacc_in hlo_in (fun m hm => by
          rw [hfn]; simpa [sqLo1DSym, hiA, hic, hciA, heq] using hlo_fin_in m hm)
      · rcases h1 with ⟨hiA, hic, hciA⟩
        have hlo_in : InBounds W K (convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s))) := fun z hz => by
          have hb1 := convZ_abs_le_convN K (a := fun r => F (i0 * K + r)) (b := fun s => F ((c - i0) * K + s))
            (sa := fun r => SA (i0 * K + r)) (sb := fun s => SA ((c - i0) * K + s))
            (fun r hr => hFA _ (by nlinarith)) (fun s hs => hFA _ (by nlinarith)) z
          have hb2 : (convN K (fun r => SA (i0 * K + r)) (fun s => SA ((c - i0) * K + s)) z : ℤ) ≤
              (fullConvN SA SA ((i0 + (c - i0)) * K + z) : ℤ) := Int.ofNat_le.mpr (convN_piece_le_full K i0 (c - i0) z)
          have hlt : (fullConvN SA SA ((i0 + (c - i0)) * K + z) : ℤ) < 2 ^ (W - 1) := by
            rw [show i0 + (c - i0) = c by omega]; exact hGuard _ (by nlinarith)
          exact abs_lt.mp ((hb1.trans hb2).trans_lt hlt) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
        dsimp only
        rw [(has i0 hiA).2, (has (c - i0) hciA).2, biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28,
          mulZ_lo_eq hW (has i0 hiA).1 (has (c - i0) hciA).1 hlo_in, hacc]
        have h1_in' : InBounds W K (fun m => partialSq1DSym K as.length F c i0 m +
            convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s)) m) := fun m hm => by
          simpa [hiA, hic, hciA] using h1_in m hm
        rw [addZ_eq hW hacc_in hlo_in h1_in']
        have h2_fn : (fun m => (partialSq1DSym K as.length F c i0 m + convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s)) m) +
              convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - i0) * K + s)) m) =
            (fun m => partialSq1DSym K as.length F c i0 m + sqLo1DSym K as.length F c i0 m) :=
          funext fun m => by unfold sqLo1DSym; rw [if_pos ⟨hiA, hic, hciA⟩, if_neg heq]; ring
        rw [← h2_fn]
        exact addZ_eq hW h1_in' hlo_in (fun m hm => by
          rw [h2_fn]
          have hb := hlo_fin_in m hm
          dsimp only at hb ⊢
          unfold sqLo1DSym
          rw [if_pos ⟨hiA, hic, hciA⟩, if_neg heq]
          rw [if_neg heq, if_pos ⟨hiA, hic, hciA⟩] at hb
          simpa [zero_mul, mul_zero, add_zero] using hb)
      · rw [hacc]
        exact congrArg (encZ W K) (funext fun m => by simp [sqLo1DSym, h1])
    unfold chunkSqTermZ
    dsimp only
    rw [hlo_step]
    have hacc1_in : InBounds W K (fun m => partialSq1DSym K as.length F c i0 m + sqLo1DSym K as.length F c i0 m) := fun m hm => by
      dsimp only
      have hb := hlo_fin_in m hm
      dsimp only at hb
      unfold sqLo1DSym
      by_cases h1 : i0 < as.length ∧ 2 * i0 ≤ c ∧ c - i0 < as.length
      · rw [if_pos h1]; simpa [h1] using hb
      · rw [if_neg h1]; simpa [h1] using hb
    split_ifs with h2 heq2
    · rcases h2 with ⟨hiA, hcpos, hic, hciA⟩
      have hFi : InBounds W K (fun r => F (i0 * K + r)) := fun r hr =>
        abs_lt.mp ((has i0 hiA).1 r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hGj : InBounds W K (fun s => F ((c - 1 - i0) * K + s)) := fun s hs =>
        abs_lt.mp ((has (c - 1 - i0) hciA).1 s hs) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hprod_in : InBounds W (2 * K) (convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s))) := fun z hz => by
        have hb1 := convZ_abs_le_convN K (a := fun r => F (i0 * K + r)) (b := fun s => F ((c - 1 - i0) * K + s))
          (sa := fun r => SA (i0 * K + r)) (sb := fun s => SA ((c - 1 - i0) * K + s))
          (fun r hr => hFA _ (by nlinarith)) (fun s hs => hFA _ (by nlinarith)) z
        have hb2 : (convN K (fun r => SA (i0 * K + r)) (fun s => SA ((c - 1 - i0) * K + s)) z : ℤ) ≤
            (fullConvN SA SA ((i0 + (c - 1 - i0)) * K + z) : ℤ) := Int.ofNat_le.mpr (convN_piece_le_full K i0 (c - 1 - i0) z)
        have hlt : (fullConvN SA SA ((i0 + (c - 1 - i0)) * K + z) : ℤ) < 2 ^ (W - 1) := by
          rw [show i0 + (c - 1 - i0) = c - 1 by omega]
          have hc1 : c - 1 + 2 = c + 1 := by omega
          exact hGuard _ (calc (c - 1) * K + z < (c - 1) * K + 2 * K := by omega
            _ = (c + 1) * K := by rw [← Nat.add_mul, hc1])
        exact abs_lt.mp ((hb1.trans hb2).trans_lt hlt) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      rw [(has i0 hiA).2, (has (c - 1 - i0) hciA).2, biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28,
        mulZ_eq hW hFi hGj hprod_in, splitChunkZ_eq hW hprod_in]
      dsimp only
      have hfn : (fun m => (partialSq1DSym K as.length F c i0 m + sqLo1DSym K as.length F c i0 m) +
            convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s)) (K + m)) =
          partialSq1DSym K as.length F c (i0 + 1) := funext fun m => by
        unfold partialSq1DSym sqHi1DSym; rw [Finset.sum_range_succ]; simp [hiA, hcpos, hic, hciA, heq2, add_assoc]
      rw [← hfn]
      exact addZ_eq hW hacc1_in (fun m hm => hprod_in (K + m) (by omega)) (hfn ▸ hhi_fin_in)
    · rcases h2 with ⟨hiA, hcpos, hic, hciA⟩
      have hFi : InBounds W K (fun r => F (i0 * K + r)) := fun r hr =>
        abs_lt.mp ((has i0 hiA).1 r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hGj : InBounds W K (fun s => F ((c - 1 - i0) * K + s)) := fun s hs =>
        abs_lt.mp ((has (c - 1 - i0) hciA).1 s hs) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hprod_in : InBounds W (2 * K) (convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s))) := fun z hz => by
        have hb1 := convZ_abs_le_convN K (a := fun r => F (i0 * K + r)) (b := fun s => F ((c - 1 - i0) * K + s))
          (sa := fun r => SA (i0 * K + r)) (sb := fun s => SA ((c - 1 - i0) * K + s))
          (fun r hr => hFA _ (by nlinarith)) (fun s hs => hFA _ (by nlinarith)) z
        have hb2 : (convN K (fun r => SA (i0 * K + r)) (fun s => SA ((c - 1 - i0) * K + s)) z : ℤ) ≤
            (fullConvN SA SA ((i0 + (c - 1 - i0)) * K + z) : ℤ) := Int.ofNat_le.mpr (convN_piece_le_full K i0 (c - 1 - i0) z)
        have hlt : (fullConvN SA SA ((i0 + (c - 1 - i0)) * K + z) : ℤ) < 2 ^ (W - 1) := by
          rw [show i0 + (c - 1 - i0) = c - 1 by omega]
          have hc1 : c - 1 + 2 = c + 1 := by omega
          exact hGuard _ (calc (c - 1) * K + z < (c - 1) * K + 2 * K := by omega
            _ = (c + 1) * K := by rw [← Nat.add_mul, hc1])
        exact abs_lt.mp ((hb1.trans hb2).trans_lt hlt) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      rw [(has i0 hiA).2, (has (c - 1 - i0) hciA).2, biasFast_eq (by omega) hK28', biasFast_eq (by omega) hK28,
        mulZ_eq hW hFi hGj hprod_in, splitChunkZ_eq hW hprod_in]
      dsimp only
      have h1_in' : InBounds W K (fun m => (partialSq1DSym K as.length F c i0 m + sqLo1DSym K as.length F c i0 m) +
          convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s)) (K + m)) := fun m hm => by
        simpa [sqLo1DSym, hiA, hcpos, hic, hciA, add_assoc] using hhi1_in m hm
      rw [addZ_eq hW hacc1_in (fun m hm => hprod_in (K + m) (by omega)) h1_in']
      have hfn : (fun m => ((partialSq1DSym K as.length F c i0 m + sqLo1DSym K as.length F c i0 m) +
            convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s)) (K + m)) +
            convZ K (fun r => F (i0 * K + r)) (fun s => F ((c - 1 - i0) * K + s)) (K + m)) =
          partialSq1DSym K as.length F c (i0 + 1) := funext fun m => by
        unfold partialSq1DSym sqHi1DSym
        rw [Finset.sum_range_succ, if_pos ⟨hiA, hcpos, hic, hciA⟩, if_neg heq2]
        ring
      rw [← hfn]
      exact addZ_eq hW h1_in' (fun m hm => hprod_in (K + m) (by omega)) (hfn ▸ hhi_fin_in)
    · refine congrArg (encZ W K) (funext fun m => ?_)
      unfold partialSq1DSym sqHi1DSym
      rw [Finset.sum_range_succ, if_neg h2, add_zero]

theorem chunkSqAtZ_eq {W K : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as : List ℕ} {F : ℕ → ℤ} {SA : ℕ → ℕ}
    (has : ∀ i < as.length, (∀ r < K, |F (i * K + r)| < (2 ^ (W - 1) : ℤ)) ∧ as.getD i 0 = encZ W K (fun r => F (i * K + r)))
    (hFA : ∀ x < as.length * K, |F x| ≤ (SA x : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    {c : ℕ} (hGuard : ∀ m < (c + 1) * K, (fullConvN SA SA m : ℤ) < 2 ^ (W - 1)) :
    chunkSqAtZ W K as c = encZ W K (fun m => fullConvZ F F (c * K + m)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have h0_eq : biasFast W K = encZ W K (partialSq1DSym K as.length F c 0) := by
    rw [biasFast_eq (by omega) hK28', bias_eq W K (by omega), encZ]
    refine pack_congr W K fun m _ => ?_
    simp only [partialSq1DSym, Finset.sum_range_zero, Int.zero_add, zero_add]
    exact (Int.toNat_natCast (2 ^ (W - 1))).symm
  unfold chunkSqAtZ
  rw [chunkSqRangeZ_eq hW hK hK28 has hFA hSA0 hGuard 0 _ _ h0_eq, Nat.zero_add]
  rw [encZ, encZ]
  refine pack_congr W K fun m hm => congrArg (fun z : ℤ => (z + 2 ^ (W - 1)).toNat) ?_
  have hfc := fullConvZ_chunk (nA := as.length) (nB := as.length) hK hF0 hF0 c m hm
  rw [hfc]
  have hpad : partialSq1DSym K as.length F c (min as.length (c / 2 + 1)) m =
      partialSq1DSym K as.length F c as.length m := by
    unfold partialSq1DSym
    rw [← Finset.sum_range_add_sum_Ico _ (min_le_left as.length (c / 2 + 1))]
    have hz : ∑ i ∈ Finset.Ico (min as.length (c / 2 + 1)) as.length,
        (sqLo1DSym K as.length F c i m + sqHi1DSym K as.length F c i m) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hge := (Finset.mem_Ico.mp hi).1
        have hiA := (Finset.mem_Ico.mp hi).2
        unfold sqLo1DSym sqHi1DSym
        rcases min_le_iff.mp hge with h | h
        · omega
        · rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [hz, add_zero]
  rw [hpad]
  unfold partialSq1DSym
  simp only [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hc1 := sum_upper_collapse_Z as.length c
        (fun i j => convZ K (fun r => F (i * K + r)) (fun s => F (j * K + s)) m)
        (fun i j => convZ_symm K _ _ m)
    rw [← hc1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiA := mem_range.mp hi
    simp [sqLo1DSym, hiA]
  · rcases c with _ | c'
    · simp [sqHi1DSym]
    · have hc2 := sum_upper_collapse_Z as.length c'
          (fun i j => convZ K (fun r => F (i * K + r)) (fun s => F (j * K + s)) (K + m))
          (fun i j => convZ_symm K _ _ (K + m))
      have hL : (∑ i ∈ range as.length, sqHi1DSym K as.length F (c' + 1) i m) =
          ∑ i ∈ range as.length, if 2 * i ≤ c' ∧ c' - i < as.length then
            (if 2 * i = c' then 1 else 2) * convZ K (fun r => F (i * K + r)) (fun s => F ((c' - i) * K + s)) (K + m) else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiA := mem_range.mp hi
        unfold sqHi1DSym
        simp only [hiA, true_and, show 0 < c' + 1 by omega, Nat.add_sub_cancel]
        by_cases h1 : 2 * i ≤ c' ∧ c' - i < as.length
        · rw [if_pos (by omega), if_pos h1]
          by_cases h2 : 2 * i = c' <;> simp [show (2 * i + 1 = c' + 1) ↔ (2 * i = c') by omega, h2]
        · rw [if_neg (by omega), if_neg h1]
      rw [hL, hc2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i + j = c' <;> simp [hij, show (i + j + 1 = c' + 1) ↔ (i + j = c') by omega]

/-! ### Per-Chunk 2-Adic Vector Convolution & Squaring (`negConv` / `negSq`) -/

def chunkNegConvTermZ (W K d bK b2K c : ℕ) (as bs : List (List ℕ)) (i : ℕ) (acc : List ℕ) : List ℕ :=
  let acc1 :=
    if i < as.length ∧ i ≤ c ∧ c - i < bs.length then
      let lo := (negConvI bK b2K d (as.getD i []) (bs.getD (c - i) [])).map (fun x => (splitChunkZ W K x).1)
      listAddZ bK acc lo
    else acc
  if i < as.length ∧ 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < bs.length then
    let hi := (negConvI bK b2K d (as.getD i []) (bs.getD (c - 1 - i) [])).map (fun x => (splitChunkZ W K x).2)
    listAddZ bK acc1 hi
  else acc1

def chunkNegConvRangeZ (W K d bK b2K c : ℕ) (as bs : List (List ℕ)) : ℕ → ℕ → List ℕ → List ℕ
  | _, 0, acc => acc
  | i0, cnt + 1, acc =>
    chunkNegConvRangeZ W K d bK b2K c as bs (i0 + 1) cnt (chunkNegConvTermZ W K d bK b2K c as bs i0 acc)

def chunkNegConvAtZ (W K d : ℕ) (as bs : List (List ℕ)) (c : ℕ) : List ℕ :=
  chunkNegConvRangeZ W K d (biasFast W K) (biasFast W (2 * K)) c as bs 0 (min as.length (c + 1))
    (List.replicate (2 ^ d) (biasFast W K))

theorem chunkNegConvRangeZ_add (W K d bK b2K c : ℕ) (as bs : List (List ℕ)) (i0 a b : ℕ) (acc : List ℕ) :
    chunkNegConvRangeZ W K d bK b2K c as bs i0 (a + b) acc =
      chunkNegConvRangeZ W K d bK b2K c as bs (i0 + a) b
        (chunkNegConvRangeZ W K d bK b2K c as bs i0 a acc) := by
  induction a generalizing i0 acc with
  | zero => simp [chunkNegConvRangeZ]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    dsimp only [chunkNegConvRangeZ]
    rw [ih (i0 + 1) (chunkNegConvTermZ W K d bK b2K c as bs i0 acc), show i0 + (a + 1) = i0 + 1 + a by omega]

private def negLoZ (K nA nB d : ℕ) (F G : ℕ → ℕ → ℤ) (c i t m : ℕ) : ℤ :=
  if i < nA ∧ i ≤ c ∧ c - i < nB then
    specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v ((c - i) * K + s)) t m
  else 0

private def negHiZ (K nA nB d : ℕ) (F G : ℕ → ℕ → ℤ) (c i t m : ℕ) : ℤ :=
  if i < nA ∧ 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < nB then
    specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v ((c - 1 - i) * K + s)) t (K + m)
  else 0

private def partialNegChunkZ (K nA nB d : ℕ) (F G : ℕ → ℕ → ℤ) (c i0 t m : ℕ) : ℤ :=
  ∑ i ∈ range i0, (negLoZ K nA nB d F G c i t m + negHiZ K nA nB d F G c i t m)

private theorem partialNegChunkZ_bound {K nA nB d : ℕ} (hK : 0 < K) {F G : ℕ → ℕ → ℤ} {SA SB : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < nB * K, ∑ v ∈ range (2 ^ d), |G v y| ≤ (SB y : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0) (hSB0 : ∀ y, nB * K ≤ y → SB y = 0)
    (c i0 : ℕ) {t m : ℕ} (ht : t < 2 ^ d) (hm : m < K) (δ : ℕ) (hδ : δ ≤ 1) :
    |partialNegChunkZ K nA nB d F G c i0 t m + (δ : ℤ) * negLoZ K nA nB d F G c i0 t m| ≤
      (fullConvN SA SB (c * K + m) : ℤ) := by
  let S_i : ℕ → ℤ := fun i =>
    (if i ≤ c ∧ c - i < nB then (convN K (fun r => SA (i * K + r)) (fun s => SB ((c - i) * K + s)) m : ℤ) else 0) +
    (if 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < nB then (convN K (fun r => SA (i * K + r)) (fun s => SB ((c - 1 - i) * K + s)) (K + m) : ℤ) else 0)
  have hSi_nn : ∀ i, 0 ≤ S_i i := fun i => by dsimp only [S_i]; positivity
  have hconv_eq : ∀ i j z, convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SB (j * K + s) : ℤ)) z =
      (convN K (fun r => SA (i * K + r)) (fun s => SB (j * K + s)) z : ℤ) := fun i j z => by
    unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  have hlo_le : ∀ i, |negLoZ K nA nB d F G c i t m| ≤
      (if i < nA ∧ i ≤ c ∧ c - i < nB then (convN K (fun r => SA (i * K + r)) (fun s => SB ((c - i) * K + s)) m : ℤ) else 0) := by
    intro i; unfold negLoZ; split_ifs with h
    · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => G v ((c - i) * K + s)) (fun s => (SB ((c - i) * K + s) : ℤ)) :=
        fun s hs => hGSB _ (by nlinarith)
      exact (specNeg_entry_le hLi hLj ht m).trans_eq (hconv_eq _ _ _)
    · simp
  have hhi_le : ∀ i, |negHiZ K nA nB d F G c i t m| ≤
      (if i < nA ∧ 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < nB then (convN K (fun r => SA (i * K + r)) (fun s => SB ((c - 1 - i) * K + s)) (K + m) : ℤ) else 0) := by
    intro i; unfold negHiZ; split_ifs with h
    · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => G v ((c - 1 - i) * K + s)) (fun s => (SB ((c - 1 - i) * K + s) : ℤ)) :=
        fun s hs => hGSB _ (by nlinarith)
      exact (specNeg_entry_le hLi hLj ht (K + m)).trans_eq (hconv_eq _ _ _)
    · simp
  have hterm_le : ∀ i ∈ range nA, |negLoZ K nA nB d F G c i t m| + |negHiZ K nA nB d F G c i t m| ≤ S_i i := by
    intro i hi; have hiA := mem_range.mp hi
    exact add_le_add (by simpa [hiA] using hlo_le i) (by simpa [hiA] using hhi_le i)
  have hpref : ∀ s ⊆ range nA, ∑ i ∈ s, (|negLoZ K nA nB d F G c i t m| + |negHiZ K nA nB d F G c i t m|) ≤ ∑ i ∈ range nA, S_i i :=
    fun s hs => (Finset.sum_le_sum fun i hi => hterm_le i (hs hi)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => hSi_nn i)
  rw [← mulChunk_collapse_SA hK hSA0 hSB0 c m hm]
  have hp_eq : partialNegChunkZ K nA nB d F G c i0 t m =
      ∑ i ∈ range (min i0 nA), (negLoZ K nA nB d F G c i t m + negHiZ K nA nB d F G c i t m) := by
    unfold partialNegChunkZ
    by_cases hle : i0 ≤ nA
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle), ← Finset.sum_range_add_sum_Ico _ (le_of_not_ge hle)]
      have hz : ∑ i ∈ Finset.Ico nA i0, (negLoZ K nA nB d F G c i t m + negHiZ K nA nB d F G c i t m) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hge := (Finset.mem_Ico.mp hi).1
          simp [negLoZ, negHiZ, show ¬ i < nA by omega]
      rw [hz, add_zero]
  rw [hp_eq]
  by_cases hi0A : i0 < nA
  · rw [min_eq_left hi0A.le]
    have hdisj : insert i0 (range i0) ⊆ range nA := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact mem_range.mpr hi0A
      · exact mem_range.mpr ((mem_range.mp hx').trans hi0A)
    calc |∑ i ∈ range i0, (negLoZ K nA nB d F G c i t m + negHiZ K nA nB d F G c i t m) + (δ : ℤ) * negLoZ K nA nB d F G c i0 t m|
        ≤ |∑ i ∈ range i0, (negLoZ K nA nB d F G c i t m + negHiZ K nA nB d F G c i t m)| + |(δ : ℤ) * negLoZ K nA nB d F G c i0 t m| := abs_add_le _ _
      _ ≤ ∑ i ∈ range i0, (|negLoZ K nA nB d F G c i t m| + |negHiZ K nA nB d F G c i t m|) +
            (|negLoZ K nA nB d F G c i0 t m| + |negHiZ K nA nB d F G c i0 t m|) := by
          refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_add_le _ _)) ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg δ)]
          have hδZ : (δ : ℤ) ≤ 1 := by exact_mod_cast hδ
          nlinarith [abs_nonneg (negLoZ K nA nB d F G c i0 t m), abs_nonneg (negHiZ K nA nB d F G c i0 t m)]
      _ = ∑ i ∈ insert i0 (range i0), (|negLoZ K nA nB d F G c i t m| + |negHiZ K nA nB d F G c i t m|) := by
          rw [Finset.sum_insert (Finset.notMem_range_self), add_comm]
      _ ≤ ∑ i ∈ range nA, S_i i := hpref _ hdisj
  · have hlo0 : negLoZ K nA nB d F G c i0 t m = 0 := by simp [negLoZ, show ¬ i0 < nA by omega]
    rw [hlo0, mul_zero, add_zero]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_add_le _ _)).trans
      (hpref _ (Finset.range_mono (min_le_right _ _)))

theorem chunkNegConvRangeZ_eq {W K d : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as bs : List (List ℕ)} {F G : ℕ → ℕ → ℤ} {SA SB : ℕ → ℕ}
    (has : ∀ i < as.length, EncList W K (2 ^ d) (as.getD i []) (fun u r => F u (i * K + r)))
    (hbs : ∀ j < bs.length, EncList W K (2 ^ d) (bs.getD j []) (fun v s => G v (j * K + s)))
    (hFSA : ∀ x < as.length * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < bs.length * K, ∑ v ∈ range (2 ^ d), |G v y| ≤ (SB y : ℤ))
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, bs.length * K ≤ y → SB y = 0)
    (hSA : ∀ x < as.length * K, (SA x : ℤ) < 2 ^ (W - 1))
    (hSB : ∀ y < bs.length * K, (SB y : ℤ) < 2 ^ (W - 1))
    {c : ℕ} (hGuard : ∀ m < (c + 1) * K, (3 : ℤ) * (fullConvN SA SB m : ℤ) < 2 ^ (W - 1))
    (i0 cnt : ℕ) (acc : List ℕ)
    (hacc : EncList W K (2 ^ d) acc (partialNegChunkZ K as.length bs.length d F G c i0)) :
    EncList W K (2 ^ d) (chunkNegConvRangeZ W K d (biasFast W K) (biasFast W (2 * K)) c as bs i0 cnt acc)
      (partialNegChunkZ K as.length bs.length d F G c (i0 + cnt)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have hGuard1 : ∀ m < (c + 1) * K, (fullConvN SA SB m : ℤ) < 2 ^ (W - 1) := fun m hm =>
    (le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide : (1 : ℤ) ≤ 3)).trans_lt (hGuard m hm)
  induction cnt generalizing i0 acc with
  | zero => simpa [chunkNegConvRangeZ] using hacc
  | succ cnt ih =>
    dsimp only [chunkNegConvRangeZ]
    refine ih (i0 + 1) _ ?_ |> fun h => by
      simpa only [show i0 + 1 + cnt = i0 + (cnt + 1) by omega] using h
    have h1_in : ∀ t < 2 ^ d, InBounds W K (fun m =>
        partialNegChunkZ K as.length bs.length d F G c i0 t m + negLoZ K as.length bs.length d F G c i0 t m) := fun t ht m hm => by
      have hbd := partialNegChunkZ_bound hK hFSA hGSB hSA0 hSB0 c i0 ht hm 1 (by omega)
      simp only [Nat.cast_one, one_mul] at hbd
      exact abs_lt.mp (hbd.trans_lt (hGuard1 (c * K + m) (by nlinarith))) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have h2_in : ∀ t < 2 ^ d, InBounds W K (partialNegChunkZ K as.length bs.length d F G c (i0 + 1) t) := fun t ht m hm => by
      have hbd := partialNegChunkZ_bound hK hFSA hGSB hSA0 hSB0 c (i0 + 1) ht hm 0 (by omega)
      simp only [Nat.cast_zero, zero_mul, add_zero] at hbd
      exact abs_lt.mp (hbd.trans_lt (hGuard1 (c * K + m) (by nlinarith))) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have mk_negConv_enc : ∀ i j, i < as.length → j < bs.length → (z : ℕ) → i + j = z → z < c →
        EncList W (2 * K) (2 ^ d)
          (negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i []) (bs.getD j []))
          (specNeg d K (fun u r => F u (i * K + r)) (fun v s => G v (j * K + s))) := by
      intro i j hiA hjB z hij hzc
      have ha : EncList W K (2 ^ d) (as.getD i []) (fun u r => F u (i * K + r)) := has i hiA
      have hb : EncList W K (2 ^ d) (bs.getD j []) (fun v s => G v (j * K + s)) := hbs j hjB
      have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i * K + r)) (fun r => (SA (i * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => G v (j * K + s)) (fun s => (SB (j * K + s) : ℤ)) :=
        fun s hs => hGSB _ (by nlinarith)
      have hSP : ∀ w < 2 * K, 3 * convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SB (j * K + s) : ℤ)) w < 2 ^ (W - 1) := fun w hw => by
        have hconv_eq : convZ K (fun r => (SA (i * K + r) : ℤ)) (fun s => (SB (j * K + s) : ℤ)) w =
            (convN K (fun r => SA (i * K + r)) (fun s => SB (j * K + s)) w : ℤ) := by
          unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        have hle := convN_piece_le_full (SA := SA) (SB := SB) K i j w
        rw [hconv_eq]
        exact (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) (by decide)).trans_lt
          (hGuard _ (by rw [hij]; nlinarith))
      have hneg := negConvI_eq W K hW (fun r => (SA (i * K + r) : ℤ)) (fun s => (SB (j * K + s) : ℤ))
        (fun _ _ => Int.natCast_nonneg _) (fun _ _ => Int.natCast_nonneg _)
        (fun r hr => hSA _ (by nlinarith)) (fun s hs => hSB _ (by nlinarith)) hSP d
        (as.getD i []) (bs.getD j []) _ _ ha hb hLi hLj
      rwa [← biasFast_eq (by omega) hK28', ← biasFast_eq (by omega) hK28] at hneg
    have hadd1 : ∀ x y, listAddZ (biasFast W K) x y = listAddZ (bias W K) x y :=
      fun _ _ => by rw [biasFast_eq (by omega) hK28']
    let acc1 :=
      if i0 < as.length ∧ i0 ≤ c ∧ c - i0 < bs.length then
        let lo := (negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (bs.getD (c - i0) [])).map (fun x => (splitChunkZ W K x).1)
        listAddZ (biasFast W K) acc lo
      else acc
    have hlo_step : EncList W K (2 ^ d) acc1
        (fun t m => partialNegChunkZ K as.length bs.length d F G c i0 t m + negLoZ K as.length bs.length d F G c i0 t m) := by
      dsimp only [acc1]
      split_ifs with h1
      · rcases h1 with ⟨hiA, hic, hciB⟩
        have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i0 * K + r)) (fun r => (SA (i0 * K + r) : ℤ)) :=
          fun r hr => hFSA _ (by nlinarith)
        have hLj : L1Bounded K (2 ^ d) (fun v s => G v ((c - i0) * K + s)) (fun s => (SB ((c - i0) * K + s) : ℤ)) :=
          fun s hs => hGSB _ (by nlinarith)
        have hlo_bnd : ∀ t < 2 ^ d, InBounds W K
            (specNeg d K (fun u r => F u (i0 * K + r)) (fun v s => G v ((c - i0) * K + s)) t) := fun t ht m hm => by
          have hb1 := specNeg_entry_le hLi hLj ht m
          have hconv_eq : convZ K (fun r => (SA (i0 * K + r) : ℤ)) (fun s => (SB ((c - i0) * K + s) : ℤ)) m =
              (convN K (fun r => SA (i0 * K + r)) (fun s => SB ((c - i0) * K + s)) m : ℤ) := by
            unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
          have hb2 := convN_piece_le_full (SA := SA) (SB := SB) K i0 (c - i0) m
          have hlt : (fullConvN SA SB ((i0 + (c - i0)) * K + m) : ℤ) < 2 ^ (W - 1) := by
            rw [show i0 + (c - i0) = c by omega]; exact hGuard1 _ (by nlinarith)
          exact abs_lt.mp ((hb1.trans (hconv_eq ▸ Int.ofNat_le.mpr hb2)).trans_lt hlt) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
        have hneg := negConvI_lo_eq hW (has i0 hiA) (hbs (c - i0) hciB) hLi hLj
          (fun r hr => hSA _ (by nlinarith)) (fun s hs => hSB _ (by nlinarith)) hlo_bnd
        rw [← biasFast_eq (by omega) hK28', ← biasFast_eq (by omega) hK28] at hneg
        have hlo_enc : EncList W K (2 ^ d)
            ((negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (bs.getD (c - i0) [])).map (fun x => (splitChunkZ W K x).1))
            (negLoZ K as.length bs.length d F G c i0) := by
          refine ⟨by rw [List.length_map, hneg.1], fun t ht => ?_⟩
          have ht_len : t < (negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (bs.getD (c - i0) [])).length :=
            hneg.1.symm ▸ ht
          refine ⟨fun m hm => ?_, ?_⟩
          · change -(2 ^ (W - 1) : ℤ) ≤ _ ∧ _ < (2 ^ (W - 1) : ℤ)
            simp only [negLoZ, hiA, hic, hciB, and_self, ↓reduceIte]
            exact hlo_bnd t ht m hm
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some]
          have hget := hneg.2 t ht
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at hget
          rw [hget]
          exact congrArg (encZ W K) (funext fun m => by simp [negLoZ, hiA, hic, hciB])
        rw [hadd1]
        exact EncList_add hW hacc hlo_enc h1_in
      · exact EncList_congr hacc fun t _ m _ => by simp [negLoZ, h1]
    unfold chunkNegConvTermZ
    dsimp only
    by_cases h2 : i0 < as.length ∧ 0 < c ∧ i0 ≤ c - 1 ∧ c - 1 - i0 < bs.length
    · rw [if_pos h2]
      rcases h2 with ⟨hiA, hcpos, hic, hciB⟩
      have hneg := mk_negConv_enc i0 (c - 1 - i0) hiA hciB (c - 1) (by omega) (by omega)
      have hhi_enc : EncList W K (2 ^ d)
          ((negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (bs.getD (c - 1 - i0) [])).map (fun x => (splitChunkZ W K x).2))
          (negHiZ K as.length bs.length d F G c i0) := by
        refine ⟨by rw [List.length_map, hneg.1], fun t ht => ?_⟩
        have ht_len : t < (negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (bs.getD (c - 1 - i0) [])).length :=
          hneg.1.symm ▸ ht
        have hsp := splitChunkZ_eq hW (hneg.2 t ht).1
        refine ⟨fun m hm => ?_, ?_⟩
        · change -(2 ^ (W - 1) : ℤ) ≤ _ ∧ _ < (2 ^ (W - 1) : ℤ)
          simp only [negHiZ, hiA, hcpos, hic, hciB, and_self, ↓reduceIte]
          exact (hneg.2 t ht).1 (K + m) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some]
        have hget := (hneg.2 t ht).2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at hget
        rw [hget, hsp]
        exact congrArg (encZ W K) (funext fun m => by simp [negHiZ, hiA, hcpos, hic, hciB])
      have hadd : EncList W K (2 ^ d)
          (listAddZ (biasFast W K) acc1 ((negConvI (biasFast W K) (biasFast W (2 * K)) d (as.getD i0 []) (bs.getD (c - 1 - i0) [])).map (fun x => (splitChunkZ W K x).2)))
          (fun t m => (partialNegChunkZ K as.length bs.length d F G c i0 t m + negLoZ K as.length bs.length d F G c i0 t m) + negHiZ K as.length bs.length d F G c i0 t m) := by
        rw [hadd1]
        exact EncList_add hW hlo_step hhi_enc (fun t ht m hm => by
          have hb := h2_in t ht m hm
          have h2eq : (partialNegChunkZ K as.length bs.length d F G c i0 t m + negLoZ K as.length bs.length d F G c i0 t m) +
              negHiZ K as.length bs.length d F G c i0 t m =
              partialNegChunkZ K as.length bs.length d F G c (i0 + 1) t m := by
            unfold partialNegChunkZ; rw [Finset.sum_range_succ]; ring
          dsimp only
          rw [h2eq]; exact hb)
      exact EncList_congr hadd fun t _ m _ => by
        simp [partialNegChunkZ, Finset.sum_range_succ, add_assoc]
    · rw [if_neg h2]
      exact EncList_congr hlo_step fun t _ m _ => by
        unfold partialNegChunkZ negHiZ; rw [Finset.sum_range_succ, if_neg h2]; ring

theorem chunkNegConvRangeZ_range_eq {W K d : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as bs : List (List ℕ)} {F G : ℕ → ℕ → ℤ} {SA SB : ℕ → ℕ}
    (has : ∀ i < as.length, EncList W K (2 ^ d) (as.getD i []) (fun u r => F u (i * K + r)))
    (hbs : ∀ j < bs.length, EncList W K (2 ^ d) (bs.getD j []) (fun v s => G v (j * K + s)))
    (hFSA : ∀ x < as.length * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hGSB : ∀ y < bs.length * K, ∑ v ∈ range (2 ^ d), |G v y| ≤ (SB y : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → ∀ u < 2 ^ d, F u x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → ∀ v < 2 ^ d, G v y = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSB0 : ∀ y, bs.length * K ≤ y → SB y = 0)
    (hSA : ∀ x < as.length * K, (SA x : ℤ) < 2 ^ (W - 1))
    (hSB : ∀ y < bs.length * K, (SB y : ℤ) < 2 ^ (W - 1))
    {c cnt : ℕ} (hcnt : min as.length (c + 1) ≤ cnt)
    (hGuard : ∀ m < (c + 1) * K, (3 : ℤ) * (fullConvN SA SB m : ℤ) < 2 ^ (W - 1)) :
    EncList W K (2 ^ d)
      (chunkNegConvRangeZ W K d (biasFast W K) (biasFast W (2 * K)) c as bs 0 cnt (List.replicate (2 ^ d) (biasFast W K)))
      (fun t m => fullNegConv d F G t (c * K + m)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have hinit : EncList W K (2 ^ d) (List.replicate (2 ^ d) (biasFast W K))
      (partialNegChunkZ K as.length bs.length d F G c 0) := by
    refine ⟨List.length_replicate .., fun t ht => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos ht, Option.getD_some,
      biasFast_eq (by omega) hK28', bias_eq W K (by omega), encZ]
    refine ⟨fun m _ => ⟨by simp [partialNegChunkZ], by simp [partialNegChunkZ]⟩,
      pack_congr W K fun m _ => by
        simp only [partialNegChunkZ, Finset.sum_range_zero, Int.zero_add, zero_add]
        exact (Int.toNat_natCast (2 ^ (W - 1))).symm⟩
  have hres := chunkNegConvRangeZ_eq hW hK hK28 has hbs hFSA hGSB hSA0 hSB0 hSA hSB hGuard 0 cnt _ hinit
  refine EncList_congr hres fun t _ m hm => ?_
  rw [Nat.zero_add, fullNegConv_chunk hK hF0 hG0 t c m hm]
  have hsplit : partialNegChunkZ K as.length bs.length d F G c cnt t m =
      partialNegChunkZ K as.length bs.length d F G c (min as.length (c + 1)) t m := by
    unfold partialNegChunkZ
    rw [← Finset.sum_range_add_sum_Ico _ hcnt]
    have hz : ∑ i ∈ Finset.Ico (min as.length (c + 1)) cnt,
        (negLoZ K as.length bs.length d F G c i t m + negHiZ K as.length bs.length d F G c i t m) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hge := (Finset.mem_Ico.mp hi).1
        unfold negLoZ negHiZ
        rcases min_le_iff.mp hge with h | h
        · rw [if_neg (by omega), if_neg (by omega), add_zero]
        · rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [hz, add_zero]
  rw [hsplit]
  have hpadA : partialNegChunkZ K as.length bs.length d F G c (min as.length (c + 1)) t m =
      partialNegChunkZ K as.length bs.length d F G c as.length t m := by
    unfold partialNegChunkZ
    rw [← Finset.sum_range_add_sum_Ico _ (min_le_left as.length (c + 1))]
    have hz : ∑ i ∈ Finset.Ico (min as.length (c + 1)) as.length,
        (negLoZ K as.length bs.length d F G c i t m + negHiZ K as.length bs.length d F G c i t m) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hge := (Finset.mem_Ico.mp hi).1
        have hiA := (Finset.mem_Ico.mp hi).2
        unfold negLoZ negHiZ
        rcases min_le_iff.mp hge with h | h
        · omega
        · rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [hz, add_zero]
  rw [hpadA]
  unfold partialNegChunkZ
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiA := mem_range.mp hi
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold negLoZ
    by_cases h1 : i ≤ c ∧ c - i < bs.length
    · rw [if_pos ⟨hiA, h1⟩, Finset.sum_eq_single (c - i)]
      · rw [if_pos (by omega)]
      · intro j _ hne; rw [if_neg (by omega)]
      · intro hn; exact absurd (mem_range.mpr h1.2) hn
    · rw [if_neg (fun h => h1 h.2)]; symm; apply Finset.sum_eq_zero; intro j hj
      have hjB := mem_range.mp hj; rw [if_neg (by omega)]
  · unfold negHiZ
    by_cases h2 : 0 < c ∧ i ≤ c - 1 ∧ c - 1 - i < bs.length
    · rw [if_pos ⟨hiA, h2⟩, Finset.sum_eq_single (c - 1 - i)]
      · rw [if_pos (by omega)]
      · intro j _ hne; rw [if_neg (by omega)]
      · intro hn; exact absurd (mem_range.mpr h2.2.2) hn
    · rw [if_neg (fun h => h2 h.2)]; symm; apply Finset.sum_eq_zero; intro j hj
      have hjB := mem_range.mp hj; rw [if_neg (by omega)]


end Ap2PowCoordEngine
end
