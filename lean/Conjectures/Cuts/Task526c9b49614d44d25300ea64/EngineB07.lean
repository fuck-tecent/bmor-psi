import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB06

section
namespace Ap2PowCoordEngine
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse

theorem stage5_1D_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 b4 : List ℕ}
    (hb1 : BlockStage0 k σ 1 b1) (hb4 : BlockStage0 k σ 4 b4) :
    BlockStage0 k σ 5 (runStage5_0 k b1 b4) := by
  unfold runStage5_0 runStage5_0_of_co bindB
  dsimp only
  have c5d := coord_params_ok k hk 5 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  have hK5_eq : KStage k 5 = Kchunk k / 4 := by simp [KStage, stageStride]
  rw [hK5_eq] at c5d
  have hdvd64 : 64 ∣ Kchunk k := coord_K_dvd64 k hk
  have hdvd256 : 256 ∣ jBase k := coord_jB_dvd256 k hk
  have hK4_mul : 4 * (Kchunk k / 4) = Kchunk k := by omega
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hdim0 : coordDim 0 = 1 := rfl
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hlimS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4,
      nOutStage k 5 ≤ nOutStage k 4 ∧ nOutStage k 5 ≤ c1NumChunks k ∧
      limStage k 5 * 4 ≤ limStage k 4 ∧ limStage k 5 * 4 ≤ c1NumChunks k * Kchunk k := by decide
  obtain ⟨hn54, hn51, hl54, hl51⟩ := hn_le k hk
  let F1 := truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0)
  let F4 := truncFnZ (limStage k 4) (fwdBlock k σ 0 (resStageFn k 4) 0)
  have hF1_le : ∀ x, |F1 x| ≤ (2 ^ 28 : ℤ) := fun x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS1 0 (by simp [coordDim]) (limS k 1) x le_rfl).le
  have hF4_le : ∀ x, |F4 x| ≤ (2 ^ 28 : ℤ) := fun x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS4 0 (by simp [coordDim]) (limS k 4) x le_rfl).le
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb1_xs : ∀ c < b1.length, b1.getD c 0 = encZ 44 (2 ^ 2 * (Kchunk k / 4)) (fun j => F1 (c * (2 ^ 2 * (Kchunk k / 4)) + j)) := fun c hc => by
    have h := hb1.2 c (hb1.1 ▸ hc)
    rw [show (2 ^ 2 : ℕ) * (Kchunk k / 4) = Kchunk k by omega, ← hK1_eq]
    exact h
  have hb4_len : b4.length = nOutStage k 4 := hb4.1
  have hb4_xs : ∀ c < b4.length, b4.getD c 0 = encZ 44 (2 ^ 2 * (Kchunk k / 4)) (fun j => F4 (c * (2 ^ 2 * (Kchunk k / 4)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 2 : ℕ) * (Kchunk k / 4) = Kchunk k by omega]
    simpa only [hK4_eq, limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_4_tr := coarsenTruncListZ_sound (r := 2) (Kout := Kchunk k / 4) (lim := limStage k 5)
    (by decide) c5d.2.2.2.1 (by omega)
    (hle_n := by rw [← c5d.2.2.2.2.2 (by decide), hb4_len]; exact hn54)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF4_le x) hb4_xs
  have hb1_4_tr := coarsenTruncListZ_sound (r := 2) (Kout := Kchunk k / 4) (lim := limStage k 5)
    (by decide) c5d.2.2.2.1 (by omega)
    (hle_n := by rw [← c5d.2.2.2.2.2 (by decide), hb1_len]; exact hn51)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF1_le x) hb1_xs
  rw [show (2 ^ 2 : ℕ) = 4 from rfl] at hb4_4_tr hb1_4_tr
  rw [← c5d.2.2.2.2.2 (by decide)] at hb4_4_tr hb1_4_tr
  have hL5_SA : ∀ x < nOutStage k 5 * (Kchunk k / 4),
      |truncFnZ (limStage k 5) (coarsenFnZ 4 F4) x| ≤
        (truncFn (limStage k 5) (coarsenFn 4 (limStage k 4) (stageFn k 4)) x : ℤ) := fun x _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 4) hk (by decide) (by decide) ht0 (lim := limStage k 4) (s := 4) (limStage k 5) x
    simpa only [hdim0, range_one, sum_singleton] using this
  have hR5_SA : ∀ y < nOutStage k 5 * (Kchunk k / 4),
      |truncFnZ (limStage k 5) (coarsenFnZ 4 F1) y| ≤
        (truncFn (limStage k 5) (coarsenFn 4 (c1NumChunks k * Kchunk k) (stageFn k 1)) y : ℤ) := fun y _ => by
    dsimp only [F1]
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht0 (lim := limS k 1) (s := 4) (limStage k 5) y
    simpa only [hdim0, range_one, sum_singleton, limS, ↓reduceIte] using this
  have hSA5L_0 : ∀ x, nOutStage k 5 * (Kchunk k / 4) ≤ x → truncFn (limStage k 5) (coarsenFn 4 (limStage k 4) (stageFn k 4)) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c5d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 5))]
  have hSA5R_0 : ∀ y, nOutStage k 5 * (Kchunk k / 4) ≤ y → truncFn (limStage k 5) (coarsenFn 4 (c1NumChunks k * Kchunk k) (stageFn k 1)) y = 0 :=
    fun y hy => by simp [truncFn, if_neg (by have := c5d.2.2.2.2.1; simp [limS] at this; omega : ¬ (y < limStage k 5))]
  have hconv5 : ∀ m < limStage k 5, fwdBlock k σ 0 (resStageFn k 5) 0 m =
      fullConvZ (truncFnZ (limStage k 5) (coarsenFnZ 4 F4)) (truncFnZ (limStage k 5) (coarsenFnZ 4 F1)) m := by
    intro m hm
    have h := runBlock_conv_coarsen (σ := σ) (t := 0) (r := 1) (s := 4) hk ht0 hSupp
      (by decide) (by decide) (by decide) (dvd_trans (by decide : 4 ∣ 256) hdvd256) rfl hl54 hl51 0 (by simp [coordDim]) m hm
    simpa only [↓reduceIte] using h
  have hb5_step := stage_mul1D_gen (σ := σ) (p := 5)
    c5d.2.2.2.1 c5d.2.2.1 (c5d.2.2.2.2.2 (by decide))
    (hb4_4_tr.1 ▸ hb4_4_tr.2.1) (hb1_4_tr.1 ▸ hb1_4_tr.2.1)
    (hb4_4_tr.1 ▸ hL5_SA) (hb1_4_tr.1 ▸ hR5_SA)
    (hb4_4_tr.1 ▸ hb4_4_tr.2.2) (hb1_4_tr.1 ▸ hb1_4_tr.2.2)
    (hb4_4_tr.1 ▸ hSA5L_0) (hb1_4_tr.1 ▸ hSA5R_0)
    hconv5 (fun m hm => by
      have h := hb.raw_guard_lt 5 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK5_eq] using hm) (hraw_le 5 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨hb5_step.1, fun c hc => by rw [hK5_eq]; exact (hb5_step.2.1 c hc).2⟩

theorem stage6_1D_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b2 b4 : List ℕ}
    (hb2 : BlockStage0 k σ 2 b2) (hb4 : BlockStage0 k σ 4 b4) :
    BlockStage0 k σ 6 (runStage6_0 k b2 b4) := by
  unfold runStage6_0 runStage6_0_of_co bindB
  dsimp only
  have c6d := coord_params_ok k hk 6 (by decide)
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  have hK6_eq : KStage k 6 = Kchunk k / 16 := by simp [KStage, stageStride]
  rw [hK6_eq] at c6d
  have hdvd64 : 64 ∣ Kchunk k := coord_K_dvd64 k hk
  have hdvd256 : 256 ∣ jBase k := coord_jB_dvd256 k hk
  have hK4_16 : 16 * (Kchunk k / 16) = Kchunk k := by omega
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hdim0 : coordDim 0 = 1 := rfl
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hlimS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4,
      nOutStage k 6 ≤ nOutStage k 4 ∧ nOutStage k 6 ≤ nOutStage k 2 ∧
      limStage k 6 * 16 ≤ limStage k 4 ∧ limStage k 6 * 16 ≤ limStage k 2 := by decide
  obtain ⟨hn64, hn62, hl64, hl62⟩ := hn_le k hk
  let F2 := truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0)
  let F4 := truncFnZ (limStage k 4) (fwdBlock k σ 0 (resStageFn k 4) 0)
  have hF2_le : ∀ x, |F2 x| ≤ (2 ^ 28 : ℤ) := fun x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) x le_rfl).le
  have hF4_le : ∀ x, |F4 x| ≤ (2 ^ 28 : ℤ) := fun x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS4 0 (by simp [coordDim]) (limS k 4) x le_rfl).le
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hb2_xs : ∀ c < b2.length, b2.getD c 0 = encZ 44 (2 ^ 4 * (Kchunk k / 16)) (fun j => F2 (c * (2 ^ 4 * (Kchunk k / 16)) + j)) := fun c hc => by
    have h := hb2.2 c (hb2_len ▸ hc)
    rw [show (2 ^ 4 : ℕ) * (Kchunk k / 16) = Kchunk k by omega]
    simpa only [hK2_eq, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_len : b4.length = nOutStage k 4 := hb4.1
  have hb4_xs : ∀ c < b4.length, b4.getD c 0 = encZ 44 (2 ^ 4 * (Kchunk k / 16)) (fun j => F4 (c * (2 ^ 4 * (Kchunk k / 16)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 4 : ℕ) * (Kchunk k / 16) = Kchunk k by omega]
    simpa only [hK4_eq, limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hK6_28 : 2 ^ (4 - 1) * (Kchunk k / 16) < 2 ^ 28 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hb4_16_tr := coarsenTruncListZ_sound (r := 4) (Kout := Kchunk k / 16) (lim := limStage k 6)
    (by decide) c6d.2.2.2.1 hK6_28
    (hle_n := by rw [← c6d.2.2.2.2.2 (by decide), hb4_len]; exact hn64)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF4_le x) hb4_xs
  have hb2_16_tr := coarsenTruncListZ_sound (r := 4) (Kout := Kchunk k / 16) (lim := limStage k 6)
    (by decide) c6d.2.2.2.1 hK6_28
    (hle_n := by rw [← c6d.2.2.2.2.2 (by decide), hb2_len]; exact hn62)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF2_le x) hb2_xs
  rw [show (2 ^ 4 : ℕ) = 16 from rfl] at hb4_16_tr hb2_16_tr
  rw [← c6d.2.2.2.2.2 (by decide)] at hb4_16_tr hb2_16_tr
  have hL6_SA : ∀ x < nOutStage k 6 * (Kchunk k / 16),
      |truncFnZ (limStage k 6) (coarsenFnZ 16 F4) x| ≤
        (truncFn (limStage k 6) (coarsenFn 16 (limStage k 4) (stageFn k 4)) x : ℤ) := fun x _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 4) hk (by decide) (by decide) ht0 (lim := limStage k 4) (s := 16) (limStage k 6) x
    simpa only [hdim0, range_one, sum_singleton] using this
  have hR6_SA : ∀ y < nOutStage k 6 * (Kchunk k / 16),
      |truncFnZ (limStage k 6) (coarsenFnZ 16 F2) y| ≤
        (truncFn (limStage k 6) (coarsenFn 16 (limStage k 2) (stageFn k 2)) y : ℤ) := fun y _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht0 (lim := limStage k 2) (s := 16) (limStage k 6) y
    simpa only [hdim0, range_one, sum_singleton] using this
  have hSA6L_0 : ∀ x, nOutStage k 6 * (Kchunk k / 16) ≤ x → truncFn (limStage k 6) (coarsenFn 16 (limStage k 4) (stageFn k 4)) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c6d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 6))]
  have hSA6R_0 : ∀ y, nOutStage k 6 * (Kchunk k / 16) ≤ y → truncFn (limStage k 6) (coarsenFn 16 (limStage k 2) (stageFn k 2)) y = 0 :=
    fun y hy => by simp [truncFn, if_neg (by have := c6d.2.2.2.2.1; simp [limS] at this; omega : ¬ (y < limStage k 6))]
  have hconv6 : ∀ m < limStage k 6, fwdBlock k σ 0 (resStageFn k 6) 0 m =
      fullConvZ (truncFnZ (limStage k 6) (coarsenFnZ 16 F4)) (truncFnZ (limStage k 6) (coarsenFnZ 16 F2)) m := by
    intro m hm
    have h := runBlock_conv_coarsen (σ := σ) (t := 0) (r := 2) (s := 16) hk ht0 hSupp
      (by decide) (by decide) (by decide) (dvd_trans (by decide : 16 ∣ 256) hdvd256) rfl hl64 hl62 0 (by simp [coordDim]) m hm
    simpa only [↓reduceIte, limS, show (2 : ℕ) ≠ 1 by decide] using h
  have hb6_step := stage_mul1D_gen (σ := σ) (p := 6)
    c6d.2.2.2.1 c6d.2.2.1 (c6d.2.2.2.2.2 (by decide))
    (hb4_16_tr.1 ▸ hb4_16_tr.2.1) (hb2_16_tr.1 ▸ hb2_16_tr.2.1)
    (hb4_16_tr.1 ▸ hL6_SA) (hb2_16_tr.1 ▸ hR6_SA)
    (hb4_16_tr.1 ▸ hb4_16_tr.2.2) (hb2_16_tr.1 ▸ hb2_16_tr.2.2)
    (hb4_16_tr.1 ▸ hSA6L_0) (hb2_16_tr.1 ▸ hSA6R_0)
    hconv6 (fun m hm => by
      have h := hb.raw_guard_lt 6 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK6_eq] using hm) (hraw_le 6 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨hb6_step.1, fun c hc => by rw [hK6_eq]; exact (hb6_step.2.1 c hc).2⟩

theorem stage7_1D_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b3 b4 : List ℕ}
    (hb3 : BlockStage0 k σ 3 b3) (hb4 : BlockStage0 k σ 4 b4) :
    BlockStage0 k σ 7 (runStage7_0 k b3 b4) := by
  unfold runStage7_0 runStage7_0_of_co bindB
  dsimp only
  have c7d := coord_params_ok k hk 7 (by decide)
  have hK3_eq : KStage k 3 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  have hK7_eq : KStage k 7 = Kchunk k / 64 := by simp [KStage, stageStride]
  rw [hK7_eq] at c7d
  have hdvd64 : 64 ∣ Kchunk k := coord_K_dvd64 k hk
  have hdvd256 : 256 ∣ jBase k := coord_jB_dvd256 k hk
  have hK4_64 : 64 * (Kchunk k / 64) = Kchunk k := by omega
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hdim0 : coordDim 0 = 1 := rfl
  have hlimS3 : ∀ m < limS k 3, stageFn k 3 m < 2 ^ 28 := fun m hm => hb.stage_lt 3 (by decide) m hm
  have hlimS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4,
      nOutStage k 7 ≤ nOutStage k 4 ∧ nOutStage k 7 ≤ nOutStage k 3 ∧
      limStage k 7 * 64 ≤ limStage k 4 ∧ limStage k 7 * 64 ≤ limStage k 3 := by decide
  obtain ⟨hn74, hn73, hl74, hl73⟩ := hn_le k hk
  let F3 := truncFnZ (limStage k 3) (fwdBlock k σ 0 (resStageFn k 3) 0)
  let F4 := truncFnZ (limStage k 4) (fwdBlock k σ 0 (resStageFn k 4) 0)
  have hF3_le : ∀ x, |F3 x| ≤ (2 ^ 28 : ℤ) := fun x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS3 0 (by simp [coordDim]) (limS k 3) x le_rfl).le
  have hF4_le : ∀ x, |F4 x| ≤ (2 ^ 28 : ℤ) := fun x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS4 0 (by simp [coordDim]) (limS k 4) x le_rfl).le
  have hb3_len : b3.length = nOutStage k 3 := hb3.1
  have hb3_xs : ∀ c < b3.length, b3.getD c 0 = encZ 44 (2 ^ 6 * (Kchunk k / 64)) (fun j => F3 (c * (2 ^ 6 * (Kchunk k / 64)) + j)) := fun c hc => by
    have h := hb3.2 c (hb3_len ▸ hc)
    rw [show (2 ^ 6 : ℕ) * (Kchunk k / 64) = Kchunk k by omega]
    simpa only [hK3_eq, limS, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_len : b4.length = nOutStage k 4 := hb4.1
  have hb4_xs : ∀ c < b4.length, b4.getD c 0 = encZ 44 (2 ^ 6 * (Kchunk k / 64)) (fun j => F4 (c * (2 ^ 6 * (Kchunk k / 64)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 6 : ℕ) * (Kchunk k / 64) = Kchunk k by omega]
    simpa only [hK4_eq, limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hK7_28 : 2 ^ (6 - 1) * (Kchunk k / 64) < 2 ^ 28 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hb4_64_tr := coarsenTruncListZ_sound (r := 6) (Kout := Kchunk k / 64) (lim := limStage k 7)
    (by decide) c7d.2.2.2.1 hK7_28
    (hle_n := by rw [← c7d.2.2.2.2.2 (by decide), hb4_len]; exact hn74)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF4_le x) hb4_xs
  have hb3_64_tr := coarsenTruncListZ_sound (r := 6) (Kout := Kchunk k / 64) (lim := limStage k 7)
    (by decide) c7d.2.2.2.1 hK7_28
    (hle_n := by rw [← c7d.2.2.2.2.2 (by decide), hb3_len]; exact hn73)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun x _ => hF3_le x) hb3_xs
  rw [show (2 ^ 6 : ℕ) = 64 from rfl] at hb4_64_tr hb3_64_tr
  rw [← c7d.2.2.2.2.2 (by decide)] at hb4_64_tr hb3_64_tr
  have hL7_SA : ∀ x < nOutStage k 7 * (Kchunk k / 64),
      |truncFnZ (limStage k 7) (coarsenFnZ 64 F4) x| ≤
        (truncFn (limStage k 7) (coarsenFn 64 (limStage k 4) (stageFn k 4)) x : ℤ) := fun x _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 4) hk (by decide) (by decide) ht0 (lim := limStage k 4) (s := 64) (limStage k 7) x
    simpa only [hdim0, range_one, sum_singleton] using this
  have hR7_SA : ∀ y < nOutStage k 7 * (Kchunk k / 64),
      |truncFnZ (limStage k 7) (coarsenFnZ 64 F3) y| ≤
        (truncFn (limStage k 7) (coarsenFn 64 (limStage k 3) (stageFn k 3)) y : ℤ) := fun y _ => by
    have := coarsen_truncBlk_L1_le (σ := σ) (r := 3) hk (by decide) (by decide) ht0 (lim := limStage k 3) (s := 64) (limStage k 7) y
    simpa only [hdim0, range_one, sum_singleton] using this
  have hSA7L_0 : ∀ x, nOutStage k 7 * (Kchunk k / 64) ≤ x → truncFn (limStage k 7) (coarsenFn 64 (limStage k 4) (stageFn k 4)) x = 0 :=
    fun x hx => by simp [truncFn, if_neg (by have := c7d.2.2.2.2.1; simp [limS] at this; omega : ¬ (x < limStage k 7))]
  have hSA7R_0 : ∀ y, nOutStage k 7 * (Kchunk k / 64) ≤ y → truncFn (limStage k 7) (coarsenFn 64 (limStage k 3) (stageFn k 3)) y = 0 :=
    fun y hy => by simp [truncFn, if_neg (by have := c7d.2.2.2.2.1; simp [limS] at this; omega : ¬ (y < limStage k 7))]
  have hconv7 : ∀ m < limStage k 7, fwdBlock k σ 0 (resStageFn k 7) 0 m =
      fullConvZ (truncFnZ (limStage k 7) (coarsenFnZ 64 F4)) (truncFnZ (limStage k 7) (coarsenFnZ 64 F3)) m := by
    intro m hm
    have h := runBlock_conv_coarsen (σ := σ) (t := 0) (r := 3) (s := 64) hk ht0 hSupp
      (by decide) (by decide) (by decide) (dvd_trans (by decide : 64 ∣ 256) hdvd256) rfl hl74 hl73 0 (by simp [coordDim]) m hm
    simpa only [↓reduceIte, limS, show (3 : ℕ) ≠ 1 by decide] using h
  have hb7_step := stage_mul1D_gen (σ := σ) (p := 7)
    c7d.2.2.2.1 c7d.2.2.1 (c7d.2.2.2.2.2 (by decide))
    (hb4_64_tr.1 ▸ hb4_64_tr.2.1) (hb3_64_tr.1 ▸ hb3_64_tr.2.1)
    (hb4_64_tr.1 ▸ hL7_SA) (hb3_64_tr.1 ▸ hR7_SA)
    (hb4_64_tr.1 ▸ hb4_64_tr.2.2) (hb3_64_tr.1 ▸ hb3_64_tr.2.2)
    (hb4_64_tr.1 ▸ hSA7L_0) (hb3_64_tr.1 ▸ hSA7R_0)
    hconv7 (fun m hm => by
      have h := hb.raw_guard_lt 7 (by decide) m (Nat.lt_of_lt_of_le (by simpa only [hK7_eq] using hm) (hraw_le 7 (by decide)))
      simpa only [stageRawFn] using h)
  exact ⟨hb7_step.1, fun c hc => by rw [hK7_eq]; exact (hb7_step.2.1 c hc).2⟩

theorem stage5_1D_of_co_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 b4 b1_4 b4_4 : List ℕ}
    (hb1 : BlockStage0 k σ 1 b1) (hb4 : BlockStage0 k σ 4 b4)
    (h1co : b1_4 = coarsenTruncListZ 2 44 (Kchunk k / 4) (limStage k 5) b1)
    (h4co : b4_4 = coarsenTruncListZ 2 44 (Kchunk k / 4) (limStage k 5) b4) :
    BlockStage0 k σ 5 (runStage5_0_of_co k b1_4 b4_4) := by
  rw [h1co, h4co]
  exact stage5_1D_sound hk hSupp hb hb1 hb4

theorem stage6_1D_of_co_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b2 b4 b2_16 b4_16 : List ℕ}
    (hb2 : BlockStage0 k σ 2 b2) (hb4 : BlockStage0 k σ 4 b4)
    (h2co : b2_16 = coarsenTruncListZ 4 44 (Kchunk k / 16) (limStage k 6) b2)
    (h4co : b4_16 = coarsenTruncListZ 4 44 (Kchunk k / 16) (limStage k 6) b4) :
    BlockStage0 k σ 6 (runStage6_0_of_co k b2_16 b4_16) := by
  rw [h2co, h4co]
  exact stage6_1D_sound hk hSupp hb hb2 hb4

theorem stage7_1D_of_co_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b3 b4 b3_64 b4_64 : List ℕ}
    (hb3 : BlockStage0 k σ 3 b3) (hb4 : BlockStage0 k σ 4 b4)
    (h3co : b3_64 = coarsenTruncListZ 6 44 (Kchunk k / 64) (limStage k 7) b3)
    (h4co : b4_64 = coarsenTruncListZ 6 44 (Kchunk k / 64) (limStage k 7) b4) :
    BlockStage0 k σ 7 (runStage7_0_of_co k b3_64 b4_64) := by
  rw [h3co, h4co]
  exact stage7_1D_sound hk hSupp hb hb3 hb4

theorem s8FromB4_of_co_sound {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b4 : List ℕ} (hb4 : BlockStage0 k 0 4 b4)
    {b4_256_0 : ℕ}
    (hb4_256 : b4_256_0 = coarsenTruncChunkZ 8 44 (Kchunk k / 256) (limStage k 8) 0 (b4.getD 0 0)) :
    s8FromB4_of_co k b4_256_0 =
      packed 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) i) := by
  have hpos : 0 < min b4.length (nChunks (Kchunk k / 256) (limStage k 8)) := by
    have hn : nChunks (Kchunk k / 256) (limStage k 8) = 1 ∧
        nChunks (Kchunk k / 256) (limStage k 8) ≤ nOutStage k 4 := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    have hlen : b4.length = nOutStage k 4 := hb4.1
    omega
  have hco : (coarsenTruncListZ 8 44 (Kchunk k / 256) (limStage k 8) b4).getD 0 0 = b4_256_0 := by
    rw [hb4_256]
    unfold coarsenTruncListZ coarsenTruncChunkZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpos, Option.map_some, Option.getD_some]
  have heq : s8FromB4_of_co k b4_256_0 = s8FromB4 k b4 := by
    unfold s8FromB4_of_co s8FromB4
    dsimp only
    rw [hco]
  rw [heq]
  exact s8FromB4_sound hk hSupp hb hb4

theorem stage5Vec_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 b4 : List (List ℕ)}
    (hb1 : BlockStagePos k σ t 1 b1) (hb4 : BlockStagePos k σ t 4 b4) :
    BlockStagePos k σ t 5 (runStage5_pos k t b1 b4) := by
  unfold runStage5_pos runStage5_pos_of_co bindB
  dsimp only
  have c5d := coord_params_ok k hk 5 (by decide)
  have hK1_eq : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  have hK5_eq : KStage k 5 = Kchunk k / 4 := by simp [KStage, stageStride]
  rw [hK5_eq] at c5d
  have hdvd64 : 64 ∣ Kchunk k := coord_K_dvd64 k hk
  have hdvd256 : 256 ∣ jBase k := coord_jB_dvd256 k hk
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hlimS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4,
      nOutStage k 5 ≤ nOutStage k 4 ∧ nOutStage k 5 ≤ c1NumChunks k ∧
      limStage k 5 * 4 ≤ limStage k 4 ∧ limStage k 5 * 4 ≤ c1NumChunks k * Kchunk k := by decide
  obtain ⟨hn54, hn51, hl54, hl51⟩ := hn_le k hk
  let F1 := fun u x => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) x
  let F4 := fun u x => truncFnZ (limStage k 4) (fwdBlock k σ t (resStageFn k 4) u) x
  have hF1_le : ∀ u < 2 ^ (t - 1), ∀ x, |F1 u x| ≤ (2 ^ 28 : ℤ) := fun u hu x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hlimS1 u (hdim ▸ hu) (limS k 1) x le_rfl).le
  have hF4_le : ∀ u < 2 ^ (t - 1), ∀ x, |F4 u x| ≤ (2 ^ 28 : ℤ) := fun u hu x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hlimS4 u (hdim ▸ hu) (limS k 4) x le_rfl).le
  have hb1_len : b1.length = c1NumChunks k := by simpa only [nOutStage, ↓reduceIte] using hb1.1
  have hb1_xs : ∀ c < b1.length, EncList 44 (2 ^ 2 * (Kchunk k / 4)) (2 ^ (t - 1)) (b1.getD c [])
      (fun u j => F1 u (c * (2 ^ 2 * (Kchunk k / 4)) + j)) := fun c hc => by
    have h := hb1.2 c (hb1.1 ▸ hc)
    rw [show (2 ^ 2 : ℕ) * (Kchunk k / 4) = Kchunk k by omega, ← hK1_eq, ← hdim]
    exact h
  have hb4_len : b4.length = nOutStage k 4 := hb4.1
  have hb4_xs : ∀ c < b4.length, EncList 44 (2 ^ 2 * (Kchunk k / 4)) (2 ^ (t - 1)) (b4.getD c [])
      (fun u j => F4 u (c * (2 ^ 2 * (Kchunk k / 4)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 2 : ℕ) * (Kchunk k / 4) = Kchunk k by omega]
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
  have hb1_4_tr := coarsenTruncVecZ_sound (r := 2) (d := t - 1) (Kout := Kchunk k / 4) (lim := limStage k 5)
    (by decide) c5d.2.2.2.1 (by omega)
    (hle_n := by rw [← c5d.2.2.2.2.2 (by decide), hb1_len]; exact hn51)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF1_le u hu x) hb1_xs
  rw [show (2 ^ 2 : ℕ) = 4 from rfl] at hb4_4_tr hb1_4_tr
  have h4_4 := mk_vec_0 hb4_4_tr
  have h1_4 := mk_vec_0 hb1_4_tr
  rw [← c5d.2.2.2.2.2 (by decide)] at h4_4 h1_4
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
  exact ⟨hb5_step.1, fun c hc => by rw [hK5_eq, hdim]; exact hb5_step.2.1 c hc⟩

theorem stage6Vec_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b2 b4 : List (List ℕ)}
    (hb2 : BlockStagePos k σ t 2 b2) (hb4 : BlockStagePos k σ t 4 b4) :
    BlockStagePos k σ t 6 (runStage6_pos k t b2 b4) := by
  unfold runStage6_pos runStage6_pos_of_co bindB
  dsimp only
  have c6d := coord_params_ok k hk 6 (by decide)
  have hK2_eq : KStage k 2 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  have hK6_eq : KStage k 6 = Kchunk k / 16 := by simp [KStage, stageStride]
  rw [hK6_eq] at c6d
  have hdvd64 : 64 ∣ Kchunk k := coord_K_dvd64 k hk
  have hdvd256 : 256 ∣ jBase k := coord_jB_dvd256 k hk
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hlimS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4,
      nOutStage k 6 ≤ nOutStage k 4 ∧ nOutStage k 6 ≤ nOutStage k 2 ∧
      limStage k 6 * 16 ≤ limStage k 4 ∧ limStage k 6 * 16 ≤ limStage k 2 := by decide
  obtain ⟨hn64, hn62, hl64, hl62⟩ := hn_le k hk
  let F2 := fun u x => truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u) x
  let F4 := fun u x => truncFnZ (limStage k 4) (fwdBlock k σ t (resStageFn k 4) u) x
  have hF2_le : ∀ u < 2 ^ (t - 1), ∀ x, |F2 u x| ≤ (2 ^ 28 : ℤ) := fun u hu x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hlimS2 u (hdim ▸ hu) (limS k 2) x le_rfl).le
  have hF4_le : ∀ u < 2 ^ (t - 1), ∀ x, |F4 u x| ≤ (2 ^ 28 : ℤ) := fun u hu x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hlimS4 u (hdim ▸ hu) (limS k 4) x le_rfl).le
  have hb2_len : b2.length = nOutStage k 2 := hb2.1
  have hb2_xs : ∀ c < b2.length, EncList 44 (2 ^ 4 * (Kchunk k / 16)) (2 ^ (t - 1)) (b2.getD c [])
      (fun u j => F2 u (c * (2 ^ 4 * (Kchunk k / 16)) + j)) := fun c hc => by
    have h := hb2.2 c (hb2_len ▸ hc)
    rw [show (2 ^ 4 : ℕ) * (Kchunk k / 16) = Kchunk k by omega]
    simpa only [hK2_eq, hdim, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_len : b4.length = nOutStage k 4 := hb4.1
  have hb4_xs : ∀ c < b4.length, EncList 44 (2 ^ 4 * (Kchunk k / 16)) (2 ^ (t - 1)) (b4.getD c [])
      (fun u j => F4 u (c * (2 ^ 4 * (Kchunk k / 16)) + j)) := fun c hc => by
    have h := hb4.2 c (hb4_len ▸ hc)
    rw [show (2 ^ 4 : ℕ) * (Kchunk k / 16) = Kchunk k by omega]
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
  have hK6_28 : 2 ^ (4 - 1) * (Kchunk k / 16) < 2 ^ 28 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hb4_16_tr := coarsenTruncVecZ_sound (r := 4) (d := t - 1) (Kout := Kchunk k / 16) (lim := limStage k 6)
    (by decide) c6d.2.2.2.1 hK6_28
    (hle_n := by rw [← c6d.2.2.2.2.2 (by decide), hb4_len]; exact hn64)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF4_le u hu x) hb4_xs
  have hb2_16_tr := coarsenTruncVecZ_sound (r := 4) (d := t - 1) (Kout := Kchunk k / 16) (lim := limStage k 6)
    (by decide) c6d.2.2.2.1 hK6_28
    (hle_n := by rw [← c6d.2.2.2.2.2 (by decide), hb2_len]; exact hn62)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF2_le u hu x) hb2_xs
  rw [show (2 ^ 4 : ℕ) = 16 from rfl] at hb4_16_tr hb2_16_tr
  have h4_16 := mk_vec_0 hb4_16_tr
  have h2_16 := mk_vec_0 hb2_16_tr
  rw [← c6d.2.2.2.2.2 (by decide)] at h4_16 h2_16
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
  exact ⟨hb6_step.1, fun c hc => by rw [hK6_eq, hdim]; exact hb6_step.2.1 c hc⟩

theorem stage7Vec_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b3 b4 : List (List ℕ)}
    (hb3 : BlockStagePos k σ t 3 b3) (hb4 : BlockStagePos k σ t 4 b4) :
    BlockStagePos k σ t 7 (runStage7_pos k t b3 b4) := by
  unfold runStage7_pos runStage7_pos_of_co bindB
  dsimp only
  have c7d := coord_params_ok k hk 7 (by decide)
  have hK3_eq : KStage k 3 = Kchunk k := by simp [KStage, stageStride]
  have hK4_eq : KStage k 4 = Kchunk k := by simp [KStage, stageStride]
  have hK7_eq : KStage k 7 = Kchunk k / 64 := by simp [KStage, stageStride]
  rw [hK7_eq] at c7d
  have hdvd64 : 64 ∣ Kchunk k := coord_K_dvd64 k hk
  have hdvd256 : 256 ∣ jBase k := coord_jB_dvd256 k hk
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hlimS3 : ∀ m < limS k 3, stageFn k 3 m < 2 ^ 28 := fun m hm => hb.stage_lt 3 (by decide) m hm
  have hlimS4 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hraw_le := nOut_le_rawGuard k hk
  have hn_le : ∀ k ≤ 4,
      nOutStage k 7 ≤ nOutStage k 4 ∧ nOutStage k 7 ≤ nOutStage k 3 ∧
      limStage k 7 * 64 ≤ limStage k 4 ∧ limStage k 7 * 64 ≤ limStage k 3 := by decide
  obtain ⟨hn74, hn73, hl74, hl73⟩ := hn_le k hk
  let F3 := fun u x => truncFnZ (limStage k 3) (fwdBlock k σ t (resStageFn k 3) u) x
  let F4 := fun u x => truncFnZ (limStage k 4) (fwdBlock k σ t (resStageFn k 4) u) x
  have hF3_le : ∀ u < 2 ^ (t - 1), ∀ x, |F3 u x| ≤ (2 ^ 28 : ℤ) := fun u hu x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hlimS3 u (hdim ▸ hu) (limS k 3) x le_rfl).le
  have hF4_le : ∀ u < 2 ^ (t - 1), ∀ x, |F4 u x| ≤ (2 ^ 28 : ℤ) := fun u hu x =>
    (stage_entry_lt28 hk (by decide) (by decide) ht hlimS4 u (hdim ▸ hu) (limS k 4) x le_rfl).le
  have hb3_len : b3.length = nOutStage k 3 := hb3.1
  have hb3_xs : ∀ c < b3.length, EncList 44 (2 ^ 6 * (Kchunk k / 64)) (2 ^ (t - 1)) (b3.getD c [])
      (fun u j => F3 u (c * (2 ^ 6 * (Kchunk k / 64)) + j)) := fun c hc => by
    have h := hb3.2 c (hb3_len ▸ hc)
    rw [show (2 ^ 6 : ℕ) * (Kchunk k / 64) = Kchunk k by omega]
    simpa only [hK3_eq, hdim, limS, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] using h
  have hb4_len : b4.length = nOutStage k 4 := hb4.1
  have hb4_xs : ∀ c < b4.length, EncList 44 (2 ^ 6 * (Kchunk k / 64)) (2 ^ (t - 1)) (b4.getD c [])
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
  have hK7_28 : 2 ^ (6 - 1) * (Kchunk k / 64) < 2 ^ 28 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hb4_64_tr := coarsenTruncVecZ_sound (r := 6) (d := t - 1) (Kout := Kchunk k / 64) (lim := limStage k 7)
    (by decide) c7d.2.2.2.1 hK7_28
    (hle_n := by rw [← c7d.2.2.2.2.2 (by decide), hb4_len]; exact hn74)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF4_le u hu x) hb4_xs
  have hb3_64_tr := coarsenTruncVecZ_sound (r := 6) (d := t - 1) (Kout := Kchunk k / 64) (lim := limStage k 7)
    (by decide) c7d.2.2.2.1 hK7_28
    (hle_n := by rw [← c7d.2.2.2.2.2 (by decide), hb3_len]; exact hn73)
    (B := 2 ^ 28) (by norm_num) (by norm_num) (fun u hu x _ => hF3_le u hu x) hb3_xs
  rw [show (2 ^ 6 : ℕ) = 64 from rfl] at hb4_64_tr hb3_64_tr
  have h4_64 := mk_vec_0 hb4_64_tr
  have h3_64 := mk_vec_0 hb3_64_tr
  rw [← c7d.2.2.2.2.2 (by decide)] at h4_64 h3_64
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
  exact ⟨hb7_step.1, fun c hc => by rw [hK7_eq, hdim]; exact hb7_step.2.1 c hc⟩

theorem stage5Vec_of_co_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 b4 b1_4 b4_4 : List (List ℕ)}
    (hb1 : BlockStagePos k σ t 1 b1) (hb4 : BlockStagePos k σ t 4 b4)
    (h1co : b1_4 = coarsenTruncVecZ 2 44 (Kchunk k / 4) (limStage k 5) b1)
    (h4co : b4_4 = coarsenTruncVecZ 2 44 (Kchunk k / 4) (limStage k 5) b4) :
    BlockStagePos k σ t 5 (runStage5_pos_of_co k t b1_4 b4_4) := by
  rw [h1co, h4co]
  exact stage5Vec_sound hk ht1 ht hSupp hb hb1 hb4

theorem stage6Vec_of_co_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b2 b4 b2_16 b4_16 : List (List ℕ)}
    (hb2 : BlockStagePos k σ t 2 b2) (hb4 : BlockStagePos k σ t 4 b4)
    (h2co : b2_16 = coarsenTruncVecZ 4 44 (Kchunk k / 16) (limStage k 6) b2)
    (h4co : b4_16 = coarsenTruncVecZ 4 44 (Kchunk k / 16) (limStage k 6) b4) :
    BlockStagePos k σ t 6 (runStage6_pos_of_co k t b2_16 b4_16) := by
  rw [h2co, h4co]
  exact stage6Vec_sound hk ht1 ht hSupp hb hb2 hb4

theorem stage7Vec_of_co_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b3 b4 b3_64 b4_64 : List (List ℕ)}
    (hb3 : BlockStagePos k σ t 3 b3) (hb4 : BlockStagePos k σ t 4 b4)
    (h3co : b3_64 = coarsenTruncVecZ 6 44 (Kchunk k / 64) (limStage k 7) b3)
    (h4co : b4_64 = coarsenTruncVecZ 6 44 (Kchunk k / 64) (limStage k 7) b4) :
    BlockStagePos k σ t 7 (runStage7_pos_of_co k t b3_64 b4_64) := by
  rw [h3co, h4co]
  exact stage7Vec_sound hk ht1 ht hSupp hb hb3 hb4

-- =====================================================================
-- 0. General `packed` & `encZ` splitting helpers
-- =====================================================================

private theorem packed_shr_eq {w a b : ℕ} {g : ℕ → ℕ} (hg : Fits w a g) :
    packed w (a + b) g >>> (w * a) = packed w b (fun j => g (a + j)) := by
  have hlt : word (2 ^ w) a g < 2 ^ (w * a) := packed_lt w a g hg
  have hsp := Ap2PowWords.split (2 ^ w) a b g
  rw [Nat.shiftRight_eq_div_pow]
  change word (2 ^ w) (a + b) g / 2 ^ (w * a) = _
  rw [hsp, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
    Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlt), Nat.zero_add]

private theorem packed_mod_shl_eq {w a b : ℕ} {g : ℕ → ℕ} (hg : Fits w a g) :
    packed w (a + b) g - ((packed w (a + b) g >>> (w * a)) <<< (w * a)) = packed w a g := by
  rw [packed_shr_eq hg, Nat.shiftLeft_eq]
  have hsp := Ap2PowWords.split (2 ^ w) a b g
  change word (2 ^ w) (a + b) g - word (2 ^ w) b (fun j => g (a + j)) * 2 ^ (w * a) = _
  rw [hsp, pow_mul, Nat.mul_comm ((2 ^ w) ^ a), Nat.add_sub_cancel]

private theorem packed_join_eq (w a b : ℕ) (g : ℕ → ℕ) :
    packed w a g + (packed w b (fun j => g (a + j)) <<< (w * a)) = packed w (a + b) g := by
  rw [Nat.shiftLeft_eq, pow_mul]
  change word (2 ^ w) a g + word (2 ^ w) b (fun j => g (a + j)) * (2 ^ w) ^ a = word (2 ^ w) (a + b) g
  rw [Ap2PowWords.split (2 ^ w) a b g, Nat.mul_comm ((2 ^ w) ^ a)]

private theorem encZ_shr_eq {W a b : ℕ} (hW : 2 ≤ W) {f : ℕ → ℤ} (hf : ∀ i < a, |f i| < (2 ^ (W - 1) : ℤ)) :
    encZ W (a + b) f >>> (W * a) = encZ W b (fun j => f (a + j)) := by
  have hfa : InBounds W a f := fun i hi => abs_lt.mp (hf i hi) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  exact packed_shr_eq (encZ_fits hW hfa)

private theorem encZ_low_eq {W a b : ℕ} (hW : 2 ≤ W) {f : ℕ → ℤ} (hf : ∀ i < a, |f i| < (2 ^ (W - 1) : ℤ)) :
    encZ W (a + b) f - ((encZ W (a + b) f >>> (W * a)) <<< (W * a)) = encZ W a f := by
  have hfa : InBounds W a f := fun i hi => abs_lt.mp (hf i hi) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  exact packed_mod_shl_eq (encZ_fits hW hfa)

private theorem encZ_join_eq (W a b : ℕ) (f : ℕ → ℤ) :
    encZ W a f + (encZ W b (fun j => f (a + j)) <<< (W * a)) = encZ W (a + b) f :=
  packed_join_eq W a b _

private theorem encZ_congr {W n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) :
    encZ W n f = encZ W n g :=
  pack_congr W n fun i hi => by rw [h i hi]

-- =====================================================================
-- 2. L2-cache Block 44->30 Compaction
-- =====================================================================

def steps44to30_16k_raw : {s : List (ℕ × ℕ) // s = buildCompactSteps 44 30 (buildReps 14 (44 <<< 14) 1 [])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

def compactFullBlocks (wIn wOut L : ℕ) (steps : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 0
  | _, 1, x => applyCompactSteps steps x
  | 0, _, x => applyCompactSteps steps x
  | fuel + 1, n, x =>
    let nLo := n / 2
    let nHi := n - nLo
    let shIn := wIn * (nLo * L)
    let hi := x >>> shIn
    let lo := x - (hi <<< shIn)
    compactFullBlocks wIn wOut L steps fuel nLo lo + (compactFullBlocks wIn wOut L steps fuel nHi hi <<< (wOut * (nLo * L)))

def compactFast44to30 (take x : ℕ) : ℕ :=
  let L := 16384
  let nFull := take / L
  let rem := take % L
  let fullIn := 44 * (nFull * L)
  let xFull := x - ((x >>> fullIn) <<< fullIn)
  let cFull := compactFullBlocks 44 30 L steps44to30_16k_raw.1 (Nat.log2 nFull + 1) nFull xFull
  if rem = 0 then cFull
  else
    let xRem := x >>> fullIn
    let cRem := compactV2 (Nat.log2 rem + 1) 44 30 xRem
    cFull + (cRem <<< (30 * (nFull * L)))

theorem compactFullBlocks44to30_eq :
    ∀ fuel n, n ≤ 2 ^ fuel → ∀ (f : ℕ → ℕ), Fits 30 (n * 16384) f →
      compactFullBlocks 44 30 16384 steps44to30_16k_raw.1 fuel n (packed 44 (n * 16384) f) =
        packed 30 (n * 16384) f := by
  have h14 : (16384 : ℕ) ≤ 2 ^ 14 := by norm_num
  intro fuel
  induction fuel with
  | zero =>
    intro n hn f hf
    have hn1 : n = 0 ∨ n = 1 := by simp only [pow_zero] at hn; omega
    rcases hn1 with rfl | rfl
    · simp [compactFullBlocks, packed, word]
    · simp only [Nat.one_mul] at hf ⊢
      rw [compactFullBlocks, steps44to30_16k_raw.2, applyCompactSteps_buildCompactSteps]
      have hcv : ∀ x, compactAux 44 30 (buildReps 14 (44 <<< 14) 1 []) x = compactV2 14 44 30 x := fun _ => rfl
      rw [hcv]
      exact compactV2_n (by norm_num) (by norm_num) h14 f hf
  | succ fuel ih =>
    intro n hn f hf
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · simp [compactFullBlocks, packed, word]
    · simp only [Nat.one_mul] at hf ⊢
      rw [compactFullBlocks, steps44to30_16k_raw.2, applyCompactSteps_buildCompactSteps]
      have hcv : ∀ x, compactAux 44 30 (buildReps 14 (44 <<< 14) 1 []) x = compactV2 14 44 30 x := fun _ => rfl
      rw [hcv]
      exact compactV2_n (by norm_num) (by norm_num) h14 f hf
    · set nLo := n / 2
      set nHi := n - nLo
      have hn_sum : n = nLo + nHi := by omega
      have hpow_succ : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := pow_succ' 2 fuel
      have hnLo_le : nLo ≤ 2 ^ fuel := by omega
      have hnHi_le : nHi ≤ 2 ^ fuel := by omega
      have hmul : n * 16384 = nLo * 16384 + nHi * 16384 := by rw [hn_sum, Nat.add_mul]
      have hf30_lo : Fits 30 (nLo * 16384) f := fun i hi =>
        hf i (lt_of_lt_of_le hi (by rw [hmul]; exact Nat.le_add_right _ _))
      have hf44_lo : Fits 44 (nLo * 16384) f := fun i hi =>
        lt_trans (hf30_lo i hi) (Nat.pow_lt_pow_right (by norm_num) (by norm_num : 30 < 44))
      have hf30_hi : Fits 30 (nHi * 16384) (fun j => f (nLo * 16384 + j)) := fun j hj =>
        hf _ (by rw [hmul]; exact Nat.add_lt_add_left hj _)
      have hshr : packed 44 (n * 16384) f >>> (44 * (nLo * 16384)) =
          packed 44 (nHi * 16384) (fun j => f (nLo * 16384 + j)) := by
        rw [hmul]; exact packed_shr_eq hf44_lo
      have hlo : packed 44 (n * 16384) f - ((packed 44 (n * 16384) f >>> (44 * (nLo * 16384))) <<< (44 * (nLo * 16384))) =
          packed 44 (nLo * 16384) f := by
        rw [hmul]; exact packed_mod_shl_eq hf44_lo
      rw [compactFullBlocks, hlo, hshr, ih nLo hnLo_le f hf30_lo, ih nHi hnHi_le _ hf30_hi,
        packed_join_eq 30 (nLo * 16384) (nHi * 16384) f, ← hmul]
      · omega
      · omega

theorem compactFast44to30_eq {take : ℕ} {f : ℕ → ℕ} (hf : Fits 30 take f) :
    compactFast44to30 take (packed 44 take f) = packed 30 take f := by
  set nFull := take / 16384
  set rem := take % 16384
  have htake : take = nFull * 16384 + rem := by
    have := Nat.div_add_mod take 16384; rw [Nat.mul_comm] at this; exact this.symm
  have hnFull_log : nFull ≤ 2 ^ (Nat.log2 nFull + 1) := by
    by_cases h0 : nFull = 0
    · simp [h0]
    · exact Nat.lt_log2_self.le
  have hf30_full : Fits 30 (nFull * 16384) f := fun i hi =>
    hf i (lt_of_lt_of_le hi (by rw [htake]; exact Nat.le_add_right _ _))
  have hf44_full : Fits 44 (nFull * 16384) f := fun i hi =>
    lt_trans (hf30_full i hi) (Nat.pow_lt_pow_right (by norm_num) (by norm_num : 30 < 44))
  have hshr : packed 44 take f >>> (44 * (nFull * 16384)) =
      packed 44 rem (fun j => f (nFull * 16384 + j)) := by
    conv_lhs => rw [htake]
    exact packed_shr_eq hf44_full
  have hlo : packed 44 take f - ((packed 44 take f >>> (44 * (nFull * 16384))) <<< (44 * (nFull * 16384))) =
      packed 44 (nFull * 16384) f := by
    conv_lhs => rw [htake]
    exact packed_mod_shl_eq hf44_full
  unfold compactFast44to30
  dsimp only
  rw [hlo, hshr, compactFullBlocks44to30_eq (Nat.log2 nFull + 1) nFull hnFull_log f hf30_full]
  by_cases hrem0 : rem = 0
  · have htk : nFull * 16384 = take := by omega
    change (if rem = 0 then _ else _) = _
    simp only [hrem0, ↓reduceIte, htk]
  · have hf_rem : Fits 30 rem (fun j => f (nFull * 16384 + j)) := fun j hj =>
      hf _ (by rw [htake]; exact Nat.add_lt_add_left hj _)
    change (if rem = 0 then _ else _) = _
    simp only [hrem0, ↓reduceIte]
    rw [compactV2_n (by norm_num) (by norm_num) Nat.lt_log2_self.le _ hf_rem]
    conv_rhs => rw [htake]
    exact packed_join_eq 30 (nFull * 16384) rem f

-- =====================================================================
-- 3. Trimmed-K' Helpers for k=3,4 (trimChunkZ, padChunkZ, truncHighTrimZ)
-- =====================================================================

def trimChunkZ (W K' x : ℕ) : ℕ :=
  let sh := W * K'
  x - ((x >>> sh) <<< sh)

def padChunkZ (W K' K x : ℕ) : ℕ :=
  x + (biasFast W (K - K') <<< (W * K'))

def truncHighTrimZ (K lim z : ℕ) : ℕ :=
  let r := lim - K
  let hi := z >>> (44 * K)
  let sh := 44 * r
  (hi - ((hi >>> sh) <<< sh)) + (biasFast 44 (K - r) <<< sh)

theorem trimChunkZ_eq {W K' K : ℕ} (hW : 2 ≤ W) (hKK : K' ≤ K)
    {f : ℕ → ℤ} (hf : ∀ i < K', |f i| < (2 ^ (W - 1) : ℤ)) :
    trimChunkZ W K' (encZ W K f) = encZ W K' f := by
  have hK : encZ W K f = encZ W (K' + (K - K')) f := by
    rw [show K' + (K - K') = K by omega]
  unfold trimChunkZ
  dsimp only
  rw [hK]
  exact encZ_low_eq hW hf

theorem padChunkZ_eq {W K' K : ℕ} (hW : 2 ≤ W) (hKK : K' ≤ K) (hK28 : K < 2 ^ 28)
    {g : ℕ → ℤ} :
    padChunkZ W K' K (encZ W K' g) = encZ W K (fun i => if i < K' then g i else 0) := by
  unfold padChunkZ
  have hsub : K - K' < 2 ^ 28 := by omega
  have hbias : biasFast W (K - K') = encZ W (K - K') (fun _ => 0) := by
    rw [biasFast_eq (by omega) hsub, bias_eq W (K - K') (by omega), encZ]
    exact pack_congr W (K - K') fun _ _ => by simp; exact (Int.toNat_natCast _).symm
  rw [hbias]
  have hL : encZ W K' g = encZ W K' (fun i => if i < K' then g i else 0) :=
    encZ_congr fun i hi => by simp [hi]
  have hR : encZ W (K - K') (fun _ => 0) = encZ W (K - K') (fun j => if K' + j < K' then g (K' + j) else 0) :=
    encZ_congr fun j _ => by simp
  rw [hL, hR, encZ_join_eq W K' (K - K') _, show K' + (K - K') = K by omega]

theorem truncHighTrimZ_eq {K lim K' : ℕ} (hKK' : K < 2 * K') (hK : K ≤ lim) (hlim : lim ≤ 2 * K')
    (hlimK : lim - K ≤ K) (hK28 : K < 2 ^ 28)
    {h : ℕ → ℤ} (hh : ∀ m < 2 * K', |h m| < (2 ^ 43 : ℤ)) :
    truncHighTrimZ K lim (encZ 44 (2 * K') h) =
      encZ 44 K (fun i => if K + i < lim then h (K + i) else 0) := by
  have hhK : ∀ i < K, |h i| < (2 ^ (44 - 1) : ℤ) := fun i hi => hh i (by omega)
  have hK2 : encZ 44 (2 * K') h = encZ 44 (K + (2 * K' - K)) h := by
    rw [show K + (2 * K' - K) = 2 * K' by omega]
  have hshr : encZ 44 (2 * K') h >>> (44 * K) = encZ 44 (2 * K' - K) (fun j => h (K + j)) := by
    rw [hK2]
    exact encZ_shr_eq (by decide) hhK
  set r := lim - K
  have hr : r ≤ 2 * K' - K := by omega
  have hKr : encZ 44 (2 * K' - K) (fun j => h (K + j)) = encZ 44 (r + (2 * K' - K - r)) (fun j => h (K + j)) := by
    rw [show r + (2 * K' - K - r) = 2 * K' - K by omega]
  have hhhi : ∀ j < r, |h (K + j)| < (2 ^ (44 - 1) : ℤ) := fun j hj => hh (K + j) (by omega)
  have hlo : (encZ 44 (2 * K' - K) (fun j => h (K + j))) -
      (((encZ 44 (2 * K' - K) (fun j => h (K + j))) >>> (44 * r)) <<< (44 * r)) =
      encZ 44 r (fun j => h (K + j)) := by
    rw [hKr]
    exact encZ_low_eq (by decide) hhhi
  unfold truncHighTrimZ
  dsimp only [r]
  rw [hshr, hlo]
  exact (padChunkZ_eq (by decide) hlimK hK28).trans (encZ_congr fun i _ => by
    by_cases hi : i < lim - K <;> simp [r, hi, show K + i < lim ↔ i < lim - K by omega])

def runStage2_pos_trim (k t : ℕ) (b1 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  let K' := 132 * 2 ^ (19 - k)
  let b1_0 := (b1.getD 0 []).map (trimChunkZ 44 K')
  let res := negSqI (biasFast 44 K') (biasFast 44 (2 * K')) (t - 1) b1_0
  [res.map (trimChunkZ 44 K1), res.map (truncHighTrimZ K1 (limStage k 2))]

def runStage4_pos_trim (k t : ℕ) (b2 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  let K' := limStage k 4
  let b2_0 := (b2.getD 0 []).map (trimChunkZ 44 K')
  let res := negSqI (biasFast 44 K') (biasFast 44 (2 * K')) (t - 1) b2_0
  [res.map (fun z => padChunkZ 44 K' K1 (trimChunkZ 44 K' z))]

def runStage2_0_trim (k : ℕ) (b1 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  let K' := 132 * 2 ^ (19 - k)
  let x := trimChunkZ 44 K' (b1.getD 0 0)
  let p := sqZ (biasFast 44 K') (biasFast 44 (2 * K')) x
  [trimChunkZ 44 K1 p, truncHighTrimZ K1 (limStage k 2) p]

def runStage4_0_trim (k : ℕ) (b2 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  let K' := limStage k 4
  let x := trimChunkZ 44 K' (b2.getD 0 0)
  let p := sqZ (biasFast 44 K') (biasFast 44 (2 * K')) x
  [padChunkZ 44 K' K1 (trimChunkZ 44 K' p)]

private theorem resStage1_tail_zero_132 {k u x : ℕ} (_hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hx : 132 * 2 ^ (19 - k) ≤ x) :
    resStageFn k 1 u x = 0 := by
  have hcz := count_hi_zero (q := 4 * 2 ^ k) (B := capB) (c := (oddResidues k).getD u 0)
      (bin := logBin (4194304 / 2 ^ k)) (b1 := jBase k + 132 * 2 ^ (19 - k))
      (fun a => (hSupp a).2) (Nat.add_le_add_left hx (jBase k))
  unfold resStageFn
  simp only [show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, Nat.one_mul, hcz, Int.ofNat_zero]

private theorem fwdCyc_pt_zero (t d x : ℕ) (ht : t ≤ d) :
    ∀ a : ℕ → ℕ → ℤ, (∀ u < 2 ^ d, a u x = 0) → ∀ u < coordDim t, fwdCyc t d a u x = 0 := by
  induction d with
  | zero =>
    have h0 : t = 0 := by omega
    subst h0; intro a ha u hu
    simp only [coordDim, pow_zero] at hu ⊢; simp only [fwdCyc]; exact ha u hu
  | succ m ih =>
    intro a ha u hu
    unfold fwdCyc
    by_cases htm : t = m + 1
    · subst htm; simp only [↓reduceIte, coordDim] at hu ⊢
      have hm : u < 2 ^ m := hu
      rw [ha u (by rw [pow_succ']; omega), ha (2 ^ m + u) (by rw [pow_succ']; omega), sub_self]
    · simp only [htm, ↓reduceIte]
      exact ih (by omega) _ (fun w hw => by
        rw [ha w (by rw [pow_succ']; omega), ha (2 ^ m + w) (by rw [pow_succ']; omega), add_zero]) u hu

private theorem fwdBlock_zero_of_tail {k σ t N : ℕ} (ht : t ≤ k) {f : ℕ → ℕ → ℤ}
    (hf : ∀ u x, N ≤ x → f u x = 0) :
    ∀ u < coordDim t, ∀ x, N ≤ x → fwdBlock k σ t f u x = 0 := by
  intro u hu x hx
  unfold fwdBlock c2Branch
  exact fwdCyc_pt_zero t k x ht _ (fun w _ => by
    split_ifs <;> simp [hf w x hx, hf (2 ^ k + w) x hx]) u hu

theorem stage2_pos_trim_sound {k σ t : ℕ} (hk34 : k = 3 ∨ k = 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 : List (List ℕ)} (hb1 : BlockStagePos k σ t 1 b1)
:
    BlockStagePos k σ t 2 (runStage2_pos_trim k t b1) := by
  have hk : k ≤ 4 := by rcases hk34 with rfl | rfl <;> decide
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => omega | succ _ => rfl
  have hL1_fn : ∀ i, ∑ u ∈ range (coordDim t), |truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) i| ≤
      (truncFn (limS k 1) (stageFn k 1) i : ℤ) := fun i => by
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) (by rcases hk34 with rfl | rfl <;> decide) (by decide) (by decide) ht (limS k 1) i
    simpa only [limS, ↓reduceIte] using this
  have hConv_fn : ∀ u < coordDim t, ∀ m < limStage k 2,
      fwdBlock k σ t (resStageFn k 2) u m =
        fullNegConv (t - 1)
          (fun u1 x => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u1)) x)
          (fun u2 y => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u2)) y) u m := by
    intro u hu m hm
    have hk' : k ≤ 4 := by rcases hk34 with rfl | rfl <;> decide
    have ht0' : t ≠ 0 := by omega
    have h := runBlock_conv_pair (σ := σ) (t := t) (p := 2) (r1 := 1) (r2 := 1) hk' ht hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (fun w x _ => resStage1_trunc_eq hk' hSupp w x) (fun w x _ => resStage1_trunc_eq hk' hSupp w x) u hu m hm
    simpa only [if_neg ht0', limS, ↓reduceIte] using h
  have ht0 : t ≠ 0 := by omega
  have hp : Kchunk k = KStage k 1 ∧ Kchunk k = KStage k 2 ∧
      nOutStage k 1 = 1 ∧ nOutStage k 2 = 2 ∧
      132 * 2 ^ (19 - k) ≤ Kchunk k ∧
      Kchunk k < 2 * (132 * 2 ^ (19 - k)) ∧
      limStage k 2 ≤ 2 * (132 * 2 ^ (19 - k)) ∧
      limStage k 2 - Kchunk k ≤ Kchunk k ∧
      Kchunk k ≤ limStage k 2 ∧
      Kchunk k < 2 ^ 28 ∧
      2 * (132 * 2 ^ (19 - k)) ≤ rawGuardLim k 2 ∧
      limStage k 2 = limS k 2 ∧
      132 * 2 ^ (19 - k) < 2 ^ 28 ∧
      2 * (132 * 2 ^ (19 - k)) < 2 ^ 28 ∧
      132 * 2 ^ (19 - k) ≤ limS k 1 ∧
      132 * 2 ^ (19 - k) ≤ limStage k 2 ∧
      132 * 2 ^ (19 - k) ≤ c1NumChunks k * Kchunk k := by
    rcases hk34 with rfl | rfl <;> decide
  rcases hp with ⟨hK1_eq, hK2_eq, hn1, hn2, hKpK, hK2Kp, hlim2Kp, hlimK, hKlim, hK28, hrg, hl2, hKp28, h2Kp28, hlimS1_K', hKp_lim2, hKp_c1⟩
  set K1 := Kchunk k
  set K' := 132 * 2 ^ (19 - k)
  have hb1_0 : EncList 44 K1 (2 ^ (t - 1)) (b1.getD 0 []) (fun u r => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) r) := by
    have h := hb1.2 0 (by omega)
    simpa only [← hK1_eq, hdim, Nat.zero_mul, Nat.zero_add] using h
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hF_lt : ∀ u < 2 ^ (t - 1), ∀ r < K', |truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) r| < (2 ^ 43 : ℤ) :=
    fun u hu r _ => (stage_entry_lt28 hk (by decide) (by decide) ht hlimS1 u (hdim ▸ hu) (limS k 1) r le_rfl).trans (by norm_num)
  have hb1_trim : EncList 44 K' (2 ^ (t - 1)) ((b1.getD 0 []).map (trimChunkZ 44 K'))
      (fun u r => truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) r) := by
    refine ⟨by rw [List.length_map, hb1_0.1], fun u hu => ⟨fun r hr => abs_lt.mp (hF_lt u hu r hr) |> fun ⟨l, hi⟩ => ⟨l.le, hi⟩, ?_⟩⟩
    have hu_len : u < (b1.getD 0 []).length := hb1_0.1 ▸ hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len, Option.map_some, Option.getD_some]
    have hgu : (b1.getD 0 [])[u] = (b1.getD 0 []).getD u 0 := by
      conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len, Option.getD_some]
    exact (congrArg (trimChunkZ 44 K') (hgu.trans (hb1_0.2 u hu).2)).trans (trimChunkZ_eq (by decide) hKpK (hF_lt u hu))
  let F : ℕ → ℕ → ℤ := fun u r => if r < K' then truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) r else 0
  have hb1_trim' : EncList 44 K' (2 ^ (t - 1)) ((b1.getD 0 []).map (trimChunkZ 44 K')) F :=
    ⟨hb1_trim.1, fun u hu => ⟨fun r hr => by simpa [F, hr] using (hb1_trim.2 u hu).1 r hr,
      (hb1_trim.2 u hu).2.trans (encZ_congr fun r hr => by simp [F, hr])⟩⟩
  let SA : ℕ → ℤ := fun i => (stageFn k 1 i : ℤ)
  have hSA0 : ∀ i < K', 0 ≤ SA i := fun _ _ => Int.natCast_nonneg _
  have hSA43 : ∀ i < K', SA i < (2 ^ 43 : ℤ) := fun i hi => by
    have h1 := hb.stage_lt 1 (by decide) i (hi.trans_le hlimS1_K')
    dsimp only [SA]
    exact_mod_cast h1.trans (by norm_num : 2 ^ 28 < 2 ^ 43)
  have hL1 : L1Bounded K' (2 ^ (t - 1)) F SA := fun i hi => by
    have h := hL1_fn i
    rw [hdim] at h
    calc ∑ u ∈ range (2 ^ (t - 1)), |F u i|
        = ∑ u ∈ range (2 ^ (t - 1)), |truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u) i| := by
          refine Finset.sum_congr rfl fun u _ => by simp [F, hi]
      _ ≤ (truncFn (limS k 1) (stageFn k 1) i : ℤ) := h
      _ ≤ SA i := by
          dsimp only [truncFn, SA]; split_ifs <;> [exact le_rfl; exact Int.natCast_nonneg _]
  have hSP : ∀ m < 2 * K', 3 * convZ K' SA SA m < (2 ^ 43 : ℤ) := fun m hm => by
    have hconv_eq_le : convZ K' SA SA m ≤ (fullConvN (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1))
        (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)) m : ℤ) := by
      unfold convZ fullConvN
      push_cast
      calc ∑ x ∈ range (min K' (m + 1)), (if m - x < K' then SA x * SA (m - x) else 0)
          ≤ ∑ x ∈ range (min K' (m + 1)), (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x : ℤ) *
              (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) (m - x) : ℤ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxK : x < K' := lt_of_lt_of_le (Finset.mem_range.mp hx) (min_le_left _ _)
            have hx1 : x < c1NumChunks k * Kchunk k := lt_of_lt_of_le hxK hKp_c1
            by_cases hmx : m - x < K'
            · have hmx1 : m - x < c1NumChunks k * Kchunk k := lt_of_lt_of_le hmx hKp_c1
              simp [SA, hmx, truncFn, hx1, hmx1]
            · simp only [hmx, ↓reduceIte]; positivity
        _ ≤ ∑ x ∈ range (m + 1), (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x : ℤ) *
              (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) (m - x) : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right K' (m + 1))) fun _ _ _ => by positivity
    have hraw := hb.raw_guard_lt 2 (by decide) m (hm.trans_le hrg)
    change stageRawFn k 2 m < 2 ^ 41 at hraw
    simp only [stageRawFn] at hraw
    have hrawZ : (fullConvN (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1))
        (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)) m : ℤ) < 2 ^ 41 := by exact_mod_cast hraw
    omega
  have hres := negConvI_eq 44 K' (by decide) SA SA hSA0 hSA0 hSA43 hSA43 hSP (t - 1) _ _ F F hb1_trim' hb1_trim' hL1 hL1
  rw [← negSqI_eq_negConvI, ← biasFast_eq (by decide) hKp28, ← biasFast_eq (by decide) h2Kp28] at hres
  have hres_eq : ∀ u < 2 ^ (t - 1), ∀ m < 2 * K',
      specNeg (t - 1) K' F F u m =
        (if m < limStage k 2 then truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u) m else
          specNeg (t - 1) K' F F u m) := fun u hu m hm => by
    by_cases hml : m < limStage k 2
    · simp only [hml, ↓reduceIte]
      have hconv := hConv_fn u (hdim ▸ hu) m hml
      have hf_fb : ∀ w < coordDim t, ∀ x, truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) w) x =
          if x < K' then truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) w) x else 0 := fun w hw x => by
        by_cases hx : x < K'
        · simp [hx]
        · rw [if_neg hx]
          have hzx : fwdBlock k σ t (resStageFn k 1) w x = 0 :=
            fwdBlock_zero_of_tail ht (fun a y hy => resStage1_tail_zero_132 hk hSupp hy) w hw x (Nat.le_of_not_lt hx)
          unfold truncFnZ; split_ifs <;> simp [hzx]
      have hspec : specNeg (t - 1) K' F F u m =
          fullNegConv (t - 1)
            (fun u1 x => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u1)) x)
            (fun u2 y => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u2)) y) u m := by
        have hconvZ : ∀ u' v', u' < 2 ^ (t - 1) → v' < 2 ^ (t - 1) →
            convZ K' (F u') (F v') m =
              fullConvZ (fun r => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u')) r)
                (fun s => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) v')) s) m := fun u' v' hu' hv' => by
          unfold convZ fullConvZ
          by_cases hmK : m + 1 ≤ K'
          · rw [min_eq_right hmK]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx' := Finset.mem_range.mp hx
            have hxK : x < K' := lt_of_lt_of_le hx' hmK
            have hmxK : m - x < K' := by omega
            have hxl : x < limStage k 2 := lt_of_lt_of_le hxK hKp_lim2
            have hmxl : m - x < limStage k 2 := lt_of_lt_of_le hmxK hKp_lim2
            have hxl1 : x < limS k 1 := lt_of_lt_of_le hxK hlimS1_K'
            have hmxl1 : m - x < limS k 1 := lt_of_lt_of_le hmxK hlimS1_K'
            simp [F, hxK, hmxK, truncFnZ, hxl, hmxl, hxl1, hmxl1]
          · have hKm : K' ≤ m + 1 := by omega
            rw [min_eq_left hKm, ← Finset.sum_range_add_sum_Ico _ hKm]
            have hz2 : ∑ x ∈ Finset.Ico K' (m + 1),
                truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u')) x *
                  truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) v')) (m - x) = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hx' := (Finset.mem_Ico.mp hx).1
                have hfx := hf_fb u' (hdim ▸ hu') x
                rw [if_neg (by omega)] at hfx
                rw [truncFnZ, hfx]
                simp
            rw [hz2, add_zero]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx' := Finset.mem_range.mp hx
            have hxl : x < limStage k 2 := lt_of_lt_of_le hx' hKp_lim2
            have hmxl : m - x < limStage k 2 := by omega
            have hxl1 : x < limS k 1 := lt_of_lt_of_le hx' hlimS1_K'
            by_cases hmxK : m - x < K'
            · have hmxl1 : m - x < limS k 1 := lt_of_lt_of_le hmxK hlimS1_K'
              simp [F, hx', hmxK, truncFnZ, hxl, hmxl, hxl1, hmxl1]
            · have hfx := hf_fb v' (hdim ▸ hv') (m - x); rw [if_neg hmxK] at hfx
              have htr0 : truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) v')) (m - x) = 0 := by
                rw [truncFnZ]; split_ifs <;> first | exact hfx | rfl
              dsimp only; rw [htr0, mul_zero, if_neg hmxK]
        have hfull : fullNegConv (t - 1)
            (fun u1 x => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u1)) x)
            (fun u2 y => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u2)) y) u m =
            (∑ u' ∈ range (2 ^ (t - 1)), ∑ v' ∈ range (2 ^ (t - 1)), if u' + v' = u then
              fullConvZ (fun r => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u')) r)
                (fun s => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) v')) s) m else 0) -
            (∑ u' ∈ range (2 ^ (t - 1)), ∑ v' ∈ range (2 ^ (t - 1)), if u' + v' = 2 ^ (t - 1) + u then
              fullConvZ (fun r => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) u')) r)
                (fun s => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ t (resStageFn k 1) v')) s) m else 0) := by
          unfold fullNegConv negMulZ fullConvZ
          rw [Finset.sum_sub_distrib]
          congr 1 <;>
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v' _ => ?_
            split_ifs <;> simp
        rw [hfull]
        unfold specNeg specOpen
        congr 1 <;> refine Finset.sum_congr rfl fun u' hu' => Finset.sum_congr rfl fun v' hv' => by
          have hu'' : u' < 2 ^ (t - 1) := Finset.mem_range.mp hu'
          have hv'' : v' < 2 ^ (t - 1) := Finset.mem_range.mp hv'
          split_ifs <;> [exact hconvZ u' v' hu'' hv''; rfl]
      have htrunc2 : truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u) m = fwdBlock k σ t (resStageFn k 2) u m := by
        simp [truncFnZ, hl2 ▸ hml]
      rw [htrunc2, hconv, hspec]
    · simp [hml]
  have hspec_lt : ∀ u < 2 ^ (t - 1), ∀ m < 2 * K', |specNeg (t - 1) K' F F u m| < (2 ^ 43 : ℤ) := fun u hu m hm => by
    have hle := specNeg_entry_le hL1 hL1 hu m
    exact lt_of_le_of_lt hle (by have := hSP m hm; have := convZ_SP_nonneg hSA0 hSA0 m; omega)
  have hb2_len : (runStage2_pos_trim k t b1).length = nOutStage k 2 := by
    unfold runStage2_pos_trim; simp [hn2]
  let res := negSqI (biasFast 44 K') (biasFast 44 (2 * K')) (t - 1) ((b1.getD 0 []).map (trimChunkZ 44 K'))
  have hrun : runStage2_pos_trim k t b1 = [res.map (trimChunkZ 44 K1), res.map (truncHighTrimZ K1 (limStage k 2))] := rfl
  have gd0 : ∀ a b : List ℕ, ([a, b] : List (List ℕ)).getD 0 [] = a := fun _ _ => rfl
  have gd1 : ∀ a b : List ℕ, ([a, b] : List (List ℕ)).getD 1 [] = b := fun _ _ => rfl
  have hmap_getD : ∀ (f : ℕ → ℕ) (u : ℕ), u < res.length → (res.map f).getD u 0 = f (res.getD u 0) := fun f u hu => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hu, Option.map_some, Option.getD_some, Option.getD_some]
  refine ⟨hb2_len, fun c hc => ?_⟩
  rw [hn2] at hc
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · refine ⟨by unfold runStage2_pos_trim; simpa [hdim] using hres.1, fun u hu => ?_⟩
    have hu' : u < 2 ^ (t - 1) := hdim ▸ hu
    have hu_len : u < res.length := hres.1 ▸ hu'
    have htr := (hres.2 u hu').2
    have h_out : trimChunkZ 44 K1 (res.getD u 0) =
        encZ 44 K1 (fun i => truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u) i) := by
      rw [htr]
      refine (trimChunkZ_eq (by decide) (by omega : K1 ≤ 2 * K') (fun i hi => hspec_lt u hu' i (by omega))).trans ?_
      exact encZ_congr fun i hi => by
        have him : i < limStage k 2 := hi.trans_le hKlim
        simpa [him] using hres_eq u hu' i (by omega)
    have hfit2 : ∀ i < K1, |truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u) i| < (2 ^ 43 : ℤ) := fun i hi => by
      have h1 := hspec_lt u hu' i (by omega)
      rw [hres_eq u hu' i (by omega), if_pos (hi.trans_le hKlim)] at h1
      exact h1
    simp only [← hK2_eq, Nat.zero_mul, Nat.zero_add]
    refine ⟨fun i hi => abs_lt.mp (hfit2 i hi) |> fun ⟨l, r⟩ => ⟨l.le, r⟩, ?_⟩
    rw [hrun, gd0, hmap_getD _ u hu_len]
    exact h_out
  · refine ⟨by unfold runStage2_pos_trim; simpa [hdim] using hres.1, fun u hu => ?_⟩
    have hu' : u < 2 ^ (t - 1) := hdim ▸ hu
    have hu_len : u < res.length := hres.1 ▸ hu'
    have htr := (hres.2 u hu').2
    have h_out : truncHighTrimZ K1 (limStage k 2) (res.getD u 0) =
        encZ 44 K1 (fun i => truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u) (K1 + i)) := by
      rw [htr]
      refine (truncHighTrimZ_eq hK2Kp hKlim hlim2Kp hlimK hK28 (hspec_lt u hu')).trans ?_
      exact encZ_congr fun i hi => by
        by_cases him : K1 + i < limStage k 2
        · simp only [him, ↓reduceIte]
          simpa [him] using hres_eq u hu' (K1 + i) (by omega)
        · simp only [him, ↓reduceIte, truncFnZ, show ¬ K1 + i < limS k 2 by rw [← hl2]; exact him]
    have hfit2 : ∀ i < K1, |truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u) (K1 + i)| < (2 ^ 43 : ℤ) := fun i hi => by
      by_cases him : K1 + i < limStage k 2
      · have h1 := hspec_lt u hu' (K1 + i) (by omega)
        rw [hres_eq u hu' (K1 + i) (by omega), if_pos him] at h1; exact h1
      · simp [truncFnZ, show ¬ K1 + i < limS k 2 by rw [← hl2]; exact him]
    simp only [← hK2_eq, Nat.one_mul]
    refine ⟨fun i hi => abs_lt.mp (hfit2 i hi) |> fun ⟨l, r⟩ => ⟨l.le, r⟩, ?_⟩
    rw [hrun, gd1, hmap_getD _ u hu_len]
    exact h_out

theorem stage2_0_trim_sound {k σ : ℕ} (hk34 : k = 3 ∨ k = 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 : List ℕ} (hb1 : BlockStage0 k σ 1 b1)
:
    BlockStage0 k σ 2 (runStage2_0_trim k b1) := by
  have hk : k ≤ 4 := by rcases hk34 with rfl | rfl <;> decide
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hdim0 : coordDim 0 = 1 := rfl
  have hL1_fn : ∀ i, |truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) i| ≤
      (truncFn (limS k 1) (stageFn k 1) i : ℤ) := fun i => by
    have := truncBlk_vec_L1_le (σ := σ) (r := 1) hk (by decide) (by decide) ht0 (limS k 1) i
    simpa only [hdim0, range_one, sum_singleton, limS, ↓reduceIte] using this
  have hConv_fn : ∀ m < limStage k 2,
      fwdBlock k σ 0 (resStageFn k 2) 0 m =
        fullConvZ
          (fun x => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0)) x)
          (fun y => truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0)) y) m := by
    intro m hm
    have h := runBlock_conv_pair (σ := σ) (t := 0) (p := 2) (r1 := 1) (r2 := 1) hk ht0 hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (fun w x _ => resStage1_trunc_eq hk hSupp w x) (fun w x _ => resStage1_trunc_eq hk hSupp w x) 0 (by simp [coordDim]) m hm
    simpa only [↓reduceIte, limS] using h
  have hp : Kchunk k = KStage k 1 ∧ Kchunk k = KStage k 2 ∧
      nOutStage k 1 = 1 ∧ nOutStage k 2 = 2 ∧
      132 * 2 ^ (19 - k) ≤ Kchunk k ∧
      Kchunk k < 2 * (132 * 2 ^ (19 - k)) ∧
      limStage k 2 ≤ 2 * (132 * 2 ^ (19 - k)) ∧
      limStage k 2 - Kchunk k ≤ Kchunk k ∧
      Kchunk k ≤ limStage k 2 ∧
      Kchunk k < 2 ^ 28 ∧
      2 * (132 * 2 ^ (19 - k)) ≤ rawGuardLim k 2 ∧
      limStage k 2 = limS k 2 ∧
      132 * 2 ^ (19 - k) < 2 ^ 28 ∧
      2 * (132 * 2 ^ (19 - k)) < 2 ^ 28 ∧
      132 * 2 ^ (19 - k) ≤ limS k 1 ∧
      132 * 2 ^ (19 - k) ≤ limStage k 2 := by
    rcases hk34 with rfl | rfl <;> decide
  rcases hp with ⟨hK1_eq, hK2_eq, hn1, hn2, hKpK, hK2Kp, hlim2Kp, hlimK, hKlim, hK28, hrg, hl2, hKp28, h2Kp28, hlimS1_K', hKp_lim2⟩
  set K1 := Kchunk k
  set K' := 132 * 2 ^ (19 - k)
  have hlimS1 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28 := fun m hm => hb.stage_lt 1 (by decide) m hm
  have hF_lt : ∀ r < K', |truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) r| < (2 ^ 43 : ℤ) :=
    fun r _ => (stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS1 0 (by simp [coordDim]) (limS k 1) r le_rfl).trans (by norm_num)
  have hb1_0 : b1.getD 0 0 = encZ 44 K1 (fun r => truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) r) := by
    simpa only [← hK1_eq, Nat.zero_mul, Nat.zero_add] using hb1.2 0 (by omega)
  have htrim_eq : trimChunkZ 44 K' (b1.getD 0 0) =
      encZ 44 K' (fun r => truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) r) := by
    rw [hb1_0]; exact trimChunkZ_eq (by decide) hKpK hF_lt
  let F : ℕ → ℤ := fun r => if r < K' then truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) r else 0
  have htrim_eq' : trimChunkZ 44 K' (b1.getD 0 0) = encZ 44 K' F :=
    htrim_eq.trans (encZ_congr fun r hr => by simp [F, hr])
  have hF_in : InBounds 44 K' F := fun r hr => abs_lt.mp (by simpa [F, hr] using hF_lt r hr) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hconv_lt : ∀ m < 2 * K', |convZ K' F F m| < (2 ^ 43 : ℤ) := fun m hm => by
    have hL1 : ∀ i < K', |F i| ≤ (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) i : ℤ) := fun i hi => by
      rw [show c1NumChunks k * Kchunk k = limS k 1 by simp [limS]]
      simpa [F, hi] using hL1_fn i
    have hconv_le : |convZ K' F F m| ≤ (fullConvN (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1))
        (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)) m : ℤ) := by
      unfold convZ fullConvN
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      push_cast
      calc ∑ x ∈ range (min K' (m + 1)), |(if m - x < K' then F x * F (m - x) else 0)|
          ≤ ∑ x ∈ range (min K' (m + 1)), (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x : ℤ) *
              (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) (m - x) : ℤ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxK : x < K' := lt_of_lt_of_le (Finset.mem_range.mp hx) (min_le_left _ _)
            by_cases hmx : m - x < K'
            · simp only [hmx, ↓reduceIte, abs_mul]
              exact mul_le_mul (hL1 x hxK) (hL1 (m - x) hmx) (abs_nonneg _) (Int.natCast_nonneg _)
            · simp only [hmx, ↓reduceIte, abs_zero]; positivity
        _ ≤ ∑ x ∈ range (m + 1), (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) x : ℤ) *
              (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1) (m - x) : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right K' (m + 1))) fun _ _ _ => by positivity
    have hraw := hb.raw_guard_lt 2 (by decide) m (hm.trans_le hrg)
    change stageRawFn k 2 m < 2 ^ 41 at hraw
    simp only [stageRawFn] at hraw
    have hrawZ : (fullConvN (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1))
        (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)) m : ℤ) < 2 ^ 41 := by exact_mod_cast hraw
    omega
  have hprod_in : InBounds 44 (2 * K') (convZ K' F F) := fun m hm =>
    abs_lt.mp (hconv_lt m hm) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hsq : sqZ (biasFast 44 K') (biasFast 44 (2 * K')) (trimChunkZ 44 K' (b1.getD 0 0)) =
      encZ 44 (2 * K') (convZ K' F F) := by
    rw [htrim_eq', sqZ_eq_mulZ, biasFast_eq (by decide) hKp28, biasFast_eq (by decide) h2Kp28]
    exact mulZ_eq (by decide) hF_in hF_in hprod_in
  have hconv_eq : ∀ m < 2 * K', m < limStage k 2 →
      convZ K' F F m = truncFnZ (limS k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) m := fun m hm hml => by
    have hconv := hConv_fn m hml
    have htrunc2 : truncFnZ (limS k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) m = fwdBlock k σ 0 (resStageFn k 2) 0 m := by
      simp [truncFnZ, hl2 ▸ hml]
    rw [htrunc2, hconv]
    unfold convZ fullConvZ
    by_cases hmK : m + 1 ≤ K'
    · rw [min_eq_right hmK]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      have hxK : x < K' := lt_of_lt_of_le hx' hmK
      have hmxK : m - x < K' := by omega
      have hxl : x < limStage k 2 := lt_of_lt_of_le hxK hKp_lim2
      have hmxl : m - x < limStage k 2 := lt_of_lt_of_le hmxK hKp_lim2
      have hxl1 : x < limS k 1 := lt_of_lt_of_le hxK hlimS1_K'
      have hmxl1 : m - x < limS k 1 := lt_of_lt_of_le hmxK hlimS1_K'
      simp [F, hxK, hmxK, truncFnZ, hxl, hmxl, hxl1, hmxl1]
    · have hKm : K' ≤ m + 1 := by omega
      rw [min_eq_left hKm, ← Finset.sum_range_add_sum_Ico _ hKm]
      have hz2 : ∑ x ∈ Finset.Ico K' (m + 1),
          truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0)) x *
            truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0)) (m - x) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hx' := (Finset.mem_Ico.mp hx).1
          have hzx : fwdBlock k σ 0 (resStageFn k 1) 0 x = 0 :=
            fwdBlock_zero_of_tail ht0 (fun a y hy => resStage1_tail_zero_132 hk hSupp hy) 0 (by simp [coordDim]) x hx'
          unfold truncFnZ; split_ifs <;> simp [hzx]
      rw [hz2, add_zero]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      have hxl : x < limStage k 2 := lt_of_lt_of_le hx' hKp_lim2
      have hmxl : m - x < limStage k 2 := by omega
      have hxl1 : x < limS k 1 := lt_of_lt_of_le hx' hlimS1_K'
      by_cases hmxK : m - x < K'
      · have hmxl1 : m - x < limS k 1 := lt_of_lt_of_le hmxK hlimS1_K'
        simp [F, hx', hmxK, truncFnZ, hxl, hmxl, hxl1, hmxl1]
      · have hzm : fwdBlock k σ 0 (resStageFn k 1) 0 (m - x) = 0 :=
          fwdBlock_zero_of_tail ht0 (fun a y hy => resStage1_tail_zero_132 hk hSupp hy) 0 (by simp [coordDim]) (m - x) (Nat.le_of_not_lt hmxK)
        have htzm : truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0) (m - x) = 0 := by
          unfold truncFnZ; split_ifs <;> simp [hzm]
        have htr0 : truncFnZ (limStage k 2) (truncFnZ (limS k 1) (fwdBlock k σ 0 (resStageFn k 1) 0)) (m - x) = 0 := by
          rw [truncFnZ]; split_ifs <;> first | exact htzm | rfl
        dsimp only; rw [htr0, mul_zero, if_neg hmxK]
  have gd0 : ∀ a b : ℕ, ([a, b] : List ℕ).getD 0 0 = a := fun _ _ => rfl
  have gd1 : ∀ a b : ℕ, ([a, b] : List ℕ).getD 1 0 = b := fun _ _ => rfl
  refine ⟨by unfold runStage2_0_trim; simp [hn2], fun c hc => ?_⟩
  rw [hn2] at hc
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · unfold runStage2_0_trim; rw [gd0, hsq]
    simp only [← hK2_eq, Nat.zero_mul, Nat.zero_add]
    exact (trimChunkZ_eq (by decide) (by omega : K1 ≤ 2 * K') (fun i hi => hconv_lt i (by omega))).trans
      (encZ_congr fun i hi => hconv_eq i (by omega) (hi.trans_le hKlim))
  · unfold runStage2_0_trim; rw [gd1, hsq, ← hK2_eq, Nat.one_mul]
    refine (truncHighTrimZ_eq hK2Kp hKlim hlim2Kp hlimK hK28 hconv_lt).trans (encZ_congr fun i hi => ?_)
    by_cases him : K1 + i < limStage k 2
    · simp only [him, ↓reduceIte]; exact hconv_eq (K1 + i) (by omega) him
    · simp only [him, ↓reduceIte, truncFnZ, show ¬ K1 + i < limS k 2 by rw [← hl2]; exact him]


theorem stage4_pos_trim_sound {k σ t : ℕ} (hk34 : k = 3 ∨ k = 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b2 : List (List ℕ)} (hb2 : BlockStagePos k σ t 2 b2) :
    BlockStagePos k σ t 4 (runStage4_pos_trim k t b2) := by
  have hk : k ≤ 4 := by rcases hk34 with rfl | rfl <;> decide
  have ht0 : t ≠ 0 := by omega
  have hdim : coordDim t = 2 ^ (t - 1) := by cases t with | zero => exact (ht0 rfl).elim | succ _ => rfl
  have hp : Kchunk k = KStage k 2 ∧ Kchunk k = KStage k 4 ∧
      nOutStage k 2 = 2 ∧ nOutStage k 4 = 1 ∧
      limStage k 4 ≤ Kchunk k ∧
      limStage k 4 ≤ limStage k 2 ∧
      limStage k 4 ≤ rawGuardLim k 4 ∧
      limStage k 4 = limS k 4 ∧
      limStage k 4 < 2 ^ 28 ∧
      2 * limStage k 4 < 2 ^ 28 ∧
      Kchunk k < 2 ^ 28 := by
    rcases hk34 with rfl | rfl <;> decide
  rcases hp with ⟨hK2_eq, hK4_eq, hn2, hn4, hKpK, hKp_lim2, hrg, hl4, hKp28, h2Kp28, hK28⟩
  set K1 := Kchunk k
  set K' := limStage k 4
  have hb2_0 : EncList 44 K1 (2 ^ (t - 1)) (b2.getD 0 [])
      (fun u r => truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u) r) := by
    simpa only [← hK2_eq, hdim, Nat.zero_mul, Nat.zero_add, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using hb2.2 0 (by omega)
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hF_lt : ∀ u < 2 ^ (t - 1), ∀ r < K', |truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u) r| < (2 ^ 43 : ℤ) :=
    fun u hu r _ => by
      have h := stage_entry_lt28 hk (by decide) (by decide) ht hlimS2 u (hdim ▸ hu) (limS k 2) r le_rfl (σ := σ)
      simpa only [limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h.trans (by norm_num)
  have hb2_trim : EncList 44 K' (2 ^ (t - 1)) ((b2.getD 0 []).map (trimChunkZ 44 K'))
      (fun u r => truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u) r) := by
    refine ⟨by simpa only [List.length_map, List.getD_eq_getElem?_getD] using hb2_0.1, fun u hu => ?_⟩
    have hu_len : u < (b2.getD 0 []).length := hb2_0.1 ▸ hu
    refine ⟨fun r hr => abs_lt.mp (hF_lt u hu r hr) |> fun ⟨l, u'⟩ => ⟨l.le, u'⟩, ?_⟩
    have hget : (List.map (trimChunkZ 44 K') (b2.getD 0 [])).getD u 0 =
        trimChunkZ 44 K' ((b2.getD 0 []).getD u 0) := by
      have hu_len' : u < (b2[0]?.getD []).length := by simpa only [List.getD_eq_getElem?_getD] using hu_len
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len',
        Option.map_some, Option.getD_some]
    exact hget.trans ((congrArg (trimChunkZ 44 K') (hb2_0.2 u hu).2).trans (trimChunkZ_eq (by decide) hKpK (hF_lt u hu)))
  let F : ℕ → ℕ → ℤ := fun u r => if r < K' then truncFnZ (limStage k 2) (fwdBlock k σ t (resStageFn k 2) u) r else 0
  have hb2_trim' : EncList 44 K' (2 ^ (t - 1)) ((b2.getD 0 []).map (trimChunkZ 44 K')) F :=
    ⟨hb2_trim.1, fun u hu => ⟨fun r hr => by simpa [F, hr] using (hb2_trim.2 u hu).1 r hr,
      (hb2_trim.2 u hu).2.trans (encZ_congr fun r hr => by simp [F, hr])⟩⟩
  let SA : ℕ → ℤ := fun i => (truncFn (limStage k 2) (stageFn k 2) i : ℤ)
  have hSA0 : ∀ i < K', 0 ≤ SA i := fun _ _ => Int.natCast_nonneg _
  have hSA43 : ∀ i < K', SA i < (2 ^ 43 : ℤ) := fun i hi => by
    have hi2 : i < limStage k 2 := hi.trans_le hKp_lim2
    have h1 := hb.stage_lt 2 (by decide) i (by simpa [limS] using hi2)
    have h1' : (truncFn (limStage k 2) (stageFn k 2) i : ℤ) < ((2 ^ 28 : ℕ) : ℤ) := by
      simpa only [truncFn, hi2, ite_true] using Int.ofNat_lt.mpr h1
    exact lt_trans (by change SA i < ((2 ^ 28 : ℕ) : ℤ); exact h1') (by norm_num)
  have hL1 : L1Bounded K' (2 ^ (t - 1)) F SA := fun i hi => by
    have h := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht (limStage k 2) i
    simpa only [hdim, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, F, SA, hi] using h
  have hSP : ∀ m < K', 3 * convZ K' SA SA m < (2 ^ 43 : ℤ) := fun m hm => by
    have hconv_le : convZ K' SA SA m ≤ (fullConvN (truncFn K' (stageFn k 2)) (truncFn K' (stageFn k 2)) m : ℤ) := by
      unfold convZ fullConvN; push_cast
      calc ∑ x ∈ range (min K' (m + 1)), (if m - x < K' then SA x * SA (m - x) else 0)
          ≤ ∑ x ∈ range (min K' (m + 1)), (truncFn K' (stageFn k 2) x : ℤ) * (truncFn K' (stageFn k 2) (m - x) : ℤ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxK : x < K' := lt_of_lt_of_le (Finset.mem_range.mp hx) (min_le_left _ _)
            by_cases hmx : m - x < K'
            · have hx2 : x < limStage k 2 := hxK.trans_le hKp_lim2
              have hmx2 : m - x < limStage k 2 := hmx.trans_le hKp_lim2
              simp [SA, hxK, hmx, hx2, hmx2, truncFn]
            · simp only [hmx, ↓reduceIte]; positivity
        _ ≤ ∑ x ∈ range (m + 1), (truncFn K' (stageFn k 2) x : ℤ) * (truncFn K' (stageFn k 2) (m - x) : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right K' (m + 1))) fun _ _ _ => by positivity
    have hraw := hb.raw_guard_lt 4 (by decide) m (hm.trans_le hrg)
    have hrawZ : (fullConvN (truncFn K' (stageFn k 2)) (truncFn K' (stageFn k 2)) m : ℤ) < 2 ^ 41 := by
      simpa only [stageRawFn, K'] using (show (stageRawFn k 4 m : ℤ) < 2 ^ 41 from by exact_mod_cast hraw)
    omega
  have hspec_lt : ∀ u < 2 ^ (t - 1), ∀ m < K', |specNeg (t - 1) K' F F u m| < (2 ^ 43 : ℤ) := fun u hu m hm => by
    have hle := specNeg_entry_le hL1 hL1 hu m
    exact lt_of_le_of_lt hle (by have := hSP m hm; have := convZ_SP_nonneg hSA0 hSA0 m; omega)
  have hspec_in : ∀ u < 2 ^ (t - 1), InBounds 44 K' (specNeg (t - 1) K' F F u) := fun u hu m hm =>
    abs_lt.mp (hspec_lt u hu m hm) |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  have hSA_lt : ∀ r < K', ((truncFn (limStage k 2) (stageFn k 2)) r : ℤ) < 2 ^ (44 - 1) := fun r hr => hSA43 r hr
  have hres := negConvI_lo_eq (W := 44) (K := K') (d := t - 1) (by decide)
    hb2_trim' hb2_trim' hL1 hL1 hSA_lt hSA_lt (fun u hu => hspec_in u hu)
  rw [← negSqI_eq_negConvI, ← biasFast_eq (by decide) hKp28, ← biasFast_eq (by decide) h2Kp28] at hres
  have hres_eq : ∀ u < 2 ^ (t - 1), ∀ m < K',
      specNeg (t - 1) K' F F u m = truncFnZ (limS k 4) (fwdBlock k σ t (resStageFn k 4) u) m := fun u hu m hm => by
    have hml : m < limStage k 4 := hm
    have hconv := runBlock_conv_pair (σ := σ) (t := t) (p := 4) (r1 := 2) (r2 := 2) hk ht hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (resStage_trunc_ge hKp_lim2) (resStage_trunc_ge hKp_lim2) u (hdim ▸ hu) m hml
    simp only [if_neg ht0] at hconv
    have htrunc4 : truncFnZ (limS k 4) (fwdBlock k σ t (resStageFn k 4) u) m = fwdBlock k σ t (resStageFn k 4) u m := by
      simp [truncFnZ, hl4 ▸ hm]
    rw [htrunc4, hconv]
    have hls2 : limStage k 2 = limS k 2 := by rcases hk34 with rfl | rfl <;> rfl
    have hconvZ : ∀ u' v', u' < 2 ^ (t - 1) → v' < 2 ^ (t - 1) →
        convZ K' (F u') (F v') m =
          fullConvZ (fun r => truncFnZ (limStage k 4) (truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u')) r)
            (fun s => truncFnZ (limStage k 4) (truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) v')) s) m := fun u' v' _ _ => by
      unfold convZ fullConvZ
      rw [min_eq_right (by omega : m + 1 ≤ K')]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      have hxK : x < K' := by omega
      have hmxK : m - x < K' := by omega
      have hxl2 : x < limStage k 2 := hxK.trans_le hKp_lim2
      have hmxl2 : m - x < limStage k 2 := hmxK.trans_le hKp_lim2
      have hxl2s : x < limS k 2 := hls2 ▸ hxl2
      have hmxl2s : m - x < limS k 2 := hls2 ▸ hmxl2
      simp [F, hxK, hmxK, truncFnZ, K', hxl2, hmxl2, hxl2s, hmxl2s]
    have hfull : fullNegConv (t - 1)
        (fun u1 x => truncFnZ (limStage k 4) (truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u1)) x)
        (fun u2 y => truncFnZ (limStage k 4) (truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u2)) y) u m =
        (∑ u' ∈ range (2 ^ (t - 1)), ∑ v' ∈ range (2 ^ (t - 1)), if u' + v' = u then
          fullConvZ (fun r => truncFnZ (limStage k 4) (truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u')) r)
            (fun s => truncFnZ (limStage k 4) (truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) v')) s) m else 0) -
        (∑ u' ∈ range (2 ^ (t - 1)), ∑ v' ∈ range (2 ^ (t - 1)), if u' + v' = 2 ^ (t - 1) + u then
          fullConvZ (fun r => truncFnZ (limStage k 4) (truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) u')) r)
            (fun s => truncFnZ (limStage k 4) (truncFnZ (limS k 2) (fwdBlock k σ t (resStageFn k 2) v')) s) m else 0) := by
      unfold fullNegConv negMulZ fullConvZ
      rw [Finset.sum_sub_distrib]
      congr 1 <;>
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v' _ => ?_
        split_ifs <;> simp
    rw [hfull]; unfold specNeg specOpen
    congr 1 <;> refine Finset.sum_congr rfl fun u' hu' => Finset.sum_congr rfl fun v' hv' => by
      have hu'' : u' < 2 ^ (t - 1) := Finset.mem_range.mp hu'
      have hv'' : v' < 2 ^ (t - 1) := Finset.mem_range.mp hv'
      split_ifs <;> [exact hconvZ u' v' hu'' hv''; rfl]
  let res := negSqI (biasFast 44 K') (biasFast 44 (2 * K')) (t - 1) ((b2.getD 0 []).map (trimChunkZ 44 K'))
  have hrun : runStage4_pos_trim k t b2 = [res.map (fun z => padChunkZ 44 K' K1 (trimChunkZ 44 K' z))] := rfl
  refine ⟨by rw [hrun]; simp [hn4], fun c hc => ?_⟩
  rw [hn4] at hc
  rcases (by omega : c = 0) with rfl
  have hgd0 : ([res.map (fun z => padChunkZ 44 K' K1 (trimChunkZ 44 K' z))] : List (List ℕ)).getD 0 [] =
      res.map (fun z => padChunkZ 44 K' K1 (trimChunkZ 44 K' z)) := rfl
  refine ⟨by rw [hrun, hgd0]; simpa only [res, List.length_map, hdim, List.getD_eq_getElem?_getD] using hres.1, fun u hu => ?_⟩
  have hu' : u < 2 ^ (t - 1) := hdim ▸ hu
  have hu_len : u < res.length := hres.1 ▸ hu'
  have htr : trimChunkZ 44 K' (res.getD u 0) = encZ 44 K' (specNeg (t - 1) K' F F u) := by
    simpa only [res, trimChunkZ, splitChunkZ, List.getD_eq_getElem?_getD] using hres.2 u hu'
  have h_out : padChunkZ 44 K' K1 (trimChunkZ 44 K' (res.getD u 0)) =
      encZ 44 K1 (fun i => truncFnZ (limS k 4) (fwdBlock k σ t (resStageFn k 4) u) i) := by
    rw [htr]
    refine (padChunkZ_eq (by decide) hKpK hK28).trans (encZ_congr fun i hi => ?_)
    by_cases hiK : i < K'
    · simp only [hiK, ↓reduceIte]; exact hres_eq u hu' i hiK
    · have hni : ¬ i < limS k 4 := by rw [← hl4]; exact hiK
      simp [hiK, truncFnZ, hni]
  have hfit4 : ∀ i < K1, |truncFnZ (limS k 4) (fwdBlock k σ t (resStageFn k 4) u) i| < (2 ^ 43 : ℤ) := fun i hi => by
    by_cases hiK : i < K'
    · rw [← hres_eq u hu' i hiK]; exact hspec_lt u hu' i hiK
    · have hni : ¬ i < limS k 4 := by rw [← hl4]; exact hiK
      simp [truncFnZ, hni]
  simp only [← hK4_eq, Nat.zero_mul, Nat.zero_add]
  refine ⟨fun i hi => abs_lt.mp (hfit4 i hi) |> fun ⟨l, r⟩ => ⟨l.le, r⟩, ?_⟩
  rw [hrun, hgd0, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len, Option.map_some, Option.getD_some]
  have hgu : res[u] = res.getD u 0 := by simp [List.getD_eq_getElem?_getD, hu_len]
  rw [hgu]; exact h_out

theorem stage4_0_trim_sound {k σ : ℕ} (hk34 : k = 3 ∨ k = 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b2 : List ℕ} (hb2 : BlockStage0 k σ 2 b2) :
    BlockStage0 k σ 4 (runStage4_0_trim k b2) := by
  have hk : k ≤ 4 := by rcases hk34 with rfl | rfl <;> decide
  have ht0 : (0 : ℕ) ≤ k := Nat.zero_le k
  have hdim0 : coordDim 0 = 1 := rfl
  have hp : Kchunk k = KStage k 2 ∧ Kchunk k = KStage k 4 ∧
      nOutStage k 2 = 2 ∧ nOutStage k 4 = 1 ∧
      limStage k 4 ≤ Kchunk k ∧
      limStage k 4 ≤ limStage k 2 ∧
      limStage k 4 ≤ rawGuardLim k 4 ∧
      limStage k 4 = limS k 4 ∧
      limStage k 4 < 2 ^ 28 ∧
      2 * limStage k 4 < 2 ^ 28 ∧
      Kchunk k < 2 ^ 28 := by
    rcases hk34 with rfl | rfl <;> decide
  rcases hp with ⟨hK2_eq, hK4_eq, hn2, hn4, hKpK, hKp_lim2, hrg, hl4, hKp28, h2Kp28, hK28⟩
  set K1 := Kchunk k
  set K' := limStage k 4
  have hlimS2 : ∀ m < limS k 2, stageFn k 2 m < 2 ^ 28 := fun m hm => hb.stage_lt 2 (by decide) m hm
  have hF_lt : ∀ r < K', |truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) r| < (2 ^ 43 : ℤ) := fun r _ => by
    have h := stage_entry_lt28 hk (by decide) (by decide) ht0 hlimS2 0 (by simp [coordDim]) (limS k 2) r le_rfl (σ := σ)
    simpa only [limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using h.trans (by norm_num)
  have hb2_0 : b2.getD 0 0 = encZ 44 K1 (fun r => truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) r) := by
    simpa only [← hK2_eq, Nat.zero_mul, Nat.zero_add, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using hb2.2 0 (by omega)
  have htrim_eq : trimChunkZ 44 K' (b2.getD 0 0) =
      encZ 44 K' (fun r => truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) r) := by
    rw [hb2_0]; exact trimChunkZ_eq (by decide) hKpK hF_lt
  let F : ℕ → ℤ := fun r => if r < K' then truncFnZ (limStage k 2) (fwdBlock k σ 0 (resStageFn k 2) 0) r else 0
  have htrim_eq' : trimChunkZ 44 K' (b2.getD 0 0) = encZ 44 K' F :=
    htrim_eq.trans (encZ_congr fun r hr => by simp [F, hr])
  have hF_lt' : ∀ r < K', |F r| < (2 ^ 43 : ℤ) := fun r hr => by simpa [F, hr] using hF_lt r hr
  have hconv_lt : ∀ m < K', |convZ K' F F m| < (2 ^ 43 : ℤ) := fun m hm => by
    have hL1 : ∀ i < K', |F i| ≤ (truncFn K' (stageFn k 2) i : ℤ) := fun i hi => by
      have hi2 : i < limStage k 2 := hi.trans_le hKp_lim2
      have h := truncBlk_vec_L1_le (σ := σ) (r := 2) hk (by decide) (by decide) ht0 (limStage k 2) i
      simpa only [hdim0, range_one, sum_singleton, limS, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, F, hi, hi2, truncFn] using h
    have hconv_le : |convZ K' F F m| ≤ (fullConvN (truncFn K' (stageFn k 2)) (truncFn K' (stageFn k 2)) m : ℤ) := by
      unfold convZ fullConvN
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      push_cast
      calc ∑ x ∈ range (min K' (m + 1)), |(if m - x < K' then F x * F (m - x) else 0)|
          ≤ ∑ x ∈ range (min K' (m + 1)), (truncFn K' (stageFn k 2) x : ℤ) * (truncFn K' (stageFn k 2) (m - x) : ℤ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxK : x < K' := lt_of_lt_of_le (Finset.mem_range.mp hx) (min_le_left _ _)
            by_cases hmx : m - x < K'
            · simp only [hmx, ↓reduceIte, abs_mul]
              have := mul_le_mul (hL1 x hxK) (hL1 (m - x) hmx) (abs_nonneg _) (Int.natCast_nonneg _)
              simpa [truncFn, hxK, hmx] using this
            · simp only [hmx, ↓reduceIte, abs_zero]; positivity
        _ ≤ ∑ x ∈ range (m + 1), (truncFn K' (stageFn k 2) x : ℤ) * (truncFn K' (stageFn k 2) (m - x) : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right K' (m + 1))) fun _ _ _ => by positivity
    have hraw := hb.raw_guard_lt 4 (by decide) m (hm.trans_le hrg)
    have hrawZ : (fullConvN (truncFn K' (stageFn k 2)) (truncFn K' (stageFn k 2)) m : ℤ) < 2 ^ 41 := by
      simpa only [stageRawFn, K'] using (show (stageRawFn k 4 m : ℤ) < 2 ^ 41 from by exact_mod_cast hraw)
    omega
  have hprod_in : InBounds 44 K' (convZ K' F F) := fun m hm => abs_lt.mp (hconv_lt m hm) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  have hsq : trimChunkZ 44 K' (sqZ (biasFast 44 K') (biasFast 44 (2 * K')) (trimChunkZ 44 K' (b2.getD 0 0))) =
      encZ 44 K' (convZ K' F F) := by
    rw [htrim_eq', sqZ_eq_mulZ, biasFast_eq (by decide) hKp28, biasFast_eq (by decide) h2Kp28]
    exact mulZ_lo_eq (by decide) hF_lt' hF_lt' hprod_in
  have hconv_eq : ∀ m < K', convZ K' F F m = truncFnZ (limS k 4) (fwdBlock k σ 0 (resStageFn k 4) 0) m := fun m hm => by
    have hml : m < limStage k 4 := hm
    have hconv := runBlock_conv_pair (σ := σ) (t := 0) (p := 4) (r1 := 2) (r2 := 2) hk ht0 hSupp ⟨by decide, by decide⟩ (by decide) (by decide) rfl
      (resStage_trunc_ge hKp_lim2) (resStage_trunc_ge hKp_lim2) 0 (by simp [coordDim]) m hml
    simp only [↓reduceIte] at hconv
    have htrunc4 : truncFnZ (limS k 4) (fwdBlock k σ 0 (resStageFn k 4) 0) m = fwdBlock k σ 0 (resStageFn k 4) 0 m := by
      simp [truncFnZ, hl4 ▸ hm]
    rw [htrunc4, hconv]
    unfold convZ fullConvZ
    rw [min_eq_right (by omega : m + 1 ≤ K')]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    have hxK : x < K' := by omega
    have hmxK : m - x < K' := by omega
    have hxl2 : x < limStage k 2 := hxK.trans_le hKp_lim2
    have hmxl2 : m - x < limStage k 2 := hmxK.trans_le hKp_lim2
    simp [F, hxK, hmxK, truncFnZ, K', hxl2, hmxl2, limS]
  refine ⟨by unfold runStage4_0_trim; simp [hn4], fun c hc => ?_⟩
  rw [hn4] at hc
  rcases (by omega : c = 0) with rfl
  have gd0 : ∀ x : ℕ, ([x] : List ℕ).getD 0 0 = x := fun _ => rfl
  unfold runStage4_0_trim; rw [gd0, hsq]
  simp only [← hK4_eq, Nat.zero_mul, Nat.zero_add]
  refine (padChunkZ_eq (by decide) hKpK hK28).trans (encZ_congr fun i hi => ?_)
  by_cases hiK : i < K'
  · simp only [hiK, ↓reduceIte]; exact hconv_eq i hiK
  · have hni : ¬ i < limS k 4 := by rw [← hl4]; exact hiK
    simp [hiK, truncFnZ, hni]

-- =====================================================================

theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

theorem isEmpty_cons {α : Type*} (a : α) (as : List α) : (a :: as).isEmpty = false := rfl

theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

theorem add_add_zero_eq {a b c d z : ℕ} (hz : z = 0) (h1 : a = c) (h2 : b = d) :
    a + b = c + (d + z) := by rw [hz, h1, h2, Nat.add_zero]

theorem sum_map_range_one (f : ℕ → ℕ) : ((List.range 1).map f).sum = f 0 := by simp
theorem sum_map_range_two (f : ℕ → ℕ) : ((List.range 2).map f).sum = f 0 + f 1 := by simp [List.range_succ]

theorem map_range_getD {α : Type*} (n c : ℕ) (f : ℕ → α) (d : α) (hc : c < n) :
    ((List.range n).map f).getD c d = f c := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]

theorem getD_cons_zero {α : Type*} (a : α) (xs : List α) (d : α) : (a :: xs).getD 0 d = a := rfl
theorem getD_cons_succ {α : Type*} (a : α) (xs : List α) (n : ℕ) (d : α) : (a :: xs).getD (n + 1) d = xs.getD n d := rfl
theorem getD_singleton_zero {α : Type*} (x d : α) : ([x] : List α).getD 0 d = x := rfl
theorem getD_pair_zero {α : Type*} (a b d : α) : ([a, b] : List α).getD 0 d = a := rfl
theorem getD_pair_one {α : Type*} (a b d : α) : ([a, b] : List α).getD 1 d = b := rfl
theorem getD_triple_0 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 0 d = a := rfl
theorem getD_triple_1 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 1 d = b := rfl
theorem getD_triple_2 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 2 d = c := rfl
theorem getD_quad_0 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 0 d = a := rfl
theorem getD_quad_1 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 1 d = b := rfl
theorem getD_quad_2 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 2 d = c := rfl
theorem getD_quad_3 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 3 d = e := rfl
theorem getD_pent_0 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 0 d = a := rfl
theorem getD_pent_1 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 1 d = b := rfl
theorem getD_pent_2 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 2 d = c := rfl
theorem getD_pent_3 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 3 d = e := rfl
theorem getD_pent_4 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 4 d = f := rfl
theorem getD_5_0 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 0 d = a0 := rfl

end Ap2PowCoordEngine
end
