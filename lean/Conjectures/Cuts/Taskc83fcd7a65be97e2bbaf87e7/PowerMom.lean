import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB09
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerGrid

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, EngineB09–11. -/
namespace QuadAP.Power
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT
open Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse Ap2PowBoxes
open Ap2PowMomentEngine (BiasPack addWinDelta addWinDelta_eq biasChunks extractWin30 extractWin30_eq extractWin44to30 extractWin44to30_eq foldB foldB_eq lowSumsRange30 lowSumsRange30_eq lowSumsRange44to30 lowSumsRange44to30_eq mem7_props shl_240_eq stageA stageSh)

variable (seg : Fin 2)

/- Each segment has its own grid width. The lower query uses J and the upper query uses J − 1.
For coarse stages the stride can exceed the grid width by a factor of 16. -/

def dGrid (k : ℕ) : ℕ :=
  Nat.log2 (QuadAP.NGrid k seg - 1) + 1

def stageBase (k p : ℕ) (isHi : Bool) : ℕ :=
  if isHi then QuadAP.JStart k seg - 1 else QuadAP.JStart k seg - stageSh p

def stageW0 (k p : ℕ) (isHi : Bool) : ℕ :=
  let s := stageStride p
  let op := (p * jBase k) / s
  stageBase seg k p isHi / s - op + 1

def stageLim (k p : ℕ) (isHi : Bool) (i : ℕ) : ℕ :=
  let s := stageStride p
  let op := (p * jBase k) / s
  if p = 1 then c1NumChunks k * Kchunk k
  else (stageBase seg k p isHi + QuadAP.ws k seg * i) / s - op + 1

def evalStageMom (k p : ℕ) (isHi : Bool) (chunks : List ℕ) : ℕ :=
  let s := stageStride p
  let K := KStage k p
  let N := QuadAP.NGrid k seg
  let W0 := stageW0 seg k p isHi
  let A := stageA k p isHi
  if p = 1 then
    let (low0, low1) := lowSumsRange30 K (c1NumChunks k * K) chunks
    (A * low0 + low1) * onesFast 240 N
  else if QuadAP.ws k seg % s = 0 then
    let step := QuadAP.ws k seg / s
    let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
    let (low0, low1) := lowSumsRange30 K W0 chunks
    let win := extractWin30 K W0 (step * (N - 1)) chunks
    let d := dGrid seg k
    let (cntW, delW) := foldB b d (N - 1) win
    let c0 := (prefixW 240 (N - 1) cntW) <<< 240
    let d0 := (prefixW 240 (N - 1) delW) <<< 240
    let c1 := (prefixW 240 (N - 1) (fast d 240 cntW)) <<< 240
    (A * low0 + s * low1) * onesFast 240 N + (A + s * W0) * c0 + s * d0 + (s * step) * c1
  else
    let dup := Nat.log2 (s / QuadAP.ws k seg)
    let d0 := dGrid seg k - dup
    let phase := (stageBase seg k p isHi % s) / QuadAP.ws k seg
    let tMax := (phase + N - 1) / (2 ^ dup)
    let (low0, low1) := lowSumsRange30 K W0 chunks
    let win := extractWin30 K W0 tMax chunks
    let w240 := expandPow2Fast d0 30 240 win
    let c0 := (prefixW 240 tMax w240) <<< 240
    let c1 := (prefixW 240 tMax (fast d0 240 w240)) <<< 240
    let momT := (A * low0 + s * low1) * onesFast 240 (tMax + 1) + (A + s * W0) * c0 + s * c1
    ((dupPow2 dup d0 240 momT) >>> (240 * phase)) % (1 <<< (240 * N))

set_option maxHeartbeats 8000000 in
theorem mom_params_ok : ∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
    0 < QuadAP.NGrid k seg ∧ QuadAP.NGrid k seg ≤ 2 ^ dGrid seg k ∧ QuadAP.NGrid k seg < 2 ^ 20 ∧
    0 < KStage k p ∧ KStage k p ≤ 2 ^ 24 ∧
    limS k p ≤ nOutStage k p * KStage k p ∧
    (∀ isHi : Bool,
      (p ≠ 1 → stageW0 seg k p isHi ≤ limS k p) ∧
      stageA k p isHi < 2 ^ 28 ∧
      (p ≠ 1 → stageW0 seg k p isHi < 2 ^ 27) ∧
      (p ≠ 1 → QuadAP.ws k seg % stageStride p = 0 →
        stageW0 seg k p isHi + (QuadAP.ws k seg / stageStride p) * (QuadAP.NGrid k seg - 1) ≤ limS k p ∧
        (let step := QuadAP.ws k seg / stageStride p
         let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
         b ≤ 4 ∧ 2 ^ b = QuadAP.ws k seg / stageStride p)) ∧
      (p ≠ 1 → QuadAP.ws k seg % stageStride p ≠ 0 →
        let dup := Nat.log2 (stageStride p / QuadAP.ws k seg)
        let d0 := dGrid seg k - dup
        let phase := (stageBase seg k p isHi % stageStride p) / QuadAP.ws k seg
        let tMax := (phase + QuadAP.NGrid k seg - 1) / (2 ^ dup)
        2 ^ dup * QuadAP.ws k seg = stageStride p ∧
        stageW0 seg k p isHi + tMax ≤ limS k p ∧
        tMax + 1 ≤ 2 ^ d0 ∧ d0 ≤ 20)) := by
  intro k hk p hp
  have hp_eq : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega
  have hk_eq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_eq with rfl | rfl | rfl | rfl | rfl <;> fin_cases seg <;>
    rcases hp_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun isHi => ?_⟩ <;>
    cases isHi <;> dsimp only <;> decide

set_option maxHeartbeats 8000000 in
theorem mom_lim_rel : ∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool, ∀ i < QuadAP.NGrid k seg,
    (p = 1 → stageLim seg k 1 isHi i ≤ (stageBase seg k 1 isHi + QuadAP.ws k seg * i) - (1 * jBase k) / 1 + 1) ∧
    (p ≠ 1 → QuadAP.ws k seg % stageStride p = 0 →
      (stageBase seg k p isHi + QuadAP.ws k seg * i) / stageStride p - (p * jBase k) / stageStride p + 1 =
        stageW0 seg k p isHi + (QuadAP.ws k seg / stageStride p) * i) := by
  have h1 : ∀ k ≤ 4, ∀ isHi : Bool,
      c1NumChunks k * Kchunk k ≤ (stageBase seg k 1 isHi) - jBase k + 1 := by fin_cases seg <;> decide +kernel
  have hdiv : ∀ k ≤ 4, ∀ p ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool,
      QuadAP.ws k seg % stageStride p = 0 →
      stageStride p ∣ QuadAP.ws k seg ∧
        (p * jBase k) / stageStride p ≤ stageBase seg k p isHi / stageStride p := by fin_cases seg <;> decide +kernel
  intro k hk p hp isHi i hi
  constructor
  · intro hp1; subst hp1
    have hle := h1 k hk isHi
    simp only [stageLim, Nat.div_one, Nat.one_mul, ↓reduceIte]
    omega
  · intro hp1 hmod
    have hp27 : p ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ) := by
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact (hp1 rfl).elim
      · exact h
    obtain ⟨hd_ws, hop_le⟩ := hdiv k hk p hp27 isHi hmod
    have hp_eq : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp27
      omega
    have hs_pos : 0 < stageStride p := by
      rcases hp_eq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨b, hb⟩ := hd_ws
    have hdiv_lhs : (stageBase seg k p isHi + QuadAP.ws k seg * i) / stageStride p =
        stageBase seg k p isHi / stageStride p + b * i := by
      rw [hb, show stageStride p * b * i = (b * i) * stageStride p by ring,
        Nat.add_mul_div_right _ _ hs_pos]
    have hdiv_ws : QuadAP.ws k seg / stageStride p = b := by
      rw [hb, Nat.mul_div_right _ hs_pos]
    rw [hdiv_lhs, stageW0, hdiv_ws]
    omega

set_option maxHeartbeats 8000000 in
theorem mom_lim_dup_rel : ∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool, ∀ i < QuadAP.NGrid k seg,
    p ≠ 1 → QuadAP.ws k seg % stageStride p ≠ 0 →
    let s := stageStride p
    let dup := Nat.log2 (s / QuadAP.ws k seg)
    let phase := (stageBase seg k p isHi % s) / QuadAP.ws k seg
    (stageBase seg k p isHi + QuadAP.ws k seg * i) / s - (p * jBase k) / s + 1 =
      stageW0 seg k p isHi + (phase + i) / (2 ^ dup) := by
  have hop : ∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool,
      p ≠ 1 → QuadAP.ws k seg % stageStride p ≠ 0 →
      (p * jBase k) / stageStride p ≤ stageBase seg k p isHi / stageStride p ∧
      0 < QuadAP.ws k seg ∧
      (let s := stageStride p
       let dup := Nat.log2 (s / QuadAP.ws k seg)
       2 ^ dup * QuadAP.ws k seg = s) := by fin_cases seg <;> decide +kernel
  intro k hk p hp isHi i _ hp1 hmod
  obtain ⟨hop_le, hw_pos, hsw⟩ := hop k hk p hp isHi hp1 hmod
  set s := stageStride p
  set dup := Nat.log2 (s / QuadAP.ws k seg)
  set phase := (stageBase seg k p isHi % s) / QuadAP.ws k seg
  dsimp only at hsw
  change 2 ^ dup * QuadAP.ws k seg = s at hsw
  have hs_pos : 0 < s := by
    rw [← hsw]; exact Nat.mul_pos (Nat.two_pow_pos dup) hw_pos
  have hbase_eq : stageBase seg k p isHi = s * (stageBase seg k p isHi / s) + stageBase seg k p isHi % s :=
    (Nat.div_add_mod (stageBase seg k p isHi) s).symm
  have hmod_s : stageBase seg k p isHi % s = QuadAP.ws k seg * phase + stageBase seg k p isHi % s % QuadAP.ws k seg :=
    (Nat.div_add_mod (stageBase seg k p isHi % s) (QuadAP.ws k seg)).symm
  have hq := Nat.div_add_mod (phase + i) (2 ^ dup)
  have hrem_lt : QuadAP.ws k seg * ((phase + i) % 2 ^ dup) + stageBase seg k p isHi % s % QuadAP.ws k seg < s := by
    have h1 : (phase + i) % 2 ^ dup < 2 ^ dup := Nat.mod_lt _ (Nat.two_pow_pos dup)
    have h2 : stageBase seg k p isHi % s % QuadAP.ws k seg < QuadAP.ws k seg := Nat.mod_lt _ hw_pos
    calc QuadAP.ws k seg * ((phase + i) % 2 ^ dup) + stageBase seg k p isHi % s % QuadAP.ws k seg
        < QuadAP.ws k seg * ((phase + i) % 2 ^ dup) + QuadAP.ws k seg := Nat.add_lt_add_left h2 _
      _ = QuadAP.ws k seg * ((phase + i) % 2 ^ dup + 1) := by ring
      _ ≤ QuadAP.ws k seg * 2 ^ dup := Nat.mul_le_mul_left _ h1
      _ = s := by rw [Nat.mul_comm, hsw]
  have hdiv : (stageBase seg k p isHi + QuadAP.ws k seg * i) / s =
      stageBase seg k p isHi / s + (phase + i) / 2 ^ dup := by
    have hsum : stageBase seg k p isHi + QuadAP.ws k seg * i =
        s * (stageBase seg k p isHi / s + (phase + i) / 2 ^ dup) +
          (QuadAP.ws k seg * ((phase + i) % 2 ^ dup) + stageBase seg k p isHi % s % QuadAP.ws k seg) := by
      calc stageBase seg k p isHi + QuadAP.ws k seg * i
          = s * (stageBase seg k p isHi / s) + (QuadAP.ws k seg * (phase + i) + stageBase seg k p isHi % s % QuadAP.ws k seg) := by
            conv_lhs => rw [hbase_eq, hmod_s]
            ring
        _ = s * (stageBase seg k p isHi / s) +
            (QuadAP.ws k seg * (2 ^ dup * ((phase + i) / 2 ^ dup) + (phase + i) % 2 ^ dup) + stageBase seg k p isHi % s % QuadAP.ws k seg) := by
            rw [hq]
        _ = s * (stageBase seg k p isHi / s + (phase + i) / 2 ^ dup) +
            (QuadAP.ws k seg * ((phase + i) % 2 ^ dup) + stageBase seg k p isHi % s % QuadAP.ws k seg) := by
            rw [← hsw]; ring
    rw [hsum, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  dsimp only [s, dup, phase] at *
  rw [hdiv]
  unfold stageW0
  dsimp only
  rw [Nat.add_comm (stageBase seg k p isHi / stageStride p) _, Nat.add_sub_assoc hop_le]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem evalStageMom_eq {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    (isHi : Bool) {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOutStage k p * KStage k p, g m < 2 ^ 30)
    (hchunks : ∀ c < nOutStage k p, chunks.getD c 0 = packed 30 (KStage k p) (fun r => g (c * KStage k p + r))) :
    evalStageMom seg k p isHi chunks =
      packed 240 (QuadAP.NGrid k seg) (fun i =>
        ∑ m ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * m) * g m) := by
  obtain ⟨hN_pos, hNd, hN20, hK_pos, hK23, hlim_le, hmeta⟩ := mom_params_ok seg k hk p hp
  obtain ⟨hW0_lim, hA28, hW027, hdiv_meta, hdup_meta⟩ := hmeta isHi
  have hs_le64 : stageStride p ≤ 64 := (mem7_props hk hp).2.2.1
  have hN28 : QuadAP.NGrid k seg < 2 ^ 28 := hN20.trans (by decide)
  by_cases hp1 : p = 1
  · subst hp1
    have hs1 : stageStride 1 = 1 := rfl
    have hlim_eq : limS k 1 = c1NumChunks k * KStage k 1 := by
      simp only [limS, KStage, stageStride, Nat.div_one, ↓reduceIte]
    have hlow := lowSumsRange30_eq hK_pos hK23 (hlim_eq ▸ hlim_le) hg_fit hchunks
    have hK1 : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
    unfold evalStageMom
    simp only [↓reduceIte]
    rw [hK1] at hlow ⊢
    rw [hlow, onesFast_eq (by decide : 0 < 240) hN28, Nat.mul_comm _ (ones 240 (QuadAP.NGrid k seg)),
      constant_eq 240 (QuadAP.NGrid k seg) _ (by decide)]
    refine pack_congr 240 (QuadAP.NGrid k seg) fun i _ => ?_
    simp only [stageLim, hs1, one_mul, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · by_cases hmod : QuadAP.ws k seg % stageStride p = 0
    · obtain ⟨hwin_lim, hb_meta⟩ := hdiv_meta hp1 hmod
      set step := QuadAP.ws k seg / stageStride p
      set b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
      obtain ⟨hb4, hbpow⟩ := hb_meta
      have hlow := lowSumsRange30_eq hK_pos hK23 ((hW0_lim hp1).trans hlim_le) hg_fit hchunks
      have hwin_eq := extractWin30_eq hK_pos (hwin_lim.trans hlim_le) hg_fit hchunks
      have hg_win_fit : Fits 30 (2 ^ b * (QuadAP.NGrid k seg - 1)) (fun r => g (stageW0 seg k p isHi + r)) := fun r hr => by
        rw [hbpow] at hr
        exact hg_fit _ (by omega)
      have hM_le_d : QuadAP.NGrid k seg - 1 ≤ 2 ^ dGrid seg k := by omega
      have hM26 : 8 * (QuadAP.NGrid k seg - 1) < 2 ^ 28 := by omega
      have hfold := foldB_eq hb4 hM_le_d hM26 (fun r => g (stageW0 seg k p isHi + r)) hg_win_fit
      let cntf := fun t => ∑ r ∈ range (2 ^ b), g (stageW0 seg k p isHi + (2 ^ b * t + r))
      let delf := fun t => ∑ r ∈ range (2 ^ b), r * g (stageW0 seg k p isHi + (2 ^ b * t + r))
      have hcnt_lt34 : ∀ t < QuadAP.NGrid k seg - 1, cntf t ≤ 16 * 2 ^ 30 := fun t ht => by
        have h2b16 : 2 ^ b ≤ 16 := (Nat.pow_le_pow_right (by decide : 0 < 2) hb4).trans (by norm_num)
        have h1 : cntf t ≤ ∑ _r ∈ range (2 ^ b), 2 ^ 30 :=
          Finset.sum_le_sum fun r hr => (hg_win_fit (2 ^ b * t + r) (by
            have hr' := mem_range.mp hr
            nlinarith)).le
        calc cntf t ≤ 2 ^ b * 2 ^ 30 := h1.trans_eq (by simp)
          _ ≤ 16 * 2 ^ 30 := Nat.mul_le_mul_right _ h2b16
      have hdel_lt38 : ∀ t < QuadAP.NGrid k seg - 1, delf t ≤ 256 * 2 ^ 30 := fun t ht => by
        have h2b16 : 2 ^ b ≤ 16 := (Nat.pow_le_pow_right (by decide : 0 < 2) hb4).trans (by norm_num)
        have h1 : delf t ≤ ∑ _r ∈ range (2 ^ b), 16 * 2 ^ 30 :=
          Finset.sum_le_sum fun r hr => by
            have hr' := mem_range.mp hr
            exact Nat.mul_le_mul (hr'.le.trans h2b16) (hg_win_fit _ (by nlinarith)).le
        calc delf t ≤ 2 ^ b * (16 * 2 ^ 30) := h1.trans_eq (by simp)
          _ ≤ 16 * (16 * 2 ^ 30) := Nat.mul_le_mul_right _ h2b16
          _ = 256 * 2 ^ 30 := by ring
      have htot_c0 : total cntf (QuadAP.NGrid k seg - 1) < 2 ^ 240 - 1 := by
        have h1 := total_cap hcnt_lt34
        have h2 : (QuadAP.NGrid k seg - 1) * (16 * 2 ^ 30) < 2 ^ 240 - 1 := by
          calc (QuadAP.NGrid k seg - 1) * (16 * 2 ^ 30) ≤ 2 ^ 20 * (16 * 2 ^ 30) := Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ 240 - 1 := by norm_num
        exact h1.trans_lt h2
      have htot_d0 : total delf (QuadAP.NGrid k seg - 1) < 2 ^ 240 - 1 := by
        have h1 := total_cap hdel_lt38
        have h2 : (QuadAP.NGrid k seg - 1) * (256 * 2 ^ 30) < 2 ^ 240 - 1 := by
          calc (QuadAP.NGrid k seg - 1) * (256 * 2 ^ 30) ≤ 2 ^ 20 * (256 * 2 ^ 30) := Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ 240 - 1 := by norm_num
        exact h1.trans_lt h2
      have hcnt_fit : Fits 240 (QuadAP.NGrid k seg - 1) cntf := fun t ht =>
        (hcnt_lt34 t ht).trans_lt (by norm_num)
      have hfast_c : fast (dGrid seg k) 240 (packed 240 (QuadAP.NGrid k seg - 1) cntf) =
          packed 240 (QuadAP.NGrid k seg - 1) (fun t => t * cntf t) :=
        fast_ok (by decide) hM_le_d cntf hcnt_fit
      have htot_c1 : total (fun t => t * cntf t) (QuadAP.NGrid k seg - 1) < 2 ^ 240 - 1 := by
        have h1 := total_cap (f := fun t => t * cntf t) (n := QuadAP.NGrid k seg - 1) (L := 2 ^ 20 * (16 * 2 ^ 30))
          fun t ht => Nat.mul_le_mul (by omega) (hcnt_lt34 t ht)
        have h2 : (QuadAP.NGrid k seg - 1) * (2 ^ 20 * (16 * 2 ^ 30)) < 2 ^ 240 - 1 := by
          calc (QuadAP.NGrid k seg - 1) * (2 ^ 20 * (16 * 2 ^ 30)) ≤ 2 ^ 20 * (2 ^ 20 * (16 * 2 ^ 30)) :=
                Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ 240 - 1 := by norm_num
        exact h1.trans_lt h2
      have hfit_cum_c0 : Fits 240 (QuadAP.NGrid k seg - 1) (cumulative cntf) := fun i hi => by
        have := Finset.sum_le_sum_of_subset (f := cntf) (Finset.range_mono (show i + 1 ≤ QuadAP.NGrid k seg - 1 by omega))
        exact this.trans_lt (htot_c0.trans (by norm_num))
      have hfit_cum_d0 : Fits 240 (QuadAP.NGrid k seg - 1) (cumulative delf) := fun i hi => by
        have := Finset.sum_le_sum_of_subset (f := delf) (Finset.range_mono (show i + 1 ≤ QuadAP.NGrid k seg - 1 by omega))
        exact this.trans_lt (htot_d0.trans (by norm_num))
      have hfit_cum_c1 : Fits 240 (QuadAP.NGrid k seg - 1) (cumulative (fun t => t * cntf t)) := fun i hi => by
        have := Finset.sum_le_sum_of_subset (f := fun t => t * cntf t)
          (Finset.range_mono (show i + 1 ≤ QuadAP.NGrid k seg - 1 by omega))
        exact this.trans_lt (htot_c1.trans (by norm_num))
      have hwin_eq2 : extractWin30 (KStage k p) (stageW0 seg k p isHi) (QuadAP.ws k seg / stageStride p * (QuadAP.NGrid k seg - 1)) chunks =
          packed 30 (2 ^ b * (QuadAP.NGrid k seg - 1)) (fun r => g (stageW0 seg k p isHi + r)) := by
        rw [hwin_eq]; exact congrArg (fun n => packed 30 (n * (QuadAP.NGrid k seg - 1)) _) hbpow.symm
      have hfold2 : foldB (if QuadAP.ws k seg / stageStride p = 1 then 0 else if QuadAP.ws k seg / stageStride p = 2 then 1 else
          if QuadAP.ws k seg / stageStride p = 4 then 2 else if QuadAP.ws k seg / stageStride p = 8 then 3 else 4)
          (dGrid seg k) (QuadAP.NGrid k seg - 1) (extractWin30 (KStage k p) (stageW0 seg k p isHi) (QuadAP.ws k seg / stageStride p * (QuadAP.NGrid k seg - 1)) chunks) =
          (packed 240 (QuadAP.NGrid k seg - 1) cntf, packed 240 (QuadAP.NGrid k seg - 1) delf) := by
        rw [hwin_eq2]; exact hfold
      unfold evalStageMom
      simp only [hp1, hmod, ↓reduceIte]
      rw [hlow, hfold2]
      dsimp only
      rw [hfast_c, prefix_eq (by decide) _ _ htot_c0, prefix_eq (by decide) _ _ htot_d0,
        prefix_eq (by decide) _ _ htot_c1, shl_240_eq hN_pos hfit_cum_c0,
        shl_240_eq hN_pos hfit_cum_d0, shl_240_eq hN_pos hfit_cum_c1,
        onesFast_eq (by decide : 0 < 240) hN28,
        Nat.mul_comm _ (ones 240 (QuadAP.NGrid k seg)), constant_eq 240 (QuadAP.NGrid k seg) _ (by decide),
        scale_pack, scale_pack, scale_pack, pack_add, pack_add, pack_add]
      refine pack_congr 240 (QuadAP.NGrid k seg) fun i hi => ?_
      have hlim_i : stageLim seg k p isHi i = stageW0 seg k p isHi + step * i := by
        simpa only [stageLim, hp1, ↓reduceIte] using
          (mom_lim_rel seg k hk p hp isHi i hi).2 hp1 hmod
      rw [hlim_i, Finset.sum_range_add]
      have hlow_eq : (∑ m ∈ range (stageW0 seg k p isHi), (stageA k p isHi + stageStride p * m) * g m) =
          stageA k p isHi * ∑ m ∈ range (stageW0 seg k p isHi), g m +
          stageStride p * ∑ m ∈ range (stageW0 seg k p isHi), m * g m := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hlow_eq]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hi_ge : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
        have hstep_b : step = 2 ^ b := hbpow.symm
        simp only [hi0, ↓reduceIte, cumulative, total]
        have htail_eq :
            (∑ x ∈ range (step * i), (stageA k p isHi + stageStride p * (stageW0 seg k p isHi + x)) *
              g (stageW0 seg k p isHi + x)) =
            (stageA k p isHi + stageStride p * stageW0 seg k p isHi) * ∑ t ∈ range i, cntf t +
              stageStride p * ∑ t ∈ range i, delf t +
              stageStride p * step * ∑ t ∈ range i, t * cntf t := by
          rw [hstep_b, show (2 ^ b) * i = ∑ _t ∈ range i, 2 ^ b by simp [Nat.mul_comm]]
          clear htot_c0 htot_d0 htot_c1 hfit_cum_c0 hfit_cum_d0 hfit_cum_c1 hi hlim_i hi0 hi_ge
          induction i with
          | zero => simp
          | succ j ih =>
            simp only [Finset.sum_range_succ]
            have hsp : (∑ x ∈ range (∑ _t ∈ range j, 2 ^ b + 2 ^ b),
                (stageA k p isHi + stageStride p * (stageW0 seg k p isHi + x)) * g (stageW0 seg k p isHi + x)) =
                (∑ x ∈ range (∑ _t ∈ range j, 2 ^ b),
                  (stageA k p isHi + stageStride p * (stageW0 seg k p isHi + x)) * g (stageW0 seg k p isHi + x)) +
                (∑ r ∈ range (2 ^ b),
                  (stageA k p isHi + stageStride p * (stageW0 seg k p isHi + (2 ^ b * j + r))) *
                    g (stageW0 seg k p isHi + (2 ^ b * j + r))) := by
              rw [Finset.sum_range_add, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm j (2 ^ b)]
            have hblk : (∑ r ∈ range (2 ^ b),
                (stageA k p isHi + stageStride p * (stageW0 seg k p isHi + (2 ^ b * j + r))) *
                  g (stageW0 seg k p isHi + (2 ^ b * j + r))) =
                (stageA k p isHi + stageStride p * stageW0 seg k p isHi) * cntf j +
                stageStride p * delf j + stageStride p * 2 ^ b * (j * cntf j) := by
              simp only [cntf, delf, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ => by ring
            rw [hsp, ih, hblk]; ring
        have hci : i - 1 + 1 = i := by omega
        rw [hci, htail_eq]; ring
    · obtain ⟨hsw_eq, htmax_lim, htmax_d0, hd0_le20⟩ := hdup_meta hp1 hmod
      set dup := Nat.log2 (stageStride p / QuadAP.ws k seg)
      set d0 := dGrid seg k - dup
      set phase := (stageBase seg k p isHi % stageStride p) / QuadAP.ws k seg
      set tMax := (phase + QuadAP.NGrid k seg - 1) / (2 ^ dup)
      have hlow := lowSumsRange30_eq hK_pos hK23 ((hW0_lim hp1).trans hlim_le) hg_fit hchunks
      have hwin_eq := extractWin30_eq hK_pos (htmax_lim.trans hlim_le) hg_fit hchunks
      have htmax_le_d0 : tMax ≤ 2 ^ d0 := by omega
      have htmax_20 : tMax + 1 ≤ 2 ^ 20 := htmax_d0.trans (Nat.pow_le_pow_right (by decide) hd0_le20)
      have htmax_le20 : tMax ≤ 2 ^ 20 := by omega
      have htmax_28 : tMax < 2 ^ 28 := lt_of_le_of_lt htmax_le20 (by decide)
      have htmax1_28 : tMax + 1 < 2 ^ 28 := lt_of_le_of_lt htmax_20 (by decide)
      have hg_win_fit : Fits 30 tMax (fun r => g (stageW0 seg k p isHi + r)) := fun r hr =>
        hg_fit _ (by omega)
      have hsp_win : expandPow2Fast d0 30 240 (extractWin30 (KStage k p) (stageW0 seg k p isHi) tMax chunks) =
          packed 240 tMax (fun r => g (stageW0 seg k p isHi + r)) := by
        rw [hwin_eq]
        exact expandPow2Fast_n (by decide) (by decide) htmax_le_d0 _ hg_win_fit
      let wfn := fun r => g (stageW0 seg k p isHi + r)
      have hw_lt30 : ∀ r < tMax, wfn r ≤ 2 ^ 30 := fun r hr => (hg_win_fit r hr).le
      have htot0 : total wfn tMax < 2 ^ 240 - 1 := by
        have h1 := total_cap hw_lt30
        have h2 : tMax * 2 ^ 30 < 2 ^ 240 - 1 := by
          calc tMax * 2 ^ 30 ≤ 2 ^ 20 * 2 ^ 30 := Nat.mul_le_mul_right _ htmax_le20
            _ < 2 ^ 240 - 1 := by norm_num
        exact h1.trans_lt h2
      have htot1 : total (fun t => t * wfn t) tMax < 2 ^ 240 - 1 := by
        have h1 := total_cap (f := fun t => t * wfn t) (n := tMax) (L := 2 ^ 20 * 2 ^ 30)
          fun t ht => Nat.mul_le_mul (ht.le.trans htmax_le20) (hw_lt30 t ht)
        have h2 : tMax * (2 ^ 20 * 2 ^ 30) < 2 ^ 240 - 1 := by
          calc tMax * (2 ^ 20 * 2 ^ 30) ≤ 2 ^ 20 * (2 ^ 20 * 2 ^ 30) := Nat.mul_le_mul_right _ htmax_le20
            _ < 2 ^ 240 - 1 := by norm_num
        exact h1.trans_lt h2
      have hw_fit240 : Fits 240 tMax wfn := fun r hr => (hg_win_fit r hr).trans (by norm_num)
      have hfast_w : fast d0 240 (packed 240 tMax wfn) = packed 240 tMax (fun t => t * wfn t) :=
        fast_ok (by decide) htmax_le_d0 wfn hw_fit240
      have hfit_c0 : Fits 240 tMax (cumulative wfn) := fun i hi => by
        have := Finset.sum_le_sum_of_subset (f := wfn) (Finset.range_mono (show i + 1 ≤ tMax by omega))
        exact this.trans_lt (htot0.trans (by norm_num))
      have hfit_c1 : Fits 240 tMax (cumulative (fun t => t * wfn t)) := fun i hi => by
        have := Finset.sum_le_sum_of_subset (f := fun t => t * wfn t) (Finset.range_mono (show i + 1 ≤ tMax by omega))
        exact this.trans_lt (htot1.trans (by norm_num))
      let momfn : ℕ → ℕ := fun q =>
        if q < tMax + 1 then
          ∑ m ∈ range (stageW0 seg k p isHi + q), (stageA k p isHi + stageStride p * m) * g m
        else 0
      have hmom_fit : Fits 240 (2 ^ d0) momfn := fun q _ => by
        dsimp only [momfn]
        split_ifs with hq
        · have hW0_lt := hW027 hp1
          have hbd1 : ∑ m ∈ range (stageW0 seg k p isHi + q), (stageA k p isHi + stageStride p * m) * g m ≤
              (stageW0 seg k p isHi + q) * ((2 ^ 28 + 64 * (2 ^ 27 + 2 ^ 20)) * 2 ^ 30) := by
            refine (Finset.sum_le_sum (g := fun _ => (2 ^ 28 + 64 * (2 ^ 27 + 2 ^ 20)) * 2 ^ 30) fun m hm =>
              Nat.mul_le_mul ?_ (hg_fit m (by have := mem_range.mp hm; omega)).le).trans_eq (by simp)
            have hm' := mem_range.mp hm
            have := hA28.le; have := hs_le64; nlinarith
          have hbd2 : (stageW0 seg k p isHi + q) * ((2 ^ 28 + 64 * (2 ^ 27 + 2 ^ 20)) * 2 ^ 30) < 2 ^ 240 :=
            (Nat.mul_le_mul_right _ (by omega : stageW0 seg k p isHi + q ≤ 2 ^ 27 + 2 ^ 20)).trans_lt (by norm_num)
          exact hbd1.trans_lt hbd2
        · exact Nat.two_pow_pos 240
      have hmomT :
          (stageA k p isHi * (lowSumsRange30 (KStage k p) (stageW0 seg k p isHi) chunks).1 +
              stageStride p * (lowSumsRange30 (KStage k p) (stageW0 seg k p isHi) chunks).2) *
              onesFast 240 (tMax + 1) +
            (stageA k p isHi + stageStride p * stageW0 seg k p isHi) *
              (prefixW 240 tMax (expandPow2Fast d0 30 240 (extractWin30 (KStage k p) (stageW0 seg k p isHi) tMax chunks)) <<< 240) +
            stageStride p *
              (prefixW 240 tMax (fast d0 240 (expandPow2Fast d0 30 240 (extractWin30 (KStage k p) (stageW0 seg k p isHi) tMax chunks))) <<< 240) =
          packed 240 (2 ^ d0) momfn := by
        have hpos1 : 0 < tMax + 1 := Nat.add_pos_right tMax (by decide)
        have hfit_c0' : Fits 240 (tMax + 1 - 1) (cumulative wfn) := fun i hi => hfit_c0 i (by omega)
        have hfit_c1' : Fits 240 (tMax + 1 - 1) (cumulative (fun t => t * wfn t)) := fun i hi => hfit_c1 i (by omega)
        have hshl0 : (packed 240 tMax (cumulative wfn)) <<< 240 =
            packed 240 (tMax + 1) (fun i => if i = 0 then 0 else cumulative wfn (i - 1)) := by
          simpa only [Nat.add_sub_cancel] using shl_240_eq hpos1 hfit_c0'
        have hshl1 : (packed 240 tMax (cumulative (fun t => t * wfn t))) <<< 240 =
            packed 240 (tMax + 1) (fun i => if i = 0 then 0 else cumulative (fun t => t * wfn t) (i - 1)) := by
          simpa only [Nat.add_sub_cancel] using shl_240_eq hpos1 hfit_c1'
        rw [hlow, hsp_win, hfast_w, prefix_eq (by decide) _ _ htot0, prefix_eq (by decide) _ _ htot1,
          hshl0, hshl1,
          onesFast_eq (by decide : 0 < 240) htmax1_28,
          Nat.mul_comm _ (ones 240 (tMax + 1)),
          constant_eq 240 (tMax + 1) _ (by decide),
          scale_pack, scale_pack, pack_add, pack_add]
        dsimp only
        have hpad : packed 240 (2 ^ d0) momfn = packed 240 (tMax + 1) momfn := by
          have heq : momfn = (fun i => if i < tMax + 1 then momfn i else 0) := by
            funext q
            by_cases hq : q < tMax + 1
            · rw [ite_eq_left hq]
            · rw [ite_eq_right hq]; dsimp only [momfn]; rw [ite_eq_right hq]
          conv_lhs => rw [heq]
          exact padded 240 (tMax + 1) (2 ^ d0) momfn htmax_d0
        rw [hpad]
        refine pack_congr 240 (tMax + 1) fun q hqt => ?_
        simp only [momfn, hqt, ↓reduceIte, Finset.sum_range_add]
        have hlow_eq : (∑ m ∈ range (stageW0 seg k p isHi), (stageA k p isHi + stageStride p * m) * g m) =
            stageA k p isHi * ∑ m ∈ range (stageW0 seg k p isHi), g m +
            stageStride p * ∑ m ∈ range (stageW0 seg k p isHi), m * g m := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [hlow_eq]
        by_cases hq0 : q = 0
        · subst hq0; simp
        · simp only [hq0, ↓reduceIte, cumulative, total]
          have hq1 : q - 1 + 1 = q := by omega
          have htail : (∑ x ∈ range q, (stageA k p isHi + stageStride p * (stageW0 seg k p isHi + x)) * wfn x) =
              (stageA k p isHi + stageStride p * stageW0 seg k p isHi) * ∑ t ∈ range q, wfn t +
              stageStride p * ∑ t ∈ range q, t * wfn t := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ => by ring
          rw [hq1, htail]; ring
      have hdup := dupPow2_eq dup d0 240 (by decide) momfn hmom_fit
      have hdup_fit : Fits 240 (2 ^ (d0 + dup)) (fun r => momfn (r / 2 ^ dup)) := fun r hr =>
        hmom_fit (r / 2 ^ dup) (by rw [pow_add] at hr; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos dup)).mpr hr)
      unfold evalStageMom
      simp only [hp1, hmod, ↓reduceIte]
      rw [hmomT, hdup, low_lanes 240 (QuadAP.NGrid k seg) _ (by decide)]
      refine pack_congr 240 (QuadAP.NGrid k seg) fun i hi => ?_
      rw [lane_shr, lane_packed 240 (2 ^ (d0 + dup)) _ hdup_fit]
      have hq_le : (phase + i) / 2 ^ dup ≤ tMax := Nat.div_le_div_right (by omega)
      have hq_lt : (phase + i) / 2 ^ dup < tMax + 1 := Nat.lt_succ_of_le hq_le
      have hlt_pow : i + phase < 2 ^ (d0 + dup) := by
        rw [pow_add, Nat.add_comm i phase]
        exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos dup)).mp hq_lt)
          (Nat.mul_le_mul_right _ htmax_d0)
      dsimp only [phase] at hlt_pow
      rw [ite_eq_left hlt_pow, Nat.add_comm i]
      dsimp only [momfn]
      rw [ite_eq_left hq_lt]
      have hlim_i : stageLim seg k p isHi i = stageW0 seg k p isHi + (phase + i) / 2 ^ dup := by
        simpa only [stageLim, hp1, ↓reduceIte] using
          mom_lim_dup_rel seg k hk p hp isHi i hi hp1 hmod
      rw [hlim_i]

def evalStageMom44 (k p : ℕ) (isHi : Bool) (chunks : List ℕ) : ℕ :=
  let s := stageStride p
  let K := KStage k p
  let N := QuadAP.NGrid k seg
  let dP := dChunk k p
  let W0 := stageW0 seg k p isHi
  let A := stageA k p isHi
  if p = 1 then
    let (low0, low1) := lowSumsRange44to30 K (c1NumChunks k * K) chunks
    (A * low0 + low1) * onesFast 240 N
  else if QuadAP.ws k seg % s = 0 then
    let step := QuadAP.ws k seg / s
    let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
    let (low0, low1) := lowSumsRange44to30 K W0 chunks
    let win := extractWin44to30 dP K W0 (step * (N - 1)) chunks
    let d := dGrid seg k
    let (cntW, delW) := foldB b d (N - 1) win
    let c0 := (prefixW 240 (N - 1) cntW) <<< 240
    let d0 := (prefixW 240 (N - 1) delW) <<< 240
    let c1 := (prefixW 240 (N - 1) (fast d 240 cntW)) <<< 240
    (A * low0 + s * low1) * onesFast 240 N + (A + s * W0) * c0 + s * d0 + (s * step) * c1
  else
    let dup := Nat.log2 (s / QuadAP.ws k seg)
    let d0 := dGrid seg k - dup
    let phase := (stageBase seg k p isHi % s) / QuadAP.ws k seg
    let tMax := (phase + N - 1) / (2 ^ dup)
    let (low0, low1) := lowSumsRange44to30 K W0 chunks
    let win := extractWin44to30 dP K W0 tMax chunks
    let w240 := expandPow2Fast d0 30 240 win
    let c0 := (prefixW 240 tMax w240) <<< 240
    let c1 := (prefixW 240 tMax (fast d0 240 w240)) <<< 240
    let momT := (A * low0 + s * low1) * onesFast 240 (tMax + 1) + (A + s * W0) * c0 + s * c1
    ((dupPow2 dup d0 240 momT) >>> (240 * phase)) % (1 <<< (240 * N))

set_option maxHeartbeats 8000000 in
theorem evalStageMom44_eq {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    (isHi : Bool) {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOutStage k p * KStage k p, g m < 2 ^ 30)
    (hchunks : ∀ c < nOutStage k p, chunks.getD c 0 = packed 44 (KStage k p) (fun r => g (c * KStage k p + r) + (2 ^ 43 - 2 ^ 29))) :
    evalStageMom44 seg k p isHi chunks =
      packed 240 (QuadAP.NGrid k seg) (fun i =>
        ∑ m ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * m) * g m) := by
  obtain ⟨hKd, hK28, _, hK_pos, _⟩ := coord_params_ok k hk p hp
  have hK23 : KStage k p ≤ 2 ^ 24 := (mom_params_ok seg k hk p hp).2.2.2.2.1
  have hlim_le : limS k p ≤ nOutStage k p * KStage k p := (mom_params_ok seg k hk p hp).2.2.2.2.2.1
  have hmeta := (mom_params_ok seg k hk p hp).2.2.2.2.2.2 isHi
  let chunks30 := (List.range (nOutStage k p)).map (fun c => packed 30 (KStage k p) (fun r => g (c * KStage k p + r)))
  have hchunks30 : ∀ c < nOutStage k p, chunks30.getD c 0 = packed 30 (KStage k p) (fun r => g (c * KStage k p + r)) := by
    intro c hc
    simp only [chunks30, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some]
  have hlow_eq : ∀ cut, cut ≤ nOutStage k p * KStage k p →
      lowSumsRange44to30 (KStage k p) cut chunks = lowSumsRange30 (KStage k p) cut chunks30 := fun cut hcut => by
    rw [lowSumsRange44to30_eq hK_pos hK23 hcut hg_fit hchunks,
      lowSumsRange30_eq hK_pos hK23 hcut hg_fit hchunks30]
  have hwin_eq : ∀ start len, start + len ≤ nOutStage k p * KStage k p →
      extractWin44to30 (dChunk k p) (KStage k p) start len chunks = extractWin30 (KStage k p) start len chunks30 := by
    intro start len hlen
    rw [extractWin44to30_eq hK_pos hKd hK28 hlen hg_fit hchunks,
      extractWin30_eq hK_pos hlen hg_fit hchunks30]
  have hmain : evalStageMom44 seg k p isHi chunks = evalStageMom seg k p isHi chunks30 := by
    unfold evalStageMom44 evalStageMom
    by_cases hp1 : p = 1
    · subst hp1
      have hcut1 : c1NumChunks k * KStage k 1 ≤ nOutStage k 1 * KStage k 1 := by
        simp [nOutStage]
      simp only [↓reduceIte, hlow_eq _ hcut1]
    · have hW0_lim := hmeta.1 hp1
      by_cases hmod : QuadAP.ws k seg % stageStride p = 0
      · have hwin_lim := (hmeta.2.2.2.1 hp1 hmod).1
        simp only [hp1, hmod, ↓reduceIte,
          hlow_eq _ (hW0_lim.trans hlim_le), hwin_eq _ _ (hwin_lim.trans hlim_le)]
      · have hwin_lim := (hmeta.2.2.2.2 hp1 hmod).2.1
        simp only [hp1, hmod, ↓reduceIte,
          hlow_eq _ (hW0_lim.trans hlim_le), hwin_eq _ _ (hwin_lim.trans hlim_le)]
  rw [hmain]
  exact evalStageMom_eq seg hk hp isHi hg_fit hchunks30

def evalStageMom44Pair (k p : ℕ) (chunks : List ℕ) : ℕ × ℕ :=
  let s := stageStride p
  let K := KStage k p
  let N := QuadAP.NGrid k seg
  let dP := dChunk k p
  if p = 1 then
    let (low0, low1) := lowSumsRange44to30 K (c1NumChunks k * K) chunks
    let ones := onesFast 240 N
    ((stageA k 1 false * low0 + low1) * ones,
     (stageA k 1 true  * low0 + low1) * ones)
  else
    let W0F := stageW0 seg k p false
    let W0T := stageW0 seg k p true
    let AF := stageA k p false
    let AT := stageA k p true
    let delta := W0T - W0F
    let (low0F, low1F) := lowSumsRange44to30 K W0F chunks
    if QuadAP.ws k seg % s = 0 then
      let step := QuadAP.ws k seg / s
      let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
      let len := step * (N - 1)
      let lenU := delta + len
      let winU := extractWin44to30 dP K W0F lenU chunks
      let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
      let winF := winU % (1 <<< (30 * len))
      let winT := (winU >>> (30 * delta)) % (1 <<< (30 * len))
      let d := dGrid seg k
      let ones := onesFast 240 N
      let (cntWF, delWF) := foldB b d (N - 1) winF
      let c0F := (prefixW 240 (N - 1) cntWF) <<< 240
      let d0F := (prefixW 240 (N - 1) delWF) <<< 240
      let c1F := (prefixW 240 (N - 1) (fast d 240 cntWF)) <<< 240
      let mF := (AF * low0F + s * low1F) * ones + (AF + s * W0F) * c0F + s * d0F + (s * step) * c1F
      let (cntWT, delWT) := foldB b d (N - 1) winT
      let c0T := (prefixW 240 (N - 1) cntWT) <<< 240
      let d0T := (prefixW 240 (N - 1) delWT) <<< 240
      let c1T := (prefixW 240 (N - 1) (fast d 240 cntWT)) <<< 240
      let mT := (AT * low0T + s * low1T) * ones + (AT + s * W0T) * c0T + s * d0T + (s * step) * c1T
      (mF, mT)
    else
      let dup := Nat.log2 (s / QuadAP.ws k seg)
      let d0 := dGrid seg k - dup
      let phaseF := (stageBase seg k p false % s) / QuadAP.ws k seg
      let phaseT := (stageBase seg k p true % s) / QuadAP.ws k seg
      let tMaxF := (phaseF + N - 1) / (2 ^ dup)
      let tMaxT := (phaseT + N - 1) / (2 ^ dup)
      let lenU := max tMaxF (delta + tMaxT)
      let winU := extractWin44to30 dP K W0F lenU chunks
      let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
      let winF := winU % (1 <<< (30 * tMaxF))
      let winT := (winU >>> (30 * delta)) % (1 <<< (30 * tMaxT))
      let w240F := expandPow2Fast d0 30 240 winF
      let c0F := (prefixW 240 tMaxF w240F) <<< 240
      let c1F := (prefixW 240 tMaxF (fast d0 240 w240F)) <<< 240
      let momTF := (AF * low0F + s * low1F) * onesFast 240 (tMaxF + 1) + (AF + s * W0F) * c0F + s * c1F
      let mF := ((dupPow2 dup d0 240 momTF) >>> (240 * phaseF)) % (1 <<< (240 * N))
      let w240T := expandPow2Fast d0 30 240 winT
      let c0T := (prefixW 240 tMaxT w240T) <<< 240
      let c1T := (prefixW 240 tMaxT (fast d0 240 w240T)) <<< 240
      let momTT := (AT * low0T + s * low1T) * onesFast 240 (tMaxT + 1) + (AT + s * W0T) * c0T + s * c1T
      let mT := ((dupPow2 dup d0 240 momTT) >>> (240 * phaseT)) % (1 <<< (240 * N))
      (mF, mT)

set_option maxHeartbeats 8000000 in
theorem evalStageMom44Pair_eq {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOutStage k p * KStage k p, g m < 2 ^ 30)
    (hchunks : ∀ c < nOutStage k p, chunks.getD c 0 = packed 44 (KStage k p) (fun r => g (c * KStage k p + r) + (2 ^ 43 - 2 ^ 29))) :
    evalStageMom44Pair seg k p chunks = (evalStageMom44 seg k p false chunks, evalStageMom44 seg k p true chunks) := by
  by_cases hp1 : p = 1
  · subst hp1
    simp [evalStageMom44Pair, evalStageMom44]
  · obtain ⟨hKd, hK28, _, hK_pos, _⟩ := coord_params_ok k hk p hp
    have hK23 : KStage k p ≤ 2 ^ 24 := (mom_params_ok seg k hk p hp).2.2.2.2.1
    have hlim_le : limS k p ≤ nOutStage k p * KStage k p := (mom_params_ok seg k hk p hp).2.2.2.2.2.1
    have hmetaF := (mom_params_ok seg k hk p hp).2.2.2.2.2.2 false
    have hmetaT := (mom_params_ok seg k hk p hp).2.2.2.2.2.2 true
    have hW0F_lim := hmetaF.1 hp1
    have hW0T_lim := hmetaT.1 hp1
    have hW0_all : ∀ k' ≤ 4, ∀ p' ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        stageW0 seg k' p' false ≤ stageW0 seg k' p' true := by fin_cases seg <;> decide +kernel
    have hW0_le : stageW0 seg k p false ≤ stageW0 seg k p true := hW0_all k hk p hp
    set W0F := stageW0 seg k p false
    set W0T := stageW0 seg k p true
    set delta := W0T - W0F
    have hW0_add : W0F + delta = W0T := by omega
    have hlowF_eq : lowSumsRange44to30 (KStage k p) W0F chunks =
        (∑ m ∈ range W0F, g m, ∑ m ∈ range W0F, m * g m) :=
      lowSumsRange44to30_eq hK_pos hK23 (hW0F_lim.trans hlim_le) hg_fit hchunks
    have hlowT_eq : lowSumsRange44to30 (KStage k p) W0T chunks =
        (∑ m ∈ range W0T, g m, ∑ m ∈ range W0T, m * g m) :=
      lowSumsRange44to30_eq hK_pos hK23 (hW0T_lim.trans hlim_le) hg_fit hchunks
    have hadd_delta_eq : ∀ lenU, delta ≤ lenU → W0F + lenU ≤ nOutStage k p * KStage k p →
        addWinDelta W0F delta (extractWin44to30 (dChunk k p) (KStage k p) W0F lenU chunks)
          (lowSumsRange44to30 (KStage k p) W0F chunks).1 (lowSumsRange44to30 (KStage k p) W0F chunks).2 =
          lowSumsRange44to30 (KStage k p) W0T chunks := by
      intro lenU hdl hbd
      rw [extractWin44to30_eq hK_pos hKd hK28 hbd hg_fit hchunks,
        addWinDelta_eq hdl g (fun r hr => hg_fit _ (by omega)), hlowF_eq, hlowT_eq]
      dsimp only
      rw [← hW0_add, Finset.sum_range_add, Finset.sum_range_add]
    have hsliceF_eq : ∀ lenF lenU, lenF ≤ lenU → W0F + lenU ≤ nOutStage k p * KStage k p →
        (extractWin44to30 (dChunk k p) (KStage k p) W0F lenU chunks) % (1 <<< (30 * lenF)) =
          extractWin44to30 (dChunk k p) (KStage k p) W0F lenF chunks := by
      intro lenF lenU hfl hbd
      rw [extractWin44to30_eq hK_pos hKd hK28 hbd hg_fit hchunks,
        extractWin44to30_eq hK_pos hKd hK28 (by omega : W0F + lenF ≤ nOutStage k p * KStage k p) hg_fit hchunks]
      have hsp := (Ap2PowHistLanes.splitWord 30 lenF (lenU - lenF) (fun r => g (W0F + r)) (fun r hr => hg_fit _ (by omega))).1
      rwa [show lenF + (lenU - lenF) = lenU by omega] at hsp
    have hsliceT_eq : ∀ lenT lenU, delta + lenT ≤ lenU → W0F + lenU ≤ nOutStage k p * KStage k p →
        ((extractWin44to30 (dChunk k p) (KStage k p) W0F lenU chunks) >>> (30 * delta)) % (1 <<< (30 * lenT)) =
          extractWin44to30 (dChunk k p) (KStage k p) W0T lenT chunks := by
      intro lenT lenU htl hbd
      rw [extractWin44to30_eq hK_pos hKd hK28 hbd hg_fit hchunks,
        extractWin44to30_eq hK_pos hKd hK28 (by omega : W0T + lenT ≤ nOutStage k p * KStage k p) hg_fit hchunks]
      have hsp1 := (Ap2PowHistLanes.splitWord 30 delta (lenU - delta) (fun r => g (W0F + r)) (fun r hr => hg_fit _ (by omega))).2
      rw [show delta + (lenU - delta) = lenU by omega] at hsp1
      rw [hsp1]
      have hfun_sh : (fun j => g (W0F + (delta + j))) = fun j => g (W0T + j) :=
        funext fun j => by congr 1; omega
      rw [hfun_sh]
      have hsp2 := (Ap2PowHistLanes.splitWord 30 lenT (lenU - delta - lenT) (fun j => g (W0T + j))
        (fun r hr => hg_fit _ (by omega))).1
      rwa [show lenT + (lenU - delta - lenT) = lenU - delta by omega] at hsp2
    by_cases hmod : QuadAP.ws k seg % stageStride p = 0
    · have hwinF_lim := (hmetaF.2.2.2.1 hp1 hmod).1
      have hwinT_lim := (hmetaT.2.2.2.1 hp1 hmod).1
      set len := (QuadAP.ws k seg / stageStride p) * (QuadAP.NGrid k seg - 1)
      have hbdU : W0F + (delta + len) ≤ nOutStage k p * KStage k p := by
        have := hwinT_lim.trans hlim_le; dsimp [W0T, len] at *; omega
      have hlowT := hadd_delta_eq (delta + len) (by omega) hbdU
      have hwinF := hsliceF_eq len (delta + len) (by omega) hbdU
      have hwinT := hsliceT_eq len (delta + len) le_rfl hbdU
      unfold evalStageMom44Pair evalStageMom44
      simp only [hp1, hmod, ↓reduceIte]
      dsimp only [W0F, W0T, delta, len] at hlowT hwinF hwinT ⊢
      rw [hlowT, hwinF, hwinT]
    · have hwinF_lim := (hmetaF.2.2.2.2 hp1 hmod).2.1
      have hwinT_lim := (hmetaT.2.2.2.2 hp1 hmod).2.1
      set dup := Nat.log2 (stageStride p / QuadAP.ws k seg)
      set tMaxF := ((stageBase seg k p false % stageStride p) / QuadAP.ws k seg + QuadAP.NGrid k seg - 1) / (2 ^ dup)
      set tMaxT := ((stageBase seg k p true % stageStride p) / QuadAP.ws k seg + QuadAP.NGrid k seg - 1) / (2 ^ dup)
      set lenU := max tMaxF (delta + tMaxT)
      have hbdU : W0F + lenU ≤ nOutStage k p * KStage k p := by
        have h1 := hwinF_lim.trans hlim_le
        have h2 := hwinT_lim.trans hlim_le
        dsimp [W0F, W0T, delta, tMaxF, tMaxT, dup, lenU] at *
        omega
      have hlowT := hadd_delta_eq lenU (le_trans (le_add_right le_rfl) (le_max_right _ _)) hbdU
      have hwinF := hsliceF_eq tMaxF lenU (le_max_left _ _) hbdU
      have hwinT := hsliceT_eq tMaxT lenU (le_max_right _ _) hbdU
      unfold evalStageMom44Pair evalStageMom44
      simp only [hp1, hmod, ↓reduceIte]
      dsimp only [W0F, W0T, delta, tMaxF, tMaxT, dup, lenU] at hlowT hwinF hwinT ⊢
      rw [hlowT, hwinF, hwinT]

def evalStageMom44PairSplitLen (k p : ℕ) : ℕ :=
  let s := stageStride p
  let N := QuadAP.NGrid k seg
  let W0F := stageW0 seg k p false
  let W0T := stageW0 seg k p true
  let delta := W0T - W0F
  if QuadAP.ws k seg % s = 0 then
    delta + (QuadAP.ws k seg / s) * (N - 1)
  else
    let dup := Nat.log2 (s / QuadAP.ws k seg)
    let phaseF := (stageBase seg k p false % s) / QuadAP.ws k seg
    let phaseT := (stageBase seg k p true % s) / QuadAP.ws k seg
    let tMaxF := (phaseF + N - 1) / (2 ^ dup)
    let tMaxT := (phaseT + N - 1) / (2 ^ dup)
    max tMaxF (delta + tMaxT)

def evalStageMom44SideSplit (k p : ℕ) (isHi : Bool) (low0F low1F winU : ℕ) : ℕ :=
  let s := stageStride p
  let N := QuadAP.NGrid k seg
  let W0F := stageW0 seg k p false
  let W0T := stageW0 seg k p true
  let AF := stageA k p false
  let AT := stageA k p true
  let delta := W0T - W0F
  if QuadAP.ws k seg % s = 0 then
    let step := QuadAP.ws k seg / s
    let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
    let len := step * (N - 1)
    let d := dGrid seg k
    let ones := onesFast 240 N
    if !isHi then
      let winF := winU % (1 <<< (30 * len))
      let (cntWF, delWF) := foldB b d (N - 1) winF
      let c0F := (prefixW 240 (N - 1) cntWF) <<< 240
      let d0F := (prefixW 240 (N - 1) delWF) <<< 240
      let c1F := (prefixW 240 (N - 1) (fast d 240 cntWF)) <<< 240
      (AF * low0F + s * low1F) * ones + (AF + s * W0F) * c0F + s * d0F + (s * step) * c1F
    else
      let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
      let winT := (winU >>> (30 * delta)) % (1 <<< (30 * len))
      let (cntWT, delWT) := foldB b d (N - 1) winT
      let c0T := (prefixW 240 (N - 1) cntWT) <<< 240
      let d0T := (prefixW 240 (N - 1) delWT) <<< 240
      let c1T := (prefixW 240 (N - 1) (fast d 240 cntWT)) <<< 240
      (AT * low0T + s * low1T) * ones + (AT + s * W0T) * c0T + s * d0T + (s * step) * c1T
  else
    let dup := Nat.log2 (s / QuadAP.ws k seg)
    let d0 := dGrid seg k - dup
    let phaseF := (stageBase seg k p false % s) / QuadAP.ws k seg
    let phaseT := (stageBase seg k p true % s) / QuadAP.ws k seg
    let tMaxF := (phaseF + N - 1) / (2 ^ dup)
    let tMaxT := (phaseT + N - 1) / (2 ^ dup)
    if !isHi then
      let winF := winU % (1 <<< (30 * tMaxF))
      let w240F := expandPow2Fast d0 30 240 winF
      let c0F := (prefixW 240 tMaxF w240F) <<< 240
      let c1F := (prefixW 240 tMaxF (fast d0 240 w240F)) <<< 240
      let momTF := (AF * low0F + s * low1F) * onesFast 240 (tMaxF + 1) + (AF + s * W0F) * c0F + s * c1F
      ((dupPow2 dup d0 240 momTF) >>> (240 * phaseF)) % (1 <<< (240 * N))
    else
      let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
      let winT := (winU >>> (30 * delta)) % (1 <<< (30 * tMaxT))
      let w240T := expandPow2Fast d0 30 240 winT
      let c0T := (prefixW 240 tMaxT w240T) <<< 240
      let c1T := (prefixW 240 tMaxT (fast d0 240 w240T)) <<< 240
      let momTT := (AT * low0T + s * low1T) * onesFast 240 (tMaxT + 1) + (AT + s * W0T) * c0T + s * c1T
      ((dupPow2 dup d0 240 momTT) >>> (240 * phaseT)) % (1 <<< (240 * N))

def mkBiasPack (k : ℕ) : BiasPack :=
  let getB := fun p isHi => evalStageMom seg k p isHi (biasChunks k p)
  ⟨840 * getB 1 false + 280 * getB 3 false + 168 * getB 5 false + 120 * getB 7 false,
   420 * getB 2 true  + 210 * getB 4 true  + 140 * getB 6 true,
   840 * getB 1 true  + 280 * getB 3 true  + 168 * getB 5 true  + 120 * getB 7 true,
   420 * getB 2 false + 210 * getB 4 false + 140 * getB 6 false,
   biasFast 240 (QuadAP.NGrid k seg)⟩

end QuadAP.Power
