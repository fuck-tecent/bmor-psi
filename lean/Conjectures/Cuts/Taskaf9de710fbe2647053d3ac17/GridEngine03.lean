import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.GridEngine02

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

set_option maxHeartbeats 1800000 in
theorem znv_hi {q a c4 c5 w4 w5 : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {ZU YR Yd Qs QL Y4 Qq Qe : ℕ}
    {Vw Qt : List ℕ} {pH0 pH2 : ℕ}
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hb4 : zH 1 c4 (w4 - 4) Z0) (hb5 : zH 1 c5 (w5 - 5) Z3)
    (hb6 : zH 1 4 6 Z4) (hb7 : zH 1 4 9 ZX)
    (hL4 : c4 * L_c64 1 4 c4 + (w4 - 4) ≤ zo64 1 4) (hL5 : c5 * L_c64 1 5 c5 + (w5 - 5) ≤ zo64 1 5)
    (hL6 : 4 * L_c64 1 6 4 + 6 ≤ zo64 1 6) (hL7 : 4 * L_c64 1 7 4 + 9 ≤ zo64 1 7)
    (honesB0 : ZU = Nat.mul (zm 52 (2 * 69824 + 8)) Ql)
    (hmaskN52 : YR = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1)
    (hmask2W : Yd = Nat.mul (zm 52 (2 * 69824 + 8)) (Nat.sub (Nat.shiftLeft 1 26) 1))
    (U7 : Qs = Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1))
    (hmask104 : QL = Nat.sub (Nat.shiftLeft 1 (Nat.mul 104 69824)) 1)
    (hmaskWinW : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 (4 * 69824))) 1)
    (JZ : Qq = Nat.mul (zm 16 370032) (Nat.sub (Nat.shiftLeft 1 8) 1))
    (J1 : Qe = Nat.mul (zm 48 123344) (Nat.sub (Nat.shiftLeft 1 16) 1))
    (hidx52 : Vw = JG 18 52)
    (hmsExp7 : Qt = Q8 15 26 104)
    (hfit1 : ∀ i < zo64 1 1, count q B (zc 1) 1 a i < 2 ^ 8)
    (heval : zdf_hi w4 w5 12 16
      ZU YR Yd Qs QL Y4 Qq Qe Vw Qt
      (word (2 ^ 8) (zo64 1 1) (count q B (zc 1) 1 a))
      (word (2 ^ 26) (4 * 69824 + 16) (fun p => if zl64 1 2 2 + p < zp64 1 2 then zi q B (Yb 1 2) a (zl64 1 2 2 + p) else 0),
       ∑ i ∈ range (zl64 1 2 2), (2 * origin + 1 * i) * zi q B (Yb 1 2) a i,
       ∑ i ∈ range (zl64 1 2 2 + 2), (2 * origin + 2 * 1 + 1 * i) * zi q B (Yb 1 2) a i)
      (word (2 ^ 26) (4 * 69824 + 16) (fun p => if zl64 1 3 3 + p < zp64 1 3 then zi q B (Yb 1 3) a (zl64 1 3 3 + p) else 0),
       ∑ i ∈ range (zl64 1 3 3), (3 * origin + 1 * i) * zi q B (Yb 1 3) a i,
       ∑ i ∈ range (zl64 1 3 3 + 3), (3 * origin + 3 * 1 + 1 * i) * zi q B (Yb 1 3) a i)
      (word (2 ^ 26) (4 * 69824 + 16) (fun p => if zl64 1 4 w4 + p < c4 * L_c64 1 4 c4 then zi q B (zq c4 Z0) a (zl64 1 4 w4 + p) else 0),
       ∑ i ∈ range (zl64 1 4 w4), (4 * origin + 1 * i) * zi q B (zq c4 Z0) a i,
       ∑ i ∈ range (zl64 1 4 w4 + w4), (4 * origin + w4 * 1 + 1 * i) * zi q B (zq c4 Z0) a i)
      (word (2 ^ 26) (4 * 69824 + 16) (fun p => if zl64 1 5 w5 + p < c5 * L_c64 1 5 c5 then zi q B (zq c5 Z3) a (zl64 1 5 w5 + p) else 0),
       ∑ i ∈ range (zl64 1 5 w5), (5 * origin + 1 * i) * zi q B (zq c5 Z3) a i,
       ∑ i ∈ range (zl64 1 5 w5 + w5), (5 * origin + w5 * 1 + 1 * i) * zi q B (zq c5 Z3) a i)
      (word (2 ^ 26) (4 * 69824 + 16) (fun p => if zl64 1 6 12 + p < 4 * L_c64 1 6 4 then zi q B (zq 4 Z4) a (zl64 1 6 12 + p) else 0),
       ∑ i ∈ range (zl64 1 6 12), (6 * origin + 1 * i) * zi q B (zq 4 Z4) a i,
       ∑ i ∈ range (zl64 1 6 12 + 12), (6 * origin + 12 * 1 + 1 * i) * zi q B (zq 4 Z4) a i)
      (word (2 ^ 26) (L_c64 1 7 4) (zi q B ZX a)) =
      (true, (pH0, pH2))) :
    ∃ pfH : ℕ → ℕ,
      pH0 = word (2 ^ 104) 69824 (fun m => pfH (4 * m)) ∧ pH2 = word (2 ^ 104) 69824 (fun m => pfH (4 * m + 2)) ∧
      (∀ u < 4 * 69824, pfH u < 2 ^ 80) ∧
      (∀ u < 4 * 69824, ∀ j, J0_64 ≤ j →
        (Zl 1 2 2 false ≤ j ∧ (j - Zl 1 2 2 false) / 1 = zx64 1 2 2 true + u ∧ zx64 1 2 2 true + u < zp64 1 2) →
        (Zl 1 3 3 true ≤ j ∧ (j - Zl 1 3 3 true) / 1 = zx64 1 3 3 true + u ∧ zx64 1 3 3 true + u < zp64 1 3) →
        (Zl 1 4 w4 false ≤ j ∧ (j - Zl 1 4 w4 false) / 1 = zx64 1 4 w4 true + u ∧ zx64 1 4 w4 true + u < c4 * L_c64 1 4 c4) →
        (Zl 1 5 w5 true ≤ j ∧ (j - Zl 1 5 w5 true) / 1 = zx64 1 5 w5 true + u ∧ zx64 1 5 w5 true + u < c5 * L_c64 1 5 c5) →
        (Zl 1 6 12 false ≤ j ∧ (j - Zl 1 6 12 false) / 1 = zx64 1 6 12 true + u ∧ zx64 1 6 12 true + u < 4 * L_c64 1 6 4) →
        (j < Zl 1 7 16 true → u < Zn64 1 16 true) →
        (Zl 1 7 16 true ≤ j → Zn64 1 16 true ≤ u ∧ (j - Zl 1 7 16 true) / 1 = u - Zn64 1 16 true ∧ u - Zn64 1 16 true < 4 * L_c64 1 7 4) →
        (pfH u : ℤ) = (ZR Ql 1 J0_64 u : ℤ) + (Yc : ℤ) + (VX 1 q w4 w5 12 16 (zq c4 Z0) (zq c5 Z3) (zq 4 Z4) (zq 4 ZX) a j).hi) := by
  have Pl : 2 ^ 26 < 2 ^ 52 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hqm_ev : ∀ k w, 2 ≤ k → k ≤ 6 → k % 2 = 0 → w ≤ 16 → zx64 1 k w true = zl64 1 k w := fun k w _ _ hpar _ => by
    unfold zx64 zl64 Zl; simp only [hpar, Nat.zero_ne_one, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hqm_od : ∀ k w, 2 ≤ k → k ≤ 6 → k % 2 = 1 → w ≤ 16 → zx64 1 k w true = zl64 1 k w + w := fun k w _ hk6 hpar hw => by
    unfold zx64 zl64 Zl; simp only [hpar, ↓reduceIte, Nat.div_one, Nat.mul_one]
    have hko : k * origin ≤ 6 * origin := Nat.mul_le_mul_right origin hk6
    dsimp only [J0_64, origin] at *; omega
  have hq2 := hqm_ev 2 2 (by decide) (by decide) (by decide) (by decide)
  have hq3 := hqm_od 3 3 (by decide) (by decide) (by decide) (by decide)
  have hq4 := hqm_ev 4 w4 (by decide) (by decide) (by decide) (by omega)
  have hq5 := hqm_od 5 w5 (by decide) (by decide) (by decide) (by omega)
  have hq6 := hqm_ev 6 12 (by decide) (by decide) (by decide) (by decide)
  have hc2_cap : ∀ i < zp64 1 2, zi q B (Yb 1 2) a i ≤ Y2_64 1 2 := fun i hi => by
    dsimp only [Yb]; rw [It]; exact (zaE q B (zc 1) 2 a i).trans (FY64 (by decide) (by decide) (by decide) (by decide) (hi.trans_le (by decide +kernel)))
  have hc3_cap : ∀ i < zp64 1 3, zi q B (Yb 1 3) a i ≤ Y2_64 1 3 := fun i hi => by
    dsimp only [Yb]; rw [It]; exact (zaE q B (zc 1) 3 a i).trans (FY64 (by decide) (by decide) (by decide) (by decide) (hi.trans_le (by decide +kernel)))
  have hc4_cap : ∀ i < c4 * L_c64 1 4 c4, zi q B (zq c4 Z0) a i ≤ 3 * Y2_64 1 4 := fun i hi =>
    (UT64 (by decide) (by decide) (by decide) (by decide) hc4 hb4 hi hL4).trans (Nat.mul_le_mul_right _ (by omega))
  have hc5_cap : ∀ i < c5 * L_c64 1 5 c5, zi q B (zq c5 Z3) a i ≤ 8 * Y2_64 1 5 := fun i hi =>
    (UT64 (by decide) (by decide) (by decide) (by decide) hc5 hb5 hi hL5).trans (Nat.mul_le_mul_right _ (by omega))
  have hc6_cap : ∀ i < 4 * L_c64 1 6 4, zi q B (zq 4 Z4) a i ≤ 7 * Y2_64 1 6 := fun i hi =>
    UT64 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 hi hL6
  have hc7_cap : ∀ i < 4 * L_c64 1 7 4, zi q B (zq 4 ZX) a i ≤ 10 * Y2_64 1 7 := fun i hi =>
    UT64 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 hi hL7
  have hcap_lt26 : ∀ k (m : ℕ), 2 ≤ k → k ≤ 7 → m ≤ (if k = 2 then 1 else if k = 3 then 1 else if k = 4 then 3 else if k = 5 then 8 else if k = 6 then 7 else 10) * Y2_64 1 k → m < 2 ^ 26 := by
    intro k m hk2 hk7 hm; interval_cases k <;> (simp [Y2_64] at hm ⊢; omega)
  have hc7_idx_lt : ∀ i < L_c64 1 7 4, zi q B ZX a i < 2 ^ 26 := fun i hi => by
    have h := hc7_cap (4 * i) (Nat.mul_lt_mul_of_pos_left hi (by decide))
    rw [KA (by decide), Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ (by decide)] at h
    exact hcap_lt26 7 _ (by decide) (by decide) h
  have hexp7 : VI 26 104 Qt (word (2 ^ 26) (L_c64 1 7 4) (zi q B ZX a)) =
      word (2 ^ 26) (4 * L_c64 1 7 4) (zi q B (zq 4 ZX) a) := by
    rw [hmsExp7, Z9 (by decide +kernel : L_c64 1 7 4 ≤ 2 ^ 15), show (104 : ℕ) = 4 * 26 by decide,
        zaG (d := 15) (w := 26) (c := 4) (by decide) (by decide) _ (fun i _ => by split_ifs with h; exact hc7_idx_lt i h; exact Nat.two_pow_pos 26)]
    rw [show 2 ^ 15 * 4 = 4 * 2 ^ 15 by ring, Z9 (Nat.mul_le_mul_left 4 (by decide +kernel : L_c64 1 7 4 ≤ 2 ^ 15))]
    refine zT fun j _ => ?_; rw [KA (by decide)]
    by_cases Ye : j % 4 = 0
    · rw [if_pos Ye, if_pos Ye]
      have hiff : j / 4 < L_c64 1 7 4 ↔ j < 4 * L_c64 1 7 4 := by rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
      by_cases hj : j / 4 < L_c64 1 7 4; rw [if_pos hj, if_pos (hiff.mp hj)]; rw [if_neg hj, if_neg (fun h => hj (hiff.mpr h))]
    · rw [if_neg Ye, if_neg Ye]; split_ifs <;> rfl
  unfold zdf_hi at heval; dsimp only at heval; simp only [bindN_eq, Kg] at heval
  rw [hexp7, zf0_64 hmaskWinW _ (fun i hi => hcap_lt26 7 _ (by decide) (by decide) (hc7_cap i hi)),
      zf5_64 (M2 := 370032) (P6 := 123344) (by decide +kernel) (by decide) (by decide) JZ J1 _ hfit1] at heval
  generalize hposH_def : Nat.add Yc _ = posH at heval
  generalize hnegH_def : Nat.add (Nat.mul 210 _) _ = negH at heval
  by_cases hcond1 : (!Nat.ble negH posH) = true
  · rw [if_pos hcond1] at heval; simp at heval
  · rw [if_neg hcond1] at heval
    have hleH : negH ≤ posH := Nat.le_of_ble_eq_true (F2_64 hcond1)
    set baseH := Nat.sub posH negH
    by_cases hcond2 : (!Nat.ble baseH Je) = true
    · rw [if_pos hcond2] at heval; simp at heval
    · rw [if_neg hcond2] at heval
      have hbH_lt : baseH < 2 ^ 69 := by have h1 : baseH ≤ Je := Nat.le_of_ble_eq_true (F2_64 hcond2); dsimp only [Je] at h1; omega
      have hspW : ∀ (g : ℕ → ℕ), (∀ p < 4 * 69824 + 16, g p < 2 ^ 26) →
          QO 26 Yd (word (2 ^ 26) (4 * 69824 + 16) g) =
            (word (2 ^ 52) (2 * 69824 + 8) (fun r => g (2 * r)), word (2 ^ 52) (2 * 69824 + 8) (fun r => g (2 * r + 1))) := fun g hg =>
        ER64 (W := 26) (W2 := 52) (M := 2 * 69824 + 8) (by decide) (by decide) hmask2W g hg
      have hspW7 : ∀ (g : ℕ → ℕ), (∀ p < 4 * 69824, g p < 2 ^ 26) →
          QO 26 Yd (word (2 ^ 26) (4 * 69824) g) =
            (word (2 ^ 52) (2 * 69824) (fun r => g (2 * r)), word (2 ^ 52) (2 * 69824) (fun r => g (2 * r + 1))) := fun g hg => by
        rw [Z9 (by decide : 4 * 69824 ≤ 4 * 69824 + 16), hspW _ (fun p _ => by split_ifs with h; exact hg p h; exact Nat.two_pow_pos 26)]
        refine Prod.ext ?_ ?_
        · dsimp only; rw [Z9 (by decide : 2 * 69824 ≤ 2 * 69824 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * 69824 <;> simp [h, show 2 * r < 4 * 69824 ↔ r < 2 * 69824 by omega]
        · dsimp only; rw [Z9 (by decide : 2 * 69824 ≤ 2 * 69824 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * 69824 <;> simp [h, show 2 * r + 1 < 4 * 69824 ↔ r < 2 * 69824 by omega]
      rw [hspW _ (fun p _ => by split_ifs with h; exact hcap_lt26 2 _ (by decide) (by decide) (by simpa using hc2_cap _ h); exact Nat.two_pow_pos 26),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_lt26 3 _ (by decide) (by decide) (by simpa using hc3_cap _ h); exact Nat.two_pow_pos 26),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_lt26 4 _ (by decide) (by decide) (hc4_cap _ h); exact Nat.two_pow_pos 26),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_lt26 5 _ (by decide) (by decide) (hc5_cap _ h); exact Nat.two_pow_pos 26),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_lt26 6 _ (by decide) (by decide) (hc6_cap _ h); exact Nat.two_pow_pos 26),
          hspW7 _ (fun p _ => by split_ifs with h; exact hcap_lt26 7 _ (by decide) (by decide) (hc7_cap _ h.2); exact Nat.two_pow_pos 26)] at heval
      dsimp only at heval
      rw [K0_64 (W2 := 52) (N52 := 2 * 69824) (k := 3) (by decide)
            (fun p => if zl64 1 3 3 + p < zp64 1 3 then zi q B (Yb 1 3) a (zl64 1 3 3 + p) else 0)
            (fun p _ => by split_ifs with h; exact (hcap_lt26 3 _ (by decide) (by decide) (by simpa using hc3_cap _ h)).trans Pl; exact Nat.two_pow_pos 52),
          K0_64 (W2 := 52) (N52 := 2 * 69824) (k := w5) (by omega)
            (fun p => if zl64 1 5 w5 + p < c5 * L_c64 1 5 c5 then zi q B (zq c5 Z3) a (zl64 1 5 w5 + p) else 0)
            (fun p _ => by split_ifs with h; exact (hcap_lt26 5 _ (by decide) (by decide) (hc5_cap _ h)).trans Pl; exact Nat.two_pow_pos 52)] at heval
      dsimp only at heval
      have hk7H_pad : ∀ (g : ℕ → ℕ),
          word (2 ^ 52) (2 * 69824) (fun r => g (2 * r)) = word (2 ^ 52) (2 * 69824 + 8) (fun r => if 2 * r < 4 * 69824 then g (2 * r) else 0) ∧
          word (2 ^ 52) (2 * 69824) (fun r => g (2 * r + 1)) = word (2 ^ 52) (2 * 69824 + 8) (fun r => if 2 * r + 1 < 4 * 69824 then g (2 * r + 1) else 0) := fun g => by
        constructor
        · rw [Z9 (by decide : 2 * 69824 ≤ 2 * 69824 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * 69824 <;> simp [h, show 2 * r < 4 * 69824 ↔ r < 2 * 69824 by omega]
        · rw [Z9 (by decide : 2 * 69824 ≤ 2 * 69824 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * 69824 <;> simp [h, show 2 * r + 1 < 4 * 69824 ↔ r < 2 * 69824 by omega]
      let f2H : ℕ → ℕ := fun p => if zl64 1 2 2 + p < zp64 1 2 then zi q B (Yb 1 2) a (zl64 1 2 2 + p) else 0
      let f3H : ℕ → ℕ := fun p => if p + 3 < 2 * (2 * 69824 + 8) then (if zl64 1 3 3 + (p + 3) < zp64 1 3 then zi q B (Yb 1 3) a (zl64 1 3 3 + (p + 3)) else 0) else 0
      let f4H : ℕ → ℕ := fun p => if zl64 1 4 w4 + p < c4 * L_c64 1 4 c4 then zi q B (zq c4 Z0) a (zl64 1 4 w4 + p) else 0
      let f5H : ℕ → ℕ := fun p => if p + w5 < 2 * (2 * 69824 + 8) then (if zl64 1 5 w5 + (p + w5) < c5 * L_c64 1 5 c5 then zi q B (zq c5 Z3) a (zl64 1 5 w5 + (p + w5)) else 0) else 0
      let f6H : ℕ → ℕ := fun p => if zl64 1 6 12 + p < 4 * L_c64 1 6 4 then zi q B (zq 4 Z4) a (zl64 1 6 12 + p) else 0
      let f7H : ℕ → ℕ := fun p => if p < 4 * 69824 then (if Zn64 1 16 true ≤ p ∧ p - Zn64 1 16 true < 4 * L_c64 1 7 4 then zi q B (zq 4 ZX) a (p - Zn64 1 16 true) else 0) else 0
      have hbH := zdh64 (f2 := f2H) (f3 := f3H) (f4 := f4H) (f5 := f5H) (f6 := f6H) (f7 := f7H) true hw4 hw5 rfl rfl
        (fun p _ => by dsimp only [f2H]; split_ifs with h; exact hc2_cap _ h; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f3H]; split_ifs with h1 h2; exact hc3_cap _ h2; exact Nat.zero_le _; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f4H]; split_ifs with h; exact hc4_cap _ h; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f5H]; split_ifs with h1 h2; exact hc5_cap _ h2; exact Nat.zero_le _; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f6H]; split_ifs with h; exact hc6_cap _ h; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f7H]; split_ifs with h1 h2; exact hc7_cap _ h2.2; exact Nat.zero_le _; exact Nat.zero_le _)
      obtain ⟨pfH, hpfHW, zb2, hpfHZ⟩ := zeC64 (Jb := J0_64) (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16) (B0 := Ql) (Y0 := baseH)
        (by decide) hw4.1 hw5.1 (by decide) (by decide) hbH_lt true honesB0 hmaskN52 U7 hmask104 hidx52
        hbH.1 hbH.2.1 (fun p hp => by have := hbH.2.2.2.1 p hp; omega) hbH.2.2.2.2.1 hbH.2.2.2.2.2
      have hk7H_e := (hk7H_pad (fun p => if Zn64 1 16 true ≤ p ∧ p - Zn64 1 16 true < 4 * L_c64 1 7 4 then zi q B (zq 4 ZX) a (p - Zn64 1 16 true) else 0)).1
      have hk7H_o := (hk7H_pad (fun p => if Zn64 1 16 true ≤ p ∧ p - Zn64 1 16 true < 4 * L_c64 1 7 4 then zi q B (zq 4 ZX) a (p - Zn64 1 16 true) else 0)).2
      rw [hk7H_e, hk7H_o] at heval
      change (true,
        FF64 J0_64 _ _ _ _ _ _ _ _ _ _ _ true baseH
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f2H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f2H (2 * r + 1))
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f3H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f3H (2 * r + 1))
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f4H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f4H (2 * r + 1))
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f5H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f5H (2 * r + 1))
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f6H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f6H (2 * r + 1))
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f7H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f7H (2 * r + 1))) = _ at heval
      rw [hpfHW] at heval; simp only [Prod.mk.injEq] at heval
      obtain ⟨_, eH0, eH2⟩ := heval
      have hbaseHZ : (baseH : ℤ) = (Yc : ℤ) +
          (420 * ((origin * (∑ i ∈ range (zo64 1 1), count q B (zc 1) 1 a i) + 1 * (∑ i ∈ range (zo64 1 1), i * count q B (zc 1) 1 a i)) +
                  1 * (∑ i ∈ range (zo64 1 1), count q B (zc 1) 1 a i) : ℕ) +
           140 * (∑ i ∈ range (zx64 1 3 3 true), (Y9 1 3 3 true + 1 * i) * zi q B (Yb 1 3) a i : ℕ) +
           84 * (∑ i ∈ range (zx64 1 5 w5 true), (Y9 1 5 w5 true + 1 * i) * zi q B (zq c5 Z3) a i : ℕ)) -
          (210 * (∑ i ∈ range (zx64 1 2 2 true), (Y9 1 2 2 false + 1 * i) * zi q B (Yb 1 2) a i : ℕ) +
           105 * (∑ i ∈ range (zx64 1 4 w4 true), (Y9 1 4 w4 false + 1 * i) * zi q B (zq c4 Z0) a i : ℕ) +
           70 * (∑ i ∈ range (zx64 1 6 12 true), (Y9 1 6 12 false + 1 * i) * zi q B (zq 4 Z4) a i : ℕ)) := by
        dsimp only [baseH]; rw [ZN, Int.ofNat_sub hleH, ← hposH_def, ← hnegH_def]
        simp only [Zg, Zh, Y9, Bool.false_eq_true, ↓reduceIte, hq2, hq3, hq4, hq5, hq6, Nat.one_mul]; push_cast; ring
      have sc : ∀ (u' : ℕ), u' < 4 * 69824 → ∀ (c : ℤ) (g1 g2 : ℕ → ℕ), (∀ p < 4 * 69824, g1 p = g2 p) →
          ∑ p ∈ range (u' + 1), (c + (p : ℤ)) * (g1 p : ℤ) = ∑ p ∈ range (u' + 1), (c + (p : ℤ)) * (g2 p : ℤ) :=
        fun u' hu' c g1 g2 hg => Finset.sum_congr rfl fun p hp => by rw [hg p (by have := Finset.mem_range.mp hp; omega)]
      have hf2H : ∀ p < 4 * 69824, f2H p = if zx64 1 2 2 true + p < zp64 1 2 then zi q B (Yb 1 2) a (zx64 1 2 2 true + p) else 0 :=
        fun p _ => by dsimp only [f2H]; rw [hq2]
      have hf3H : ∀ p < 4 * 69824, f3H p = if zx64 1 3 3 true + p < zp64 1 3 then zi q B (Yb 1 3) a (zx64 1 3 3 true + p) else 0 :=
        fun p hp => by dsimp only [f3H]; rw [if_pos (by omega), show zl64 1 3 3 + (p + 3) = zx64 1 3 3 true + p by omega]
      have hf4H : ∀ p < 4 * 69824, f4H p = if zx64 1 4 w4 true + p < c4 * L_c64 1 4 c4 then zi q B (zq c4 Z0) a (zx64 1 4 w4 true + p) else 0 :=
        fun p _ => by dsimp only [f4H]; rw [hq4]
      have hf5H : ∀ p < 4 * 69824, f5H p = if zx64 1 5 w5 true + p < c5 * L_c64 1 5 c5 then zi q B (zq c5 Z3) a (zx64 1 5 w5 true + p) else 0 :=
        fun p hp => by dsimp only [f5H]; rw [if_pos (by omega), show zl64 1 5 w5 + (p + w5) = zx64 1 5 w5 true + p by omega]
      have hf6H : ∀ p < 4 * 69824, f6H p = if zx64 1 6 12 true + p < 4 * L_c64 1 6 4 then zi q B (zq 4 Z4) a (zx64 1 6 12 true + p) else 0 :=
        fun p _ => by dsimp only [f6H]; rw [hq6]
      have hf7H : ∀ p < 4 * 69824, f7H p = if Zn64 1 16 true ≤ p ∧ p - Zn64 1 16 true < 4 * L_c64 1 7 4 then zi q B (zq 4 ZX) a (p - Zn64 1 16 true) else 0 :=
        fun p hp => by dsimp only [f7H]; rw [if_pos hp]
      refine ⟨pfH, eH0.symm, eH2.symm, zb2, ?_⟩
      intro u hu j hj hk2 hk3 hk4 hk5 hk6 h7lt h7ge
      exact zaY_hi (q := q) (s := 1) (a := a) (M4 := 69824) (B0 := Ql) (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16)
        (L4f := c4 * L_c64 1 4 c4) (L5f := c5 * L_c64 1 5 c5) (L6f := 4 * L_c64 1 6 4) (L7f := 4 * L_c64 1 7 4)
        (f4 := zq c4 Z0) (f5 := zq c5 Z3) (f6 := zq 4 Z4) (f7 := zq 4 ZX)
        (Y0 := baseH) (pf := pfH) (by decide) (by decide) (by decide) (by omega) (by omega) (by decide) (by decide)
        (by decide +kernel) hbaseHZ
        (fun u' hu' => by
          have h := hpfHZ u' hu'
          simp only [↓reduceIte, rOf, Nat.cast_zero, sub_zero, Nat.cast_one, mul_one, one_mul] at h ⊢
          rw [h, sc u' hu' _ _ _ hf2H, sc u' hu' _ _ _ hf3H, sc u' hu' _ _ _ hf4H, sc u' hu' _ _ _ hf5H, sc u' hu' _ _ _ hf6H, sc u' hu' _ _ _ hf7H])
        hu hj hk2 hk3 hk4 hk5 hk6 h7lt h7ge

set_option maxHeartbeats 1800000 in
theorem znw_hi {q a c4 c5 w4 w5 : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {ZU YR Yd JF Y4 Qq Qe : ℕ}
    {Pa Qt : List ℕ} {pH : ℕ}
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hb4 : zH 1 c4 (w4 - 4) Z0) (hb5 : zH 1 c5 (w5 - 5) Z3)
    (hb6 : zH 1 4 6 Z4) (hb7 : zH 1 4 9 ZX)
    (hL4 : c4 * L_c64 1 4 c4 + (w4 - 4) ≤ zo64 1 4) (hL5 : c5 * L_c64 1 5 c5 + (w5 - 5) ≤ zo64 1 5)
    (hL6 : 4 * L_c64 1 6 4 + 6 ≤ zo64 1 6) (hL7 : 4 * L_c64 1 7 4 + 9 ≤ zo64 1 7)
    (honesB0 : ZU = Nat.mul (zm 52 (2 * 69824 + 8)) Ql)
    (hmaskN52 : YR = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1)
    (hmask2W : Yd = Nat.mul (zm 52 (2 * 69824 + 8)) (Nat.sub (Nat.shiftLeft 1 26) 1))
    (hmaskEv52 : JF = Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1))
    (hmaskWinW : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 (4 * 69824))) 1)
    (JZ : Qq = Nat.mul (zm 16 370032) (Nat.sub (Nat.shiftLeft 1 8) 1))
    (J1 : Qe = Nat.mul (zm 48 123344) (Nat.sub (Nat.shiftLeft 1 16) 1))
    (hidx104 : Pa = JG 17 104)
    (hmsExp7 : Qt = Q8 15 26 104)
    (hfit1 : ∀ i < zo64 1 1, count q B (zc 1) 1 a i < 2 ^ 8)
    (heval : zdg_hi w4 w5 12 16
      ZU YR Yd JF Y4 Qq Qe Pa Qt
      (word (2 ^ 8) (zo64 1 1) (count q B (zc 1) 1 a))
      (word (2 ^ 26) (4 * 69824 + 16) (fun p => if zl64 1 2 2 + p < zp64 1 2 then zi q B (Yb 1 2) a (zl64 1 2 2 + p) else 0),
       ∑ i ∈ range (zl64 1 2 2), (2 * origin + 1 * i) * zi q B (Yb 1 2) a i,
       ∑ i ∈ range (zl64 1 2 2 + 2), (2 * origin + 2 * 1 + 1 * i) * zi q B (Yb 1 2) a i)
      (word (2 ^ 26) (4 * 69824 + 16) (fun p => if zl64 1 3 3 + p < zp64 1 3 then zi q B (Yb 1 3) a (zl64 1 3 3 + p) else 0),
       ∑ i ∈ range (zl64 1 3 3), (3 * origin + 1 * i) * zi q B (Yb 1 3) a i,
       ∑ i ∈ range (zl64 1 3 3 + 3), (3 * origin + 3 * 1 + 1 * i) * zi q B (Yb 1 3) a i)
      (word (2 ^ 26) (4 * 69824 + 16) (fun p => if zl64 1 4 w4 + p < c4 * L_c64 1 4 c4 then zi q B (zq c4 Z0) a (zl64 1 4 w4 + p) else 0),
       ∑ i ∈ range (zl64 1 4 w4), (4 * origin + 1 * i) * zi q B (zq c4 Z0) a i,
       ∑ i ∈ range (zl64 1 4 w4 + w4), (4 * origin + w4 * 1 + 1 * i) * zi q B (zq c4 Z0) a i)
      (word (2 ^ 26) (4 * 69824 + 16) (fun p => if zl64 1 5 w5 + p < c5 * L_c64 1 5 c5 then zi q B (zq c5 Z3) a (zl64 1 5 w5 + p) else 0),
       ∑ i ∈ range (zl64 1 5 w5), (5 * origin + 1 * i) * zi q B (zq c5 Z3) a i,
       ∑ i ∈ range (zl64 1 5 w5 + w5), (5 * origin + w5 * 1 + 1 * i) * zi q B (zq c5 Z3) a i)
      (word (2 ^ 26) (4 * 69824 + 16) (fun p => if zl64 1 6 12 + p < 4 * L_c64 1 6 4 then zi q B (zq 4 Z4) a (zl64 1 6 12 + p) else 0),
       ∑ i ∈ range (zl64 1 6 12), (6 * origin + 1 * i) * zi q B (zq 4 Z4) a i,
       ∑ i ∈ range (zl64 1 6 12 + 12), (6 * origin + 12 * 1 + 1 * i) * zi q B (zq 4 Z4) a i)
      (word (2 ^ 26) (L_c64 1 7 4) (zi q B ZX a)) =
      (true, pH)) :
    ∃ pfH : ℕ → ℕ,
      pH = word (2 ^ 104) 69824 (fun q => pfH (4 * q)) ∧
      (∀ u < 4 * 69824, pfH u < 2 ^ 80) ∧
      (∀ u < 4 * 69824, ∀ j, J0_64 ≤ j →
        (Zl 1 2 2 false ≤ j ∧ (j - Zl 1 2 2 false) / 1 = zx64 1 2 2 true + u ∧ zx64 1 2 2 true + u < zp64 1 2) →
        (Zl 1 3 3 true ≤ j ∧ (j - Zl 1 3 3 true) / 1 = zx64 1 3 3 true + u ∧ zx64 1 3 3 true + u < zp64 1 3) →
        (Zl 1 4 w4 false ≤ j ∧ (j - Zl 1 4 w4 false) / 1 = zx64 1 4 w4 true + u ∧ zx64 1 4 w4 true + u < c4 * L_c64 1 4 c4) →
        (Zl 1 5 w5 true ≤ j ∧ (j - Zl 1 5 w5 true) / 1 = zx64 1 5 w5 true + u ∧ zx64 1 5 w5 true + u < c5 * L_c64 1 5 c5) →
        (Zl 1 6 12 false ≤ j ∧ (j - Zl 1 6 12 false) / 1 = zx64 1 6 12 true + u ∧ zx64 1 6 12 true + u < 4 * L_c64 1 6 4) →
        (j < Zl 1 7 16 true → u < Zn64 1 16 true) →
        (Zl 1 7 16 true ≤ j → Zn64 1 16 true ≤ u ∧ (j - Zl 1 7 16 true) / 1 = u - Zn64 1 16 true ∧ u - Zn64 1 16 true < 4 * L_c64 1 7 4) →
        (pfH u : ℤ) = (ZR Ql 1 J0_64 u : ℤ) + (Yc : ℤ) + (VX 1 q w4 w5 12 16 (zq c4 Z0) (zq c5 Z3) (zq 4 Z4) (zq 4 ZX) a j).hi) := by
  have Pl : 2 ^ 26 < 2 ^ 52 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hqm_ev : ∀ k w, 2 ≤ k → k ≤ 6 → k % 2 = 0 → w ≤ 16 → zx64 1 k w true = zl64 1 k w := fun k w _ _ hpar _ => by
    unfold zx64 zl64 Zl; simp only [hpar, Nat.zero_ne_one, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hqm_od : ∀ k w, 2 ≤ k → k ≤ 6 → k % 2 = 1 → w ≤ 16 → zx64 1 k w true = zl64 1 k w + w := fun k w _ hk6 hpar hw => by
    unfold zx64 zl64 Zl; simp only [hpar, ↓reduceIte, Nat.div_one, Nat.mul_one]
    have hko : k * origin ≤ 6 * origin := Nat.mul_le_mul_right origin hk6
    dsimp only [J0_64, origin] at *; omega
  have hq2 := hqm_ev 2 2 (by decide) (by decide) (by decide) (by decide)
  have hq3 := hqm_od 3 3 (by decide) (by decide) (by decide) (by decide)
  have hq4 := hqm_ev 4 w4 (by decide) (by decide) (by decide) (by omega)
  have hq5 := hqm_od 5 w5 (by decide) (by decide) (by decide) (by omega)
  have hq6 := hqm_ev 6 12 (by decide) (by decide) (by decide) (by decide)
  have hc2_cap : ∀ i < zp64 1 2, zi q B (Yb 1 2) a i ≤ Y2_64 1 2 := fun i hi => by
    dsimp only [Yb]; rw [It]; exact (zaE q B (zc 1) 2 a i).trans (FY64 (by decide) (by decide) (by decide) (by decide) (hi.trans_le (by decide +kernel)))
  have hc3_cap : ∀ i < zp64 1 3, zi q B (Yb 1 3) a i ≤ Y2_64 1 3 := fun i hi => by
    dsimp only [Yb]; rw [It]; exact (zaE q B (zc 1) 3 a i).trans (FY64 (by decide) (by decide) (by decide) (by decide) (hi.trans_le (by decide +kernel)))
  have hc4_cap : ∀ i < c4 * L_c64 1 4 c4, zi q B (zq c4 Z0) a i ≤ 3 * Y2_64 1 4 := fun i hi =>
    (UT64 (by decide) (by decide) (by decide) (by decide) hc4 hb4 hi hL4).trans (Nat.mul_le_mul_right _ (by omega))
  have hc5_cap : ∀ i < c5 * L_c64 1 5 c5, zi q B (zq c5 Z3) a i ≤ 8 * Y2_64 1 5 := fun i hi =>
    (UT64 (by decide) (by decide) (by decide) (by decide) hc5 hb5 hi hL5).trans (Nat.mul_le_mul_right _ (by omega))
  have hc6_cap : ∀ i < 4 * L_c64 1 6 4, zi q B (zq 4 Z4) a i ≤ 7 * Y2_64 1 6 := fun i hi =>
    UT64 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 hi hL6
  have hc7_cap : ∀ i < 4 * L_c64 1 7 4, zi q B (zq 4 ZX) a i ≤ 10 * Y2_64 1 7 := fun i hi =>
    UT64 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 hi hL7
  have hcap_lt26 : ∀ k (m : ℕ), 2 ≤ k → k ≤ 7 → m ≤ (if k = 2 then 1 else if k = 3 then 1 else if k = 4 then 3 else if k = 5 then 8 else if k = 6 then 7 else 10) * Y2_64 1 k → m < 2 ^ 26 := by
    intro k m hk2 hk7 hm; interval_cases k <;> (simp [Y2_64] at hm ⊢; omega)
  have hc7_idx_lt : ∀ i < L_c64 1 7 4, zi q B ZX a i < 2 ^ 26 := fun i hi => by
    have h := hc7_cap (4 * i) (Nat.mul_lt_mul_of_pos_left hi (by decide))
    rw [KA (by decide), Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ (by decide)] at h
    exact hcap_lt26 7 _ (by decide) (by decide) h
  have hexp7 : VI 26 104 Qt (word (2 ^ 26) (L_c64 1 7 4) (zi q B ZX a)) =
      word (2 ^ 26) (4 * L_c64 1 7 4) (zi q B (zq 4 ZX) a) := by
    rw [hmsExp7, Z9 (by decide +kernel : L_c64 1 7 4 ≤ 2 ^ 15), show (104 : ℕ) = 4 * 26 by decide,
        zaG (d := 15) (w := 26) (c := 4) (by decide) (by decide) _ (fun i _ => by split_ifs with h; exact hc7_idx_lt i h; exact Nat.two_pow_pos 26)]
    rw [show 2 ^ 15 * 4 = 4 * 2 ^ 15 by ring, Z9 (Nat.mul_le_mul_left 4 (by decide +kernel : L_c64 1 7 4 ≤ 2 ^ 15))]
    refine zT fun j _ => ?_; rw [KA (by decide)]
    by_cases Ye : j % 4 = 0
    · rw [if_pos Ye, if_pos Ye]
      have hiff : j / 4 < L_c64 1 7 4 ↔ j < 4 * L_c64 1 7 4 := by rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
      by_cases hj : j / 4 < L_c64 1 7 4; rw [if_pos hj, if_pos (hiff.mp hj)]; rw [if_neg hj, if_neg (fun h => hj (hiff.mpr h))]
    · rw [if_neg Ye, if_neg Ye]; split_ifs <;> rfl
  unfold zdg_hi at heval; dsimp only at heval; simp only [bindN_eq, Kg] at heval
  rw [hexp7, zf0_64 hmaskWinW _ (fun i hi => hcap_lt26 7 _ (by decide) (by decide) (hc7_cap i hi)),
      zf5_64 (M2 := 370032) (P6 := 123344) (by decide +kernel) (by decide) (by decide) JZ J1 _ hfit1] at heval
  generalize hposH_def : Nat.add Yc _ = posH at heval
  generalize hnegH_def : Nat.add (Nat.mul 210 _) _ = negH at heval
  by_cases hcond1 : (!Nat.ble negH posH) = true
  · rw [if_pos hcond1] at heval; simp at heval
  · rw [if_neg hcond1] at heval
    have hleH : negH ≤ posH := Nat.le_of_ble_eq_true (F2_64 hcond1)
    set baseH := Nat.sub posH negH
    by_cases hcond2 : (!Nat.ble baseH Je) = true
    · rw [if_pos hcond2] at heval; simp at heval
    · rw [if_neg hcond2] at heval
      have hbH_lt : baseH < 2 ^ 69 := by have h1 : baseH ≤ Je := Nat.le_of_ble_eq_true (F2_64 hcond2); dsimp only [Je] at h1; omega
      have hspW : ∀ (g : ℕ → ℕ), (∀ p < 4 * 69824 + 16, g p < 2 ^ 26) →
          QO 26 Yd (word (2 ^ 26) (4 * 69824 + 16) g) =
            (word (2 ^ 52) (2 * 69824 + 8) (fun r => g (2 * r)), word (2 ^ 52) (2 * 69824 + 8) (fun r => g (2 * r + 1))) := fun g hg =>
        ER64 (W := 26) (W2 := 52) (M := 2 * 69824 + 8) (by decide) (by decide) hmask2W g hg
      have hspW7 : ∀ (g : ℕ → ℕ), (∀ p < 4 * 69824, g p < 2 ^ 26) →
          QO 26 Yd (word (2 ^ 26) (4 * 69824) g) =
            (word (2 ^ 52) (2 * 69824) (fun r => g (2 * r)), word (2 ^ 52) (2 * 69824) (fun r => g (2 * r + 1))) := fun g hg => by
        rw [Z9 (by decide : 4 * 69824 ≤ 4 * 69824 + 16), hspW _ (fun p _ => by split_ifs with h; exact hg p h; exact Nat.two_pow_pos 26)]
        refine Prod.ext ?_ ?_
        · dsimp only; rw [Z9 (by decide : 2 * 69824 ≤ 2 * 69824 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * 69824 <;> simp [h, show 2 * r < 4 * 69824 ↔ r < 2 * 69824 by omega]
        · dsimp only; rw [Z9 (by decide : 2 * 69824 ≤ 2 * 69824 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * 69824 <;> simp [h, show 2 * r + 1 < 4 * 69824 ↔ r < 2 * 69824 by omega]
      rw [hspW _ (fun p _ => by split_ifs with h; exact hcap_lt26 2 _ (by decide) (by decide) (by simpa using hc2_cap _ h); exact Nat.two_pow_pos 26),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_lt26 3 _ (by decide) (by decide) (by simpa using hc3_cap _ h); exact Nat.two_pow_pos 26),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_lt26 4 _ (by decide) (by decide) (hc4_cap _ h); exact Nat.two_pow_pos 26),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_lt26 5 _ (by decide) (by decide) (hc5_cap _ h); exact Nat.two_pow_pos 26),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_lt26 6 _ (by decide) (by decide) (hc6_cap _ h); exact Nat.two_pow_pos 26),
          hspW7 _ (fun p _ => by split_ifs with h; exact hcap_lt26 7 _ (by decide) (by decide) (hc7_cap _ h.2); exact Nat.two_pow_pos 26)] at heval
      dsimp only at heval
      rw [K0_64 (W2 := 52) (N52 := 2 * 69824) (k := 3) (by decide)
            (fun p => if zl64 1 3 3 + p < zp64 1 3 then zi q B (Yb 1 3) a (zl64 1 3 3 + p) else 0)
            (fun p _ => by split_ifs with h; exact (hcap_lt26 3 _ (by decide) (by decide) (by simpa using hc3_cap _ h)).trans Pl; exact Nat.two_pow_pos 52),
          K0_64 (W2 := 52) (N52 := 2 * 69824) (k := w5) (by omega)
            (fun p => if zl64 1 5 w5 + p < c5 * L_c64 1 5 c5 then zi q B (zq c5 Z3) a (zl64 1 5 w5 + p) else 0)
            (fun p _ => by split_ifs with h; exact (hcap_lt26 5 _ (by decide) (by decide) (hc5_cap _ h)).trans Pl; exact Nat.two_pow_pos 52)] at heval
      dsimp only at heval
      have hk7H_pad : ∀ (g : ℕ → ℕ),
          word (2 ^ 52) (2 * 69824) (fun r => g (2 * r)) = word (2 ^ 52) (2 * 69824 + 8) (fun r => if 2 * r < 4 * 69824 then g (2 * r) else 0) ∧
          word (2 ^ 52) (2 * 69824) (fun r => g (2 * r + 1)) = word (2 ^ 52) (2 * 69824 + 8) (fun r => if 2 * r + 1 < 4 * 69824 then g (2 * r + 1) else 0) := fun g => by
        constructor
        · rw [Z9 (by decide : 2 * 69824 ≤ 2 * 69824 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * 69824 <;> simp [h, show 2 * r < 4 * 69824 ↔ r < 2 * 69824 by omega]
        · rw [Z9 (by decide : 2 * 69824 ≤ 2 * 69824 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * 69824 <;> simp [h, show 2 * r + 1 < 4 * 69824 ↔ r < 2 * 69824 by omega]
      let f2H : ℕ → ℕ := fun p => if zl64 1 2 2 + p < zp64 1 2 then zi q B (Yb 1 2) a (zl64 1 2 2 + p) else 0
      let f3H : ℕ → ℕ := fun p => if p + 3 < 2 * (2 * 69824 + 8) then (if zl64 1 3 3 + (p + 3) < zp64 1 3 then zi q B (Yb 1 3) a (zl64 1 3 3 + (p + 3)) else 0) else 0
      let f4H : ℕ → ℕ := fun p => if zl64 1 4 w4 + p < c4 * L_c64 1 4 c4 then zi q B (zq c4 Z0) a (zl64 1 4 w4 + p) else 0
      let f5H : ℕ → ℕ := fun p => if p + w5 < 2 * (2 * 69824 + 8) then (if zl64 1 5 w5 + (p + w5) < c5 * L_c64 1 5 c5 then zi q B (zq c5 Z3) a (zl64 1 5 w5 + (p + w5)) else 0) else 0
      let f6H : ℕ → ℕ := fun p => if zl64 1 6 12 + p < 4 * L_c64 1 6 4 then zi q B (zq 4 Z4) a (zl64 1 6 12 + p) else 0
      let f7H : ℕ → ℕ := fun p => if p < 4 * 69824 then (if Zn64 1 16 true ≤ p ∧ p - Zn64 1 16 true < 4 * L_c64 1 7 4 then zi q B (zq 4 ZX) a (p - Zn64 1 16 true) else 0) else 0
      have hbH := zdh64 (f2 := f2H) (f3 := f3H) (f4 := f4H) (f5 := f5H) (f6 := f6H) (f7 := f7H) true hw4 hw5 rfl rfl
        (fun p _ => by dsimp only [f2H]; split_ifs with h; exact hc2_cap _ h; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f3H]; split_ifs with h1 h2; exact hc3_cap _ h2; exact Nat.zero_le _; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f4H]; split_ifs with h; exact hc4_cap _ h; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f5H]; split_ifs with h1 h2; exact hc5_cap _ h2; exact Nat.zero_le _; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f6H]; split_ifs with h; exact hc6_cap _ h; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f7H]; split_ifs with h1 h2; exact hc7_cap _ h2.2; exact Nat.zero_le _; exact Nat.zero_le _)
      obtain ⟨pfH, hpfHW, zb2, hpfHZ⟩ := zeD64 (Jb := J0_64) (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16) (B0 := Ql) (Y0 := baseH)
        (by decide) hw4.1 hw5.1 (by decide) (by decide) hbH_lt true honesB0 hmaskN52 hmaskEv52 hidx104
        hbH.1 hbH.2.2.1 hbH.2.2.2.1 hbH.2.2.2.2.1 hbH.2.2.2.2.2
      have hk7H_e := (hk7H_pad (fun p => if Zn64 1 16 true ≤ p ∧ p - Zn64 1 16 true < 4 * L_c64 1 7 4 then zi q B (zq 4 ZX) a (p - Zn64 1 16 true) else 0)).1
      have hk7H_o := (hk7H_pad (fun p => if Zn64 1 16 true ≤ p ∧ p - Zn64 1 16 true < 4 * L_c64 1 7 4 then zi q B (zq 4 ZX) a (p - Zn64 1 16 true) else 0)).2
      rw [hk7H_e, hk7H_o] at heval
      change (true,
        FG64 J0_64 _ _ _ _ _ _ _ _ _ _ true baseH
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f2H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f2H (2 * r + 1))
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f3H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f3H (2 * r + 1))
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f4H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f4H (2 * r + 1))
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f5H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f5H (2 * r + 1))
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f6H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f6H (2 * r + 1))
          (word (2 ^ 52) (2 * 69824 + 8) fun r => f7H (2 * r)) (word (2 ^ 52) (2 * 69824 + 8) fun r => f7H (2 * r + 1))) = _ at heval
      rw [hpfHW] at heval; simp only [Prod.mk.injEq] at heval
      obtain ⟨_, eH⟩ := heval
      have hbaseHZ : (baseH : ℤ) = (Yc : ℤ) +
          (420 * ((origin * (∑ i ∈ range (zo64 1 1), count q B (zc 1) 1 a i) + 1 * (∑ i ∈ range (zo64 1 1), i * count q B (zc 1) 1 a i)) +
                  1 * (∑ i ∈ range (zo64 1 1), count q B (zc 1) 1 a i) : ℕ) +
           140 * (∑ i ∈ range (zx64 1 3 3 true), (Y9 1 3 3 true + 1 * i) * zi q B (Yb 1 3) a i : ℕ) +
           84 * (∑ i ∈ range (zx64 1 5 w5 true), (Y9 1 5 w5 true + 1 * i) * zi q B (zq c5 Z3) a i : ℕ)) -
          (210 * (∑ i ∈ range (zx64 1 2 2 true), (Y9 1 2 2 false + 1 * i) * zi q B (Yb 1 2) a i : ℕ) +
           105 * (∑ i ∈ range (zx64 1 4 w4 true), (Y9 1 4 w4 false + 1 * i) * zi q B (zq c4 Z0) a i : ℕ) +
           70 * (∑ i ∈ range (zx64 1 6 12 true), (Y9 1 6 12 false + 1 * i) * zi q B (zq 4 Z4) a i : ℕ)) := by
        dsimp only [baseH]; rw [ZN, Int.ofNat_sub hleH, ← hposH_def, ← hnegH_def]
        simp only [Zg, Zh, Y9, Bool.false_eq_true, ↓reduceIte, hq2, hq3, hq4, hq5, hq6, Nat.one_mul]; push_cast; ring
      have sc : ∀ (u' : ℕ), u' < 4 * 69824 → ∀ (c : ℤ) (g1 g2 : ℕ → ℕ), (∀ p < 4 * 69824, g1 p = g2 p) →
          ∑ p ∈ range (u' + 1), (c + (p : ℤ)) * (g1 p : ℤ) = ∑ p ∈ range (u' + 1), (c + (p : ℤ)) * (g2 p : ℤ) :=
        fun u' hu' c g1 g2 hg => Finset.sum_congr rfl fun p hp => by rw [hg p (by have := Finset.mem_range.mp hp; omega)]
      have hf2H : ∀ p < 4 * 69824, f2H p = if zx64 1 2 2 true + p < zp64 1 2 then zi q B (Yb 1 2) a (zx64 1 2 2 true + p) else 0 :=
        fun p _ => by dsimp only [f2H]; rw [hq2]
      have hf3H : ∀ p < 4 * 69824, f3H p = if zx64 1 3 3 true + p < zp64 1 3 then zi q B (Yb 1 3) a (zx64 1 3 3 true + p) else 0 :=
        fun p hp => by dsimp only [f3H]; rw [if_pos (by omega), show zl64 1 3 3 + (p + 3) = zx64 1 3 3 true + p by omega]
      have hf4H : ∀ p < 4 * 69824, f4H p = if zx64 1 4 w4 true + p < c4 * L_c64 1 4 c4 then zi q B (zq c4 Z0) a (zx64 1 4 w4 true + p) else 0 :=
        fun p _ => by dsimp only [f4H]; rw [hq4]
      have hf5H : ∀ p < 4 * 69824, f5H p = if zx64 1 5 w5 true + p < c5 * L_c64 1 5 c5 then zi q B (zq c5 Z3) a (zx64 1 5 w5 true + p) else 0 :=
        fun p hp => by dsimp only [f5H]; rw [if_pos (by omega), show zl64 1 5 w5 + (p + w5) = zx64 1 5 w5 true + p by omega]
      have hf6H : ∀ p < 4 * 69824, f6H p = if zx64 1 6 12 true + p < 4 * L_c64 1 6 4 then zi q B (zq 4 Z4) a (zx64 1 6 12 true + p) else 0 :=
        fun p _ => by dsimp only [f6H]; rw [hq6]
      have hf7H : ∀ p < 4 * 69824, f7H p = if Zn64 1 16 true ≤ p ∧ p - Zn64 1 16 true < 4 * L_c64 1 7 4 then zi q B (zq 4 ZX) a (p - Zn64 1 16 true) else 0 :=
        fun p hp => by dsimp only [f7H]; rw [if_pos hp]
      refine ⟨pfH, eH.symm, zb2, ?_⟩
      intro u hu j hj hk2 hk3 hk4 hk5 hk6 h7lt h7ge
      exact zaY_hi (q := q) (s := 1) (a := a) (M4 := 69824) (B0 := Ql) (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16)
        (L4f := c4 * L_c64 1 4 c4) (L5f := c5 * L_c64 1 5 c5) (L6f := 4 * L_c64 1 6 4) (L7f := 4 * L_c64 1 7 4)
        (f4 := zq c4 Z0) (f5 := zq c5 Z3) (f6 := zq 4 Z4) (f7 := zq 4 ZX)
        (Y0 := baseH) (pf := pfH) (by decide) (by decide) (by decide) (by omega) (by omega) (by decide) (by decide)
        (by decide +kernel) hbaseHZ
        (fun u' hu' => by
          have h := hpfHZ u' hu'
          simp only [↓reduceIte, rOf, Nat.cast_zero, sub_zero, Nat.cast_one, mul_one, one_mul] at h ⊢
          rw [h, sc u' hu' _ _ _ hf2H, sc u' hu' _ _ _ hf3H, sc u' hu' _ _ _ hf4H, sc u' hu' _ _ _ hf5H, sc u' hu' _ _ _ hf6H, sc u' hu' _ _ _ hf7H])
        hu hj hk2 hk3 hk4 hk5 hk6 h7lt h7ge


-- ============================================================
-- 10. Upper-bound-only Checker 1: zes64 / zmx64 (s=1, st=2)
-- ============================================================
noncomputable def zes64 (q lo cnt w4 w5 ZY : ℕ)
    (res : List ℕ) (e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)) (c7s : List ℕ) : Bool :=
  let stop := K3_64 q
  let sS := zQ64 q
  if !Kh_hi zD_64 stop ZY then false
  else
    let M4 := 69824; let QP := 69823
    zb (zm 104 M4) fun QH =>
    zb (zm 104 QP) fun Qa =>
    zb (mSh 104 M4) fun QL =>
    zb (Nat.shiftLeft QH 103) fun top104 =>
    zb (Nat.shiftLeft Qa 103) fun top104M1 =>
    zb (Nat.mul (zm 52 139656) Ql) fun ZU =>
    zb (mSh 52 139648) fun YR =>
    zb (Nat.mul (zm 52 139656) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun Yd =>
    zb (Nat.mul QH (Nat.sub (Nat.shiftLeft 1 52) 1)) fun Qs =>
    zb (mSh 26 279296) fun Y4 =>
    zb (Nat.mul (zm 16 370032) (Nat.sub (Nat.shiftLeft 1 8) 1)) fun Qq =>
    zb (Nat.mul (zm 48 123344) (Nat.sub (Nat.shiftLeft 1 16) 1)) fun Qe =>
    zd (JG 18 52) fun Vw =>
    zd (Q8 15 26 104) fun Qt =>
    zd (Vn 17 192 104) fun JT =>
    zb (Nat.mul (zm 192 M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) fun JS =>
    zb (Nat.sub (VB 96 stop ZY) (Nat.mul (zm 96 stop) Zm)) fun diffHi =>
    zb (V8 2 104 stop 0 sS JS QH JT diffHi) fun tH0 =>
    zb (V8 2 104 stop 1 sS JS Qa JT diffHi) fun tH1 =>
    if !Zq top104 tH0 (Nat.mul QH ZI) || !Zq top104M1 tH1 (Nat.mul Qa ZI) then false
    else
      Yq (FF64 J0_64 (Qf 1 false) (Qg 1 false) (Qh 1 4 false) (Qi 1 5 false) (Qj 1 6 false) (Qk 1 7 false)
          ZU YR Qs QL Vw false 0 0 0 0 0 0 0 0 0 0 0 0 0) fun q0 q2 =>
      zb (Nat.add tH0 q2) fun tHQ0 =>
      zb (Nat.add tH1 (Nat.shiftRight q0 104)) fun tHQ1 =>
      Iq lo cnt fun idx =>
        match zdf_hi w4 w5 12 16
            ZU YR Yd Qs QL Y4 Qq Qe Vw Qt
            (JK64 q (res.getD idx 0))
            (e2s.getD idx (0, 0, 0)) (e3s.getD idx (0, 0, 0)) (e4s.getD idx (0, 0, 0))
            (e5s.getD idx (0, 0, 0)) (e6s.getD idx (0, 0, 0)) (c7s.getD idx 0) with
        | (false, _) => false
        | (true, (pH0, pH2)) =>
          Zq top104 pH2 tHQ0 &&
          Zq top104M1 (Nat.shiftRight pH0 104) tHQ1

set_option maxHeartbeats 1600000 in
theorem zmx64 {q lo cnt c4 c5 w4 w5 ZY : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {res c7s : List ℕ} {e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)}
    (hq : EffMod64 q) (hs1 : scaleOf64 q = 1)
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hb4 : zH 1 c4 (w4 - 4) Z0) (hb5 : zH 1 c5 (w5 - 5) Z3)
    (hb6 : zH 1 4 6 Z4) (hb7 : zH 1 4 9 ZX)
    (hL4 : c4 * L_c64 1 4 c4 + (w4 - 4) ≤ zo64 1 4) (hL5 : c5 * L_c64 1 5 c5 + (w5 - 5) ≤ zo64 1 5)
    (hreqHi : ZY = PA64 q US64.val Jv64.val (UA64 q) (UI64 q) Jw64.val)
    (hvu : Qb q res = true)
    (he2 : Zt q 1 2 2 (index (zc 1)) (zp64 1 2) (zl64 1 2 2) (4 * 69824 + 16) res e2s)
    (he3 : Zt q 1 3 3 (index (zc 1)) (zp64 1 3) (zl64 1 3 3) (4 * 69824 + 16) res e3s)
    (he4 : Zt q 1 4 w4 (zq c4 Z0) (c4 * L_c64 1 4 c4) (zl64 1 4 w4) (4 * 69824 + 16) res e4s)
    (he5 : Zt q 1 5 w5 (zq c5 Z3) (c5 * L_c64 1 5 c5) (zl64 1 5 w5) (4 * 69824 + 16) res e5s)
    (he6 : Zt q 1 6 12 (zq 4 Z4) (4 * L_c64 1 6 4) (zl64 1 6 12) (4 * 69824 + 16) res e6s)
    (hc7 : zS q 1 ZX (L_c64 1 7 4) res c7s)
    (hok : zes64 q lo cnt w4 w5 ZY res e2s e3s e4s e5s e6s c7s = true) :
    ∀ idx, lo ≤ idx → idx < lo + cnt → idx < res.length →
      let a := res.getD idx 0
      ∀ n, 4000000000 ≤ n → n ≤ Xcut64 q →
        psi q a n - (n : ℝ) / q.totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hsS_props := EM64 hq
  have Zu := (zbb64 hq).2.1
  unfold zes64 at hok; dsimp only at hok
  by_cases hrb : Kh_hi zD_64 (K3_64 q) ZY = true
  · rw [hrb, Bool.not_true, if_neg Bool.false_ne_true] at hok
    obtain ⟨hhiW, h95, hhiB, _⟩ := Fy_hi Zu hrb
    refine zj64 hok fun QH hones104 hok => ?_
    refine zj64 hok fun Qa hones104M1 hok => ?_
    refine zj64 hok fun QL hmask104 hok => ?_
    refine zj64 hok fun top104 htop104 hok => ?_
    refine zj64 hok fun top104M1 htop104M1 hok => ?_
    refine zj64 hok fun ZU honesB0 hok => ?_
    refine zj64 hok fun YR hmaskN52 hok => ?_
    refine zj64 hok fun Yd hmask2W hok => ?_
    refine zj64 hok fun Qs U7 hok => ?_
    refine zj64 hok fun Y4 hmaskWinW hok => ?_
    refine zj64 hok fun Qq JZ hok => ?_
    refine zj64 hok fun Qe J1 hok => ?_
    refine ze64 hok fun Vw hidx52 hok => ?_
    refine ze64 hok fun Qt hmsExp7 hok => ?_
    refine ze64 hok fun JT zb0 hok => ?_
    refine zj64 hok fun JS zbZ hok => ?_
    refine zj64 hok fun diffHi hdiffHi hok => ?_
    refine zj64 hok fun tH0 UC hok => ?_
    refine zj64 hok fun tH1 UD hok => ?_
    have hmask2_96' : JS = Nat.mul (zm (Nat.mul 96 2) 69824) (Nat.sub (Nat.shiftLeft 1 96) 1) := zbZ
    have hms192' : JT = Vn 17 (Nat.mul 96 2) 104 := zb0
    obtain ⟨tH0f, htH0W, JO, htH0le, _⟩ := Jr64 (N := zD_64) (R := 2) (W4 := 104) (d := 17) (M4 := 69824) (lenR := 69824) (r := 0)
      (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask2_96' hones104 hms192' hdiffHi
    obtain ⟨tH1f, htH1W, JP, htH1le, _⟩ := Jr64 (N := zD_64) (R := 2) (W4 := 104) (d := 17) (M4 := 69824) (lenR := 69823) (r := 1)
      (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask2_96' hones104M1 hms192' hdiffHi
    replace htH0W := UC.trans htH0W; replace htH1W := UD.trans htH1W
    by_cases hcapH : (!Zq top104 tH0 (Nat.mul QH ZI) || !Zq top104M1 tH1 (Nat.mul Qa ZI)) = true
    · rw [if_pos hcapH] at hok; exact absurd hok Bool.false_ne_true
    · rw [if_neg hcapH] at hok
      have ⟨hcap0, hcap1⟩ := Fj64 hcapH
      have Jk : 2 ^ 93 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
      have Jm : ZI < 2 ^ 103 := by decide +kernel
      have htop104' : top104 = Nat.shiftLeft (zm 104 69824) (Nat.sub 104 1) := htop104.trans (congrArg₂ Nat.shiftLeft hones104 rfl)
      have htop104M1' : top104M1 = Nat.shiftLeft (zm 104 69823) (Nat.sub 104 1) := htop104M1.trans (congrArg₂ Nat.shiftLeft hones104M1 rfl)
      have Px : ∀ m < 69824, tH0f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (JO m hm).trans Jk) (fun _ _ => Jm) htop104' htH0W (Jz64 (by decide) hones104) hcap0
      have Py : ∀ m < 69823, tH1f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (JP m hm).trans Jk) (fun _ _ => Jm) htop104M1' htH1W (Jz64 (by decide) hones104M1) hcap1
      refine zua64 hok fun q0 q2 hq02 hok => ?_
      have honesB0' : ZU = Nat.mul (zm 52 (2 * 69824 + 8)) Ql := honesB0
      have hmaskN52' : YR = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1 := hmaskN52
      have hmask2W' : Yd = Nat.mul (zm 52 (2 * 69824 + 8)) (Nat.sub (Nat.shiftLeft 1 26) 1) := hmask2W
      have hmask2_52' : Qs = Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1) := U7.trans (congrArg (Nat.mul · _) hones104)
      have hmaskWinW' : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 (4 * 69824))) 1 := hmaskWinW
      have hqZ := zny64 (Jb := J0_64) (B0 := Ql)
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        honesB0' hmaskN52' hmask2_52' hmask104 hidx52
      rw [hqZ] at hq02; simp only [Prod.mk.injEq] at hq02; obtain ⟨hq0, hq2⟩ := hq02
      refine zj64 hok fun tHQ0 htHQ0 hok => ?_
      refine zj64 hok fun tHQ1 htHQ1 hok => ?_
      intro idx hlo_i hhi_i zE
      have Qd := F4 lo cnt _ hok idx hlo_i hhi_i
      set a := res.getD idx 0
      have ⟨ha_lt, ha_cop⟩ := (YZ hvu).2.1 idx zE
      have hb1 : JK64 q a = word (2 ^ 8) (zo64 1 1) (count q B (zc 1) 1 a) := by
        have h := IS64 hq ha_lt ha_cop; rw [hs1] at h; exact h
      have hfit1 : ∀ i < zo64 1 1, count q B (zc 1) 1 a i < 2 ^ 8 := fun i hi => by
        have h := Pf64 hq ha_lt (by rw [hs1]; exact hi); rw [hs1] at h; exact h
      have hW1 : zV 1 = 26 := rfl
      rw [hb1, he2.2 idx zE, he3.2 idx zE, he4.2 idx zE, he5.2 idx zE, he6.2 idx zE, hc7.2 idx zE, hW1] at Qd
      rcases hev : zdf_hi w4 w5 12 16 ZU YR Yd Qs QL Y4 Qq Qe Vw Qt _ _ _ _ _ _ _ with ⟨okE, ⟨pH0, pH2⟩⟩
      rw [hev] at Qd
      cases okE
      · exact absurd Qd Bool.false_ne_true
      · dsimp only at Qd
        obtain ⟨pfH, U8, Pv, hpf80, hpfHZ⟩ :=
          znv_hi (q := q) (a := a) hc4 hc5 hw4 hw5 hb4 hb5 hb6 hb7 hL4 hL5
            (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmask2W' hmask2_52' hmask104 hmaskWinW' JZ J1 hidx52 hmsExp7 hfit1 hev
        simp only [Bool.and_eq_true] at Qd
        obtain ⟨Pp, Pq⟩ := Qd
        have hq75 : ∀ u < 4 * 69824, ZR Ql 1 J0_64 u < 2 ^ 75 := fun u hu => EI64 (by decide +kernel) (by decide) (by decide) hu
        have Vr : 2 ^ 75 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
        have QB : 2 ^ 80 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
        have QK : 2 ^ 80 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
        have hsum94 : ∀ x y, x < 2 ^ 93 → y < 2 ^ 75 → x + y < 2 ^ 103 := fun x y hx hy => by have : 2 ^ 93 + 2 ^ 75 < 2 ^ 103 := (by decide +kernel); omega
        have hH0 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (JO m hm) (hq75 _ (by omega))) htop104' Pv (htHQ0.trans (Qw64 htH0W hq2)) Pp
        have hH1 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 (4 * (1 + m)) (by omega)).trans QB) (fun m hm => hsum94 _ _ (JP m hm) (hq75 (4 * (1 + m)) (by omega))) htop104M1'
          (Us64 (M4 := 69824) (QP := 69823) (by decide) (fun m => pfH (4 * m)) (fun m hm => (hpf80 (4 * m) (by omega)).trans QK) U8)
          (htHQ1.trans (Qw64 htH1W (Us64 (M4 := 69824) (QP := 69823) (by decide) (fun m => ZR Ql 1 J0_64 (4 * m)) (fun m hm => (hq75 (4 * m) (by omega)).trans Vr) hq0))) Pq
        let tHAll : ℕ → ℕ := fun i => if i % 2 = 0 then tH0f (i / 2) else tH1f (i / 2)
        obtain ⟨sHiFn, hs70, hsHiZ, hsIneq⟩ := F3_hi (q := q) (s := 1) (st := 2) (N := zD_64) (a := a)
          (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16) (f4 := zq c4 Z0) (f5 := zq c5 Z3) (f6 := zq 4 Z4) (f7 := zq 4 ZX)
          (qH := fun i => ZR Ql 1 J0_64 (2 * i + 2)) (pfH := fun i => pfH (2 * i + 2)) (tH := tHAll)
          (fun i hi => by
            have g := Ud64_hi (s := 1) (j := J0_64 + 2 * (i + 1)) (u := 2 * i + 2) (by decide) (by decide) hc4 hc5 hw4 hw5 (by omega) (by dsimp only [zD_64] at hi ⊢; omega) (by intro _; omega) (by intro _; omega) (by simp; omega)
            exact hpfHZ (2 * i + 2) (by dsimp only [zD_64] at hi; omega) (J0_64 + 2 * (i + 1)) (by omega) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2)
          (fun i hi => by dsimp only [tHAll]; by_cases hp : i % 2 = 0; rw [if_pos hp, show 2 * i + 2 = 4 * (i / 2) + 2 by omega]; exact hH0 (i / 2) (by dsimp only [zD_64] at hi; omega); rw [if_neg hp, show 2 * i + 2 = 4 * (1 + i / 2) by omega]; exact hH1 (i / 2) (by dsimp only [zD_64] at hi; omega))
          (fun i hi => by dsimp only [tHAll]; by_cases hp : i % 2 = 0; rw [if_pos hp]; exact Px (i / 2) (by dsimp only [zD_64] at hi; omega); rw [if_neg hp]; exact Py (i / 2) (by dsimp only [zD_64] at hi; omega))
        have hsHiBd := EO_hi (by decide) (by decide) hw4.1 hw5.1 hb4 hb5 hb6 hb7 hsHiZ
        have hckHi := EK_hi hq Zu KI64.property EV64.property hrb hs70
          (fun i hi => by
            have hiN := hi.trans_le Zu; have h1 := hsIneq i hiN
            have h2 : Zm + zQ64 q * tHAll i ≤ ZT 96 i ZY := by
              dsimp only [tHAll]; by_cases hp : i % 2 = 0
              · rw [if_pos hp]; have := htH0le (i / 2) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 2 * (i / 2) + 0 = i by omega] at this
              · rw [if_neg hp]; have := htH1le (i / 2) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 2 * (i / 2) + 1 = i by omega] at this
            exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _).trans h2)
        rw [hreqHi] at hckHi
        exact grid_upper_sound_ev hq ha_lt ha_cop rfl hs70 hsHiBd hckHi
  · have hbf := Bool.eq_false_iff.mpr hrb; rw [hbf, Bool.not_false, if_pos rfl] at hok; exact absurd hok Bool.false_ne_true

-- ============================================================
-- 11. Upper-bound-only Checker 2: KR64 / Uz64 (s=1, st=4)
-- ============================================================
noncomputable def KR64 (q lo cnt w4 w5 ZY : ℕ)
    (res : List ℕ) (e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)) (c7s : List ℕ) : Bool :=
  let stop := Kt_64 q
  let sS := zQ64 q
  if !Kh_hi zP_64 stop ZY then false
  else
    let M4 := 69824; let QP := 69823
    zb (zm 104 M4) fun QH =>
    zb (zm 104 QP) fun Qa =>
    zb (zm 104 34912) fun zkd =>
    zb (zm 104 34911) fun zke =>
    zb (mSh 104 QP) fun QM =>
    zb (Nat.shiftLeft Qa 103) fun top104M1 =>
    zb (Nat.mul (zm 52 139656) Ql) fun ZU =>
    zb (mSh 52 139648) fun YR =>
    zb (Nat.mul (zm 52 139656) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun Yd =>
    zb (Nat.mul QH (Nat.sub (Nat.shiftLeft 1 52) 1)) fun JF =>
    zb (mSh 26 279296) fun Y4 =>
    zb (Nat.mul (zm 16 370032) (Nat.sub (Nat.shiftLeft 1 8) 1)) fun Qq =>
    zb (Nat.mul (zm 48 123344) (Nat.sub (Nat.shiftLeft 1 16) 1)) fun Qe =>
    zd (JG 17 104) fun Pa =>
    zd (Q8 15 26 104) fun Qt =>
    zd (Vn 16 192 104) fun JT =>
    zd (Q8 16 104 208) fun zcl =>
    zb (Nat.mul (zm 192 34912) (Nat.sub (Nat.shiftLeft 1 96) 1)) fun JS =>
    zb (Nat.sub (VB 96 stop ZY) (Nat.mul (zm 96 stop) Zm)) fun diffHi =>
    zb (V8 2 104 stop 0 sS JS zkd JT diffHi) fun tH0 =>
    zb (V8 2 104 stop 1 sS JS zke JT diffHi) fun tH1 =>
    zb (Nat.land (Nat.add (VI 104 208 zcl tH0) (Nat.shiftLeft (VI 104 208 zcl tH1) 104)) QM) fun tH =>
    if !Zq top104M1 tH (Nat.mul Qa ZI) then false
    else
      zb (FG64 J0_64 (Qf 1 false) (Qg 1 false) (Qh 1 4 false) (Qi 1 5 false) (Qj 1 6 false) (Qk 1 7 false)
          ZU YR JF Pa false 0 0 0 0 0 0 0 0 0 0 0 0 0) fun qAll =>
      zb (Nat.add tH (Nat.shiftRight qAll 104)) fun tHQ =>
      Iq lo cnt fun idx =>
        match zdg_hi w4 w5 12 16
            ZU YR Yd JF Y4 Qq Qe Pa Qt
            (JK64 q (res.getD idx 0))
            (e2s.getD idx (0, 0, 0)) (e3s.getD idx (0, 0, 0)) (e4s.getD idx (0, 0, 0))
            (e5s.getD idx (0, 0, 0)) (e6s.getD idx (0, 0, 0)) (c7s.getD idx 0) with
        | (false, _) => false
        | (true, pH) =>
          Zq top104M1 (Nat.shiftRight pH 104) tHQ

set_option maxHeartbeats 1600000 in
theorem Uz64 {q lo cnt c4 c5 w4 w5 ZY : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {res c7s : List ℕ} {e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)}
    (hq : EffMod64 q) (hs1 : scaleOf64 q = 1)
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hb4 : zH 1 c4 (w4 - 4) Z0) (hb5 : zH 1 c5 (w5 - 5) Z3)
    (hb6 : zH 1 4 6 Z4) (hb7 : zH 1 4 9 ZX)
    (hL4 : c4 * L_c64 1 4 c4 + (w4 - 4) ≤ zo64 1 4) (hL5 : c5 * L_c64 1 5 c5 + (w5 - 5) ≤ zo64 1 5)
    (hreqHi : ZY = Vf64 q Q5_64.val Yk64.val (QT64 q) (QW64 q) Yl64.val)
    (hvu : Qb q res = true)
    (he2 : Zt q 1 2 2 (index (zc 1)) (zp64 1 2) (zl64 1 2 2) (4 * 69824 + 16) res e2s)
    (he3 : Zt q 1 3 3 (index (zc 1)) (zp64 1 3) (zl64 1 3 3) (4 * 69824 + 16) res e3s)
    (he4 : Zt q 1 4 w4 (zq c4 Z0) (c4 * L_c64 1 4 c4) (zl64 1 4 w4) (4 * 69824 + 16) res e4s)
    (he5 : Zt q 1 5 w5 (zq c5 Z3) (c5 * L_c64 1 5 c5) (zl64 1 5 w5) (4 * 69824 + 16) res e5s)
    (he6 : Zt q 1 6 12 (zq 4 Z4) (4 * L_c64 1 6 4) (zl64 1 6 12) (4 * 69824 + 16) res e6s)
    (hc7 : zS q 1 ZX (L_c64 1 7 4) res c7s)
    (hok : KR64 q lo cnt w4 w5 ZY res e2s e3s e4s e5s e6s c7s = true) :
    ∀ idx, lo ≤ idx → idx < lo + cnt → idx < res.length →
      let a := res.getD idx 0
      ∀ n, 4000000000 ≤ n → n ≤ Xcut64 q →
        psi q a n - (n : ℝ) / q.totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hsS_props := EM64 hq
  have Zu := (ES64 hq).2.1
  unfold KR64 at hok; dsimp only at hok
  by_cases hrb : Kh_hi zP_64 (Kt_64 q) ZY = true
  · rw [hrb, Bool.not_true, if_neg Bool.false_ne_true] at hok
    obtain ⟨hhiW, h95, hhiB, _⟩ := Fy_hi Zu hrb
    refine zj64 hok fun QH hones104 hok => ?_
    refine zj64 hok fun Qa hones104M1 hok => ?_
    refine zj64 hok fun zkd zql hok => ?_
    refine zj64 hok fun zke hones104_34M1 hok => ?_
    refine zj64 hok fun QM hmask104M1 hok => ?_
    refine zj64 hok fun top104M1 htop104M1 hok => ?_
    refine zj64 hok fun ZU honesB0 hok => ?_
    refine zj64 hok fun YR hmaskN52 hok => ?_
    refine zj64 hok fun Yd hmask2W hok => ?_
    refine zj64 hok fun JF hmaskEv52 hok => ?_
    refine zj64 hok fun Y4 hmaskWinW hok => ?_
    refine zj64 hok fun Qq JZ hok => ?_
    refine zj64 hok fun Qe J1 hok => ?_
    refine ze64 hok fun Pa hidx104 hok => ?_
    refine ze64 hok fun Qt hmsExp7 hok => ?_
    refine ze64 hok fun JT zb0 hok => ?_
    refine ze64 hok fun zcl hmsExpThr hok => ?_
    refine zj64 hok fun JS zbZ hok => ?_
    refine zj64 hok fun diffHi hdiffHi hok => ?_
    refine zj64 hok fun tH0 UC hok => ?_
    refine zj64 hok fun tH1 UD hok => ?_
    refine zj64 hok fun tH htH hok => ?_
    have hmask2_96' : JS = Nat.mul (zm (Nat.mul 96 2) 34912) (Nat.sub (Nat.shiftLeft 1 96) 1) := zbZ
    have hms192' : JT = Vn 16 (Nat.mul 96 2) 104 := zb0
    obtain ⟨tH0f, htH0W, JO, htH0le, _⟩ := Jr64 (N := zP_64) (R := 2) (W4 := 104) (d := 16) (M4 := 34912) (lenR := 34912) (r := 0)
      (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask2_96' zql hms192' hdiffHi
    obtain ⟨tH1f, htH1W, JP, htH1le, _⟩ := Jr64 (N := zP_64) (R := 2) (W4 := 104) (d := 16) (M4 := 34912) (lenR := 34911) (r := 1)
      (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask2_96' hones104_34M1 hms192' hdiffHi
    replace htH0W := UC.trans htH0W; replace htH1W := UD.trans htH1W
    have zdu : 2 ^ 93 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
    have Jk : 2 ^ 93 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
    let tHAll : ℕ → ℕ := fun k => if k % 2 = 0 then tH0f (k / 2) else tH1f (k / 2)
    have htHW : tH = word (2 ^ 104) 69823 tHAll := htH.trans (zi0_64 htH0W htH1W (fun m hm => (JO m hm).trans zdu) (fun m hm => (JP m hm).trans zdu) hmsExpThr hmask104M1)
    have ziZ : ∀ k < 69823, tHAll k < 2 ^ 93 := fun k hk => by dsimp only [tHAll]; split_ifs; exact JO _ (by omega); exact JP _ (by omega)
    by_cases hcapH : (!Zq top104M1 tH (Nat.mul Qa ZI)) = true
    · rw [if_pos hcapH] at hok; exact absurd hok Bool.false_ne_true
    · rw [if_neg hcapH] at hok
      have hcap0 := F2_64 hcapH
      have Jm : ZI < 2 ^ 103 := by decide +kernel
      have htop104M1' : top104M1 = Nat.shiftLeft (zm 104 69823) (Nat.sub 104 1) := htop104M1.trans (congrArg₂ Nat.shiftLeft hones104M1 rfl)
      have zqv : ∀ k < 69823, tHAll k ≤ ZI := YU64 (W4 := 104) (by decide) (fun k hk => (ziZ k hk).trans Jk) (fun _ _ => Jm) htop104M1' htHW (Jz64 (by decide) hones104M1) hcap0
      refine zj64 hok fun qAll hqAll hok => ?_
      have honesB0' : ZU = Nat.mul (zm 52 (2 * 69824 + 8)) Ql := honesB0
      have hmaskN52' : YR = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1 := hmaskN52
      have hmask2W' : Yd = Nat.mul (zm 52 (2 * 69824 + 8)) (Nat.sub (Nat.shiftLeft 1 26) 1) := hmask2W
      have hmaskEv52' : JF = Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1) := hmaskEv52.trans (congrArg (Nat.mul · _) hones104)
      have hmaskWinW' : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 (4 * 69824))) 1 := hmaskWinW
      have hqW : qAll = word (2 ^ 104) 69824 (fun k => ZR Ql 1 J0_64 (4 * k)) :=
        hqAll.trans (znz64 (Jb := J0_64) (B0 := Ql) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmaskEv52' hidx104)
      refine zj64 hok fun tHQ htHQ hok => ?_
      intro idx hlo_i hhi_i zE
      have Qd := F4 lo cnt _ hok idx hlo_i hhi_i
      set a := res.getD idx 0
      have ⟨ha_lt, ha_cop⟩ := (YZ hvu).2.1 idx zE
      have hb1 : JK64 q a = word (2 ^ 8) (zo64 1 1) (count q B (zc 1) 1 a) := by
        have h := IS64 hq ha_lt ha_cop; rw [hs1] at h; exact h
      have hfit1 : ∀ i < zo64 1 1, count q B (zc 1) 1 a i < 2 ^ 8 := fun i hi => by
        have h := Pf64 hq ha_lt (by rw [hs1]; exact hi); rw [hs1] at h; exact h
      have hW1 : zV 1 = 26 := rfl
      rw [hb1, he2.2 idx zE, he3.2 idx zE, he4.2 idx zE, he5.2 idx zE, he6.2 idx zE, hc7.2 idx zE, hW1] at Qd
      rcases hev : zdg_hi w4 w5 12 16 ZU YR Yd JF Y4 Qq Qe Pa Qt _ _ _ _ _ _ _ with ⟨okE, pH⟩
      rw [hev] at Qd
      cases okE
      · exact absurd Qd Bool.false_ne_true
      · dsimp only at Qd
        obtain ⟨pfH, hpH, hpf80, hpfHZ⟩ :=
          znw_hi (q := q) (a := a) hc4 hc5 hw4 hw5 hb4 hb5 hb6 hb7 hL4 hL5
            (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmask2W' hmaskEv52' hmaskWinW' JZ J1 hidx104 hmsExp7 hfit1 hev
        have hq75 : ∀ u < 4 * 69824, ZR Ql 1 J0_64 u < 2 ^ 75 := fun u hu => EI64 (by decide +kernel) (by decide) (by decide) hu
        have Vr : 2 ^ 75 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
        have QB : 2 ^ 80 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
        have QK : 2 ^ 80 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
        have hsum94 : ∀ x y, x < 2 ^ 93 → y < 2 ^ 75 → x + y < 2 ^ 103 := fun x y hx hy => by have : 2 ^ 93 + 2 ^ 75 < 2 ^ 103 := (by decide +kernel); omega
        have hH := YU64 (W4 := 104) (by decide) (fun k hk => (hpf80 (4 * (1 + k)) (by omega)).trans QB) (fun k hk => hsum94 _ _ (ziZ k hk) (hq75 (4 * (1 + k)) (by omega))) htop104M1'
          (Us64 (M4 := 69824) (QP := 69823) (by decide) (fun k => pfH (4 * k)) (fun k hk => (hpf80 (4 * k) (by omega)).trans QK) hpH)
          (htHQ.trans (Qw64 htHW (Us64 (M4 := 69824) (QP := 69823) (by decide) (fun k => ZR Ql 1 J0_64 (4 * k)) (fun k hk => (hq75 (4 * k) (by omega)).trans Vr) hqW))) Qd
        obtain ⟨sHiFn, hs70, hsHiZ, hsIneq⟩ := F3_hi (q := q) (s := 1) (st := 4) (N := zP_64) (a := a)
          (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16) (f4 := zq c4 Z0) (f5 := zq c5 Z3) (f6 := zq 4 Z4) (f7 := zq 4 ZX)
          (qH := fun k => ZR Ql 1 J0_64 (4 * (k + 1))) (pfH := fun k => pfH (4 * (k + 1))) (tH := tHAll)
          (fun k hk => by
            have g := Ud64_hi (s := 1) (j := J0_64 + 4 * (k + 1)) (u := 4 * (k + 1)) (by decide) (by decide) hc4 hc5 hw4 hw5 (by omega) (by dsimp only [zP_64, zD_64] at *; omega) (by intro _; omega) (by intro _; omega) (by simp)
            exact hpfHZ (4 * (k + 1)) (by dsimp only [zP_64] at hk; omega) (J0_64 + 4 * (k + 1)) (by omega) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2)
          (fun k hk => by simpa only [Nat.add_comm 1 k] using hH k hk)
          (fun k hk => zqv k hk)
        have hsHiBd := EO_hi (by decide) (by decide) hw4.1 hw5.1 hb4 hb5 hb6 hb7 hsHiZ
        have hckHi := EK_hi hq Zu Kr64.property F1_64.property hrb hs70
          (fun k hk => by
            have hkN := hk.trans_le Zu; have h1 := hsIneq k hkN
            have h2 : Zm + zQ64 q * tHAll k ≤ ZT 96 k ZY := by
              dsimp only [tHAll]; by_cases hp : k % 2 = 0
              · rw [if_pos hp]; have := htH0le (k / 2) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 2 * (k / 2) + 0 = k by omega] at this
              · rw [if_neg hp]; have := htH1le (k / 2) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 2 * (k / 2) + 1 = k by omega] at this
            exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _).trans h2)
        rw [hreqHi] at hckHi
        exact grid_upper_sound_st4 hq ha_lt ha_cop rfl hs70 hsHiBd hckHi
  · have hbf := Bool.eq_false_iff.mpr hrb; rw [hbf, Bool.not_false, if_pos rfl] at hok; exact absurd hok Bool.false_ne_true

-- ============================================================
-- 12. Upper-bound-only Checker 3: zaD64 / zc764 (s=2, st=2)
-- ============================================================
noncomputable def zaD64 (q lo cnt w4 w5 ZY : ℕ)
    (res : List ℕ) (e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)) (c7s : List ℕ) : Bool :=
  let stop := K3_64 q
  let sS := zQ64 q
  if !Kh_hi zD_64 stop ZY then false
  else
    let M4 := 34912; let QP := 34911
    zb (zm 104 M4) fun QH =>
    zb (zm 104 QP) fun Qa =>
    zb (mSh 104 M4) fun QL =>
    zb (Nat.shiftLeft QH 103) fun top104 =>
    zb (Nat.shiftLeft Qa 103) fun top104M1 =>
    zb (Nat.mul (zm 52 69832) VG) fun ZU =>
    zb (mSh 52 69824) fun YR =>
    zb (Nat.mul (zm 52 69832) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun Yd =>
    zb (Nat.mul QH (Nat.sub (Nat.shiftLeft 1 52) 1)) fun Qs =>
    zb (mSh 26 139648) fun Y4 =>
    zb (Nat.mul (zm 16 185016) (Nat.sub (Nat.shiftLeft 1 8) 1)) fun Qq =>
    zb (Nat.mul (zm 48 61672) (Nat.sub (Nat.shiftLeft 1 16) 1)) fun Qe =>
    zd (JG 17 52) fun Vw =>
    zd (Q8 14 26 104) fun Qt =>
    zd (Vn 16 384 104) fun II =>
    zb (Nat.mul (zm 384 M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) fun JE =>
    zb (Nat.sub (VB 96 stop ZY) (Nat.mul (zm 96 stop) Zm)) fun diffHi =>
    zb (V8 4 104 stop 0 sS JE QH II diffHi) fun tH0 =>
    zb (V8 4 104 stop 1 sS JE QH II diffHi) fun tH1 =>
    zb (V8 4 104 stop 2 sS JE QH II diffHi) fun tH2 =>
    zb (V8 4 104 stop 3 sS JE Qa II diffHi) fun tH3 =>
    if !Zq top104 tH0 (Nat.mul QH ZI) || !Zq top104 tH1 (Nat.mul QH ZI) ||
       !Zq top104 tH2 (Nat.mul QH ZI) || !Zq top104M1 tH3 (Nat.mul Qa ZI) then false
    else
      Io (UV 52 104 M4 17 2 J0_64 (Qf 2 false) (Qg 2 false) (Qh 2 4 false) (Qi 2 5 false) (Qj 2 6 false) (Qk 2 7 false)
          ZU YR Qs QL Vw false 0 0 0 0 0 0 0 0 0 0 0 0 0) fun q0 q1 q2 q3 =>
      zb (Nat.add tH0 q1) fun tHQ0 =>
      zb (Nat.add tH1 q2) fun tHQ1 =>
      zb (Nat.add tH2 q3) fun tHQ2 =>
      zb (Nat.add tH3 (Nat.shiftRight q0 104)) fun tHQ3 =>
      Iq lo cnt fun idx =>
        match UU_hi 2 26 52 104 M4 17 w4 w5 12 16
            ZU YR Yd Qs QL Y4 Qq Qe Vw Qt
            (JK64 q (res.getD idx 0))
            (e2s.getD idx (0, 0, 0)) (e3s.getD idx (0, 0, 0)) (e4s.getD idx (0, 0, 0))
            (e5s.getD idx (0, 0, 0)) (e6s.getD idx (0, 0, 0)) (c7s.getD idx 0) with
        | (false, _) => false
        | (true, (pH0, pH1, pH2, pH3)) =>
          Zq top104 pH1 tHQ0 && Zq top104 pH2 tHQ1 && Zq top104 pH3 tHQ2 &&
          Zq top104M1 (Nat.shiftRight pH0 104) tHQ3

set_option maxHeartbeats 1600000 in
theorem zc764 {q lo cnt c4 c5 w4 w5 ZY : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {res c7s : List ℕ} {e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)}
    (hq : EffMod64 q) (hs2 : scaleOf64 q = 2)
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hb4 : zH 2 c4 (w4 - 4) Z0) (hb5 : zH 2 c5 (w5 - 5) Z3)
    (hb6 : zH 2 4 6 Z4) (hb7 : zH 2 4 9 ZX)
    (hL4 : c4 * L_c64 2 4 c4 + (w4 - 4) ≤ zo64 2 4) (hL5 : c5 * L_c64 2 5 c5 + (w5 - 5) ≤ zo64 2 5)
    (hreqHi : ZY = PA64 q US64.val Jv64.val (UA64 q) (UI64 q) Jw64.val)
    (hvu : Qb q res = true)
    (he2 : Zt q 2 2 2 (index (zc 2)) (zp64 2 2) (zl64 2 2 2) (4 * 34912 + 16) res e2s)
    (he3 : Zt q 2 3 3 (index (zc 2)) (zp64 2 3) (zl64 2 3 3) (4 * 34912 + 16) res e3s)
    (he4 : Zt q 2 4 w4 (zq c4 Z0) (c4 * L_c64 2 4 c4) (zl64 2 4 w4) (4 * 34912 + 16) res e4s)
    (he5 : Zt q 2 5 w5 (zq c5 Z3) (c5 * L_c64 2 5 c5) (zl64 2 5 w5) (4 * 34912 + 16) res e5s)
    (he6 : Zt q 2 6 12 (zq 4 Z4) (4 * L_c64 2 6 4) (zl64 2 6 12) (4 * 34912 + 16) res e6s)
    (hc7 : zS q 2 ZX (L_c64 2 7 4) res c7s)
    (hok : zaD64 q lo cnt w4 w5 ZY res e2s e3s e4s e5s e6s c7s = true) :
    ∀ idx, lo ≤ idx → idx < lo + cnt → idx < res.length →
      let a := res.getD idx 0
      ∀ n, 4000000000 ≤ n → n ≤ Xcut64 q →
        psi q a n - (n : ℝ) / q.totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hsS_props := EM64 hq
  have Zu := (zbb64 hq).2.1
  unfold zaD64 at hok; dsimp only at hok
  by_cases hrb : Kh_hi zD_64 (K3_64 q) ZY = true
  · rw [hrb, Bool.not_true, if_neg Bool.false_ne_true] at hok
    obtain ⟨hhiW, h95, hhiB, _⟩ := Fy_hi Zu hrb
    refine zj64 hok fun QH hones104 hok => ?_
    refine zj64 hok fun Qa hones104M1 hok => ?_
    refine zj64 hok fun QL hmask104 hok => ?_
    refine zj64 hok fun top104 htop104 hok => ?_
    refine zj64 hok fun top104M1 htop104M1 hok => ?_
    refine zj64 hok fun ZU honesB0 hok => ?_
    refine zj64 hok fun YR hmaskN52 hok => ?_
    refine zj64 hok fun Yd hmask2W hok => ?_
    refine zj64 hok fun Qs U7 hok => ?_
    refine zj64 hok fun Y4 hmaskWinW hok => ?_
    refine zj64 hok fun Qq JZ hok => ?_
    refine zj64 hok fun Qe J1 hok => ?_
    refine ze64 hok fun Vw hidx52 hok => ?_
    refine ze64 hok fun Qt hmsExp7 hok => ?_
    refine ze64 hok fun II zqi hok => ?_
    refine zj64 hok fun JE zfo hok => ?_
    refine zj64 hok fun diffHi hdiffHi hok => ?_
    refine zj64 hok fun tH0 UC hok => ?_
    refine zj64 hok fun tH1 UD hok => ?_
    refine zj64 hok fun tH2 Ep hok => ?_
    refine zj64 hok fun tH3 zb4 hok => ?_
    have hmask4_96' : JE = Nat.mul (zm (Nat.mul 96 4) 34912) (Nat.sub (Nat.shiftLeft 1 96) 1) := zfo
    have hms384' : II = Vn 16 (Nat.mul 96 4) 104 := zqi
    obtain ⟨tH0f, htH0W, JO, htH0le, _⟩ := Jr64 (N := zD_64) (R := 4) (W4 := 104) (d := 16) (M4 := 34912) (lenR := 34912) (r := 0) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask4_96' hones104 hms384' hdiffHi
    obtain ⟨tH1f, htH1W, JP, htH1le, _⟩ := Jr64 (N := zD_64) (R := 4) (W4 := 104) (d := 16) (M4 := 34912) (lenR := 34912) (r := 1) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask4_96' hones104 hms384' hdiffHi
    obtain ⟨tH2f, htH2W, Pz, htH2le, _⟩ := Jr64 (N := zD_64) (R := 4) (W4 := 104) (d := 16) (M4 := 34912) (lenR := 34912) (r := 2) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask4_96' hones104 hms384' hdiffHi
    obtain ⟨tH3f, htH3W, FM, htH3le, _⟩ := Jr64 (N := zD_64) (R := 4) (W4 := 104) (d := 16) (M4 := 34912) (lenR := 34911) (r := 3) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask4_96' hones104M1 hms384' hdiffHi
    replace htH0W := UC.trans htH0W; replace htH1W := UD.trans htH1W; replace htH2W := Ep.trans htH2W; replace htH3W := zb4.trans htH3W
    by_cases hcapH : (!Zq top104 tH0 (Nat.mul QH ZI) || !Zq top104 tH1 (Nat.mul QH ZI) ||
        !Zq top104 tH2 (Nat.mul QH ZI) || !Zq top104M1 tH3 (Nat.mul Qa ZI)) = true
    · rw [if_pos hcapH] at hok; exact absurd hok Bool.false_ne_true
    · rw [if_neg hcapH] at hok
      have ⟨hcap0, hcap1, hcap2, hcap3⟩ := zfG64 hcapH
      have Jk : 2 ^ 93 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
      have Jm : ZI < 2 ^ 103 := by decide +kernel
      have htop104' : top104 = Nat.shiftLeft (zm 104 34912) (Nat.sub 104 1) := htop104.trans (congrArg₂ Nat.shiftLeft hones104 rfl)
      have htop104M1' : top104M1 = Nat.shiftLeft (zm 104 34911) (Nat.sub 104 1) := htop104M1.trans (congrArg₂ Nat.shiftLeft hones104M1 rfl)
      have Px : ∀ m < 34912, tH0f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (JO m hm).trans Jk) (fun _ _ => Jm) htop104' htH0W (Jz64 (by decide) hones104) hcap0
      have Py : ∀ m < 34912, tH1f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (JP m hm).trans Jk) (fun _ _ => Jm) htop104' htH1W (Jz64 (by decide) hones104) hcap1
      have Er : ∀ m < 34912, tH2f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (Pz m hm).trans Jk) (fun _ _ => Jm) htop104' htH2W (Jz64 (by decide) hones104) hcap2
      have zb5 : ∀ m < 34911, tH3f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (FM m hm).trans Jk) (fun _ _ => Jm) htop104M1' htH3W (Jz64 (by decide) hones104M1) hcap3
      refine zcC64 hok fun q0 q1 q2 q3 hq03 hok => ?_
      have honesB0' : ZU = Nat.mul (zm 52 (2 * 34912 + 8)) VG := honesB0
      have hmaskN52' : YR = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 34912))) 1 := hmaskN52
      have hmask2W' : Yd = Nat.mul (zm 52 (2 * 34912 + 8)) (Nat.sub (Nat.shiftLeft 1 26) 1) := hmask2W
      have hmask2_52' : Qs = Nat.mul (zm 104 34912) (Nat.sub (Nat.shiftLeft 1 52) 1) := U7.trans (congrArg (Nat.mul · _) hones104)
      have hmaskWinW' : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 (4 * 34912))) 1 := hmaskWinW
      have hqZ := zbA64 (W := 26) (W2 := 52) (W4 := 104) (M4 := 34912) (QE := 17) (s := 2) (Jb := J0_64) (B0 := VG)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmask2_52' hmask104 hidx52
      rw [hqZ] at hq03; simp only [Prod.mk.injEq] at hq03; obtain ⟨hq0, hq1, hq2, hq3⟩ := hq03
      refine zj64 hok fun tHQ0 htHQ0 hok => ?_
      refine zj64 hok fun tHQ1 htHQ1 hok => ?_
      refine zj64 hok fun tHQ2 htHQ2 hok => ?_
      refine zj64 hok fun tHQ3 htHQ3 hok => ?_
      intro idx hlo_i hhi_i zE
      have Qd := F4 lo cnt _ hok idx hlo_i hhi_i
      set a := res.getD idx 0
      have ⟨ha_lt, ha_cop⟩ := (YZ hvu).2.1 idx zE
      have hb1 : JK64 q a = word (2 ^ 8) (zo64 2 1) (count q B (zc 2) 1 a) := by
        have h := IS64 hq ha_lt ha_cop; rw [hs2] at h; exact h
      have hfit1 : ∀ i < zo64 2 1, count q B (zc 2) 1 a i < 2 ^ 8 := fun i hi => by
        have h := Pf64 hq ha_lt (by rw [hs2]; exact hi); rw [hs2] at h; exact h
      have hW2 : zV 2 = 26 := rfl
      rw [hb1, he2.2 idx zE, he3.2 idx zE, he4.2 idx zE, he5.2 idx zE, he6.2 idx zE, hc7.2 idx zE, hW2] at Qd
      rcases hev : UU_hi 2 26 52 104 34912 17 w4 w5 12 16 ZU YR Yd Qs QL Y4 Qq Qe Vw Qt _ _ _ _ _ _ _ with ⟨okE, ⟨pH0, pH1, pH2, pH3⟩⟩
      rw [hev] at Qd
      cases okE
      · exact absurd Qd Bool.false_ne_true
      · dsimp only at Qd
        obtain ⟨pfH, U8, Fa, Pv, Fb, hpf80, hpfHZ⟩ :=
          zbz_hi (q := q) (s := 2) (a := a) (W := 26) (W2 := 52) (W4 := 104) (M4 := 34912) (M2 := 185016) (P6 := 61672) (QE := 17) (d7 := 14) (B0 := VG)
            (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl hc4 hc5 hw4 (by omega) hw5 hb4 hb5 hb6 hb7 hL4 hL5
            (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmask2W' hmask2_52' hmask104 hmaskWinW' JZ J1 hidx52 hmsExp7 hfit1 hev
        simp only [Bool.and_eq_true] at Qd
        obtain ⟨⟨⟨Pp, Pq⟩, El⟩, zbV⟩ := Qd
        have hq75 : ∀ u < 4 * 34912, ZR VG 2 J0_64 u < 2 ^ 75 := fun u hu => EI64 (by decide +kernel) (by decide) (by decide) (by omega)
        have Vr : 2 ^ 75 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
        have QB : 2 ^ 80 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
        have QK : 2 ^ 80 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
        have hsum94 : ∀ x y, x < 2 ^ 93 → y < 2 ^ 75 → x + y < 2 ^ 103 := fun x y hx hy => by have : 2 ^ 93 + 2 ^ 75 < 2 ^ 103 := (by decide +kernel); omega
        have hH0 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (JO m hm) (hq75 _ (by omega))) htop104' Fa (htHQ0.trans (Qw64 htH0W hq1)) Pp
        have hH1 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (JP m hm) (hq75 _ (by omega))) htop104' Pv (htHQ1.trans (Qw64 htH1W hq2)) Pq
        have hH2 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (Pz m hm) (hq75 _ (by omega))) htop104' Fb (htHQ2.trans (Qw64 htH2W hq3)) El
        have hH3 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 (4 * (1 + m)) (by omega)).trans QB) (fun m hm => hsum94 _ _ (FM m hm) (hq75 (4 * (1 + m)) (by omega))) htop104M1'
          (Us64 (M4 := 34912) (QP := 34911) (by decide) (fun m => pfH (4 * m)) (fun m hm => (hpf80 (4 * m) (by omega)).trans QK) U8)
          (htHQ3.trans (Qw64 htH3W (Us64 (M4 := 34912) (QP := 34911) (by decide) (fun m => ZR VG 2 J0_64 (4 * m)) (fun m hm => (hq75 (4 * m) (by omega)).trans Vr) hq0))) zbV
        let tHAll : ℕ → ℕ := fun i => match i % 4 with | 0 => tH0f (i / 4) | 1 => tH1f (i / 4) | 2 => tH2f (i / 4) | _ => tH3f (i / 4)
        obtain ⟨sHiFn, hs70, hsHiZ, hsIneq⟩ := F3_hi (q := q) (s := 2) (st := 2) (N := zD_64) (a := a)
          (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16) (f4 := zq c4 Z0) (f5 := zq c5 Z3) (f6 := zq 4 Z4) (f7 := zq 4 ZX)
          (qH := fun i => ZR VG 2 J0_64 (i + 1)) (pfH := fun i => pfH (i + 1)) (tH := tHAll)
          (fun i hi => by
            have g := Ud64_hi (s := 2) (j := J0_64 + 2 * (i + 1)) (u := i + 1) (by decide) (by decide) hc4 hc5 hw4 hw5 (by omega) (by dsimp only [zD_64] at hi ⊢; omega) (by intro _; omega) (by intro _; omega) (by omega)
            exact hpfHZ (i + 1) (by dsimp only [zD_64] at hi; omega) (J0_64 + 2 * (i + 1)) (by omega) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2)
          (fun i hi => by
            dsimp only [tHAll]; have hlt4 : i % 4 < 4 := Nat.mod_lt i (by decide); interval_cases hr : i % 4
            · rw [show i + 1 = 4 * (i / 4) + 1 by omega]; exact hH0 (i / 4) (by dsimp only [zD_64] at hi; omega)
            · rw [show i + 1 = 4 * (i / 4) + 2 by omega]; exact hH1 (i / 4) (by dsimp only [zD_64] at hi; omega)
            · rw [show i + 1 = 4 * (i / 4) + 3 by omega]; exact hH2 (i / 4) (by dsimp only [zD_64] at hi; omega)
            · rw [show i + 1 = 4 * (1 + i / 4) by omega]; exact hH3 (i / 4) (by dsimp only [zD_64] at hi; omega))
          (fun i hi => by
            dsimp only [tHAll]; have hlt4 : i % 4 < 4 := Nat.mod_lt i (by decide); interval_cases hr : i % 4
            · exact Px (i / 4) (by dsimp only [zD_64] at hi; omega)
            · exact Py (i / 4) (by dsimp only [zD_64] at hi; omega)
            · exact Er (i / 4) (by dsimp only [zD_64] at hi; omega)
            · exact zb5 (i / 4) (by dsimp only [zD_64] at hi; omega))
        have hsHiBd := EO_hi (by decide) (by decide) hw4.1 hw5.1 hb4 hb5 hb6 hb7 hsHiZ
        have hckHi := EK_hi hq Zu KI64.property EV64.property hrb hs70
          (fun i hi => by
            have hiN := hi.trans_le Zu; have h1 := hsIneq i hiN
            have h2 : Zm + zQ64 q * tHAll i ≤ ZT 96 i ZY := by
              dsimp only [tHAll]; have hlt4 : i % 4 < 4 := Nat.mod_lt i (by decide); interval_cases hr : i % 4
              · have := htH0le (i / 4) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 4 * (i / 4) + 0 = i by omega] at this
              · have := htH1le (i / 4) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 4 * (i / 4) + 1 = i by omega] at this
              · have := htH2le (i / 4) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 4 * (i / 4) + 2 = i by omega] at this
              · have := htH3le (i / 4) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 4 * (i / 4) + 3 = i by omega] at this
            exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _).trans h2)
        rw [hreqHi] at hckHi
        exact grid_upper_sound_ev hq ha_lt ha_cop rfl hs70 hsHiBd hckHi
  · have hbf := Bool.eq_false_iff.mpr hrb; rw [hbf, Bool.not_false, if_pos rfl] at hok; exact absurd hok Bool.false_ne_true

-- ============================================================
-- 13. Upper-bound-only Checker 4: zbn64 / zet64 (s=2, st=4)
-- ============================================================
noncomputable def zbn64 (q lo cnt w4 w5 ZY : ℕ)
    (res : List ℕ) (e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)) (c7s : List ℕ) : Bool :=
  let stop := Kt_64 q
  let sS := zQ64 q
  if !Kh_hi zP_64 stop ZY then false
  else
    let M4 := 34912; let QP := 34911
    zb (zm 104 M4) fun QH =>
    zb (zm 104 QP) fun Qa =>
    zb (mSh 104 M4) fun QL =>
    zb (Nat.shiftLeft QH 103) fun top104 =>
    zb (Nat.shiftLeft Qa 103) fun top104M1 =>
    zb (Nat.mul (zm 52 69832) VG) fun ZU =>
    zb (mSh 52 69824) fun YR =>
    zb (Nat.mul (zm 52 69832) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun Yd =>
    zb (Nat.mul QH (Nat.sub (Nat.shiftLeft 1 52) 1)) fun Qs =>
    zb (mSh 26 139648) fun Y4 =>
    zb (Nat.mul (zm 16 185016) (Nat.sub (Nat.shiftLeft 1 8) 1)) fun Qq =>
    zb (Nat.mul (zm 48 61672) (Nat.sub (Nat.shiftLeft 1 16) 1)) fun Qe =>
    zd (JG 17 52) fun Vw =>
    zd (Q8 14 26 104) fun Qt =>
    zd (Vn 16 192 104) fun JT =>
    zb (Nat.mul (zm 192 M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) fun JS =>
    zb (Nat.sub (VB 96 stop ZY) (Nat.mul (zm 96 stop) Zm)) fun diffHi =>
    zb (V8 2 104 stop 0 sS JS QH JT diffHi) fun tH0 =>
    zb (V8 2 104 stop 1 sS JS Qa JT diffHi) fun tH1 =>
    if !Zq top104 tH0 (Nat.mul QH ZI) || !Zq top104M1 tH1 (Nat.mul Qa ZI) then false
    else
      Io (UV 52 104 M4 17 2 J0_64 (Qf 2 false) (Qg 2 false) (Qh 2 4 false) (Qi 2 5 false) (Qj 2 6 false) (Qk 2 7 false)
          ZU YR Qs QL Vw false 0 0 0 0 0 0 0 0 0 0 0 0 0) fun q0 _q1 q2 _q3 =>
      zb (Nat.add tH0 q2) fun tHQ0 =>
      zb (Nat.add tH1 (Nat.shiftRight q0 104)) fun tHQ1 =>
      Iq lo cnt fun idx =>
        match UU_hi 2 26 52 104 M4 17 w4 w5 12 16
            ZU YR Yd Qs QL Y4 Qq Qe Vw Qt
            (JK64 q (res.getD idx 0))
            (e2s.getD idx (0, 0, 0)) (e3s.getD idx (0, 0, 0)) (e4s.getD idx (0, 0, 0))
            (e5s.getD idx (0, 0, 0)) (e6s.getD idx (0, 0, 0)) (c7s.getD idx 0) with
        | (false, _) => false
        | (true, (pH0, _, pH2, _)) =>
          Zq top104 pH2 tHQ0 &&
          Zq top104M1 (Nat.shiftRight pH0 104) tHQ1

set_option maxHeartbeats 1600000 in
theorem zet64 {q lo cnt c4 c5 w4 w5 ZY : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {res c7s : List ℕ} {e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)}
    (hq : EffMod64 q) (hs2 : scaleOf64 q = 2)
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hb4 : zH 2 c4 (w4 - 4) Z0) (hb5 : zH 2 c5 (w5 - 5) Z3)
    (hb6 : zH 2 4 6 Z4) (hb7 : zH 2 4 9 ZX)
    (hL4 : c4 * L_c64 2 4 c4 + (w4 - 4) ≤ zo64 2 4) (hL5 : c5 * L_c64 2 5 c5 + (w5 - 5) ≤ zo64 2 5)
    (hreqHi : ZY = Vf64 q Q5_64.val Yk64.val (QT64 q) (QW64 q) Yl64.val)
    (hvu : Qb q res = true)
    (he2 : Zt q 2 2 2 (index (zc 2)) (zp64 2 2) (zl64 2 2 2) (4 * 34912 + 16) res e2s)
    (he3 : Zt q 2 3 3 (index (zc 2)) (zp64 2 3) (zl64 2 3 3) (4 * 34912 + 16) res e3s)
    (he4 : Zt q 2 4 w4 (zq c4 Z0) (c4 * L_c64 2 4 c4) (zl64 2 4 w4) (4 * 34912 + 16) res e4s)
    (he5 : Zt q 2 5 w5 (zq c5 Z3) (c5 * L_c64 2 5 c5) (zl64 2 5 w5) (4 * 34912 + 16) res e5s)
    (he6 : Zt q 2 6 12 (zq 4 Z4) (4 * L_c64 2 6 4) (zl64 2 6 12) (4 * 34912 + 16) res e6s)
    (hc7 : zS q 2 ZX (L_c64 2 7 4) res c7s)
    (hok : zbn64 q lo cnt w4 w5 ZY res e2s e3s e4s e5s e6s c7s = true) :
    ∀ idx, lo ≤ idx → idx < lo + cnt → idx < res.length →
      let a := res.getD idx 0
      ∀ n, 4000000000 ≤ n → n ≤ Xcut64 q →
        psi q a n - (n : ℝ) / q.totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hsS_props := EM64 hq
  have Zu := (ES64 hq).2.1
  unfold zbn64 at hok; dsimp only at hok
  by_cases hrb : Kh_hi zP_64 (Kt_64 q) ZY = true
  · rw [hrb, Bool.not_true, if_neg Bool.false_ne_true] at hok
    obtain ⟨hhiW, h95, hhiB, _⟩ := Fy_hi Zu hrb
    refine zj64 hok fun QH hones104 hok => ?_
    refine zj64 hok fun Qa hones104M1 hok => ?_
    refine zj64 hok fun QL hmask104 hok => ?_
    refine zj64 hok fun top104 htop104 hok => ?_
    refine zj64 hok fun top104M1 htop104M1 hok => ?_
    refine zj64 hok fun ZU honesB0 hok => ?_
    refine zj64 hok fun YR hmaskN52 hok => ?_
    refine zj64 hok fun Yd hmask2W hok => ?_
    refine zj64 hok fun Qs U7 hok => ?_
    refine zj64 hok fun Y4 hmaskWinW hok => ?_
    refine zj64 hok fun Qq JZ hok => ?_
    refine zj64 hok fun Qe J1 hok => ?_
    refine ze64 hok fun Vw hidx52 hok => ?_
    refine ze64 hok fun Qt hmsExp7 hok => ?_
    refine ze64 hok fun JT zb0 hok => ?_
    refine zj64 hok fun JS zbZ hok => ?_
    refine zj64 hok fun diffHi hdiffHi hok => ?_
    refine zj64 hok fun tH0 UC hok => ?_
    refine zj64 hok fun tH1 UD hok => ?_
    have hmask2_96' : JS = Nat.mul (zm (Nat.mul 96 2) 34912) (Nat.sub (Nat.shiftLeft 1 96) 1) := zbZ
    have hms192' : JT = Vn 16 (Nat.mul 96 2) 104 := zb0
    obtain ⟨tH0f, htH0W, JO, htH0le, _⟩ := Jr64 (N := zP_64) (R := 2) (W4 := 104) (d := 16) (M4 := 34912) (lenR := 34912) (r := 0) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask2_96' hones104 hms192' hdiffHi
    obtain ⟨tH1f, htH1W, JP, htH1le, _⟩ := Jr64 (N := zP_64) (R := 2) (W4 := 104) (d := 16) (M4 := 34912) (lenR := 34911) (r := 1) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask2_96' hones104M1 hms192' hdiffHi
    replace htH0W := UC.trans htH0W; replace htH1W := UD.trans htH1W
    by_cases hcapH : (!Zq top104 tH0 (Nat.mul QH ZI) || !Zq top104M1 tH1 (Nat.mul Qa ZI)) = true
    · rw [if_pos hcapH] at hok; exact absurd hok Bool.false_ne_true
    · rw [if_neg hcapH] at hok
      have ⟨hcap0, hcap1⟩ := Fj64 hcapH
      have Jk : 2 ^ 93 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
      have Jm : ZI < 2 ^ 103 := by decide +kernel
      have htop104' : top104 = Nat.shiftLeft (zm 104 34912) (Nat.sub 104 1) := htop104.trans (congrArg₂ Nat.shiftLeft hones104 rfl)
      have htop104M1' : top104M1 = Nat.shiftLeft (zm 104 34911) (Nat.sub 104 1) := htop104M1.trans (congrArg₂ Nat.shiftLeft hones104M1 rfl)
      have Px : ∀ m < 34912, tH0f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (JO m hm).trans Jk) (fun _ _ => Jm) htop104' htH0W (Jz64 (by decide) hones104) hcap0
      have Py : ∀ m < 34911, tH1f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (JP m hm).trans Jk) (fun _ _ => Jm) htop104M1' htH1W (Jz64 (by decide) hones104M1) hcap1
      refine zcC64 hok fun q0 q1 q2 q3 hq03 hok => ?_
      have honesB0' : ZU = Nat.mul (zm 52 (2 * 34912 + 8)) VG := honesB0
      have hmaskN52' : YR = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 34912))) 1 := hmaskN52
      have hmask2W' : Yd = Nat.mul (zm 52 (2 * 34912 + 8)) (Nat.sub (Nat.shiftLeft 1 26) 1) := hmask2W
      have hmask2_52' : Qs = Nat.mul (zm 104 34912) (Nat.sub (Nat.shiftLeft 1 52) 1) := U7.trans (congrArg (Nat.mul · _) hones104)
      have hmaskWinW' : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 (4 * 34912))) 1 := hmaskWinW
      have hqZ := zbA64 (W := 26) (W2 := 52) (W4 := 104) (M4 := 34912) (QE := 17) (s := 2) (Jb := J0_64) (B0 := VG)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmask2_52' hmask104 hidx52
      rw [hqZ] at hq03; simp only [Prod.mk.injEq] at hq03; obtain ⟨hq0, _, hq2, _⟩ := hq03
      refine zj64 hok fun tHQ0 htHQ0 hok => ?_
      refine zj64 hok fun tHQ1 htHQ1 hok => ?_
      intro idx hlo_i hhi_i zE
      have Qd := F4 lo cnt _ hok idx hlo_i hhi_i
      set a := res.getD idx 0
      have ⟨ha_lt, ha_cop⟩ := (YZ hvu).2.1 idx zE
      have hb1 : JK64 q a = word (2 ^ 8) (zo64 2 1) (count q B (zc 2) 1 a) := by
        have h := IS64 hq ha_lt ha_cop; rw [hs2] at h; exact h
      have hfit1 : ∀ i < zo64 2 1, count q B (zc 2) 1 a i < 2 ^ 8 := fun i hi => by
        have h := Pf64 hq ha_lt (by rw [hs2]; exact hi); rw [hs2] at h; exact h
      have hW2 : zV 2 = 26 := rfl
      rw [hb1, he2.2 idx zE, he3.2 idx zE, he4.2 idx zE, he5.2 idx zE, he6.2 idx zE, hc7.2 idx zE, hW2] at Qd
      rcases hev : UU_hi 2 26 52 104 34912 17 w4 w5 12 16 ZU YR Yd Qs QL Y4 Qq Qe Vw Qt _ _ _ _ _ _ _ with ⟨okE, ⟨pH0, pH1, pH2, pH3⟩⟩
      rw [hev] at Qd
      cases okE
      · exact absurd Qd Bool.false_ne_true
      · dsimp only at Qd
        obtain ⟨pfH, U8, _, Pv, _, hpf80, hpfHZ⟩ :=
          zbz_hi (q := q) (s := 2) (a := a) (W := 26) (W2 := 52) (W4 := 104) (M4 := 34912) (M2 := 185016) (P6 := 61672) (QE := 17) (d7 := 14) (B0 := VG)
            (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl hc4 hc5 hw4 (by omega) hw5 hb4 hb5 hb6 hb7 hL4 hL5
            (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmask2W' hmask2_52' hmask104 hmaskWinW' JZ J1 hidx52 hmsExp7 hfit1 hev
        simp only [Bool.and_eq_true] at Qd
        obtain ⟨Pp, Pq⟩ := Qd
        have hq75 : ∀ u < 4 * 34912, ZR VG 2 J0_64 u < 2 ^ 75 := fun u hu => EI64 (by decide +kernel) (by decide) (by decide) (by omega)
        have Vr : 2 ^ 75 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
        have QB : 2 ^ 80 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
        have QK : 2 ^ 80 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
        have hsum94 : ∀ x y, x < 2 ^ 93 → y < 2 ^ 75 → x + y < 2 ^ 103 := fun x y hx hy => by have : 2 ^ 93 + 2 ^ 75 < 2 ^ 103 := (by decide +kernel); omega
        have hH0 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (JO m hm) (hq75 _ (by omega))) htop104' Pv (htHQ0.trans (Qw64 htH0W hq2)) Pp
        have hH1 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 (4 * (1 + m)) (by omega)).trans QB) (fun m hm => hsum94 _ _ (JP m hm) (hq75 (4 * (1 + m)) (by omega))) htop104M1'
          (Us64 (M4 := 34912) (QP := 34911) (by decide) (fun m => pfH (4 * m)) (fun m hm => (hpf80 (4 * m) (by omega)).trans QK) U8)
          (htHQ1.trans (Qw64 htH1W (Us64 (M4 := 34912) (QP := 34911) (by decide) (fun m => ZR VG 2 J0_64 (4 * m)) (fun m hm => (hq75 (4 * m) (by omega)).trans Vr) hq0))) Pq
        let tHAll : ℕ → ℕ := fun k => if k % 2 = 0 then tH0f (k / 2) else tH1f (k / 2)
        obtain ⟨sHiFn, hs70, hsHiZ, hsIneq⟩ := F3_hi (q := q) (s := 2) (st := 4) (N := zP_64) (a := a)
          (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16) (f4 := zq c4 Z0) (f5 := zq c5 Z3) (f6 := zq 4 Z4) (f7 := zq 4 ZX)
          (qH := fun k => ZR VG 2 J0_64 (2 * k + 2)) (pfH := fun k => pfH (2 * k + 2)) (tH := tHAll)
          (fun k hk => by
            have g := Ud64_hi (s := 2) (j := J0_64 + 4 * (k + 1)) (u := 2 * k + 2) (by decide) (by decide) hc4 hc5 hw4 hw5 (by omega) (by dsimp only [zP_64, zD_64] at *; omega) (by intro _; omega) (by intro _; omega) (by omega)
            exact hpfHZ (2 * k + 2) (by dsimp only [zP_64] at hk; omega) (J0_64 + 4 * (k + 1)) (by omega) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2)
          (fun k hk => by dsimp only [tHAll]; by_cases hp : k % 2 = 0; rw [if_pos hp, show 2 * k + 2 = 4 * (k / 2) + 2 by omega]; exact hH0 (k / 2) (by dsimp only [zP_64] at hk; omega); rw [if_neg hp, show 2 * k + 2 = 4 * (1 + k / 2) by omega]; exact hH1 (k / 2) (by dsimp only [zP_64] at hk; omega))
          (fun k hk => by dsimp only [tHAll]; by_cases hp : k % 2 = 0; rw [if_pos hp]; exact Px (k / 2) (by dsimp only [zP_64] at hk; omega); rw [if_neg hp]; exact Py (k / 2) (by dsimp only [zP_64] at hk; omega))
        have hsHiBd := EO_hi (by decide) (by decide) hw4.1 hw5.1 hb4 hb5 hb6 hb7 hsHiZ
        have hckHi := EK_hi hq Zu Kr64.property F1_64.property hrb hs70
          (fun k hk => by
            have hkN := hk.trans_le Zu; have h1 := hsIneq k hkN
            have h2 : Zm + zQ64 q * tHAll k ≤ ZT 96 k ZY := by
              dsimp only [tHAll]; by_cases hp : k % 2 = 0
              · rw [if_pos hp]; have := htH0le (k / 2) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 2 * (k / 2) + 0 = k by omega] at this
              · rw [if_neg hp]; have := htH1le (k / 2) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 2 * (k / 2) + 1 = k by omega] at this
            exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _).trans h2)
        rw [hreqHi] at hckHi
        exact grid_upper_sound_st4 hq ha_lt ha_cop rfl hs70 hsHiBd hckHi
  · have hbf := Bool.eq_false_iff.mpr hrb; rw [hbf, Bool.not_false, if_pos rfl] at hok; exact absurd hok Bool.false_ne_true

-- ============================================================
-- 14. Upper-bound-only Checker 5: zeu64 / zmy64 (s=3, st=2)
-- ============================================================
noncomputable def zeu64 (q lo cnt w4 w5 ZY : ℕ)
    (res : List ℕ) (e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)) (c7s : List ℕ) : Bool :=
  let stop := K3_64 q
  let sS := zQ64 q
  if !Kh_hi zD_64 stop ZY then false
  else
    let M4 := 23275; let QP := 23274
    zb (zm 104 M4) fun QH =>
    zb (zm 104 QP) fun Qa =>
    zb (mSh 104 M4) fun QL =>
    zb (mSh 104 QP) fun QM =>
    zb (Nat.shiftLeft QH 103) fun top104 =>
    zb (Nat.shiftLeft Qa 103) fun top104M1 =>
    zb (Nat.mul (zm 52 46558) Vb) fun ZU =>
    zb (mSh 52 46550) fun YR =>
    zb (Nat.mul (zm 52 46558) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun Yd =>
    zb (Nat.mul QH (Nat.sub (Nat.shiftLeft 1 52) 1)) fun Qs =>
    zb (mSh 26 93100) fun Y4 =>
    zb (Nat.mul (zm 16 123344) (Nat.sub (Nat.shiftLeft 1 8) 1)) fun Qq =>
    zb (Nat.mul (zm 48 41115) (Nat.sub (Nat.shiftLeft 1 16) 1)) fun Qe =>
    zd (JG 16 52) fun Vw =>
    zd (Q8 14 26 104) fun Qt =>
    zd (Vn 15 576 104) fun Uq =>
    zb (Nat.mul (zm 576 M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) fun Up =>
    zb (Nat.sub (VB 96 stop ZY) (Nat.mul (zm 96 stop) Zm)) fun diffHi =>
    zb (V8 6 104 stop 0 sS Up QH Uq diffHi) fun tH0 =>
    zb (V8 6 104 stop 1 sS Up QH Uq diffHi) fun tH1 =>
    zb (V8 6 104 stop 2 sS Up QH Uq diffHi) fun tH2 =>
    zb (V8 6 104 stop 3 sS Up Qa Uq diffHi) fun tH3 =>
    zb (V8 6 104 stop 4 sS Up Qa Uq diffHi) fun tH4 =>
    zb (V8 6 104 stop 5 sS Up Qa Uq diffHi) fun tH5 =>
    if !Zq top104 tH0 (Nat.mul QH ZI) || !Zq top104 tH1 (Nat.mul QH ZI) ||
       !Zq top104 tH2 (Nat.mul QH ZI) || !Zq top104M1 tH3 (Nat.mul Qa ZI) ||
       !Zq top104M1 tH4 (Nat.mul Qa ZI) || !Zq top104M1 tH5 (Nat.mul Qa ZI) then false
    else
      Io (UV 52 104 M4 16 3 J0_64 (Qf 3 false) (Qg 3 false) (Qh 3 4 false) (Qi 3 5 false) (Qj 3 6 false) (Qk 3 7 false)
          ZU YR Qs QL Vw false 0 0 0 0 0 0 0 0 0 0 0 0 0) fun q0 q1 q2 q3 =>
      zb (Nat.land q2 QM) fun q2m =>
      zb (Nat.land q3 QM) fun q3m =>
      zb (Nat.shiftRight q0 104) fun q0s =>
      zb (Nat.add tH0 q0) fun tHQ0 =>
      zb (Nat.add tH1 q1) fun tHQ1 =>
      zb (Nat.add tH2 q2) fun tHQ2 =>
      zb (Nat.add tH3 q2m) fun tHQ3 =>
      zb (Nat.add tH4 q3m) fun tHQ4 =>
      zb (Nat.add tH5 q0s) fun tHQ5 =>
      Iq lo cnt fun idx =>
        match UU_hi 3 26 52 104 M4 16 w4 w5 12 16
            ZU YR Yd Qs QL Y4 Qq Qe Vw Qt
            (JK64 q (res.getD idx 0))
            (e2s.getD idx (0, 0, 0)) (e3s.getD idx (0, 0, 0)) (e4s.getD idx (0, 0, 0))
            (e5s.getD idx (0, 0, 0)) (e6s.getD idx (0, 0, 0)) (c7s.getD idx 0) with
        | (false, _) => false
        | (true, (pH0, pH1, pH2, pH3)) =>
          zb (Nat.land pH2 QM) fun pH2m =>
          zb (Nat.land pH3 QM) fun pH3m =>
          Zq top104 pH0 tHQ0 && Zq top104 pH1 tHQ1 && Zq top104 pH2 tHQ2 &&
          Zq top104M1 pH2m tHQ3 && Zq top104M1 pH3m tHQ4 && Zq top104M1 (Nat.shiftRight pH0 104) tHQ5

set_option maxHeartbeats 2000000 in
theorem zmy64 {q lo cnt c4 c5 w4 w5 ZY : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {res c7s : List ℕ} {e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)}
    (hq : EffMod64 q) (hs3 : scaleOf64 q = 3)
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hw4 : w4 = 4) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hb4 : zH 3 c4 (w4 - 4) Z0) (hb5 : zH 3 c5 (w5 - 5) Z3)
    (hb6 : zH 3 4 6 Z4) (hb7 : zH 3 4 9 ZX)
    (hL4 : c4 * L_c64 3 4 c4 + (w4 - 4) ≤ zo64 3 4) (hL5 : c5 * L_c64 3 5 c5 + (w5 - 5) ≤ zo64 3 5)
    (hreqHi : ZY = PA64 q US64.val Jv64.val (UA64 q) (UI64 q) Jw64.val)
    (hvu : Qb q res = true)
    (he2 : Zt q 3 2 2 (index (zc 3)) (zp64 3 2) (zl64 3 2 2) (4 * 23275 + 16) res e2s)
    (he3 : Zt q 3 3 3 (index (zc 3)) (zp64 3 3) (zl64 3 3 3) (4 * 23275 + 16) res e3s)
    (he4 : Zt q 3 4 w4 (zq c4 Z0) (c4 * L_c64 3 4 c4) (zl64 3 4 w4) (4 * 23275 + 16) res e4s)
    (he5 : Zt q 3 5 w5 (zq c5 Z3) (c5 * L_c64 3 5 c5) (zl64 3 5 w5) (4 * 23275 + 16) res e5s)
    (he6 : Zt q 3 6 12 (zq 4 Z4) (4 * L_c64 3 6 4) (zl64 3 6 12) (4 * 23275 + 16) res e6s)
    (hc7 : zS q 3 ZX (L_c64 3 7 4) res c7s)
    (hok : zeu64 q lo cnt w4 w5 ZY res e2s e3s e4s e5s e6s c7s = true) :
    ∀ idx, lo ≤ idx → idx < lo + cnt → idx < res.length →
      let a := res.getD idx 0
      ∀ n, 4000000000 ≤ n → n ≤ Xcut64 q →
        psi q a n - (n : ℝ) / q.totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hsS_props := EM64 hq
  have Zu := (zbb64 hq).2.1
  have hw4b : 4 ≤ w4 ∧ w4 ≤ 6 := by omega
  unfold zeu64 at hok; dsimp only at hok
  by_cases hrb : Kh_hi zD_64 (K3_64 q) ZY = true
  · rw [hrb, Bool.not_true, if_neg Bool.false_ne_true] at hok
    obtain ⟨hhiW, h95, hhiB, _⟩ := Fy_hi Zu hrb
    refine zj64 hok fun QH hones104 hok => ?_
    refine zj64 hok fun Qa hones104M1 hok => ?_
    refine zj64 hok fun QL hmask104 hok => ?_
    refine zj64 hok fun QM hmask104M1 hok => ?_
    refine zj64 hok fun top104 htop104 hok => ?_
    refine zj64 hok fun top104M1 htop104M1 hok => ?_
    refine zj64 hok fun ZU honesB0 hok => ?_
    refine zj64 hok fun YR hmaskN52 hok => ?_
    refine zj64 hok fun Yd hmask2W hok => ?_
    refine zj64 hok fun Qs U7 hok => ?_
    refine zj64 hok fun Y4 hmaskWinW hok => ?_
    refine zj64 hok fun Qq JZ hok => ?_
    refine zj64 hok fun Qe J1 hok => ?_
    refine ze64 hok fun Vw hidx52 hok => ?_
    refine ze64 hok fun Qt hmsExp7 hok => ?_
    refine ze64 hok fun Uq zqk hok => ?_
    refine zj64 hok fun Up zqg hok => ?_
    refine zj64 hok fun diffHi hdiffHi hok => ?_
    refine zj64 hok fun tH0 UC hok => ?_
    refine zj64 hok fun tH1 UD hok => ?_
    refine zj64 hok fun tH2 Ep hok => ?_
    refine zj64 hok fun tH3 zb4 hok => ?_
    refine zj64 hok fun tH4 zqq hok => ?_
    refine zj64 hok fun tH5 zqs hok => ?_
    have hmask6_96' : Up = Nat.mul (zm (Nat.mul 96 6) 23275) (Nat.sub (Nat.shiftLeft 1 96) 1) := zqg
    have hms576' : Uq = Vn 15 (Nat.mul 96 6) 104 := zqk
    obtain ⟨tH0f, htH0W, JO, htH0le, _⟩ := Jr64 (N := zD_64) (R := 6) (W4 := 104) (d := 15) (M4 := 23275) (lenR := 23275) (r := 0) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask6_96' hones104 hms576' hdiffHi
    obtain ⟨tH1f, htH1W, JP, htH1le, _⟩ := Jr64 (N := zD_64) (R := 6) (W4 := 104) (d := 15) (M4 := 23275) (lenR := 23275) (r := 1) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask6_96' hones104 hms576' hdiffHi
    obtain ⟨tH2f, htH2W, Pz, htH2le, _⟩ := Jr64 (N := zD_64) (R := 6) (W4 := 104) (d := 15) (M4 := 23275) (lenR := 23275) (r := 2) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask6_96' hones104 hms576' hdiffHi
    obtain ⟨tH3f, htH3W, FM, htH3le, _⟩ := Jr64 (N := zD_64) (R := 6) (W4 := 104) (d := 15) (M4 := 23275) (lenR := 23274) (r := 3) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask6_96' hones104M1 hms576' hdiffHi
    obtain ⟨tH4f, htH4W, ziX, htH4le, _⟩ := Jr64 (N := zD_64) (R := 6) (W4 := 104) (d := 15) (M4 := 23275) (lenR := 23274) (r := 4) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask6_96' hones104M1 hms576' hdiffHi
    obtain ⟨tH5f, htH5W, ziY, htH5le, _⟩ := Jr64 (N := zD_64) (R := 6) (W4 := 104) (d := 15) (M4 := 23275) (lenR := 23274) (r := 5) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask6_96' hones104M1 hms576' hdiffHi
    replace htH0W := UC.trans htH0W; replace htH1W := UD.trans htH1W; replace htH2W := Ep.trans htH2W
    replace htH3W := zb4.trans htH3W; replace htH4W := zqq.trans htH4W; replace htH5W := zqs.trans htH5W
    by_cases hcapH : (!Zq top104 tH0 (Nat.mul QH ZI) || !Zq top104 tH1 (Nat.mul QH ZI) ||
        !Zq top104 tH2 (Nat.mul QH ZI) || !Zq top104M1 tH3 (Nat.mul Qa ZI) ||
        !Zq top104M1 tH4 (Nat.mul Qa ZI) || !Zq top104M1 tH5 (Nat.mul Qa ZI)) = true
    · rw [if_pos hcapH] at hok; exact absurd hok Bool.false_ne_true
    · rw [if_neg hcapH] at hok
      have ⟨hcap0, hcap1, hcap2, hcap3, hcap4, hcap5⟩ := zrm64 hcapH
      have Jk : 2 ^ 93 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
      have Jm : ZI < 2 ^ 103 := by decide +kernel
      have htop104' : top104 = Nat.shiftLeft (zm 104 23275) (Nat.sub 104 1) := htop104.trans (congrArg₂ Nat.shiftLeft hones104 rfl)
      have htop104M1' : top104M1 = Nat.shiftLeft (zm 104 23274) (Nat.sub 104 1) := htop104M1.trans (congrArg₂ Nat.shiftLeft hones104M1 rfl)
      have Px : ∀ m < 23275, tH0f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (JO m hm).trans Jk) (fun _ _ => Jm) htop104' htH0W (Jz64 (by decide) hones104) hcap0
      have Py : ∀ m < 23275, tH1f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (JP m hm).trans Jk) (fun _ _ => Jm) htop104' htH1W (Jz64 (by decide) hones104) hcap1
      have Er : ∀ m < 23275, tH2f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (Pz m hm).trans Jk) (fun _ _ => Jm) htop104' htH2W (Jz64 (by decide) hones104) hcap2
      have zb5 : ∀ m < 23274, tH3f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (FM m hm).trans Jk) (fun _ _ => Jm) htop104M1' htH3W (Jz64 (by decide) hones104M1) hcap3
      have zqr : ∀ m < 23274, tH4f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (ziX m hm).trans Jk) (fun _ _ => Jm) htop104M1' htH4W (Jz64 (by decide) hones104M1) hcap4
      have zqt : ∀ m < 23274, tH5f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (ziY m hm).trans Jk) (fun _ _ => Jm) htop104M1' htH5W (Jz64 (by decide) hones104M1) hcap5
      refine zcC64 hok fun q0 q1 q2 q3 hq03 hok => ?_
      have honesB0' : ZU = Nat.mul (zm 52 (2 * 23275 + 8)) Vb := honesB0
      have hmaskN52' : YR = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 23275))) 1 := hmaskN52
      have hmask2W' : Yd = Nat.mul (zm 52 (2 * 23275 + 8)) (Nat.sub (Nat.shiftLeft 1 26) 1) := hmask2W
      have hmask2_52' : Qs = Nat.mul (zm 104 23275) (Nat.sub (Nat.shiftLeft 1 52) 1) := U7.trans (congrArg (Nat.mul · _) hones104)
      have hmaskWinW' : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 (4 * 23275))) 1 := hmaskWinW
      have hqZ := zbA64 (W := 26) (W2 := 52) (W4 := 104) (M4 := 23275) (QE := 16) (s := 3) (Jb := J0_64) (B0 := Vb)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmask2_52' hmask104 hidx52
      rw [hqZ] at hq03; simp only [Prod.mk.injEq] at hq03; obtain ⟨hq0, hq1, hq2, hq3⟩ := hq03
      refine zj64 hok fun q2m hq2m hok => ?_
      refine zj64 hok fun q3m hq3m hok => ?_
      refine zj64 hok fun q0s hq0s hok => ?_
      refine zj64 hok fun tHQ0 htHQ0 hok => ?_
      refine zj64 hok fun tHQ1 htHQ1 hok => ?_
      refine zj64 hok fun tHQ2 htHQ2 hok => ?_
      refine zj64 hok fun tHQ3 htHQ3 hok => ?_
      refine zj64 hok fun tHQ4 htHQ4 hok => ?_
      refine zj64 hok fun tHQ5 htHQ5 hok => ?_
      have hq75 : ∀ u < 4 * 23275, ZR Vb 3 J0_64 u < 2 ^ 75 := fun u hu => EI64 (by decide +kernel) (by decide) (by decide) (by omega)
      have Vr : 2 ^ 75 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
      have QB : 2 ^ 80 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
      have QK : 2 ^ 80 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
      have hsum94 : ∀ x y, x < 2 ^ 93 → y < 2 ^ 75 → x + y < 2 ^ 103 := fun x y hx hy => by have : 2 ^ 93 + 2 ^ 75 < 2 ^ 103 := (by decide +kernel); omega
      have hq2mW : q2m = word (2 ^ 104) 23274 (fun m => ZR Vb 3 J0_64 (4 * m + 2)) := hq2m.trans (VV64 (by decide) _ (fun m hm => (hq75 _ (by omega)).trans Vr) hq2 hmask104M1)
      have hq3mW : q3m = word (2 ^ 104) 23274 (fun m => ZR Vb 3 J0_64 (4 * m + 3)) := hq3m.trans (VV64 (by decide) _ (fun m hm => (hq75 _ (by omega)).trans Vr) hq3 hmask104M1)
      have hq0sW : q0s = word (2 ^ 104) 23274 (fun m => ZR Vb 3 J0_64 (4 * (1 + m))) := hq0s.trans (Us64 (M4 := 23275) (QP := 23274) (by decide) (fun m => ZR Vb 3 J0_64 (4 * m)) (fun m hm => (hq75 _ (by omega)).trans Vr) hq0)
      intro idx hlo_i hhi_i zE
      have Qd := F4 lo cnt _ hok idx hlo_i hhi_i
      set a := res.getD idx 0
      have ⟨ha_lt, ha_cop⟩ := (YZ hvu).2.1 idx zE
      have hb1 : JK64 q a = word (2 ^ 8) (zo64 3 1) (count q B (zc 3) 1 a) := by
        have h := IS64 hq ha_lt ha_cop; rw [hs3] at h; exact h
      have hfit1 : ∀ i < zo64 3 1, count q B (zc 3) 1 a i < 2 ^ 8 := fun i hi => by
        have h := Pf64 hq ha_lt (by rw [hs3]; exact hi); rw [hs3] at h; exact h
      have hW3 : zV 3 = 26 := rfl
      rw [hb1, he2.2 idx zE, he3.2 idx zE, he4.2 idx zE, he5.2 idx zE, he6.2 idx zE, hc7.2 idx zE, hW3] at Qd
      rcases hev : UU_hi 3 26 52 104 23275 16 w4 w5 12 16 ZU YR Yd Qs QL Y4 Qq Qe Vw Qt _ _ _ _ _ _ _ with ⟨okE, ⟨pH0, pH1, pH2, pH3⟩⟩
      rw [hev] at Qd
      cases okE
      · exact absurd Qd Bool.false_ne_true
      · dsimp only at Qd
        obtain ⟨pfH, U8, Fa, Pv, Fb, hpf80, hpfHZ⟩ :=
          zbz_hi (q := q) (s := 3) (a := a) (W := 26) (W2 := 52) (W4 := 104) (M4 := 23275) (M2 := 123344) (P6 := 41115) (QE := 16) (d7 := 14) (B0 := Vb)
            (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl hc4 hc5 hw4b (fun _ => hw4) hw5 hb4 hb5 hb6 hb7 hL4 hL5
            (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmask2W' hmask2_52' hmask104 hmaskWinW' JZ J1 hidx52 hmsExp7 hfit1 hev
        simp only [bindN_eq, Bool.and_eq_true] at Qd
        obtain ⟨⟨⟨⟨⟨Pp, Pq⟩, El⟩, zbV⟩, zp1⟩, zp2⟩ := Qd
        have hpH2m := VV64 (by decide) _ (fun m hm => (hpf80 _ (by omega)).trans QK) Pv hmask104M1
        have hpH3m := VV64 (by decide) _ (fun m hm => (hpf80 _ (by omega)).trans QK) Fb hmask104M1
        have hpH0s := Us64 (M4 := 23275) (QP := 23274) (by decide) (fun m => pfH (4 * m)) (fun m hm => (hpf80 _ (by omega)).trans QK) U8
        have hH0 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (JO m hm) (hq75 _ (by omega))) htop104' U8 (htHQ0.trans (Qw64 htH0W hq0)) Pp
        have hH1 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (JP m hm) (hq75 _ (by omega))) htop104' Fa (htHQ1.trans (Qw64 htH1W hq1)) Pq
        have hH2 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (Pz m hm) (hq75 _ (by omega))) htop104' Pv (htHQ2.trans (Qw64 htH2W hq2)) El
        have hH3 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (FM m hm) (hq75 _ (by omega))) htop104M1' hpH2m (htHQ3.trans (Qw64 htH3W hq2mW)) zbV
        have hH4 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (ziX m hm) (hq75 _ (by omega))) htop104M1' hpH3m (htHQ4.trans (Qw64 htH4W hq3mW)) zp1
        have hH5 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (ziY m hm) (hq75 _ (by omega))) htop104M1' hpH0s (htHQ5.trans (Qw64 htH5W hq0sW)) zp2
        let tHAll : ℕ → ℕ := fun i => match i % 6 with | 0 => tH0f (i / 6) | 1 => tH1f (i / 6) | 2 => tH2f (i / 6) | 3 => tH3f (i / 6) | 4 => tH4f (i / 6) | _ => tH5f (i / 6)
        obtain ⟨sHiFn, hs70, hsHiZ, hsIneq⟩ := F3_hi (q := q) (s := 3) (st := 2) (N := zD_64) (a := a)
          (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16) (f4 := zq c4 Z0) (f5 := zq c5 Z3) (f6 := zq 4 Z4) (f7 := zq 4 ZX)
          (qH := fun i => ZR Vb 3 J0_64 ((2 * (i + 1)) / 3)) (pfH := fun i => pfH ((2 * (i + 1)) / 3)) (tH := tHAll)
          (fun i hi => by
            have g := Ud64_hi (s := 3) (j := J0_64 + 2 * (i + 1)) (u := (2 * (i + 1)) / 3) (by decide) (by decide) hc4 hc5 hw4b hw5 (by omega) (by dsimp only [zD_64] at hi ⊢; omega) (by intro _; omega) (by intro _; omega) (by simp)
            exact hpfHZ ((2 * (i + 1)) / 3) (by dsimp only [zD_64] at hi; omega) (J0_64 + 2 * (i + 1)) (by omega) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2)
          (fun i hi => by
            dsimp only [tHAll]; have hlt6 : i % 6 < 6 := Nat.mod_lt i (by decide); interval_cases hr : i % 6
            · rw [show 2 * (i + 1) / 3 = 4 * (i / 6) by omega]; exact hH0 (i / 6) (by dsimp only [zD_64] at hi; omega)
            · rw [show 2 * (i + 1) / 3 = 4 * (i / 6) + 1 by omega]; exact hH1 (i / 6) (by dsimp only [zD_64] at hi; omega)
            · rw [show 2 * (i + 1) / 3 = 4 * (i / 6) + 2 by omega]; exact hH2 (i / 6) (by dsimp only [zD_64] at hi; omega)
            · rw [show 2 * (i + 1) / 3 = 4 * (i / 6) + 2 by omega]; exact hH3 (i / 6) (by dsimp only [zD_64] at hi; omega)
            · rw [show 2 * (i + 1) / 3 = 4 * (i / 6) + 3 by omega]; exact hH4 (i / 6) (by dsimp only [zD_64] at hi; omega)
            · rw [show 2 * (i + 1) / 3 = 4 * (1 + i / 6) by omega]; exact hH5 (i / 6) (by dsimp only [zD_64] at hi; omega))
          (fun i hi => by
            dsimp only [tHAll]; have hlt6 : i % 6 < 6 := Nat.mod_lt i (by decide); interval_cases hr : i % 6
            · exact Px (i / 6) (by dsimp only [zD_64] at hi; omega)
            · exact Py (i / 6) (by dsimp only [zD_64] at hi; omega)
            · exact Er (i / 6) (by dsimp only [zD_64] at hi; omega)
            · exact zb5 (i / 6) (by dsimp only [zD_64] at hi; omega)
            · exact zqr (i / 6) (by dsimp only [zD_64] at hi; omega)
            · exact zqt (i / 6) (by dsimp only [zD_64] at hi; omega))
        have hsHiBd := EO_hi (by decide) (by decide) hw4b.1 hw5.1 hb4 hb5 hb6 hb7 hsHiZ
        have hckHi := EK_hi hq Zu KI64.property EV64.property hrb hs70
          (fun i hi => by
            have hiN := hi.trans_le Zu; have h1 := hsIneq i hiN
            have h2 : Zm + zQ64 q * tHAll i ≤ ZT 96 i ZY := by
              dsimp only [tHAll]; have hlt6 : i % 6 < 6 := Nat.mod_lt i (by decide); interval_cases hr : i % 6
              · have := htH0le (i / 6) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 6 * (i / 6) + 0 = i by omega] at this
              · have := htH1le (i / 6) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 6 * (i / 6) + 1 = i by omega] at this
              · have := htH2le (i / 6) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 6 * (i / 6) + 2 = i by omega] at this
              · have := htH3le (i / 6) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 6 * (i / 6) + 3 = i by omega] at this
              · have := htH4le (i / 6) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 6 * (i / 6) + 4 = i by omega] at this
              · have := htH5le (i / 6) (by dsimp only [zD_64] at hiN; omega) (by omega); rwa [show 6 * (i / 6) + 5 = i by omega] at this
            exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _).trans h2)
        rw [hreqHi] at hckHi
        exact grid_upper_sound_ev hq ha_lt ha_cop rfl hs70 hsHiBd hckHi
  · have hbf := Bool.eq_false_iff.mpr hrb; rw [hbf, Bool.not_false, if_pos rfl] at hok; exact absurd hok Bool.false_ne_true

-- ============================================================
-- 15. Upper-bound-only Checker 6: Ir64 / Fx64 (s=3, st=4)
-- ============================================================
noncomputable def Ir64 (q lo cnt w4 w5 ZY : ℕ)
    (res : List ℕ) (e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)) (c7s : List ℕ) : Bool :=
  let stop := Kt_64 q
  let sS := zQ64 q
  if !Kh_hi zP_64 stop ZY then false
  else
    let M4 := 23275; let QP := 23274
    zb (zm 104 M4) fun QH =>
    zb (zm 104 QP) fun Qa =>
    zb (mSh 104 M4) fun QL =>
    zb (mSh 104 QP) fun QM =>
    zb (Nat.shiftLeft QH 103) fun top104 =>
    zb (Nat.shiftLeft Qa 103) fun top104M1 =>
    zb (Nat.mul (zm 52 46558) Vb) fun ZU =>
    zb (mSh 52 46550) fun YR =>
    zb (Nat.mul (zm 52 46558) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun Yd =>
    zb (Nat.mul QH (Nat.sub (Nat.shiftLeft 1 52) 1)) fun Qs =>
    zb (mSh 26 93100) fun Y4 =>
    zb (Nat.mul (zm 16 123344) (Nat.sub (Nat.shiftLeft 1 8) 1)) fun Qq =>
    zb (Nat.mul (zm 48 41115) (Nat.sub (Nat.shiftLeft 1 16) 1)) fun Qe =>
    zd (JG 16 52) fun Vw =>
    zd (Q8 14 26 104) fun Qt =>
    zd (Vn 15 288 104) fun FU =>
    zb (Nat.mul (zm 288 M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) fun FR =>
    zb (Nat.sub (VB 96 stop ZY) (Nat.mul (zm 96 stop) Zm)) fun diffHi =>
    zb (V8 3 104 stop 0 sS FR QH FU diffHi) fun tH0 =>
    zb (V8 3 104 stop 1 sS FR Qa FU diffHi) fun tH1 =>
    zb (V8 3 104 stop 2 sS FR Qa FU diffHi) fun tH2 =>
    if !Zq top104 tH0 (Nat.mul QH ZI) || !Zq top104M1 tH1 (Nat.mul Qa ZI) ||
       !Zq top104M1 tH2 (Nat.mul Qa ZI) then false
    else
      Io (UV 52 104 M4 16 3 J0_64 (Qf 3 false) (Qg 3 false) (Qh 3 4 false) (Qi 3 5 false) (Qj 3 6 false) (Qk 3 7 false)
          ZU YR Qs QL Vw false 0 0 0 0 0 0 0 0 0 0 0 0 0) fun q0 q1 q2 _q3 =>
      zb (Nat.land q2 QM) fun q2m =>
      zb (Nat.add tH0 q1) fun tHQ0 =>
      zb (Nat.add tH1 q2m) fun tHQ1 =>
      zb (Nat.add tH2 (Nat.shiftRight q0 104)) fun tHQ2 =>
      Iq lo cnt fun idx =>
        match UU_hi 3 26 52 104 M4 16 w4 w5 12 16
            ZU YR Yd Qs QL Y4 Qq Qe Vw Qt
            (JK64 q (res.getD idx 0))
            (e2s.getD idx (0, 0, 0)) (e3s.getD idx (0, 0, 0)) (e4s.getD idx (0, 0, 0))
            (e5s.getD idx (0, 0, 0)) (e6s.getD idx (0, 0, 0)) (c7s.getD idx 0) with
        | (false, _) => false
        | (true, (pH0, pH1, pH2, _)) =>
          Zq top104 pH1 tHQ0 &&
          Zq top104M1 (Nat.land pH2 QM) tHQ1 &&
          Zq top104M1 (Nat.shiftRight pH0 104) tHQ2


end GridCheck64

end
