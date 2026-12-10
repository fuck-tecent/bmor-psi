import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Head
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.ThetaCommon

noncomputable section

namespace M69c.ThetaTileUp

open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.ProfileCtxMod
open M847f.StreamProfile M847f.PQProfile M847f.TileBound M847f.MobProfile
open M847f.RoughMobius M847f.Exec3
open M69c.PsiSubTheta M69c.ThetaCommon Finset

def checkTileUpTheta (pctx : ProfileCtx) (gctx : GridCtx) (hasK7 hasK8 : Bool)
    (limit : ℕ) (gs : GridStateUp) : Bool × GridStateUp :=
  let j0 := jMin + 2 * gs.r + 2
  let maxK := min 1024 (limit - gs.r)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  let dLo := x0.1 / B
  let (okMob, mob1) := advanceMob roughMu M847f.RoundedLog.logNatBounds56
    gctx.logBLo56 gctx.logBHi56 dLo gs.mob
  if !okMob then (false, gs)
  else
  let dNext := nextNonZeroMuLoop roughMu 1000 (dLo + 1)
  if !tileChkW j0 dNext 1 then (false, gs)
  else
  let K := M847f.Stage3.findTileWidth (tileChkW j0 dNext) maxK
  let xEnd := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))
  let ab := tileAffineBoundsUpTheta j0 K x0.1 x0.2 xEnd.2
    mob1.H_hi mob1.M_int mob1.L_lo mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56
  let p2 := pos2Up gs.r; let p3 := pos3Up gs.r; let p4 := pos4Up gs.r; let p5 := pos5Up gs.r
  let p6 := pos6Up gs.r; let p7 := pos7Up gs.r; let p8 := pos8Up gs.r
  let (st2', raw2) := gs.st2.slice p2 2048
  let (st3', raw3) := gs.st3.slice p3 2048
  let (st4', raw4) := gs.st4.slice p4 2048
  let (st5', raw5) := gs.st5.slice p5 2048
  let (st6', raw6) := gs.st6.slice p6 512
  let (st7', raw7) := if hasK7 then gs.st7.slice p7 512 else (gs.st7, 0)
  let (st8', raw8) := if hasK8 then gs.st8.slice p8 512 else (gs.st8, 0)
  let isEven := j0 % 4 == 0
  let deltaOdd := tileDeltaOddUp gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7
  let deltaEven := tileDeltaEvenUp gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8
  let baseOdd := 840 * ((off + 1) * gctx.P1 + gctx.Q1) +
    280 * ((3 * off + 3) * gs.P3 + gs.Q3) +
    168 * ((5 * off + 5) * gs.P5 + gs.Q5) +
    120 * ((7 * off + 28) * gs.P7 + gs.Q7)
  let baseEven := (840 * off - 3) * gs.P2 + 420 * gs.Q2 +
    (840 * off - 3) * gs.P4 + 210 * gs.Q4 +
    (840 * off - 3) * gs.P6 + 140 * gs.Q6 +
    (840 * off - 3) * gs.P8 + 105 * gs.Q8
  if !tileCheckSwarUp gctx K ab.1 ab.2 baseOdd baseEven deltaOdd deltaEven then (false, gs)
  else
  (true, tileAdvanceStateUp pctx hasK7 hasK8 isEven K gs p2 p3 p4 p5 p6 p7 p8
    raw2 raw3 raw4 raw5 raw6 raw7 raw8 st2' st3' st4' st5' st6' st7' st8' mob1)

def walkTilesLoopUpTheta (pctx : ProfileCtx) (gctx : GridCtx) (hasK7 hasK8 : Bool)
    (limit : ℕ) : ℕ → GridStateUp → Bool × GridStateUp
  | 0, gs => (decide (limit ≤ gs.r), gs)
  | fuel + 1, gs =>
      if limit ≤ gs.r then (true, gs)
      else
        let (ok, gs1) := checkTileUpTheta pctx gctx hasK7 hasK8 limit gs
        if ok then walkTilesLoopUpTheta pctx gctx hasK7 hasK8 limit fuel gs1 else (false, gs)

def thetaGridIneqUp (r : ℕ) : Prop :=
  Chebyshev.theta (M847f.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) ≤
    (M847f.MonotonicityBridge.node (jMin + 2 * r) : ℝ) +
      thetaBudget (M847f.MonotonicityBridge.node (jMin + 2 * r) : ℝ)

private theorem short_840M_upper
    {j : ℕ} (hj_lo : jMin + 2 ≤ j) (_hj_hi : j ≤ jMax)
    (hnode_pos : 0 < M847f.MonotonicityBridge.node j)
    (P1 Q1 P2 Q2 P3 Q3 P4 Q4 P5 Q5 P6 Q6 P7 Q7 P8 Q8 : ℕ)
    (hP1 : P1 = ∑ i ∈ range lenB, fk 1 i) (hQ1 : Q1 = ∑ i ∈ range lenB, i * fk 1 i)
    (hP2 : P2 = ∑ i ∈ range (j - 2 * off - 1), fk 2 i) (hQ2 : Q2 = ∑ i ∈ range (j - 2 * off - 1), i * fk 2 i)
    (hP3 : P3 = ∑ i ∈ range (j - 3 * off + 1), fk 3 i) (hQ3 : Q3 = ∑ i ∈ range (j - 3 * off + 1), i * fk 3 i)
    (hP4 : P4 = ∑ i ∈ range (j - 4 * off - 3), fk 4 i) (hQ4 : Q4 = ∑ i ∈ range (j - 4 * off - 3), i * fk 4 i)
    (hP5 : P5 = ∑ i ∈ range (j - 5 * off + 1), fk 5 i) (hQ5 : Q5 = ∑ i ∈ range (j - 5 * off + 1), i * fk 5 i)
    (hP6 : P6 = ∑ i ∈ range ((j - 6 * off - 24) / 4 + 1), gk 6 i)
    (hQ6 : Q6 = ∑ i ∈ range ((j - 6 * off - 24) / 4 + 1), (4 * i) * gk 6 i)
    (hP7 : P7 = ∑ i ∈ range (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0), gk 7 i)
    (hQ7 : Q7 = ∑ i ∈ range (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0), (4 * i) * gk 7 i)
    (hP8 : P8 = ∑ i ∈ range (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0), gk 8 i)
    (hQ8 : Q8 = ∑ i ∈ range (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0), (4 * i) * gk 8 i) :
    let x := M847f.MonotonicityBridge.node j
    let oddS := 840 * ((off + 1) * P1 + Q1) + 280 * ((3 * off + 3) * P3 + Q3) +
      168 * ((5 * off + 5) * P5 + Q5) + 120 * ((7 * off + 28) * P7 + Q7)
    let evenS := (840 * off - 3) * P2 + 420 * Q2 + (840 * off - 3) * P4 + 210 * Q4 +
      (840 * off - 3) * P6 + 140 * Q6 + (840 * off - 3) * P8 + 105 * Q8
    (840 * M : ℝ) * (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) ≤
      (oddS : ℝ) - (evenS : ℝ) := by
  intro x oddS evenS
  have hlog := M847f.MonotonicityBridge.node_log_bounds (j := j) (by dsimp [jMin] at *; omega)
  have hwF (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    M847f.BinTransfer.weighted_power_bounds (B := B) (M := M) (off := off) (s := 1) (k := k) (x := x) (j := j)
      (eps := (1 / 280 : ℝ)) (by decide) (by decide) (by decide) hnode_pos
      (by have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith) binGood_fine hlog.1 hlog.2
  have hwC (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    M847f.BinTransfer.weighted_power_bounds (B := B) (M := M) (off := off) (s := 4) (k := k) (x := x) (j := j)
      (eps := (1 / 280 : ℝ)) (by decide) (by decide) (by decide) hnode_pos
      (by have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith) binGood_coarse hlog.1 hlog.2
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hsum8 : (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
      ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) =
      (1 / (1 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 1) n) -
      (1 / (2 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 2) n) +
      (1 / (3 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 3) n) -
      (1 / (4 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 4) n) +
      (1 / (5 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 5) n) -
      (1 / (6 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 6) n) +
      (1 / (7 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 7) n) -
      (1 / (8 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 8) n) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  rw [hsum8]
  have ht1 : (840 * M : ℝ) * ((1 / (1 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 1) n) ≤
      ((840 * ((off + 1) * P1 + Q1) : ℕ) : ℝ) := by
    have hle := (hwF 1 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_fine j (1 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hpad : ∑ i ∈ range (j - 1 * off + 1), M847f.BinTransfer.highWeight M off 1 1 i * (fk 1 i : ℝ) =
        ∑ i ∈ range lenB, M847f.BinTransfer.highWeight M off 1 1 i * (fk 1 i : ℝ) := by
      have hsub : j - 1 * off + 1 = lenB + (j - 1 * off + 1 - lenB) := by dsimp [jMin, off, r0, R, lenB, nRows] at *; omega
      rw [hsub, Finset.sum_range_add]
      have hz : ∑ i ∈ range (j - 1 * off + 1 - lenB),
          M847f.BinTransfer.highWeight M off 1 1 (lenB + i) * (fk 1 (lenB + i) : ℝ) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [fk_one_zero_ge (by omega)]; simp)
      rw [hz, add_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 1)) hMpos.le
    rw [hsf, hpad] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 1) (s := 1) (c := 840) (N := lenB) (by decide) (by decide) (fk 1)
    simp only [Nat.cast_one] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP1, hQ1]; exact hmul
  have ht2 : (((840 * off - 3) * P2 + 420 * Q2 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (2 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 2) n) := by
    have hle := (hwF 2 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 2 * off + 1 * i + 2 * 1 ≤ j) = range (j - 2 * off - 1) := by
      have h1 : (range (j + 1)).filter (fun i => 2 * off + 1 * i + 2 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (2 * off + 2) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_fine j (2 * off + 2) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 2)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 2) (s := 1) (c := 420) (N := j - 2 * off - 1) (by decide) (by decide) (fk 2)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP2, hQ2]; exact hmul
  have ht3 : (840 * M : ℝ) * ((1 / (3 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 3) n) ≤
      ((280 * ((3 * off + 3) * P3 + Q3) : ℕ) : ℝ) := by
    have hle := (hwF 3 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_fine j (3 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 3)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 3) (s := 1) (c := 280) (N := j - 3 * off + 1) (by decide) (by decide) (fk 3)
    simp only [Nat.cast_ofNat] at heq; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP3, hQ3]; exact hmul
  have ht4 : (((840 * off - 3) * P4 + 210 * Q4 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (4 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 4) n) := by
    have hle := (hwF 4 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 4 * off + 1 * i + 4 * 1 ≤ j) = range (j - 4 * off - 3) := by
      have h1 : (range (j + 1)).filter (fun i => 4 * off + 1 * i + 4 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (4 * off + 4) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_fine j (4 * off + 4) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 4)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 4) (s := 1) (c := 210) (N := j - 4 * off - 3) (by decide) (by decide) (fk 4)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP4, hQ4]; exact hmul
  have ht5 : (840 * M : ℝ) * ((1 / (5 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 5) n) ≤
      ((168 * ((5 * off + 5) * P5 + Q5) : ℕ) : ℝ) := by
    have hle := (hwF 5 (by omega) (by omega)).2
    have hsf := M847f.Stage3.filter_fine j (5 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 5)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 5) (s := 1) (c := 168) (N := j - 5 * off + 1) (by decide) (by decide) (fk 5)
    simp only [Nat.cast_ofNat] at heq; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP5, hQ5]; exact hmul
  have ht6 : (((840 * off - 3) * P6 + 140 * Q6 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (6 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 6) n) := by
    have hle := (hwC 6 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 6 * off + 4 * i + 6 * 4 ≤ j) = range ((j - 6 * off - 24) / 4 + 1) := by
      have h1 : (range (j + 1)).filter (fun i => 6 * off + 4 * i + 6 * 4 ≤ j) =
          (range (j + 1)).filter (fun i => (6 * off + 24) + 4 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_coarse_lo j (6 * off + 24) (by decide),
        ite_eq_left (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 6)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 6) (s := 4) (c := 140) (N := (j - 6 * off - 24) / 4 + 1) (by decide) (by decide) (gk 6)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul
    rw [hP6, hQ6]; exact hmul
  have ht7 : (840 * M : ℝ) * ((1 / (7 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 7) n) ≤
      ((120 * ((7 * off + 28) * P7 + Q7) : ℕ) : ℝ) := by
    have hle := (hwC 7 (by omega) (by omega)).2
    have hsf : (range (j + 1)).filter (fun i => 7 * off + 4 * i ≤ j) =
        range (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0) := by
      rw [M847f.Stage3.filter_coarse_lo j (7 * off) (by decide)]
      by_cases hge : 7 * off ≤ j
      · simp only [hge, ↓reduceIte]
      · simp only [hge, ↓reduceIte, Finset.range_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 7)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.highWeight at hmul
    have heq := M847f.Stage3.highWeight_840M_eq (k := 7) (s := 4) (c := 120)
      (N := if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0) (by decide) (by decide) (gk 7)
    simp only [Nat.cast_ofNat] at heq; rw [heq, show 7 * 4 = 28 by decide] at hmul
    rw [hP7, hQ7]; exact hmul
  have ht8 : (((840 * off - 3) * P8 + 105 * Q8 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (8 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ 8) n) := by
    have hle := (hwC 8 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 8 * off + 4 * i + 8 * 4 ≤ j) =
        range (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0) := by
      have h1 : (range (j + 1)).filter (fun i => 8 * off + 4 * i + 8 * 4 ≤ j) =
          (range (j + 1)).filter (fun i => (8 * off + 32) + 4 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, M847f.Stage3.filter_coarse_lo j (8 * off + 32) (by decide)]
      by_cases hge : 8 * off + 32 ≤ j
      · simp only [hge, ↓reduceIte]; apply congrArg Finset.range; omega
      · simp only [hge, ↓reduceIte, Finset.range_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 8)) hMpos.le
    rw [hsf] at hmul; unfold M847f.BinTransfer.lowWeight at hmul
    have heq := M847f.Stage3.lowWeight_840M_eq (k := 8) (s := 4) (c := 105)
      (N := if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0) (by decide) (by decide) (gk 8)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul
    rw [hP8, hQ8]; exact hmul
  have hodd_cast : (oddS : ℝ) =
      ((840 * ((off + 1) * P1 + Q1) : ℕ) : ℝ) + ((280 * ((3 * off + 3) * P3 + Q3) : ℕ) : ℝ) +
      ((168 * ((5 * off + 5) * P5 + Q5) : ℕ) : ℝ) + ((120 * ((7 * off + 28) * P7 + Q7) : ℕ) : ℝ) := by
    dsimp only [oddS]; push_cast; ring
  have heven_cast : (evenS : ℝ) =
      (((840 * off - 3) * P2 + 420 * Q2 : ℕ) : ℝ) + (((840 * off - 3) * P4 + 210 * Q4 : ℕ) : ℝ) +
      (((840 * off - 3) * P6 + 140 * Q6 : ℕ) : ℝ) + (((840 * off - 3) * P8 + 105 * Q8 : ℕ) : ℝ) := by
    dsimp only [evenS]; push_cast; ring
  rw [hodd_cast, heven_cast]
  linarith [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

set_option maxHeartbeats 800000 in
private theorem psi_grid_ineq_up_theta_from_swar
    {j0 K u X0_lo X0_hi Xend_hi : ℕ} {mob : MobState} {A_tile B_tile : ℤ} {oddS evenS : ℕ}
    (hj0_lo : jMin + 2 ≤ j0) (_hju_hi : j0 + 2 * u ≤ jMax)
    (hK1 : 1 ≤ K) (hKmax : K ≤ 1024) (hu : u < K)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)))
    (hX_hi : Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hmob : mob.Valid roughMu)
    (hD_le : mob.D ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B)
    (hD_zero : ∀ d, mob.D < d → d ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B → roughMu d = 0)
    (hnode_le_max : M847f.MonotonicityBridge.node (j0 + 2 * u) < (Dmax + 1) * B)
    (hcur_ge_1012 : 10 ^ 12 ≤ M847f.MonotonicityBridge.node (j0 + 2 * u))
    (hcur_end : M847f.MonotonicityBridge.node (j0 + 2 * u) ≤ Xend_hi)
    (hprev_ge_B : B ≤ M847f.MonotonicityBridge.node (j0 + 2 * u - 2))
    (hprev_end : M847f.MonotonicityBridge.node (j0 + 2 * u - 2) ≤ Xend_hi)
    (hAB : (A_tile, B_tile) = tileAffineBoundsUpTheta j0 K X0_lo X0_hi Xend_hi
      mob.H_hi mob.M_int mob.L_lo mob.A_int mob.AL_lo (M847f.Wheel17.wheelCount wheel (B : ℝ))
      (34 * M847f.RoundedLog.log2Lo56))
    (hshort : (840 * M : ℝ) * (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (M847f.MonotonicityBridge.node (j0 + 2 * u) + 1),
          Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) ≤ (oddS : ℝ) - (evenS : ℝ))
    (hswar : (oddS : ℝ) - (evenS : ℝ) ≤ (A_tile : ℝ) + (B_tile : ℝ) * (u : ℝ)) :
    Chebyshev.theta (M847f.MonotonicityBridge.node (j0 + 2 * u) : ℝ) ≤
      (M847f.MonotonicityBridge.node (j0 + 2 * u - 2) : ℝ) +
        thetaBudget (M847f.MonotonicityBridge.node (j0 + 2 * u - 2) : ℝ) := by
  let x := M847f.MonotonicityBridge.node (j0 + 2 * u)
  let xPrev := M847f.MonotonicityBridge.node (j0 + 2 * u - 2)
  have hprev_le_x : xPrev ≤ x := M847f.MonotonicityBridge.node_mono (by omega)
  have hnode_ge_B : B ≤ x := le_trans hprev_ge_B hprev_le_x
  have hx_pos : 0 < x := lt_of_lt_of_le (by decide) hnode_ge_B
  have hprev_gt1 : 1 < xPrev := lt_of_lt_of_le (by decide) hprev_ge_B
  have hx_div : x / B ≤ Dmax := by
    have hlt : x / B < Dmax + 1 := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr hnode_le_max
    omega
  have hx_lt_53 : x < 53 ^ 9 := lt_trans hnode_le_max (by decide)
  have hx_lt_B2 : x < (B + 1) * (B + 1) := lt_trans hnode_le_max (by decide)
  have hpsi_split := M847f.LogSplit.psi_nat_eq_rough_add_smooth x
  have hsmooth := M847f.LogSplit.smooth_vonMangoldt_le x (by omega)
  obtain ⟨V, hV, hsplit⟩ := M847f.LogSplit.rough_vonMangoldt_split wheel B (by decide)
  have hrough_eq : (∑ n ∈ range (x + 1), M847f.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n) =
      (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) +
      (∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
        M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n) := by
    have h1 : (∑ n ∈ range (x + 1), M847f.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ range (x + 1), ((M847f.LogSplit.D (M847f.LogSplit.shortFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) * V) n +
          M847f.LogSplit.D (M847f.LogSplit.rough wheel ArithmeticFunction.moebius *
            M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n) :=
      Finset.sum_congr rfl (fun n hn => hsplit n (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_lt_B2))
    rw [h1, Finset.sum_add_distrib]; congr 1
    have h2 : (∑ n ∈ range (x + 1), (M847f.LogSplit.D (M847f.LogSplit.shortFactors (M847f.LogSplit.rough wheel ArithmeticFunction.zeta) B) * V) n) =
        ∑ n ∈ range (x + 1), ∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n :=
      Finset.sum_congr rfl (fun n hn => M847f.LogSplit.short_expansion B (by decide) V hV n
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_lt_53))
    rw [h2, Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  have hlarge := M847f.LargeGrouped.large_bound roughMu
    (fun d hd => roughMu_eq hd)
    M847f.WheelLift.wheel47_error
    (fun c b u0 ρ E L0 hb hu0 hl h => M847f.LogAbel.weighted c hb hu0 hl h)
    hnode_ge_B hx_div
  have hmc := mobius_const_of_zero hD_le hD_zero
  have hprev_ge : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) - (2 : ℝ) / (M : ℝ)) - 1 ≤ (xPrev : ℝ) := by
    have h1 : Real.exp ((((j0 + 2 * u - 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) - 1 < (xPrev : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : 2 ≤ j0 + 2 * u := by dsimp [jMin] at hj0_lo; omega
    have heq : (((j0 + 2 * u - 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
        ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) - (2 : ℝ) / (M : ℝ) := by
      rw [Nat.cast_sub hge2]; push_cast; ring
    rw [heq] at h1; exact h1.le
  have hprev_le : (xPrev : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) := by
    have h1 : (xPrev : ℝ) ≤ (x : ℝ) := by exact_mod_cast hprev_le_x
    have h2 : (x : ℝ) ≤ Real.exp ((((j0 + 2 * u : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    rw [add_div] at h2; exact h1.trans h2
  have hcur_le : (x : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) := by
    have h1 : (x : ℝ) ≤ Real.exp ((((j0 + 2 * u : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    rwa [add_div] at h1
  have hlogB_div : ((34 * M847f.RoundedLog.log2Lo56 : ℕ) : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := by
    rw [div_le_iff₀ (by norm_num [Q56])]; linarith [logB_bounds56.1]
  obtain ⟨-, hHlo, hHhi, hM_v, hLlo, _, hA_v, hAL_v⟩ := hmob
  have hH_nn : 0 ≤ H_real roughMu mob.D := le_trans (by positivity) hHlo
  have haff := tileAffineBoundsUpTheta_spec
    (j0 := j0) (K := K) (X0_lo := X0_lo) (X0_hi := X0_hi) (Xend_hi := Xend_hi)
    (H_hi := mob.H_hi) (M_int := mob.M_int) (L_lo := mob.L_lo) (A_int := mob.A_int) (AL_lo := mob.AL_lo)
    (wcB := M847f.Wheel17.wheelCount wheel (B : ℝ)) (logBLo56 := 34 * M847f.RoundedLog.log2Lo56)
    (H_r := H_real roughMu mob.D) (M_r := M_real roughMu mob.D) (L_r := L_real roughMu mob.D)
    (A_r := A_real roughMu mob.D) (AL_r := AL_real roughMu mob.D)
    (by dsimp [M, jMin] at *; omega) hK1 hKmax hX_lo hX_hi hH_nn hHhi hM_v hLlo hA_v hAL_v hlogB_div
    u hu hcur_le hx_pos hcur_end hprev_le_x hprev_gt1 hprev_end hprev_ge hprev_le
  dsimp only at haff; rw [← hAB] at haff
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hth_gap : (988 / 1000 : ℝ) * Real.sqrt (x : ℝ) ≤ Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) :=
    psi_sub_theta_ge (by exact_mod_cast hcur_ge_1012)
  have hcomb : (840 * M : ℝ) * Chebyshev.theta (x : ℝ) ≤
      (840 * M : ℝ) * ((xPrev : ℝ) + thetaBudget (xPrev : ℝ)) := by
    rw [hmc.1, hmc.2.1, hmc.2.2.1, hmc.2.2.2.1, hmc.2.2.2.2] at hlarge
    have hlarge' : ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n ≤
        alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu mob.D
        + alpha47 * (B : ℝ) * M_real roughMu mob.D
        - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu mob.D
        + err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu mob.D - AL_real roughMu mob.D) := by
      have hwc : M847f.LargeGrouped.wheelCount wheel (B : ℝ) = M847f.Wheel17.wheelCount wheel (B : ℝ) := rfl
      rw [hwc] at hlarge
      have hsum_d : (∑ n ∈ range (x + 1), M847f.LargeGrouped.D (M847f.LargeGrouped.rough wheel (ArithmeticFunction.moebius : M847f.LargeGrouped.AF) *
          M847f.LargeGrouped.largeFactors (M847f.LargeGrouped.rough wheel (ArithmeticFunction.zeta : M847f.LargeGrouped.AF)) B) n) =
        ∑ n ∈ range (x + 1), M847f.LogSplit.D (M847f.LogSplit.rough wheel (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
          M847f.LogSplit.largeFactors (M847f.LogSplit.rough wheel (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B) n :=
        Finset.sum_congr rfl (fun n _ => lg_D_large_eq wheel B n)
      rwa [hsum_d] at hlarge
    have hpsi_le : Chebyshev.psi (x : ℝ) ≤
        (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          ∑ n ∈ range (x + 1), Real.log n * (M847f.LogSplit.atoms B ^ (k + 1)) n) +
        (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu mob.D
          + alpha47 * (B : ℝ) * M_real roughMu mob.D
          - (M847f.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu mob.D
          + err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu mob.D - AL_real roughMu mob.D)) +
        15 * Real.log (x : ℝ) := by
      linarith [hpsi_split, hsmooth, hrough_eq, hlarge']
    have hmul := mul_le_mul_of_nonneg_left hpsi_le hMpos.le
    have hmul_gap := mul_le_mul_of_nonneg_left hth_gap hMpos.le
    linarith [hmul, hmul_gap, hshort, hswar, haff]
  exact le_of_mul_le_mul_left hcomb hMpos

private def oddStepFnUp (hasK7 isEven : Bool) (p3 p5 p7 v : ℕ) : ℕ :=
  let f3d := fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)
  let f5d := fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)
  let fv7 := if hasK7 then fvCoarse isEven (gk 7) p7 v else 0
  let c7b := if hasK7 then (if isEven then 120 * (7 * off + 28 + 4 * p7) else 120 * (7 * off + 28 + (4 * p7 - 2))) else 0
  (280 * (3 * off + 3 + p3)) * f3d + 280 * fk 3 (p3 + 2 * v + 1) +
    (168 * (5 * off + 5 + p5)) * f5d + 168 * fk 5 (p5 + 2 * v + 1) +
    c7b * fv7 + v * (560 * f3d + 336 * f5d + 240 * fv7)

private def evenStepFnUp (hasK8 isEven : Bool) (p2 p4 p6 p8 v : ℕ) : ℕ :=
  let f2d := fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)
  let f4d := fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)
  let fv6 := fvCoarse isEven (gk 6) p6 v
  let fv8 := if hasK8 then fvCoarse isEven (gk 8) p8 v else 0
  let c6b := if isEven then (840 * off - 3) + 140 * (4 * p6) else (840 * off - 3) + 140 * (4 * p6 - 2)
  let c8b := if hasK8 then (if isEven then (840 * off - 3) + 105 * (4 * p8) else (840 * off - 3) + 105 * (4 * p8 - 2)) else 0
  ((840 * off - 3) + 420 * p2) * f2d + 420 * fk 2 (p2 + 2 * v + 1) +
    ((840 * off - 3) + 210 * p4) * f4d + 210 * fk 4 (p4 + 2 * v + 1) +
    c6b * fv6 + c8b * fv8 + v * (840 * f2d + 420 * f4d + 280 * fv6 + 210 * fv8)

private theorem tileDeltaOddUp_spec {bd : BaseData} {gctx : GridCtx}
    (hgctx : gctx.Valid bd) {hasK7 isEven : Bool} {p3 p5 p7 raw3 raw5 raw7 : ℕ}
    (hp3_le : p3 < 2 ^ 29) (hp5_le : p5 < 2 ^ 29) (hp7_le : p7 < 2 ^ 26)
    (h3lt : ∀ i < 2048, fk 3 (p3 + i) < 2 ^ 24)
    (h3lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw3) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)))
    (h3hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw3) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1)))
    (h5lt : ∀ i < 2048, fk 5 (p5 + i) < 2 ^ 24)
    (h5lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw5) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)))
    (h5hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw5) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1)))
    (h7lt : hasK7 = true → ∀ i < 512, gk 7 (p7 + i) < 2 ^ 24)
    (h7w : hasK7 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 7) p7)) :
    tileDeltaOddUp gctx hasK7 isEven p3 p5 p7 raw3 raw5 raw7 =
      word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), oddStepFnUp hasK7 isEven p3 p5 p7 v) ∧
    ∀ u < 1024, (∑ v ∈ range (u + 1), oddStepFnUp hasK7 isEven p3 p5 p7 v) < 2 ^ 94 := by
  obtain ⟨hgb96, hgcap96, -, -, -, hm24, hsmF, hsmC,
    hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9, -, -, -, -, -⟩ := hgctx
  have hfv7_lt : ∀ v < 1024, (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 24 := fun v hv => by
    cases hasK7 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
    | true =>
      simp only [↓reduceIte]; dsimp only [fvCoarse]
      split_ifs <;> first | exact h7lt rfl (v / 2) (by omega) | decide
  have hf3d_lt : ∀ v < 1024, fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h3lt (2 * v) (by omega); have b := h3lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hf5d_lt : ∀ v < 1024, fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h5lt (2 * v) (by omega); have b := h5lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hoddLin_lt : ∀ v < 1024,
      560 * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) +
      336 * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) +
      240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 40 := fun v hv => by
    have a := hf3d_lt v hv; have b := hf5d_lt v hv; have c := hfv7_lt v hv; omega
  have hoddStep_lt : ∀ v < 1024, oddStepFnUp hasK7 isEven p3 p5 p7 v < 2 ^ 72 := fun v hv => by
    have a3 := hf3d_lt v hv; have b3 := h3lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b3
    have a5 := hf5d_lt v hv; have b5 := h5lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b5
    have a7 := hfv7_lt v hv; have hl := hoddLin_lt v hv
    have hoff_le : off < 2 ^ 26 := by decide
    have hc3 : 280 * (3 * off + 3 + p3) < 2 ^ 39 := by omega
    have hc5 : 168 * (5 * off + 5 + p5) < 2 ^ 39 := by omega
    have hc7 : (if hasK7 then (if isEven then 120 * (7 * off + 28 + 4 * p7) else 120 * (7 * off + 28 + (4 * p7 - 2))) else 0) < 2 ^ 39 := by
      split_ifs <;> omega
    have h1 : (280 * (3 * off + 3 + p3)) * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc3 a3) (by decide)
    have h2 : (168 * (5 * off + 5 + p5)) * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc5 a5) (by decide)
    have h3 : (if hasK7 then (if isEven then 120 * (7 * off + 28 + 4 * p7) else 120 * (7 * off + 28 + (4 * p7 - 2))) else 0) *
        (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc7 a7) (by decide)
    have h4 : v * (560 * (fk 3 (p3 + 2 * v) + fk 3 (p3 + 2 * v + 1)) +
        336 * (fk 5 (p5 + 2 * v) + fk 5 (p5 + 2 * v + 1)) + 240 * (if hasK7 then fvCoarse isEven (gk 7) p7 v else 0)) < 2 ^ 50 :=
      lt_of_lt_of_le (nat_mul_lt hv hl) (by decide)
    dsimp only [oddStepFnUp]; omega
  have hv7_eq : (if hasK7 = true then (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
      if isEven = true then w else w <<< 96) else 0) =
      word (2 ^ 96) 1024 (fun v => if hasK7 = true then fvCoarse isEven (gk 7) p7 v else 0) := by
    cases hasK7 with
    | false => simp [word]
    | true => simp only [↓reduceIte]; exact h7w rfl
  unfold tileDeltaOddUp; dsimp only
  rw [hsmF, hsmC, hm24, hgb96, hgcap96,
      hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9,
      h3lo, h3hi, h5lo, h5hi]
  dsimp only at hv7_eq; rw [hv7_eq]
  have hstep : ((280 * (3 * off + 3 + p3)) *
        (word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1))) +
      280 * word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1)) +
      (168 * (5 * off + 5 + p5)) *
        (word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1))) +
      168 * word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1)) +
      (if hasK7 then (if isEven then 120 * (7 * off + 28 + 4 * p7) else 120 * (7 * off + 28 + (4 * p7 - 2))) else 0) *
        word (2 ^ 96) 1024 (fun v => if hasK7 then fvCoarse isEven (gk 7) p7 v else 0) +
      M847f.Spread96.mulIndex10 (M847f.Spread96.bitMask10 0) (M847f.Spread96.bitMask10 1) (M847f.Spread96.bitMask10 2)
        (M847f.Spread96.bitMask10 3) (M847f.Spread96.bitMask10 4) (M847f.Spread96.bitMask10 5) (M847f.Spread96.bitMask10 6)
        (M847f.Spread96.bitMask10 7) (M847f.Spread96.bitMask10 8) (M847f.Spread96.bitMask10 9)
        (560 * (word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 3 (p3 + 2 * v + 1))) +
         336 * (word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 5 (p5 + 2 * v + 1))) +
         240 * word (2 ^ 96) 1024 (fun v => if hasK7 then fvCoarse isEven (gk 7) p7 v else 0))) =
      word (2 ^ 96) 1024 (oddStepFnUp hasK7 isEven p3 p5 p7) := by
    simp only [M847f.Stage1.word_add, M847f.Stage1.word_mul_left]
    rw [M847f.Spread96.mulIndex10_spec _ hoddLin_lt, M847f.Stage1.word_add]; rfl
  rw [hstep]
  exact prefixes96_of_lt94 (oddStepFnUp hasK7 isEven p3 p5 p7) hoddStep_lt

private theorem tileDeltaEvenUp_spec {bd : BaseData} {gctx : GridCtx}
    (hgctx : gctx.Valid bd) {hasK8 isEven : Bool} {p2 p4 p6 p8 raw2 raw4 raw6 raw8 : ℕ}
    (hp2_le : p2 < 2 ^ 29) (hp4_le : p4 < 2 ^ 29) (hp6_le : p6 < 2 ^ 26) (hp8_le : p8 < 2 ^ 25)
    (h2lt : ∀ i < 2048, fk 2 (p2 + i) < 2 ^ 24)
    (h2lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw2) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)))
    (h2hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw2) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1)))
    (h4lt : ∀ i < 2048, fk 4 (p4 + i) < 2 ^ 24)
    (h4lo : (M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw4) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)))
    (h4hi : ((M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw4) >>> 24) &&&
      word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1) = word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1)))
    (h6lt : ∀ i < 512, gk 6 (p6 + i) < 2 ^ 24)
    (h6w : (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw6;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6))
    (h8lt : hasK8 = true → ∀ i < 512, gk 8 (p8 + i) < 2 ^ 24)
    (h8w : hasK8 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
      if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 8) p8)) :
    tileDeltaEvenUp gctx hasK8 isEven p2 p4 p6 p8 raw2 raw4 raw6 raw8 =
      word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), evenStepFnUp hasK8 isEven p2 p4 p6 p8 v) ∧
    ∀ u < 1024, (∑ v ∈ range (u + 1), evenStepFnUp hasK8 isEven p2 p4 p6 p8 v) < 2 ^ 94 := by
  obtain ⟨hgb96, hgcap96, -, -, -, hm24, hsmF, hsmC,
    hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9, -, -, -, -, -⟩ := hgctx
  have hfv6_lt : ∀ v < 1024, fvCoarse isEven (gk 6) p6 v < 2 ^ 24 := fun v hv => by
    dsimp only [fvCoarse]; split_ifs; exact h6lt (v / 2) (by omega); decide; exact h6lt (v / 2) (by omega); decide
  have hfv8_lt : ∀ v < 1024, (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 24 := fun v hv => by
    cases hasK8 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
    | true =>
      simp only [↓reduceIte]; dsimp only [fvCoarse]
      split_ifs <;> first | exact h8lt rfl (v / 2) (by omega) | decide
  have hf2d_lt : ∀ v < 1024, fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h2lt (2 * v) (by omega); have b := h2lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hf4d_lt : ∀ v < 1024, fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1) < 2 ^ 29 := fun v hv => by
    have a := h4lt (2 * v) (by omega); have b := h4lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b; omega
  have hevenLin_lt : ∀ v < 1024,
      840 * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) +
      420 * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) +
      280 * fvCoarse isEven (gk 6) p6 v +
      210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 40 := fun v hv => by
    have a := hf2d_lt v hv; have b := hf4d_lt v hv; have c := hfv6_lt v hv; have d := hfv8_lt v hv; omega
  have hevenStep_lt : ∀ v < 1024, evenStepFnUp hasK8 isEven p2 p4 p6 p8 v < 2 ^ 72 := fun v hv => by
    have a2 := hf2d_lt v hv; have b2 := h2lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b2
    have a4 := hf4d_lt v hv; have b4 := h4lt (2 * v + 1) (by omega); rw [← Nat.add_assoc] at b4
    have a6 := hfv6_lt v hv; have a8 := hfv8_lt v hv; have hl := hevenLin_lt v hv
    have hoff_le : off < 2 ^ 26 := by decide
    have hc2 : (840 * off - 3) + 420 * p2 < 2 ^ 39 := by omega
    have hc4 : (840 * off - 3) + 210 * p4 < 2 ^ 39 := by omega
    have hc6 : (if isEven then (840 * off - 3) + 140 * (4 * p6) else (840 * off - 3) + 140 * (4 * p6 - 2)) < 2 ^ 39 := by
      split_ifs <;> omega
    have hc8 : (if hasK8 then (if isEven then (840 * off - 3) + 105 * (4 * p8) else (840 * off - 3) + 105 * (4 * p8 - 2)) else 0) < 2 ^ 39 := by
      split_ifs <;> omega
    have h1 : ((840 * off - 3) + 420 * p2) * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc2 a2) (by decide)
    have h2 : ((840 * off - 3) + 210 * p4) * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) < 2 ^ 68 :=
      lt_of_lt_of_le (nat_mul_lt hc4 a4) (by decide)
    have h3 : (if isEven then (840 * off - 3) + 140 * (4 * p6) else (840 * off - 3) + 140 * (4 * p6 - 2)) *
        fvCoarse isEven (gk 6) p6 v < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc6 a6) (by decide)
    have h4 : (if hasK8 then (if isEven then (840 * off - 3) + 105 * (4 * p8) else (840 * off - 3) + 105 * (4 * p8 - 2)) else 0) *
        (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) < 2 ^ 67 :=
      lt_of_lt_of_le (nat_mul_lt hc8 a8) (by decide)
    have h5 : v * (840 * (fk 2 (p2 + 2 * v) + fk 2 (p2 + 2 * v + 1)) +
        420 * (fk 4 (p4 + 2 * v) + fk 4 (p4 + 2 * v + 1)) +
        280 * fvCoarse isEven (gk 6) p6 v +
        210 * (if hasK8 then fvCoarse isEven (gk 8) p8 v else 0)) < 2 ^ 50 :=
      lt_of_lt_of_le (nat_mul_lt hv hl) (by decide)
    dsimp only [evenStepFnUp]; omega
  have hv8_eq : (if hasK8 = true then (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
      if isEven = true then w else w <<< 96) else 0) =
      word (2 ^ 96) 1024 (fun v => if hasK8 = true then fvCoarse isEven (gk 8) p8 v else 0) := by
    cases hasK8 with
    | false => simp [word]
    | true => simp only [↓reduceIte]; exact h8w rfl
  unfold tileDeltaEvenUp; dsimp only
  rw [hsmF, hsmC, hm24, hgb96, hgcap96,
      hgbm0, hgbm1, hgbm2, hgbm3, hgbm4, hgbm5, hgbm6, hgbm7, hgbm8, hgbm9,
      h2lo, h2hi, h4lo, h4hi]
  dsimp only at h6w hv8_eq; rw [h6w, hv8_eq]
  have hstep : (((840 * off - 3) + 420 * p2) *
        (word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1))) +
      420 * word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1)) +
      ((840 * off - 3) + 210 * p4) *
        (word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1))) +
      210 * word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1)) +
      (if isEven then (840 * off - 3) + 140 * (4 * p6) else (840 * off - 3) + 140 * (4 * p6 - 2)) *
        word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6) +
      (if hasK8 then (if isEven then (840 * off - 3) + 105 * (4 * p8) else (840 * off - 3) + 105 * (4 * p8 - 2)) else 0) *
        word (2 ^ 96) 1024 (fun v => if hasK8 then fvCoarse isEven (gk 8) p8 v else 0) +
      M847f.Spread96.mulIndex10 (M847f.Spread96.bitMask10 0) (M847f.Spread96.bitMask10 1) (M847f.Spread96.bitMask10 2)
        (M847f.Spread96.bitMask10 3) (M847f.Spread96.bitMask10 4) (M847f.Spread96.bitMask10 5) (M847f.Spread96.bitMask10 6)
        (M847f.Spread96.bitMask10 7) (M847f.Spread96.bitMask10 8) (M847f.Spread96.bitMask10 9)
        (840 * (word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 2 (p2 + 2 * v + 1))) +
         420 * (word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v)) + word (2 ^ 96) 1024 (fun v => fk 4 (p4 + 2 * v + 1))) +
         280 * word (2 ^ 96) 1024 (fvCoarse isEven (gk 6) p6) +
         210 * word (2 ^ 96) 1024 (fun v => if hasK8 then fvCoarse isEven (gk 8) p8 v else 0))) =
      word (2 ^ 96) 1024 (evenStepFnUp hasK8 isEven p2 p4 p6 p8) := by
    simp only [M847f.Stage1.word_add, M847f.Stage1.word_mul_left]
    rw [M847f.Spread96.mulIndex10_spec _ hevenLin_lt, M847f.Stage1.word_add]; rfl
  rw [hstep]
  exact prefixes96_of_lt94 (evenStepFnUp hasK8 isEven p2 p4 p6 p8) hevenStep_lt

private theorem tileCheckSwarUp_spec {bd : BaseData} {gctx : GridCtx} (hgctx : gctx.Valid bd)
    {K baseOdd baseEven deltaOdd deltaEven : ℕ} {A_tile B_tile : ℤ} {dOdd dEven : ℕ → ℕ}
    (hK1024 : K ≤ 1024)
    (hdOdd : deltaOdd = word (2 ^ 96) 1024 dOdd) (hOddLt : ∀ u < 1024, dOdd u < 2 ^ 94)
    (hdEven : deltaEven = word (2 ^ 96) 1024 dEven) (hEvenLt : ∀ u < 1024, dEven u < 2 ^ 94)
    (hok : tileCheckSwarUp gctx K A_tile B_tile baseOdd baseEven deltaOdd deltaEven = true) :
    ∀ u < K, ((baseOdd + dOdd u : ℕ) : ℝ) - ((baseEven + dEven u : ℕ) : ℝ) ≤
      (A_tile : ℝ) + (B_tile : ℝ) * (u : ℝ) := by
  obtain ⟨-, -, hgones96, hgguard96, hgidx96, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hgctx
  unfold tileCheckSwarUp at hok; dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨hCneg, hCpos⟩, hswar⟩ := hok
  rw [hdOdd, hdEven, hgones96, hgguard96, hgidx96] at hswar
  have h := M847f.Stage3.swar_tile_ineq
    (fun f0 g0 hf0 hg0 hc => M847f.PackedRank.all_le 95 1024 (2 ^ 96) rfl f0 g0 hf0 hg0 hc)
    (baseOdd := baseOdd) (baseEven := baseEven) (A_tile := A_tile) (B_tile := B_tile)
    (deltaOdd := dOdd) (deltaEven := dEven)
    hK1024 hOddLt hEvenLt hCneg hCpos hswar
  intro u hu
  have hu' := h u hu; push_cast at hu' ⊢; linarith

private theorem pos6Up_adv_eq (r K : ℕ) :
    pos6Up (r + K) = pos6Up r + (if ((jMin + 2 * r + 2) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  have hpar : (jMin + 2 * r + 2) % 4 = 0 ∨ (jMin + 2 * r + 2) % 4 = 2 := by dsimp [jMin]; omega
  rcases hpar with h0 | h2
  · have hb : ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h0]
    rw [ite_eq_left hb]; dsimp [pos6Up, jMin, off, r0, R] at h0 ⊢; omega
  · have hb : ¬ ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h2]
    rw [ite_eq_right hb]; dsimp [pos6Up, jMin, off, r0, R] at h2 ⊢; omega

private theorem pos7Up_eq_zero {r : ℕ} (hr : r ≤ rK7Up) : pos7Up r = 0 := by
  unfold pos7Up; rw [ite_eq_right (by dsimp [rK7Up, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos7Up_eq_pos {r : ℕ} (hr : rK7Up + 1 ≤ r) :
    pos7Up r = ((jMin + 2 * r) - 7 * off) / 4 + 1 := by
  unfold pos7Up; rw [ite_eq_left (by dsimp [rK7Up, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos7Up_adv_eq (r K : ℕ) (hge : rK7Up ≤ r) :
    pos7Up (r + K) = pos7Up r + (if ((jMin + 2 * r + 2) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  by_cases hr0 : r = rK7Up
  · subst hr0
    have hb : ((jMin + 2 * rK7Up + 2) % 4 == 0) = true := by decide
    rw [ite_eq_left hb, pos7Up_eq_zero le_rfl]
    by_cases hK : K = 0
    · subst hK; simp [pos7Up_eq_zero le_rfl]
    · rw [pos7Up_eq_pos (by omega)]; dsimp [rK7Up, jMin, off, r0, R]; omega
  · rw [pos7Up_eq_pos (by omega), pos7Up_eq_pos (by omega)]
    have hpar : (jMin + 2 * r + 2) % 4 = 0 ∨ (jMin + 2 * r + 2) % 4 = 2 := by dsimp [jMin]; omega
    rcases hpar with h0 | h2
    · have hb : ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h0]
      rw [ite_eq_left hb]; dsimp [rK7Up, jMin, off, r0, R] at hge h0 hr0 ⊢; omega
    · have hb : ¬ ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h2]
      rw [ite_eq_right hb]; dsimp [rK7Up, jMin, off, r0, R] at hge h2 hr0 ⊢; omega

private theorem pos8Up_eq_zero {r : ℕ} (hr : r ≤ rK8Up) : pos8Up r = 0 := by
  unfold pos8Up; rw [ite_eq_right (by dsimp [rK8Up, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos8Up_eq_pos {r : ℕ} (hr : rK8Up + 1 ≤ r) :
    pos8Up r = ((jMin + 2 * r) - 8 * off - 32) / 4 + 1 := by
  unfold pos8Up; rw [ite_eq_left (by dsimp [rK8Up, jMin, off, r0, R] at hr ⊢; omega)]

private theorem pos8Up_adv_eq (r K : ℕ) (hge : rK8Up ≤ r) :
    pos8Up (r + K) = pos8Up r + (if ((jMin + 2 * r + 2) % 4 == 0) = true then (K + 1) / 2 else K / 2) := by
  by_cases hr0 : r = rK8Up
  · subst hr0
    have hb : ((jMin + 2 * rK8Up + 2) % 4 == 0) = true := by decide
    rw [ite_eq_left hb, pos8Up_eq_zero le_rfl]
    by_cases hK : K = 0
    · subst hK; simp [pos8Up_eq_zero le_rfl]
    · rw [pos8Up_eq_pos (by omega)]; dsimp [rK8Up, jMin, off, r0, R]; omega
  · rw [pos8Up_eq_pos (by omega), pos8Up_eq_pos (by omega)]
    have hpar : (jMin + 2 * r + 2) % 4 = 0 ∨ (jMin + 2 * r + 2) % 4 = 2 := by dsimp [jMin]; omega
    rcases hpar with h0 | h2
    · have hb : ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h0]
      rw [ite_eq_left hb]; dsimp [rK8Up, jMin, off, r0, R] at hge h0 hr0 ⊢; omega
    · have hb : ¬ ((jMin + 2 * r + 2) % 4 == 0) = true := by simp [h2]
      rw [ite_eq_right hb]; dsimp [rK8Up, jMin, off, r0, R] at hge h2 hr0 ⊢; omega

private theorem tileAdvanceStateUp_valid {pctx : ProfileCtx} (hp : pctx.Valid)
    {hasK7 hasK8 : Bool} {limit K : ℕ} {gs : GridStateUp}
    {raw2 raw3 raw4 raw5 raw6 raw7 raw8 : ℕ}
    {st2' st3' st4' st5' st6' st7' st8' : Stream24} {mob1 : MobState}
    (hlim : limit ≤ nGrid - 1) (hgs : gs.Valid) (hK : K ≤ 1024) (hKr : gs.r + K ≤ limit)
    (hk7_cond : (hasK7 = false → limit ≤ rK7Up) ∧ (hasK7 = true → rK7Up ≤ gs.r))
    (hk8_cond : (hasK8 = false → limit ≤ rK8Up) ∧ (hasK8 = true → rK8Up ≤ gs.r))
    (h2v : st2'.Valid (fk 2)) (h2b : st2'.baseIdx ≤ pos2Up gs.r) (h2bb : st2'.blockBins = 65536)
    (h2tot : st2'.baseIdx + st2'.blocks.length * st2'.blockBins = st2End)
    (h2raw : raw2 = word (2 ^ 24) 2048 (fun i => fk 2 (pos2Up gs.r + i)))
    (h2lt : ∀ i < 2048, fk 2 (pos2Up gs.r + i) < 2 ^ 24)
    (h3v : st3'.Valid (fk 3)) (h3b : st3'.baseIdx ≤ pos3Up gs.r) (h3bb : st3'.blockBins = 65536)
    (h3tot : st3'.baseIdx + st3'.blocks.length * st3'.blockBins = st3End)
    (h3raw : raw3 = word (2 ^ 24) 2048 (fun i => fk 3 (pos3Up gs.r + i)))
    (h3lt : ∀ i < 2048, fk 3 (pos3Up gs.r + i) < 2 ^ 24)
    (h4v : st4'.Valid (fk 4)) (h4b : st4'.baseIdx ≤ pos4Up gs.r) (h4bb : st4'.blockBins = 65536)
    (h4tot : st4'.baseIdx + st4'.blocks.length * st4'.blockBins = st4End)
    (h4raw : raw4 = word (2 ^ 24) 2048 (fun i => fk 4 (pos4Up gs.r + i)))
    (h4lt : ∀ i < 2048, fk 4 (pos4Up gs.r + i) < 2 ^ 24)
    (h5v : st5'.Valid (fk 5)) (h5b : st5'.baseIdx ≤ pos5Up gs.r) (h5bb : st5'.blockBins = 65536)
    (h5tot : st5'.baseIdx + st5'.blocks.length * st5'.blockBins = st5End)
    (h5raw : raw5 = word (2 ^ 24) 2048 (fun i => fk 5 (pos5Up gs.r + i)))
    (h5lt : ∀ i < 2048, fk 5 (pos5Up gs.r + i) < 2 ^ 24)
    (h6v : st6'.Valid (gk 6)) (h6b : st6'.baseIdx ≤ pos6Up gs.r) (h6bb : st6'.blockBins = 16384)
    (h6tot : st6'.baseIdx + st6'.blocks.length * st6'.blockBins = st6End)
    (h6raw : raw6 = word (2 ^ 24) 512 (fun i => gk 6 (pos6Up gs.r + i)))
    (h6lt : ∀ i < 512, gk 6 (pos6Up gs.r + i) < 2 ^ 24)
    (h7v : st7'.Valid (gk 7)) (h7b : st7'.baseIdx ≤ pos7Up gs.r) (h7bb : st7'.blockBins = 16384)
    (h7tot : st7'.baseIdx + st7'.blocks.length * st7'.blockBins = st7End)
    (h7raw : hasK7 = true → raw7 = word (2 ^ 24) 512 (fun i => gk 7 (pos7Up gs.r + i)))
    (h7lt : hasK7 = true → ∀ i < 512, gk 7 (pos7Up gs.r + i) < 2 ^ 24)
    (h8v : st8'.Valid (gk 8)) (h8b : st8'.baseIdx ≤ pos8Up gs.r) (h8bb : st8'.blockBins = 16384)
    (h8tot : st8'.baseIdx + st8'.blocks.length * st8'.blockBins = st8End)
    (h8raw : hasK8 = true → raw8 = word (2 ^ 24) 512 (fun i => gk 8 (pos8Up gs.r + i)))
    (h8lt : hasK8 = true → ∀ i < 512, gk 8 (pos8Up gs.r + i) < 2 ^ 24)
    (hmob1 : mob1.Valid roughMu) :
    (tileAdvanceStateUp pctx hasK7 hasK8 ((jMin + 2 * gs.r + 2) % 4 == 0) K gs
      (pos2Up gs.r) (pos3Up gs.r) (pos4Up gs.r) (pos5Up gs.r)
      (pos6Up gs.r) (pos7Up gs.r) (pos8Up gs.r)
      raw2 raw3 raw4 raw5 raw6 raw7 raw8 st2' st3' st4' st5' st6' st7' st8' mob1).Valid := by
  obtain ⟨_, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8, -⟩ := hgs
  let isEven : Bool := (jMin + 2 * gs.r + 2) % 4 == 0
  let nC := if isEven then (K + 1) / 2 else K / 2
  have hnC_le : nC ≤ 512 := by dsimp [nC]; split_ifs <;> omega
  have hu2 := pqLeaf24_update_fine hp hK h2raw h2lt
  have hu3 := pqLeaf24_update_fine hp hK h3raw h3lt
  have hu4 := pqLeaf24_update_fine hp hK h4raw h4lt
  have hu5 := pqLeaf24_update_fine hp hK h5raw h5lt
  have hu6 := pqLeaf24_update_coarse hp hnC_le h6raw h6lt
  have hp2_adv : pos2Up gs.r + 2 * K = pos2Up (gs.r + K) := by dsimp [pos2Up, jMin, off, r0, R]; omega
  have hp3_adv : pos3Up gs.r + 2 * K = pos3Up (gs.r + K) := by dsimp [pos3Up, jMin, off, r0, R]; omega
  have hp4_adv : pos4Up gs.r + 2 * K = pos4Up (gs.r + K) := by dsimp [pos4Up, jMin, off, r0, R]; omega
  have hp5_adv : pos5Up gs.r + 2 * K = pos5Up (gs.r + K) := by dsimp [pos5Up, jMin, off, r0, R]; omega
  have hp6_adv : pos6Up gs.r + nC = pos6Up (gs.r + K) := (pos6Up_adv_eq gs.r K).symm
  have hP7Q7_adv :
      (let (dp7, dq7) := if hasK7 then pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw7 % ((1 : ℕ) <<< (24 * nC))) else (0, 0)
       gs.P7 + dp7 = ∑ i ∈ range (pos7Up (gs.r + K)), gk 7 i ∧
       gs.Q7 + 4 * (dq7 + pos7Up gs.r * dp7) = ∑ i ∈ range (pos7Up (gs.r + K)), (4 * i) * gk 7 i) ∧
      pos7Up gs.r ≤ pos7Up (gs.r + K) := by
    cases hasK7 with
    | false =>
      have hle := hk7_cond.1 rfl
      have hz0 : pos7Up gs.r = 0 := pos7Up_eq_zero (by omega)
      have hz1 : pos7Up (gs.r + K) = 0 := pos7Up_eq_zero (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero, hz0, hz1, Finset.range_zero, Finset.sum_empty] at hP7 hQ7 ⊢
      exact ⟨⟨hP7, hQ7⟩, le_rfl⟩
    | true =>
      have hge := hk7_cond.2 rfl
      have hp7_adv : pos7Up gs.r + nC = pos7Up (gs.r + K) := (pos7Up_adv_eq gs.r K hge).symm
      have hu7 := pqLeaf24_update_coarse hp hnC_le (h7raw rfl) (h7lt rfl)
      simp only [↓reduceIte]
      rw [← hP7, ← hQ7, hp7_adv] at hu7
      exact ⟨hu7, by omega⟩
  have hP8Q8_adv :
      (let (dp8, dq8) := if hasK8 then pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw8 % ((1 : ℕ) <<< (24 * nC))) else (0, 0)
       gs.P8 + dp8 = ∑ i ∈ range (pos8Up (gs.r + K)), gk 8 i ∧
       gs.Q8 + 4 * (dq8 + pos8Up gs.r * dp8) = ∑ i ∈ range (pos8Up (gs.r + K)), (4 * i) * gk 8 i) ∧
      pos8Up gs.r ≤ pos8Up (gs.r + K) := by
    cases hasK8 with
    | false =>
      have hle := hk8_cond.1 rfl
      have hz0 : pos8Up gs.r = 0 := pos8Up_eq_zero (by omega)
      have hz1 : pos8Up (gs.r + K) = 0 := pos8Up_eq_zero (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hP8, hQ8, hz0, hz1, Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.mul_zero, le_rfl, and_self]
    | true =>
      have hge := hk8_cond.2 rfl
      have hu8 := pqLeaf24_update_coarse hp hnC_le (h8raw rfl) (h8lt rfl)
      have hp8_adv : pos8Up gs.r + nC = pos8Up (gs.r + K) := (pos8Up_adv_eq gs.r K hge).symm
      simp only [↓reduceIte]
      exact ⟨⟨by rw [hP8, ← hp8_adv]; exact hu8.1, by rw [hQ8, ← hp8_adv]; exact hu8.2⟩, by omega⟩
  unfold GridStateUp.Valid tileAdvanceStateUp; dsimp only
  refine ⟨by omega,
    by rw [hP2, ← hp2_adv]; exact hu2.1, by rw [hQ2, ← hp2_adv]; exact hu2.2,
    by rw [hP3, ← hp3_adv]; exact hu3.1, by rw [hQ3, ← hp3_adv]; exact hu3.2,
    by rw [hP4, ← hp4_adv]; exact hu4.1, by rw [hQ4, ← hp4_adv]; exact hu4.2,
    by rw [hP5, ← hp5_adv]; exact hu5.1, by rw [hQ5, ← hp5_adv]; exact hu5.2,
    by rw [hP6, ← hp6_adv]; exact hu6.1, by rw [hQ6, ← hp6_adv]; exact hu6.2,
    hP7Q7_adv.1.1, hP7Q7_adv.1.2,
    hP8Q8_adv.1.1, hP8Q8_adv.1.2,
    h2v, le_trans h2b (by omega), h2bb, h2tot,
    h3v, le_trans h3b (by omega), h3bb, h3tot,
    h4v, le_trans h4b (by omega), h4bb, h4tot,
    h5v, le_trans h5b (by omega), h5bb, h5tot,
    h6v, le_trans h6b (by omega), h6bb, h6tot,
    h7v, le_trans h7b hP7Q7_adv.2, h7bb, h7tot,
    h8v, le_trans h8b hP8Q8_adv.2, h8bb, h8tot, hmob1⟩

private theorem oddStepFnUp_telescope {hasK7 : Bool} {r u P1 Q1 P3 Q3 P5 Q5 P7 Q7 : ℕ}
    (hk7_cond : (hasK7 = false → r + u < rK7Up) ∧ (hasK7 = true → rK7Up ≤ r))
    (hP3 : P3 = ∑ i ∈ range (pos3Up r), fk 3 i) (hQ3 : Q3 = ∑ i ∈ range (pos3Up r), i * fk 3 i)
    (hP5 : P5 = ∑ i ∈ range (pos5Up r), fk 5 i) (hQ5 : Q5 = ∑ i ∈ range (pos5Up r), i * fk 5 i)
    (hP7 : P7 = ∑ i ∈ range (pos7Up r), gk 7 i) (hQ7 : Q7 = ∑ i ∈ range (pos7Up r), (4 * i) * gk 7 i) :
    let j0 := jMin + 2 * r + 2
    let j := j0 + 2 * u
    (840 * ((off + 1) * P1 + Q1) + 280 * ((3 * off + 3) * P3 + Q3) +
      168 * ((5 * off + 5) * P5 + Q5) + 120 * ((7 * off + 28) * P7 + Q7)) +
      ∑ v ∈ range (u + 1), oddStepFnUp hasK7 (j0 % 4 == 0) (pos3Up r) (pos5Up r) (pos7Up r) v =
    840 * ((off + 1) * P1 + Q1) +
    280 * ((3 * off + 3) * (∑ i ∈ range (j - 3 * off + 1), fk 3 i) + ∑ i ∈ range (j - 3 * off + 1), i * fk 3 i) +
    168 * ((5 * off + 5) * (∑ i ∈ range (j - 5 * off + 1), fk 5 i) + ∑ i ∈ range (j - 5 * off + 1), i * fk 5 i) +
    120 * ((7 * off + 28) * (∑ i ∈ range (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0), gk 7 i) +
      ∑ i ∈ range (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0), (4 * i) * gk 7 i) := by
  intro j0 j
  have hp3 : j - 3 * off + 1 = pos3Up r + 2 * (u + 1) := by dsimp [j, j0, pos3Up, jMin, off, r0, R]; omega
  have hp5 : j - 5 * off + 1 = pos5Up r + 2 * (u + 1) := by dsimp [j, j0, pos5Up, jMin, off, r0, R]; omega
  have hp7 : (if 7 * off ≤ j then (j - 7 * off) / 4 + 1 else 0) = pos7Up (r + (u + 1)) := by
    unfold pos7Up; simp only [show jMin + 2 * (r + (u + 1)) = j by dsimp [j, j0]; ring]
  have hfine (f : ℕ → ℕ) (p : ℕ) := sum_range_two_mul_pair f p u
  have hc7 :
      120 * ((7 * off + 28) * P7 + Q7) +
      ∑ v ∈ range (u + 1),
        ((if hasK7 then (if (j0 % 4 == 0) = true then 120 * (7 * off + 28 + 4 * pos7Up r)
          else 120 * (7 * off + 28 + (4 * pos7Up r - 2))) else 0) *
            (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v else 0) +
         v * (240 * (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v else 0))) =
      120 * ((7 * off + 28) * (∑ i ∈ range (pos7Up (r + (u + 1))), gk 7 i) +
        ∑ i ∈ range (pos7Up (r + (u + 1))), (4 * i) * gk 7 i) := by
    cases hasK7 with
    | false =>
      have hlt := hk7_cond.1 rfl
      have hz0 : pos7Up r = 0 := pos7Up_eq_zero (by omega)
      have hz1 : pos7Up (r + (u + 1)) = 0 := pos7Up_eq_zero (by omega)
      simp [hP7, hQ7, hz0, hz1]
    | true =>
      have hge := hk7_cond.2 rfl
      simp only [↓reduceIte]
      have hcoarse7 :
          ∑ v ∈ range (u + 1),
            ((if (j0 % 4 == 0) = true then 120 * (7 * off + 28 + 4 * pos7Up r)
              else 120 * (7 * off + 28 + (4 * pos7Up r - 2))) * fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v +
             v * (240 * fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v)) =
          120 * ((7 * off + 28) * (∑ i ∈ range (pos7Up (r + (u + 1)) - pos7Up r), gk 7 (pos7Up r + i)) +
            ∑ i ∈ range (pos7Up (r + (u + 1)) - pos7Up r), (4 * (pos7Up r + i)) * gk 7 (pos7Up r + i)) := by
        have hpos_odd : (j0 % 4 == 0) = false → 1 ≤ pos7Up r := fun hodd => by
          have hnot0 : j0 % 4 ≠ 0 := by simpa using hodd
          have hne : r ≠ rK7Up := by intro heq; subst heq; exact hnot0 (by decide)
          rw [pos7Up_eq_pos (by omega)]; omega
        clear j hp3 hp5 hp7 hk7_cond hfine
        induction u with
        | zero =>
          have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
          rcases hpar with h0 | h2
          · have hb : (j0 % 4 == 0) = true := by simp [h0]
            have hd : pos7Up (r + 1) - pos7Up r = 1 := by
              have := pos7Up_adv_eq r 1 hge; rw [show jMin + 2 * r + 2 = j0 from rfl, hb] at this; dsimp at this; omega
            rw [hd]; simp [fvCoarse, hb]; ring
          · have hb : (j0 % 4 == 0) = false := by simp [h2]
            have hd : pos7Up (r + 1) - pos7Up r = 0 := by
              have := pos7Up_adv_eq r 1 hge; rw [show jMin + 2 * r + 2 = j0 from rfl, hb] at this; dsimp at this; omega
            rw [hd]; simp [fvCoarse, hb]
        | succ u ih =>
          rw [Finset.sum_range_succ, ih]
          have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
          rcases hpar with h0 | h2
          · have hb : (j0 % 4 == 0) = true := by simp [h0]
            have ha1 := pos7Up_adv_eq r (u + 1) hge; have ha2 := pos7Up_adv_eq r (u + 2) hge
            rw [show jMin + 2 * r + 2 = j0 from rfl, hb] at ha1 ha2; dsimp at ha1 ha2
            by_cases hev : (u + 1) % 2 = 0
            · have hd : pos7Up (r + (u + 2)) - pos7Up r = (pos7Up (r + (u + 1)) - pos7Up r) + 1 := by omega
              have hq : pos7Up (r + (u + 1)) - pos7Up r = (u + 1) / 2 := by omega
              rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
              simp only [fvCoarse, hb, ↓reduceIte, hev]
              have hdiv2 : 2 * ((u + 1) / 2) = u + 1 := by omega
              have hlin : (u + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2)) =
                  120 * (4 * ((u + 1) / 2)) * gk 7 (pos7Up r + (u + 1) / 2) := by
                calc (u + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2))
                    = (2 * ((u + 1) / 2)) * (240 * gk 7 (pos7Up r + (u + 1) / 2)) := by rw [hdiv2]
                  _ = 120 * (4 * ((u + 1) / 2)) * gk 7 (pos7Up r + (u + 1) / 2) := by ring
              linarith
            · have hd : pos7Up (r + (u + 2)) - pos7Up r = pos7Up (r + (u + 1)) - pos7Up r := by omega
              rw [hd]; simp [fvCoarse, hb, hev]
          · have hb : (j0 % 4 == 0) = false := by simp [h2]
            have hpos7 := hpos_odd hb
            have ha1 := pos7Up_adv_eq r (u + 1) hge; have ha2 := pos7Up_adv_eq r (u + 2) hge
            rw [show jMin + 2 * r + 2 = j0 from rfl, hb] at ha1 ha2; dsimp at ha1 ha2
            by_cases hodd : (u + 1) % 2 = 1
            · have hd : pos7Up (r + (u + 2)) - pos7Up r = (pos7Up (r + (u + 1)) - pos7Up r) + 1 := by omega
              have hq : pos7Up (r + (u + 1)) - pos7Up r = (u + 1) / 2 := by omega
              rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
              simp only [fvCoarse, hb, Bool.false_eq_true, ↓reduceIte, hodd]
              have hdiv2 : u + 1 = 2 * ((u + 1) / 2) + 1 := by omega
              have hsub : 4 * pos7Up r - 2 + 2 = 4 * pos7Up r := by omega
              have hstep : 120 * (7 * off + 28 + (4 * pos7Up r - 2)) * gk 7 (pos7Up r + (u + 1) / 2) +
                  (u + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2)) =
                  120 * ((7 * off + 28) * gk 7 (pos7Up r + (u + 1) / 2) +
                    4 * (pos7Up r + (u + 1) / 2) * gk 7 (pos7Up r + (u + 1) / 2)) := by
                have hmul2 : (u + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2)) =
                    (2 * ((u + 1) / 2) + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2)) := congrArg (· * _) hdiv2
                rw [hmul2]
                have : (7 * off + 28 + (4 * pos7Up r - 2)) + 2 = 7 * off + 28 + 4 * pos7Up r := by omega
                calc 120 * (7 * off + 28 + (4 * pos7Up r - 2)) * gk 7 (pos7Up r + (u + 1) / 2) +
                        (2 * ((u + 1) / 2) + 1) * (240 * gk 7 (pos7Up r + (u + 1) / 2))
                    = 120 * ((7 * off + 28 + (4 * pos7Up r - 2)) + 2 + 4 * ((u + 1) / 2)) *
                        gk 7 (pos7Up r + (u + 1) / 2) := by ring
                  _ = 120 * ((7 * off + 28 + 4 * pos7Up r) + 4 * ((u + 1) / 2)) *
                        gk 7 (pos7Up r + (u + 1) / 2) := by rw [this]
                  _ = 120 * ((7 * off + 28) * gk 7 (pos7Up r + (u + 1) / 2) +
                        4 * (pos7Up r + (u + 1) / 2) * gk 7 (pos7Up r + (u + 1) / 2)) := by ring
              linarith
            · have hd : pos7Up (r + (u + 2)) - pos7Up r = pos7Up (r + (u + 1)) - pos7Up r := by omega
              rw [hd]; simp [fvCoarse, hb, hodd]
      have h7ge : pos7Up r ≤ pos7Up (r + (u + 1)) := by have := pos7Up_adv_eq r (u + 1) hge; omega
      have h7eq : pos7Up (r + (u + 1)) = pos7Up r + (pos7Up (r + (u + 1)) - pos7Up r) := by omega
      have h7q : ∑ i ∈ range (pos7Up r + (pos7Up (r + (u + 1)) - pos7Up r)), (4 * i) * gk 7 i =
          (∑ i ∈ range (pos7Up r), (4 * i) * gk 7 i) +
          ∑ i ∈ range (pos7Up (r + (u + 1)) - pos7Up r), (4 * (pos7Up r + i)) * gk 7 (pos7Up r + i) :=
        Finset.sum_range_add (fun i => (4 * i) * gk 7 i) _ _
      rw [hcoarse7, hP7, hQ7]; conv_rhs => rw [h7eq]
      rw [Finset.sum_range_add, h7q]; ring
  have hsum_split :
      ∑ v ∈ range (u + 1), oddStepFnUp hasK7 (j0 % 4 == 0) (pos3Up r) (pos5Up r) (pos7Up r) v =
      (280 * (3 * off + 3) * (∑ v ∈ range (u + 1), (fk 3 (pos3Up r + 2 * v) + fk 3 (pos3Up r + 2 * v + 1))) +
       280 * (∑ v ∈ range (u + 1), ((pos3Up r + 2 * v) * fk 3 (pos3Up r + 2 * v) +
         (pos3Up r + 2 * v + 1) * fk 3 (pos3Up r + 2 * v + 1)))) +
      (168 * (5 * off + 5) * (∑ v ∈ range (u + 1), (fk 5 (pos5Up r + 2 * v) + fk 5 (pos5Up r + 2 * v + 1))) +
       168 * (∑ v ∈ range (u + 1), ((pos5Up r + 2 * v) * fk 5 (pos5Up r + 2 * v) +
         (pos5Up r + 2 * v + 1) * fk 5 (pos5Up r + 2 * v + 1)))) +
      ∑ v ∈ range (u + 1),
        ((if hasK7 then (if (j0 % 4 == 0) = true then 120 * (7 * off + 28 + 4 * pos7Up r)
          else 120 * (7 * off + 28 + (4 * pos7Up r - 2))) else 0) *
            (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v else 0) +
         v * (240 * (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Up r) v else 0))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; unfold oddStepFnUp; dsimp only; ring
  rw [hsum_split, ← (hfine (fk 3) (pos3Up r)).1, ← (hfine (fk 3) (pos3Up r)).2,
      ← (hfine (fk 5) (pos5Up r)).1, ← (hfine (fk 5) (pos5Up r)).2, hp3, hp5, hp7]
  have h35 : (280 * ((3 * off + 3) * P3 + Q3) + 168 * ((5 * off + 5) * P5 + Q5)) +
      ((280 * (3 * off + 3) * ∑ i ∈ range (2 * (u + 1)), fk 3 (pos3Up r + i) +
        280 * ∑ i ∈ range (2 * (u + 1)), (pos3Up r + i) * fk 3 (pos3Up r + i)) +
       (168 * (5 * off + 5) * ∑ i ∈ range (2 * (u + 1)), fk 5 (pos5Up r + i) +
        168 * ∑ i ∈ range (2 * (u + 1)), (pos5Up r + i) * fk 5 (pos5Up r + i))) =
      280 * ((3 * off + 3) * (∑ i ∈ range (pos3Up r + 2 * (u + 1)), fk 3 i) +
        ∑ i ∈ range (pos3Up r + 2 * (u + 1)), i * fk 3 i) +
      168 * ((5 * off + 5) * (∑ i ∈ range (pos5Up r + 2 * (u + 1)), fk 5 i) +
        ∑ i ∈ range (pos5Up r + 2 * (u + 1)), i * fk 5 i) := by
    rw [hP3, hQ3, hP5, hQ5, Finset.sum_range_add (fk 3), Finset.sum_range_add (fk 5),
        sum_shift_mul (fk 3), sum_shift_mul (fk 5)]; ring
  linarith [h35, hc7]

private theorem evenStepFnUp_telescope {hasK8 : Bool} {r u P2 Q2 P4 Q4 P6 Q6 P8 Q8 : ℕ}
    (hk8_cond : (hasK8 = false → r + u < rK8Up) ∧ (hasK8 = true → rK8Up ≤ r))
    (hP2 : P2 = ∑ i ∈ range (pos2Up r), fk 2 i) (hQ2 : Q2 = ∑ i ∈ range (pos2Up r), i * fk 2 i)
    (hP4 : P4 = ∑ i ∈ range (pos4Up r), fk 4 i) (hQ4 : Q4 = ∑ i ∈ range (pos4Up r), i * fk 4 i)
    (hP6 : P6 = ∑ i ∈ range (pos6Up r), gk 6 i) (hQ6 : Q6 = ∑ i ∈ range (pos6Up r), (4 * i) * gk 6 i)
    (hP8 : P8 = ∑ i ∈ range (pos8Up r), gk 8 i) (hQ8 : Q8 = ∑ i ∈ range (pos8Up r), (4 * i) * gk 8 i) :
    let j0 := jMin + 2 * r + 2
    let j := j0 + 2 * u
    ((840 * off - 3) * P2 + 420 * Q2 + (840 * off - 3) * P4 + 210 * Q4 +
      (840 * off - 3) * P6 + 140 * Q6 + (840 * off - 3) * P8 + 105 * Q8) +
      ∑ v ∈ range (u + 1), evenStepFnUp hasK8 (j0 % 4 == 0) (pos2Up r) (pos4Up r) (pos6Up r) (pos8Up r) v =
    (840 * off - 3) * (∑ i ∈ range (j - 2 * off - 1), fk 2 i) + 420 * (∑ i ∈ range (j - 2 * off - 1), i * fk 2 i) +
    (840 * off - 3) * (∑ i ∈ range (j - 4 * off - 3), fk 4 i) + 210 * (∑ i ∈ range (j - 4 * off - 3), i * fk 4 i) +
    (840 * off - 3) * (∑ i ∈ range ((j - 6 * off - 24) / 4 + 1), gk 6 i) +
      140 * (∑ i ∈ range ((j - 6 * off - 24) / 4 + 1), (4 * i) * gk 6 i) +
    (840 * off - 3) * (∑ i ∈ range (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0), gk 8 i) +
      105 * (∑ i ∈ range (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0), (4 * i) * gk 8 i) := by
  intro j0 j
  have hp2 : j - 2 * off - 1 = pos2Up r + 2 * (u + 1) := by dsimp [j, j0, pos2Up, jMin, off, r0, R]; omega
  have hp4 : j - 4 * off - 3 = pos4Up r + 2 * (u + 1) := by dsimp [j, j0, pos4Up, jMin, off, r0, R]; omega
  have hp6 : (j - 6 * off - 24) / 4 + 1 = pos6Up (r + (u + 1)) := by dsimp [j, j0, pos6Up, jMin, off, r0, R]; omega
  have hp8 : (if 8 * off + 32 ≤ j then (j - 8 * off - 32) / 4 + 1 else 0) = pos8Up (r + (u + 1)) := by
    unfold pos8Up; simp only [show jMin + 2 * (r + (u + 1)) = j by dsimp [j, j0]; ring]
  have hfine (f : ℕ → ℕ) (p : ℕ) := sum_range_two_mul_pair f p u
  have hcoarse_low (g : ℕ → ℕ) (posFn : ℕ → ℕ) (c : ℕ)
      (hadv : ∀ K, posFn (r + K) = posFn r + (if (j0 % 4 == 0) = true then (K + 1) / 2 else K / 2))
      (hpos_odd : (j0 % 4 == 0) = false → 1 ≤ posFn r) :
      ∑ v ∈ range (u + 1),
        ((if (j0 % 4 == 0) = true then (840 * off - 3) + c * (4 * posFn r)
          else (840 * off - 3) + c * (4 * posFn r - 2)) * fvCoarse (j0 % 4 == 0) g (posFn r) v +
         v * ((2 * c) * fvCoarse (j0 % 4 == 0) g (posFn r) v)) =
      (840 * off - 3) * (∑ i ∈ range (posFn (r + (u + 1)) - posFn r), g (posFn r + i)) +
      c * (∑ i ∈ range (posFn (r + (u + 1)) - posFn r), (4 * (posFn r + i)) * g (posFn r + i)) := by
    clear j hp2 hp4 hp6 hp8 hk8_cond hfine
    induction u with
    | zero =>
      have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
      rcases hpar with h0 | h2
      · have hb : (j0 % 4 == 0) = true := by simp [h0]
        have hd : posFn (r + 1) - posFn r = 1 := by have := hadv 1; rw [hb] at this; dsimp at this; omega
        rw [hd]; simp [fvCoarse, hb]; ring
      · have hb : (j0 % 4 == 0) = false := by simp [h2]
        have hd : posFn (r + 1) - posFn r = 0 := by have := hadv 1; rw [hb] at this; dsimp at this; omega
        rw [hd]; simp [fvCoarse, hb]
    | succ u ih =>
      rw [Finset.sum_range_succ, ih]
      have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
      rcases hpar with h0 | h2
      · have hb : (j0 % 4 == 0) = true := by simp [h0]
        have ha1 := hadv (u + 1); have ha2 := hadv (u + 2)
        rw [hb] at ha1 ha2; dsimp at ha1 ha2
        by_cases hev : (u + 1) % 2 = 0
        · have hd : posFn (r + (u + 2)) - posFn r = (posFn (r + (u + 1)) - posFn r) + 1 := by omega
          have hq : posFn (r + (u + 1)) - posFn r = (u + 1) / 2 := by omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
          simp only [fvCoarse, hb, ↓reduceIte, hev]
          have hdiv2 : 2 * ((u + 1) / 2) = u + 1 := by omega
          have hlin : (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
              c * (4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by
            calc (u + 1) * (2 * c * g (posFn r + (u + 1) / 2))
                = (2 * ((u + 1) / 2)) * (2 * c * g (posFn r + (u + 1) / 2)) := by rw [hdiv2]
              _ = c * (4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by ring
          linarith
        · have hd : posFn (r + (u + 2)) - posFn r = posFn (r + (u + 1)) - posFn r := by omega
          rw [hd]; simp [fvCoarse, hb, hev]
      · have hb : (j0 % 4 == 0) = false := by simp [h2]
        have hp1 := hpos_odd hb
        have ha1 := hadv (u + 1); have ha2 := hadv (u + 2)
        rw [hb] at ha1 ha2; dsimp at ha1 ha2
        by_cases hodd : (u + 1) % 2 = 1
        · have hd : posFn (r + (u + 2)) - posFn r = (posFn (r + (u + 1)) - posFn r) + 1 := by omega
          have hq : posFn (r + (u + 1)) - posFn r = (u + 1) / 2 := by omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
          simp only [fvCoarse, hb, Bool.false_eq_true, ↓reduceIte, hodd]
          have hdiv2 : u + 1 = 2 * ((u + 1) / 2) + 1 := by omega
          have hsub : 4 * posFn r - 2 + 2 = 4 * posFn r := by omega
          have hstep : ((840 * off - 3) + c * (4 * posFn r - 2)) * g (posFn r + (u + 1) / 2) +
              (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
              (840 * off - 3) * g (posFn r + (u + 1) / 2) +
              c * (4 * (posFn r + (u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by
            have hmul2 : (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
                (2 * ((u + 1) / 2) + 1) * (2 * c * g (posFn r + (u + 1) / 2)) := congrArg (· * _) hdiv2
            rw [hmul2]
            calc ((840 * off - 3) + c * (4 * posFn r - 2)) * g (posFn r + (u + 1) / 2) +
                    (2 * ((u + 1) / 2) + 1) * (2 * c * g (posFn r + (u + 1) / 2))
                = (840 * off - 3) * g (posFn r + (u + 1) / 2) +
                    c * ((4 * posFn r - 2 + 2) + 4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by ring
              _ = (840 * off - 3) * g (posFn r + (u + 1) / 2) +
                    c * (4 * (posFn r + (u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by rw [hsub]; ring
          linarith
        · have hd : posFn (r + (u + 2)) - posFn r = posFn (r + (u + 1)) - posFn r := by omega
          rw [hd]; simp [fvCoarse, hb, hodd]
  have hc6 := hcoarse_low (gk 6) pos6Up 140 (fun K => pos6Up_adv_eq r K) (fun _ => by dsimp [pos6Up, jMin, off, r0, R]; omega)
  have hc8 :
      ((840 * off - 3) * P8 + 105 * Q8) +
      ∑ v ∈ range (u + 1),
        ((if hasK8 then (if (j0 % 4 == 0) = true then (840 * off - 3) + 105 * (4 * pos8Up r)
          else (840 * off - 3) + 105 * (4 * pos8Up r - 2)) else 0) *
            (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Up r) v else 0) +
         v * (210 * (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Up r) v else 0))) =
      (840 * off - 3) * (∑ i ∈ range (pos8Up (r + (u + 1))), gk 8 i) +
      105 * (∑ i ∈ range (pos8Up (r + (u + 1))), (4 * i) * gk 8 i) := by
    cases hasK8 with
    | false =>
      have hlt := hk8_cond.1 rfl
      have hz0 : pos8Up r = 0 := pos8Up_eq_zero (by omega)
      have hz1 : pos8Up (r + (u + 1)) = 0 := pos8Up_eq_zero (by omega)
      simp [hP8, hQ8, hz0, hz1]
    | true =>
      have hge := hk8_cond.2 rfl
      simp only [↓reduceIte]
      have h8 := hcoarse_low (gk 8) pos8Up 105 (fun K => pos8Up_adv_eq r K hge) (fun hodd => by
        have hnot0 : j0 % 4 ≠ 0 := by simpa using hodd
        have hne : r ≠ rK8Up := by
          intro heq; subst heq; exact hnot0 (by decide)
        rw [pos8Up_eq_pos (by omega)]; omega)
      have h8ge : pos8Up r ≤ pos8Up (r + (u + 1)) := by have := pos8Up_adv_eq r (u + 1) hge; omega
      have h8eq : pos8Up (r + (u + 1)) = pos8Up r + (pos8Up (r + (u + 1)) - pos8Up r) := by omega
      have h8q : ∑ i ∈ range (pos8Up r + (pos8Up (r + (u + 1)) - pos8Up r)), (4 * i) * gk 8 i =
          (∑ i ∈ range (pos8Up r), (4 * i) * gk 8 i) +
          ∑ i ∈ range (pos8Up (r + (u + 1)) - pos8Up r), (4 * (pos8Up r + i)) * gk 8 (pos8Up r + i) :=
        Finset.sum_range_add (fun i => (4 * i) * gk 8 i) _ _
      rw [h8, hP8, hQ8]; conv_rhs => rw [h8eq]
      rw [Finset.sum_range_add, h8q]; ring
  have hsum_split :
      ∑ v ∈ range (u + 1), evenStepFnUp hasK8 (j0 % 4 == 0) (pos2Up r) (pos4Up r) (pos6Up r) (pos8Up r) v =
      ((840 * off - 3) * (∑ v ∈ range (u + 1), (fk 2 (pos2Up r + 2 * v) + fk 2 (pos2Up r + 2 * v + 1))) +
       420 * (∑ v ∈ range (u + 1), ((pos2Up r + 2 * v) * fk 2 (pos2Up r + 2 * v) +
         (pos2Up r + 2 * v + 1) * fk 2 (pos2Up r + 2 * v + 1)))) +
      ((840 * off - 3) * (∑ v ∈ range (u + 1), (fk 4 (pos4Up r + 2 * v) + fk 4 (pos4Up r + 2 * v + 1))) +
       210 * (∑ v ∈ range (u + 1), ((pos4Up r + 2 * v) * fk 4 (pos4Up r + 2 * v) +
         (pos4Up r + 2 * v + 1) * fk 4 (pos4Up r + 2 * v + 1)))) +
      (∑ v ∈ range (u + 1),
        ((if (j0 % 4 == 0) = true then (840 * off - 3) + 140 * (4 * pos6Up r)
          else (840 * off - 3) + 140 * (4 * pos6Up r - 2)) * fvCoarse (j0 % 4 == 0) (gk 6) (pos6Up r) v +
         v * ((2 * 140) * fvCoarse (j0 % 4 == 0) (gk 6) (pos6Up r) v))) +
      (∑ v ∈ range (u + 1),
        ((if hasK8 then (if (j0 % 4 == 0) = true then (840 * off - 3) + 105 * (4 * pos8Up r)
          else (840 * off - 3) + 105 * (4 * pos8Up r - 2)) else 0) *
            (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Up r) v else 0) +
         v * (210 * (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Up r) v else 0)))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; unfold evenStepFnUp; dsimp only; ring
  have h6ge : pos6Up r ≤ pos6Up (r + (u + 1)) := by have := pos6Up_adv_eq r (u + 1); omega
  have h6eq : pos6Up (r + (u + 1)) = pos6Up r + (pos6Up (r + (u + 1)) - pos6Up r) := by omega
  have h6q : ∑ i ∈ range (pos6Up r + (pos6Up (r + (u + 1)) - pos6Up r)), (4 * i) * gk 6 i =
      (∑ i ∈ range (pos6Up r), (4 * i) * gk 6 i) +
      ∑ i ∈ range (pos6Up (r + (u + 1)) - pos6Up r), (4 * (pos6Up r + i)) * gk 6 (pos6Up r + i) :=
    Finset.sum_range_add (fun i => (4 * i) * gk 6 i) _ _
  rw [hsum_split, hc6, ← (hfine (fk 2) (pos2Up r)).1, ← (hfine (fk 2) (pos2Up r)).2,
      ← (hfine (fk 4) (pos4Up r)).1, ← (hfine (fk 4) (pos4Up r)).2,
      hp2, hp4, hp6, hp8]
  have h24 : ((840 * off - 3) * P2 + 420 * Q2 + (840 * off - 3) * P4 + 210 * Q4 +
        (840 * off - 3) * P6 + 140 * Q6) +
      (((840 * off - 3) * ∑ i ∈ range (2 * (u + 1)), fk 2 (pos2Up r + i) +
        420 * ∑ i ∈ range (2 * (u + 1)), (pos2Up r + i) * fk 2 (pos2Up r + i)) +
       ((840 * off - 3) * ∑ i ∈ range (2 * (u + 1)), fk 4 (pos4Up r + i) +
        210 * ∑ i ∈ range (2 * (u + 1)), (pos4Up r + i) * fk 4 (pos4Up r + i)) +
       ((840 * off - 3) * ∑ i ∈ range (pos6Up (r + (u + 1)) - pos6Up r), gk 6 (pos6Up r + i) +
        140 * ∑ i ∈ range (pos6Up (r + (u + 1)) - pos6Up r), (4 * (pos6Up r + i)) * gk 6 (pos6Up r + i))) =
      (840 * off - 3) * (∑ i ∈ range (pos2Up r + 2 * (u + 1)), fk 2 i) +
        420 * (∑ i ∈ range (pos2Up r + 2 * (u + 1)), i * fk 2 i) +
      (840 * off - 3) * (∑ i ∈ range (pos4Up r + 2 * (u + 1)), fk 4 i) +
        210 * (∑ i ∈ range (pos4Up r + 2 * (u + 1)), i * fk 4 i) +
      (840 * off - 3) * (∑ i ∈ range (pos6Up (r + (u + 1))), gk 6 i) +
        140 * (∑ i ∈ range (pos6Up (r + (u + 1))), (4 * i) * gk 6 i) := by
    rw [hP2, hQ2, hP4, hQ4, hP6, hQ6]
    conv_rhs => rw [h6eq]
    rw [Finset.sum_range_add (fk 2), Finset.sum_range_add (fk 4), Finset.sum_range_add (gk 6),
        sum_shift_mul (fk 2), sum_shift_mul (fk 4), h6q]; ring
  linarith [h24, hc8]

set_option maxHeartbeats 800000 in
theorem checkTileUpTheta_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {limit : ℕ} (hlim_le : limit ≤ nGrid - 1)
    {gs gs' : GridStateUp} (hgs : gs.Valid) (hlt : gs.r < limit)
    (hk7_cond : (hasK7 = false → limit ≤ rK7Up) ∧ (hasK7 = true → rK7Up ≤ gs.r))
    (hk8_cond : (hasK8 = false → limit ≤ rK8Up) ∧ (hasK8 = true → rK8Up ≤ gs.r))
    (hok : checkTileUpTheta pctx gctx hasK7 hasK8 limit gs = (true, gs')) :
    gs'.Valid ∧ gs.r < gs'.r ∧ gs'.r ≤ limit ∧
    ∀ r, gs.r ≤ r → r < gs'.r → thetaGridIneqUp r := by
  have hbd_c := hbd; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbdP1, hbdQ1, hbdWcB⟩ := hbd_c
  have hgctx_c := hgctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hglogLo, hglogHi, hgP1, hgQ1, hgwcB⟩ := hgctx_c
  have hgs_c := hgs
  obtain ⟨hrN, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8,
    hst2, hb2, hbb2, htot2, hst3, hb3, hbb3, htot3, hst4, hb4, hbb4, htot4, hst5, hb5, hbb5, htot5,
    hst6, hb6, hbb6, htot6, hst7, hb7, hbb7, htot7, hst8, hb8, hbb8, htot8, hmob⟩ := hgs_c
  unfold checkTileUpTheta at hok; dsimp only at hok
  let j0 := jMin + 2 * gs.r + 2
  let maxK := min 1024 (limit - gs.r)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  let dLo := x0.1 / B
  cases hmob_step : advanceMob roughMu M847f.RoundedLog.logNatBounds56
      gctx.logBLo56 gctx.logBHi56 dLo gs.mob with
  | mk okMob mob1 =>
  rw [hmob_step] at hok; dsimp only at hok
  cases okMob with | false => simp at hok | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hmob1 := advanceMob_sound
    (by rw [hglogLo]; exact logB_bounds56.1) (by rw [hglogHi]; exact logB_bounds56.2)
    (fun n hn => M847f.RoundedLog.logNatBounds56_spec hn) hmob hmob_step
  let dNext := nextNonZeroMuLoop roughMu 1000 (dLo + 1)
  cases hchk1 : tileChkW j0 dNext 1 with
  | false => rw [hchk1] at hok; simp at hok
  | true =>
  rw [hchk1] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  let K := M847f.Stage3.findTileWidth (tileChkW j0 dNext) maxK
  let xEnd := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))
  have hK_spec := M847f.Stage3.findTileWidth_spec (tileChkW j0 dNext) (maxK := maxK) (by dsimp [maxK]; omega) hchk1
  obtain ⟨hK1, hK_le_max, hK_chk⟩ := hK_spec
  have hK1024 : K ≤ 1024 := le_trans hK_le_max (Nat.min_le_left _ _)
  have hKr_le : gs.r + K ≤ limit := by have := le_trans hK_le_max (Nat.min_le_right _ _); omega
  have hp2_bd : pos2Up gs.r + 2048 ≤ st2End := by dsimp [pos2Up, st2End, st2Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp3_bd : pos3Up gs.r + 2048 ≤ st3End := by dsimp [pos3Up, st3End, st3Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp4_bd : pos4Up gs.r + 2048 ≤ st4End := by dsimp [pos4Up, st4End, st4Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp5_bd : pos5Up gs.r + 2048 ≤ st5End := by dsimp [pos5Up, st5End, st5Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp6_bd : pos6Up gs.r + 512 ≤ st6End := by dsimp [pos6Up, st6End, st6Base, jMin, jMax, off, r0, R, Lc, nGrid] at hrN ⊢; omega
  have hp7_bd : pos7Up gs.r + 512 ≤ st7End := by
    by_cases h7 : gs.r ≤ rK7Up
    · rw [pos7Up_eq_zero h7]; decide
    · rw [pos7Up_eq_pos (by omega)]; dsimp [st7End, st7Base, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp8_bd : pos8Up gs.r + 512 ≤ st8End := by
    by_cases h8 : gs.r ≤ rK8Up
    · rw [pos8Up_eq_zero h8]; decide
    · rw [pos8Up_eq_pos (by omega)]; dsimp [st8End, st8Base, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  cases hsl2 : gs.st2.slice (pos2Up gs.r) 2048 with | mk st2' raw2 =>
  cases hsl3 : gs.st3.slice (pos3Up gs.r) 2048 with | mk st3' raw3 =>
  cases hsl4 : gs.st4.slice (pos4Up gs.r) 2048 with | mk st4' raw4 =>
  cases hsl5 : gs.st5.slice (pos5Up gs.r) 2048 with | mk st5' raw5 =>
  cases hsl6 : gs.st6.slice (pos6Up gs.r) 512 with | mk st6' raw6 =>
  cases hsl7 : (if hasK7 then gs.st7.slice (pos7Up gs.r) 512 else (gs.st7, 0)) with | mk st7' raw7 =>
  cases hsl8 : (if hasK8 then gs.st8.slice (pos8Up gs.r) 512 else (gs.st8, 0)) with | mk st8' raw8 =>
  rw [hsl2, hsl3, hsl4, hsl5, hsl6, hsl7, hsl8] at hok; dsimp only at hok
  have hswar_ok : tileCheckSwarUp gctx K
      (tileAffineBoundsUpTheta j0 K x0.1 x0.2 xEnd.2 mob1.H_hi mob1.M_int mob1.L_lo mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56).1
      (tileAffineBoundsUpTheta j0 K x0.1 x0.2 xEnd.2 mob1.H_hi mob1.M_int mob1.L_lo mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56).2
      (840 * ((off + 1) * gctx.P1 + gctx.Q1) + 280 * ((3 * off + 3) * gs.P3 + gs.Q3) +
        168 * ((5 * off + 5) * gs.P5 + gs.Q5) + 120 * ((7 * off + 28) * gs.P7 + gs.Q7))
      ((840 * off - 3) * gs.P2 + 420 * gs.Q2 + (840 * off - 3) * gs.P4 + 210 * gs.Q4 +
        (840 * off - 3) * gs.P6 + 140 * gs.Q6 + (840 * off - 3) * gs.P8 + 105 * gs.Q8)
      (tileDeltaOddUp gctx hasK7 (j0 % 4 == 0) (pos3Up gs.r) (pos5Up gs.r) (pos7Up gs.r) raw3 raw5 raw7)
      (tileDeltaEvenUp gctx hasK8 (j0 % 4 == 0) (pos2Up gs.r) (pos4Up gs.r) (pos6Up gs.r) (pos8Up gs.r) raw2 raw4 raw6 raw8) = true :=
    if_not_false_eq_true (congrArg Prod.fst hok)
  rw [hswar_ok] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at hok
  subst hok
  have s2 := slice_2048_lo_hi_24 hst2 hb2 hbb2 (by omega) hsl2; dsimp only at s2
  obtain ⟨h2v, h2b, h2bb, h2tot, h2raw, h2lt, h2lo, h2hi⟩ := s2
  have s3 := slice_2048_lo_hi_24 hst3 hb3 hbb3 (by omega) hsl3; dsimp only at s3
  obtain ⟨h3v, h3b, h3bb, h3tot, h3raw, h3lt, h3lo, h3hi⟩ := s3
  have s4 := slice_2048_lo_hi_24 hst4 hb4 hbb4 (by omega) hsl4; dsimp only at s4
  obtain ⟨h4v, h4b, h4bb, h4tot, h4raw, h4lt, h4lo, h4hi⟩ := s4
  have s5 := slice_2048_lo_hi_24 hst5 hb5 hbb5 (by omega) hsl5; dsimp only at s5
  obtain ⟨h5v, h5b, h5bb, h5tot, h5raw, h5lt, h5lo, h5hi⟩ := s5
  let isEven : Bool := j0 % 4 == 0
  have s6 := slice_512_coarse_24 isEven hst6 hb6 hbb6 (by omega) hsl6; dsimp only at s6
  obtain ⟨h6v, h6b, h6bb, h6tot, h6raw, h6lt, h6w⟩ := s6
  have s7_all : st7'.Valid (gk 7) ∧ st7'.baseIdx ≤ pos7Up gs.r ∧ st7'.blockBins = 16384 ∧
      st7'.baseIdx + st7'.blocks.length * st7'.blockBins = st7End ∧
      (hasK7 = true → raw7 = word (2 ^ 24) 512 (fun i => gk 7 (pos7Up gs.r + i))) ∧
      (hasK7 = true → ∀ i < 512, gk 7 (pos7Up gs.r + i) < 2 ^ 24) ∧
      (hasK7 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
        if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 7) (pos7Up gs.r))) := by
    cases hasK7 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsl7
      obtain ⟨rfl, rfl⟩ := hsl7
      exact ⟨hst7, hb7, hbb7, htot7, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [↓reduceIte] at hsl7
      have s7 := slice_512_coarse_24 isEven hst7 hb7 hbb7 (by omega) hsl7; dsimp only at s7
      exact ⟨s7.1, s7.2.1, s7.2.2.1, by rw [s7.2.2.2.1, htot7], fun _ => s7.2.2.2.2.1, fun _ => s7.2.2.2.2.2.1, fun _ => s7.2.2.2.2.2.2⟩
  obtain ⟨h7v, h7b, h7bb, h7tot, h7raw, h7lt, h7w⟩ := s7_all
  have s8_all : st8'.Valid (gk 8) ∧ st8'.baseIdx ≤ pos8Up gs.r ∧ st8'.blockBins = 16384 ∧
      st8'.baseIdx + st8'.blocks.length * st8'.blockBins = st8End ∧
      (hasK8 = true → raw8 = word (2 ^ 24) 512 (fun i => gk 8 (pos8Up gs.r + i))) ∧
      (hasK8 = true → ∀ i < 512, gk 8 (pos8Up gs.r + i) < 2 ^ 24) ∧
      (hasK8 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
        if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 8) (pos8Up gs.r))) := by
    cases hasK8 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsl8
      obtain ⟨rfl, rfl⟩ := hsl8
      exact ⟨hst8, hb8, hbb8, htot8, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [↓reduceIte] at hsl8
      have s8 := slice_512_coarse_24 isEven hst8 hb8 hbb8 (by omega) hsl8; dsimp only at s8
      exact ⟨s8.1, s8.2.1, s8.2.2.1, by rw [s8.2.2.2.1, htot8], fun _ => s8.2.2.2.2.1, fun _ => s8.2.2.2.2.2.1, fun _ => s8.2.2.2.2.2.2⟩
  obtain ⟨h8v, h8b, h8bb, h8tot, h8raw, h8lt, h8w⟩ := s8_all
  have hp2_le : pos2Up gs.r < 2 ^ 29 := by dsimp [pos2Up, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp3_le : pos3Up gs.r < 2 ^ 29 := by dsimp [pos3Up, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp4_le : pos4Up gs.r < 2 ^ 29 := by dsimp [pos4Up, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp5_le : pos5Up gs.r < 2 ^ 29 := by dsimp [pos5Up, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp6_le : pos6Up gs.r < 2 ^ 26 := by dsimp [pos6Up, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp7_le : pos7Up gs.r < 2 ^ 26 := by
    by_cases h7 : gs.r ≤ rK7Up
    · rw [pos7Up_eq_zero h7]; decide
    · rw [pos7Up_eq_pos (by omega)]; dsimp [jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp8_le : pos8Up gs.r < 2 ^ 25 := by
    by_cases h8 : gs.r ≤ rK8Up
    · rw [pos8Up_eq_zero h8]; decide
    · rw [pos8Up_eq_pos (by omega)]; dsimp [jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hdOdd := tileDeltaOddUp_spec hgctx hp3_le hp5_le hp7_le h3lt h3lo h3hi h5lt h5lo h5hi h7lt h7w
  have hdEven := tileDeltaEvenUp_spec hgctx hp2_le hp4_le hp6_le hp8_le h2lt h2lo h2hi h4lt h4lo h4hi h6lt h6w h8lt h8w
  have hswar_all := tileCheckSwarUp_spec hgctx hK1024 hdOdd.1 hdOdd.2 hdEven.1 hdEven.2 hswar_ok
  refine ⟨?_, by change gs.r < gs.r + K; omega, by change gs.r + K ≤ limit; exact hKr_le, ?_⟩
  · exact tileAdvanceStateUp_valid hp hlim_le hgs hK1024 hKr_le hk7_cond hk8_cond
      h2v h2b h2bb (by rw [h2tot, htot2]) h2raw h2lt
      h3v h3b h3bb (by rw [h3tot, htot3]) h3raw h3lt
      h4v h4b h4bb (by rw [h4tot, htot4]) h4raw h4lt
      h5v h5b h5bb (by rw [h5tot, htot5]) h5raw h5lt
      h6v h6b h6bb (by rw [h6tot, htot6]) h6raw h6lt
      h7v h7b h7bb h7tot h7raw h7lt
      h8v h8b h8bb h8tot h8raw h8lt hmob1.1
  · intro r hr_lo hr_hi
    change r < gs.r + K at hr_hi
    let u := r - gs.r
    have hu : u < K := by dsimp [u]; omega
    have hj_eq : jMin + 2 * r + 2 = j0 + 2 * u := by dsimp [j0, u]; omega
    have hj_prev_eq : jMin + 2 * r = j0 + 2 * u - 2 := by dsimp [j0, u]; omega
    unfold thetaGridIneqUp; rw [hj_eq, hj_prev_eq]
    have hju_le_max : j0 + 2 * u ≤ jMax := by dsimp [j0, jMax, jMin, nGrid] at hrN hlim_le hKr_le hu ⊢; omega
    have hj0_ge : jMin + 2 ≤ j0 := by dsimp [j0]; omega
    have hj0_divR : j0 / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hrN ⊢; omega
    have hjend_divR : (j0 + 2 * (K - 1)) / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hlim_le hKr_le hK1 ⊢; omega
    have hjprev_end_divR : (j0 + 2 * (K - 1)) / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hlim_le hKr_le hK1 ⊢; omega
    have hx0_br := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
      (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') hj0_divR
    have hx0_nd := expHalf_node_bounds hj0_divR
    have hxend_nd := expHalf_node_bounds hjend_divR
    have hxprev_end_nd := expHalf_node_bounds hjprev_end_divR
    have hcur_end : M847f.MonotonicityBridge.node (j0 + 2 * u) ≤ xEnd.2 :=
      le_trans (M847f.MonotonicityBridge.node_mono (by omega)) hxend_nd.2
    have hprev_end : M847f.MonotonicityBridge.node (j0 + 2 * u - 2) ≤ xEnd.2 :=
      le_trans (M847f.MonotonicityBridge.node_mono (by omega)) hxprev_end_nd.2
    have hnode_jmin2 : 10 ^ 12 ≤ M847f.MonotonicityBridge.node (jMin + 2) := by
      have hsp := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
        (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') (j := jMin + 2) (by decide)
      have hlo : 10 ^ 12 ≤ (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (jMin + 2)).1 := by
        decide +kernel
      exact Nat.le_floor ((by exact_mod_cast hlo : ((10 ^ 12 : ℕ) : ℝ) ≤ _).trans hsp.1)
    have hcur_ge_1012 : 10 ^ 12 ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) :=
      le_trans hnode_jmin2 (M847f.MonotonicityBridge.node_mono (by omega))
    have hnode_ge_x0 : x0.1 ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) :=
      le_trans hx0_nd.1 (M847f.MonotonicityBridge.node_mono (by omega))
    have hnode_le_end : M847f.MonotonicityBridge.node (j0 + 2 * u) ≤
        (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))).2 :=
      le_trans (M847f.MonotonicityBridge.node_mono (by omega)) hxend_nd.2
    have hprev_ge_B : B ≤ M847f.MonotonicityBridge.node (j0 + 2 * u - 2) :=
      le_trans hmin_br (le_trans (expHalf_node_bounds (by decide)).1 (M847f.MonotonicityBridge.node_mono (by omega)))
    have hnode_ge_B : B ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) :=
      le_trans hprev_ge_B (M847f.MonotonicityBridge.node_mono (by omega))
    have hnode_lt_max : M847f.MonotonicityBridge.node (j0 + 2 * u) < (Dmax + 1) * B :=
      lt_of_le_of_lt (le_trans (M847f.MonotonicityBridge.node_mono (by omega)) (expHalf_node_bounds (by decide)).2) hmax_br
    have hD_le : mob1.D ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B := by
      rw [hmob1.2]; exact Nat.div_le_div_right hnode_ge_x0
    have hD_zero : ∀ d, mob1.D < d → d ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B → roughMu d = 0 := by
      intro d hd1 hd2
      have hspec_next := nextNonZeroMuLoop_spec roughMu 1000 (dLo + 1)
      have hchk_lt : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))).2 < dNext * B := by
        simpa [tileChkW, decide_eq_true_eq] using hK_chk
      have hlt_dNext : M847f.MonotonicityBridge.node (j0 + 2 * u) / B < dNext :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (lt_of_le_of_lt hnode_le_end hchk_lt)
      rw [hmob1.2] at hd1
      exact hspec_next.2 d (by omega) (by omega)
    have hodd_tel := oddStepFnUp_telescope (hasK7 := hasK7) (u := u) (P1 := bd.P1) (Q1 := bd.Q1)
      ⟨fun h => by have := hk7_cond.1 h; omega, hk7_cond.2⟩ hP3 hQ3 hP5 hQ5 hP7 hQ7
    have heven_tel := evenStepFnUp_telescope (hasK8 := hasK8) (u := u)
      ⟨fun h => by have := hk8_cond.1 h; omega, hk8_cond.2⟩ hP2 hQ2 hP4 hQ4 hP6 hQ6 hP8 hQ8
    have hswar_u := hswar_all u hu
    rw [hgP1, hgQ1] at hswar_u
    rw [hodd_tel, heven_tel] at hswar_u
    have hshort_u := short_840M_upper (j := j0 + 2 * u) (by omega) (by omega)
      (lt_of_lt_of_le (by decide) hnode_ge_B)
      bd.P1 bd.Q1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hbdP1 hbdQ1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    dsimp only at hshort_u
    exact psi_grid_ineq_up_theta_from_swar (j0 := j0) (K := K) (u := u)
      (X0_lo := x0.1) (X0_hi := x0.2) (Xend_hi := xEnd.2)
      (mob := mob1) hj0_ge hju_le_max hK1 hK1024 hu hx0_br.1 hx0_br.2
      hmob1.1 hD_le hD_zero hnode_lt_max hcur_ge_1012 hcur_end hprev_ge_B hprev_end
      (by rw [hgwcB, hbdWcB, hglogLo]) hshort_u hswar_u

theorem walkTilesLoopUpTheta_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {limit : ℕ} (hlim_le : limit ≤ nGrid - 1)
    (hk7_lim : hasK7 = false → limit ≤ rK7Up)
    (hk8_lim : hasK8 = false → limit ≤ rK8Up) :
    ∀ (fuel : ℕ) (gs gsEnd : GridStateUp),
      gs.Valid → gs.r ≤ limit → (hasK7 = true → rK7Up ≤ gs.r) → (hasK8 = true → rK8Up ≤ gs.r) →
      walkTilesLoopUpTheta pctx gctx hasK7 hasK8 limit fuel gs = (true, gsEnd) →
      gsEnd.Valid ∧ gsEnd.r = limit ∧ ∀ r, gs.r ≤ r → r < limit → thetaGridIneqUp r := by
  intro fuel
  induction fuel with
  | zero =>
    intro gs gsEnd hgs hstart _ _ hok
    simp only [walkTilesLoopUpTheta, Prod.mk.injEq, decide_eq_true_eq] at hok
    obtain ⟨hge, rfl⟩ := hok
    exact ⟨hgs, by omega, fun r hr1 hr2 => by omega⟩
  | succ fuel ih =>
    intro gs gsEnd hgs hstart hk7_ge hk8_ge hok
    unfold walkTilesLoopUpTheta at hok
    by_cases hdone : limit ≤ gs.r
    · rw [ite_eq_left hdone] at hok
      simp only [Prod.mk.injEq, true_and] at hok; subst hok
      exact ⟨hgs, by omega, fun r hr1 hr2 => by omega⟩
    · rw [ite_eq_right hdone] at hok
      cases htile : checkTileUpTheta pctx gctx hasK7 hasK8 limit gs with
      | mk ok1 gs1 =>
        rw [htile] at hok; dsimp only at hok
        cases ok1 with
        | false => simp at hok
        | true =>
          simp only [↓reduceIte] at hok
          have ht := checkTileUpTheta_sound hbd hp hgctx hmin_br hmax_br hlim_le hgs (by omega) ⟨hk7_lim, hk7_ge⟩ ⟨hk8_lim, hk8_ge⟩ htile
          have hrest := ih gs1 gsEnd ht.1 ht.2.2.1 (fun h => le_trans (hk7_ge h) ht.2.1.le) (fun h => le_trans (hk8_ge h) ht.2.1.le) hok
          refine ⟨hrest.1, hrest.2.1, fun r hr1 hr2 => ?_⟩
          by_cases hlt1 : r < gs1.r
          · exact ht.2.2.2 r hr1 hlt1
          · exact hrest.2.2 r (by omega) hr2

def walkStepUpTheta (pctx : ProfileCtx) (gctx : GridCtx) (pd : PowerData)
    (hasK7 hasK8 : Bool) (lim fuel : ℕ) (cp0 : GridCheckpointUp) : Bool × GridCheckpointUp :=
  let res := walkTilesLoopUpTheta pctx gctx hasK7 hasK8 lim fuel (resumeGridStateUp pd cp0)
  (res.1, toCheckpointUp res.2)

theorem walkStepUpTheta_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    {pd : PowerData} (hpd : pd.Valid)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {lim fuel : ℕ} (hlim_le : lim ≤ nGrid - 1)
    {cp0 : GridCheckpointUp} (hcp0 : cp0.Valid) (hstart : cp0.r ≤ lim)
    (hk7_lim : hasK7 = false → lim ≤ rK7Up) (hk7_ge : hasK7 = true → rK7Up ≤ cp0.r)
    (hk8_lim : hasK8 = false → lim ≤ rK8Up) (hk8_ge : hasK8 = true → rK8Up ≤ cp0.r)
    {v : Bool × GridCheckpointUp}
    (hv : v = walkStepUpTheta pctx gctx pd hasK7 hasK8 lim fuel cp0)
    (hok : v.1 = true) :
    v.2.Valid ∧ v.2.r = lim ∧ ∀ r, cp0.r ≤ r → r < lim → thetaGridIneqUp r := by
  rw [hv] at hok ⊢
  unfold walkStepUpTheta at hok ⊢; dsimp only at hok ⊢
  have hloop : walkTilesLoopUpTheta pctx gctx hasK7 hasK8 lim fuel (resumeGridStateUp pd cp0) =
      (true, (walkTilesLoopUpTheta pctx gctx hasK7 hasK8 lim fuel (resumeGridStateUp pd cp0)).2) :=
    Prod.ext hok rfl
  have hres := walkTilesLoopUpTheta_sound hbd hp hgctx hmin_br hmax_br hlim_le hk7_lim hk8_lim fuel _ _
    (resumeGridStateUp_valid hpd hcp0) hstart hk7_ge hk8_ge hloop
  exact ⟨toCheckpointUp_valid hres.1, hres.2.1, hres.2.2⟩

def walkStepCheckUpTheta (hasK7 hasK8 : Bool) (lim fuel : ℕ) (cp0 cp1 : GridCheckpointUp) : Bool :=
  let res := walkStepUpTheta M847f.Exec1.cachedProfileCtx.val cachedGridCtx.val M847f.Exec2.cachedPowerData hasK7 hasK8 lim fuel cp0
  res.1 && cpUpEq res.2 cp1

theorem walkStepCheckUpTheta_sound {hasK7 hasK8 : Bool} {lim fuel : ℕ}
    (hlim_le : lim ≤ nGrid - 1) {cp0 cp1 : GridCheckpointUp}
    (hcp0 : cp0.Valid) (hstart : cp0.r ≤ lim)
    (hk7_lim : hasK7 = false → lim ≤ rK7Up) (hk7_ge : hasK7 = true → rK7Up ≤ cp0.r)
    (hk8_lim : hasK8 = false → lim ≤ rK8Up) (hk8_ge : hasK8 = true → rK8Up ≤ cp0.r)
    (hok : walkStepCheckUpTheta hasK7 hasK8 lim fuel cp0 cp1 = true) :
    cp1.Valid ∧ ∀ r, cp0.r ≤ r → r < lim → thetaGridIneqUp r := by
  unfold walkStepCheckUpTheta at hok
  simp only [Bool.and_eq_true] at hok
  have hs := walkStepUpTheta_sound M847f.Exec1.baseData_valid M847f.Exec1.cachedProfileCtx_valid cachedGridCtx_valid M847f.Exec2.cachedPowerData_valid
    hmin_br hmax_br hlim_le hcp0 hstart hk7_lim hk7_ge hk8_lim hk8_ge rfl hok.1
  rw [cpUpEq_eq hok.2] at hs
  exact ⟨hs.1, hs.2.2⟩

end M69c.ThetaTileUp
end
