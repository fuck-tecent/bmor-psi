import Mathlib
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.CoreMath2
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.CoreEval5
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.ModData.D01

namespace O08DModCommon
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile

noncomputable section

theorem shl_mul_eq (a w k : ℕ) : a <<< (w * k) = a * (2 ^ w) ^ k := by
  rw [Nat.shiftLeft_eq, pow_mul]

def bindLN {α : Type} : List ℕ → (List ℕ → α) → α
  | [], f => f []
  | x :: xt, f => bindN x fun x => bindLN xt fun xt => f (x :: xt)

theorem bindLN_eq {α : Type} (xs : List ℕ) (f : List ℕ → α) : bindLN xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xt ih => unfold bindLN; rw [bindN_eq, ih]

theorem bindN_elim {x : ℕ} {f : ℕ → Bool} (h : bindN x f = true) :
    ∃ y, y = x ∧ f y = true :=
  ⟨x, rfl, by rwa [bindN_eq] at h⟩

theorem bindN_elim_top {x : ℕ} {f : ℕ → Bool} (h : bindN x f = true) :
    ∃ y, y = x ∧ f y = true :=
  ⟨x, rfl, by rwa [bindN_eq] at h⟩

theorem if_not_false_elim {b k : Bool} (h : (if !b then false else k) = true) :
    b = true ∧ k = true := by cases b; simp at h; exact ⟨rfl, by simpa using h⟩

theorem if_else_false_elim {b k : Bool} (h : (if b then k else false) = true) :
    b = true ∧ k = true := by cases b; simp at h; exact ⟨rfl, by simpa using h⟩

def seqN {α : Type} (dep : ℕ) (x : α) : α :=
  Nat.casesOn (Nat.land dep 0) x fun _ => x

theorem seqN_eq {α : Type} (dep : ℕ) (x : α) : seqN dep x = x := by
  unfold seqN; change Nat.casesOn (dep &&& 0) x _ = x; rw [Nat.and_zero]; rfl

theorem nat_add_cast {M : ℕ} (a b : ℕ) :
    ((Nat.add a b : ℕ) : ZMod M) = (a : ZMod M) + (b : ZMod M) :=
  Nat.cast_add a b

theorem add_cast_congr {M a b : ℕ} {x y : ZMod M}
    (ha : (a : ZMod M) = x) (hb : (b : ZMod M) = y) :
    ((Nat.add a b : ℕ) : ZMod M) = x + y := by
  rw [nat_add_cast, ha, hb]

theorem sub_cast_congr {N M a b : ℕ} {x y : ZMod M}
    (hM : M ∣ 2 ^ N) (ha : (a : ZMod M) = x) (hb : (b : ZMod M) = y) :
    ((sb N a b : ℕ) : ZMod M) = x - y := by
  rw [sb_cast hM, ha, hb]

abbrev AC := @add_cast_congr
abbrev SC := @sub_cast_congr
theorem HR {sz M : ℕ} {r : ℕ → ℕ} {f : ℕ → ZMod M}
    (hr : ∀ c < sz, ((r c : ℕ) : ZMod M) = f c) (c : ℕ) (hc : c < sz := by decide) :
    ((r c : ℕ) : ZMod M) = f c := hr c hc

abbrev M32 : ℕ := (1 <<< 32) - 1
abbrev M63 : ℕ := (1 <<< 63) - 1
abbrev M64 : ℕ := (1 <<< 64) - 1
abbrev M96 : ℕ := (1 <<< 96) - 1
abbrev M112 : ℕ := (1 <<< 112) - 1
abbrev B86 : ℕ := 1 <<< 86

structure RegN where
  il : ℕ
  iu : ℕ
  oHiNeg : ℕ
  oLoNeg : ℕ
  nz : ℕ
  sumLogNz : ℕ

def unpackRegFrom (w d : ℕ) : RegN :=
  bindN (w >>> (Nat.mul 416 (Nat.sub d 39))) fun e =>
  ⟨e &&& M64, (e >>> 64) &&& M64, (e >>> 128) &&& M112, (e >>> 240) &&& M112, (e >>> 352) &&& M32, (e >>> 384) &&& M32⟩

def regOff (s : O08DRegisters.Reg) : O08DScale17Boxes.Box :=
  let lb : O08DScale17Boxes.Box := ⟨2534535 - (R0 : ℤ), 2534535 + 1 - (R0 : ℤ)⟩
  O08DScale17Boxes.times ((B0 : ℤ) * F) (O08DScale17Boxes.add (O08DScale17Boxes.times s.mass lb) ⟨s.ll, s.lu⟩)

def chkRegAgainst (w : ℕ) (f : ℕ → O08DRegisters.Reg) (d : ℕ) : Bool :=
  let s := f d
  let r := unpackRegFrom w d
  let off := regOff s
  decide ((r.il : ℤ) = s.il ∧ (r.iu : ℤ) = s.iu ∧ -(r.oHiNeg : ℤ) = off.hi ∧ -(r.oLoNeg : ℤ) = off.lo ∧ r.nz = s.nz ∧ r.sumLogNz = s.sumLogNz)

theorem centerUse_lo_of_spec {x j : ℕ} {s : O08DRegisters.Reg} {r : RegN} (hj : R0 ≤ j)
    (hspec : (r.il : ℤ) = s.il ∧ (r.iu : ℤ) = s.iu ∧ -(r.oHiNeg : ℤ) = (regOff s).hi ∧ -(r.oLoNeg : ℤ) = (regOff s).lo ∧ r.nz = s.nz ∧ r.sumLogNz = s.sumLogNz) :
    (O08DRegisters.centerUse B0 x j 2534535 s).lo =
      ((Nat.add (Nat.mul x (Nat.mul (Nat.sub j R0) r.il)) r.oHiNeg : ℕ) : ℤ) := by
  obtain ⟨hil, _, hohi, _, _, _⟩ := hspec
  have h0il : (0 : ℤ) ≤ s.il := by rw [← hil]; exact Nat.cast_nonneg _
  have h0x : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg _
  change (O08DScale17Boxes.sub
      (O08DScale17Boxes.times (x : ℤ)
        (O08DScale17Boxes.posProd ⟨(j : ℤ) - R0, (j : ℤ) + 1 - R0⟩ ⟨s.il, s.iu⟩))
      (regOff s)).lo = _
  simp only [O08DScale17Boxes.sub, O08DScale17Boxes.add, O08DScale17Boxes.neg,
    O08DScale17Boxes.posProd, O08DScale17Boxes.times, h0il, h0x, ↓reduceIte]
  rw [← hil, ← hohi]
  have hsub : ((Nat.sub j R0 : ℕ) : ℤ) = (j : ℤ) - (R0 : ℤ) := Nat.cast_sub hj
  change (x : ℤ) * ((r.il : ℤ) * ((j : ℤ) - (R0 : ℤ))) + - -(r.oHiNeg : ℤ) =
    (((x * ((Nat.sub j R0) * r.il) + r.oHiNeg : ℕ)) : ℤ)
  push_cast; rw [hsub]; ring

theorem centerUse_hi_of_spec {x j : ℕ} {s : O08DRegisters.Reg} {r : RegN} (hj : R0 ≤ j)
    (hspec : (r.il : ℤ) = s.il ∧ (r.iu : ℤ) = s.iu ∧ -(r.oHiNeg : ℤ) = (regOff s).hi ∧ -(r.oLoNeg : ℤ) = (regOff s).lo ∧ r.nz = s.nz ∧ r.sumLogNz = s.sumLogNz) :
    (O08DRegisters.centerUse B0 x j 2534535 s).hi =
      ((Nat.add (Nat.mul x (Nat.mul (Nat.sub (Nat.add j 1) R0) r.iu)) r.oLoNeg : ℕ) : ℤ) := by
  obtain ⟨_, hiu, _, holo, _, _⟩ := hspec
  have h0iu : (0 : ℤ) ≤ s.iu := by rw [← hiu]; exact Nat.cast_nonneg _
  have h0x : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg _
  change (O08DScale17Boxes.sub
      (O08DScale17Boxes.times (x : ℤ)
        (O08DScale17Boxes.posProd ⟨(j : ℤ) - R0, (j : ℤ) + 1 - R0⟩ ⟨s.il, s.iu⟩))
      (regOff s)).hi = _
  simp only [O08DScale17Boxes.sub, O08DScale17Boxes.add, O08DScale17Boxes.neg,
    O08DScale17Boxes.posProd, O08DScale17Boxes.times, h0iu, h0x, ↓reduceIte]
  rw [← hiu, ← holo]
  have hsub : ((Nat.sub (Nat.add j 1) R0 : ℕ) : ℤ) = (j : ℤ) + 1 - (R0 : ℤ) := by
    have h1 : (((j + 1 - R0 : ℕ) : ℤ)) = ((j + 1 : ℕ) : ℤ) - (R0 : ℤ) := Nat.cast_sub (by omega)
    push_cast at h1 ⊢; exact h1
  change (x : ℤ) * ((r.iu : ℤ) * ((j : ℤ) + 1 - (R0 : ℤ))) + - -(r.oLoNeg : ℤ) =
    (((x * ((Nat.sub (Nat.add j 1) R0) * r.iu) + r.oLoNeg : ℕ)) : ℤ)
  push_cast; rw [hsub]; ring

def sqrtInit (w : ℕ) : ℕ :=
  bindN ((Nat.add 180000 (Nat.div w 180000)) >>> 1) fun s1 =>
  bindN ((Nat.add s1 (Nat.div w s1)) >>> 1) fun s2 =>
  bindN ((Nat.add s2 (Nat.div w s2)) >>> 1) fun s3 =>
  bindN ((Nat.add s3 (Nat.div w s3)) >>> 1) fun s4 =>
  bindN ((Nat.add s4 (Nat.div w s4)) >>> 1) fun s5 =>
  if Nat.ble (Nat.mul s5 s5) w then s5 else Nat.sub s5 1

def stepSqrt (sq w : ℕ) : ℕ :=
  bindN (if Nat.ble (Nat.mul (Nat.add sq 8) (Nat.add sq 8)) w then Nat.add sq 8 else sq) fun s1 =>
  bindN (if Nat.ble (Nat.mul (Nat.add s1 4) (Nat.add s1 4)) w then Nat.add s1 4 else s1) fun s2 =>
  bindN (if Nat.ble (Nat.mul (Nat.add s2 2) (Nat.add s2 2)) w then Nat.add s2 2 else s2) fun s3 =>
  if Nat.ble (Nat.mul (Nat.add s3 1) (Nat.add s3 1)) w then Nat.add s3 1 else s3

def pickReg (b1 b2 : ℕ) (r0 r1 r2 : RegN) (x : ℕ) : RegN :=
  if Nat.blt x b1 then r0 else if Nat.blt x b2 then r1 else r2

theorem pickReg_eq {w d0 x : ℕ} (hlo : d0 * B0 ≤ x) (hhi : x < (d0 + 3) * B0) :
    pickReg (Nat.mul (Nat.add d0 1) B0) (Nat.mul (Nat.add d0 2) B0)
      (unpackRegFrom w d0) (unpackRegFrom w (Nat.add d0 1)) (unpackRegFrom w (Nat.add d0 2)) x = unpackRegFrom w (x / B0) ∧
    d0 ≤ x / B0 ∧ x / B0 ≤ d0 + 2 := by
  unfold pickReg
  change (if Nat.blt x ((d0 + 1) * B0) = true then unpackRegFrom w d0
    else if Nat.blt x ((d0 + 2) * B0) = true then unpackRegFrom w (d0 + 1)
    else unpackRegFrom w (d0 + 2)) = unpackRegFrom w (x / B0) ∧ d0 ≤ x / B0 ∧ x / B0 ≤ d0 + 2
  by_cases h1 : x < (d0 + 1) * B0
  · have hq : x / B0 = d0 := Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using hlo) (by simpa [Nat.mul_comm] using h1)
    rw [Nat.blt_eq.mpr h1, ite_eq_left rfl, hq]; exact ⟨rfl, le_rfl, by omega⟩
  · have hb1 : Nat.blt x ((d0 + 1) * B0) = false := by
      cases hc : Nat.blt x ((d0 + 1) * B0); rfl; exact absurd (Nat.blt_eq.mp hc) h1
    rw [hb1, ite_eq_right Bool.false_ne_true]
    by_cases h2 : x < (d0 + 2) * B0
    · have hq : x / B0 = d0 + 1 := Nat.div_eq_of_lt_le (by have := Nat.not_lt.mp h1; simpa [Nat.mul_comm] using this) (by simpa [Nat.mul_comm] using h2)
      rw [Nat.blt_eq.mpr h2, ite_eq_left rfl, hq]; exact ⟨rfl, by omega, by omega⟩
    · have hq : x / B0 = d0 + 2 := Nat.div_eq_of_lt_le (by have := Nat.not_lt.mp h2; simpa [Nat.mul_comm] using this) (by simpa [Nat.mul_comm, show d0 + 2 + 1 = d0 + 3 by omega] using hhi)
      have hb2 : Nat.blt x ((d0 + 2) * B0) = false := by
        cases hc : Nat.blt x ((d0 + 2) * B0); rfl; exact absurd (Nat.blt_eq.mp hc) h2
      rw [hb2, ite_eq_right Bool.false_ne_true, hq]; exact ⟨rfl, by omega, le_rfl⟩

def pickReg4 (b1 b2 b3 : ℕ) (r0 r1 r2 r3 : RegN) (x : ℕ) : RegN :=
  if Nat.blt x b1 then r0 else if Nat.blt x b2 then r1 else if Nat.blt x b3 then r2 else r3

theorem pickReg4_eq {w d0 x : ℕ} (hlo : d0 * B0 ≤ x) (hhi : x < (d0 + 4) * B0) :
    pickReg4 (Nat.mul (Nat.add d0 1) B0) (Nat.mul (Nat.add d0 2) B0) (Nat.mul (Nat.add d0 3) B0)
      (unpackRegFrom w d0) (unpackRegFrom w (Nat.add d0 1)) (unpackRegFrom w (Nat.add d0 2)) (unpackRegFrom w (Nat.add d0 3)) x =
    unpackRegFrom w (x / B0) ∧ d0 ≤ x / B0 ∧ x / B0 ≤ d0 + 3 := by
  unfold pickReg4
  change (if Nat.blt x ((d0 + 1) * B0) = true then unpackRegFrom w d0
    else if Nat.blt x ((d0 + 2) * B0) = true then unpackRegFrom w (d0 + 1)
    else if Nat.blt x ((d0 + 3) * B0) = true then unpackRegFrom w (d0 + 2)
    else unpackRegFrom w (d0 + 3)) = unpackRegFrom w (x / B0) ∧ d0 ≤ x / B0 ∧ x / B0 ≤ d0 + 3
  by_cases h1 : x < (d0 + 1) * B0
  · have hq : x / B0 = d0 := Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using hlo) (by simpa [Nat.mul_comm] using h1)
    rw [Nat.blt_eq.mpr h1, ite_eq_left rfl, hq]; exact ⟨rfl, le_rfl, by omega⟩
  · have hb1 : Nat.blt x ((d0 + 1) * B0) = false := by
      cases hc : Nat.blt x ((d0 + 1) * B0); rfl; exact absurd (Nat.blt_eq.mp hc) h1
    rw [hb1, ite_eq_right Bool.false_ne_true]
    by_cases h2 : x < (d0 + 2) * B0
    · have hq : x / B0 = d0 + 1 := Nat.div_eq_of_lt_le (by have := Nat.not_lt.mp h1; simpa [Nat.mul_comm] using this) (by simpa [Nat.mul_comm] using h2)
      rw [Nat.blt_eq.mpr h2, ite_eq_left rfl, hq]; exact ⟨rfl, by omega, by omega⟩
    · have hb2 : Nat.blt x ((d0 + 2) * B0) = false := by
        cases hc : Nat.blt x ((d0 + 2) * B0); rfl; exact absurd (Nat.blt_eq.mp hc) h2
      rw [hb2, ite_eq_right Bool.false_ne_true]
      by_cases h3 : x < (d0 + 3) * B0
      · have hq : x / B0 = d0 + 2 := Nat.div_eq_of_lt_le (by have := Nat.not_lt.mp h2; simpa [Nat.mul_comm] using this) (by simpa [Nat.mul_comm] using h3)
        rw [Nat.blt_eq.mpr h3, ite_eq_left rfl, hq]; exact ⟨rfl, by omega, by omega⟩
      · have hb3 : Nat.blt x ((d0 + 3) * B0) = false := by
          cases hc : Nat.blt x ((d0 + 3) * B0); rfl; exact absurd (Nat.blt_eq.mp hc) h3
        have hq : x / B0 = d0 + 3 := Nat.div_eq_of_lt_le (by have := Nat.not_lt.mp h3; simpa [Nat.mul_comm] using this) (by simpa [Nat.mul_comm, show d0 + 3 + 1 = d0 + 4 by omega] using hhi)
        rw [hb3, ite_eq_right Bool.false_ne_true, hq]; exact ⟨rfl, by omega, le_rfl⟩

theorem mul_ones_eq_packed (m a : ℕ) : a * ones 96 m = packed 96 m (fun _ => a) := by
  rw [ones_eq 96 m (by decide)]; unfold packed O08DWords.word
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

def regW39 : ℕ := O08DModData.baseRegW39

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem regW39_ok : allRange 9 367 39 (chkRegAgainst regW39 O08DRegisters.regFast) = true := by decide +kernel

theorem regW39_spec {d : ℕ} (hd1 : 39 ≤ d) (hd2 : d ≤ 405) :
    let s := O08DRegisters.record d
    let r := unpackRegFrom regW39 d
    (r.il : ℤ) = s.il ∧ (r.iu : ℤ) = s.iu ∧ -(r.oHiNeg : ℤ) = (regOff s).hi ∧ -(r.oLoNeg : ℤ) = (regOff s).lo ∧ r.nz = s.nz ∧ r.sumLogNz = s.sumLogNz := by
  have h := (allRange_eq 9 367 39 _ (by decide)).mp regW39_ok (d - 39) (by omega)
  have heq : 39 + (d - 39) = d := by omega
  rw [heq] at h; unfold chkRegAgainst at h
  rw [decide_eq_true_eq, O08DRegisters.regFast_eq (by omega)] at h; exact h

def okLoOne (scale shMul qMulV cMulV E E0 phi v sq cLo nzL sumLogL jL linL : ℕ) : Bool :=
  let fwq := Nat.mul FW qMulV
  let D := Nat.mul fwq shMul
  let c1 := Nat.mul (420 * scale * R0) fwq
  let c3 := Nat.mul (420 * scale * phiWheel) cMulV
  let J := Nat.mul shMul (Nat.add jL 1)
  let sv := Nat.mul (Nat.sub E E0) (Nat.add (Nat.mul nzL jb0) sumLogL)
  Nat.ble
    (Nat.add (Nat.add (Nat.mul c1 v) (Nat.mul (Nat.mul (Nat.mul 420 fwq) phi) (Nat.mul (Nat.mul nzL (2 * E)) J))) (Nat.mul D B86))
    (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul (4 * c1) phi) sq) (Nat.mul c3 cLo)) (Nat.mul (Nat.mul (Nat.mul (420 * scale) fwq) phi) sv)) (Nat.mul D linL))

def okHiOne (scale shMul qMulV cMulV E E0 phi w sq cHi nzU sumLogU jU linH : ℕ) : Bool :=
  let fwq := Nat.mul FW qMulV
  let D := Nat.mul fwq shMul
  let c1 := Nat.mul (420 * scale * R0) fwq
  let c3 := Nat.mul (420 * scale * phiWheel) cMulV
  let J := Nat.mul shMul (Nat.add jU 1)
  let sv := Nat.mul (Nat.sub E E0) (Nat.add (Nat.mul nzU jb0) sumLogU)
  Nat.ble
    (Nat.add (Nat.add (Nat.mul D linH) (Nat.mul c3 cHi)) (Nat.mul (Nat.mul (Nat.mul 420 fwq) phi) (Nat.mul (Nat.add (Nat.mul nzU (2 * E)) 9) J)))
    (Nat.add (Nat.add (Nat.add (Nat.mul c1 w) (Nat.mul (Nat.mul (4 * c1) phi) sq)) (Nat.mul (Nat.mul (Nat.mul (420 * scale) fwq) phi) sv)) (Nat.mul D B86))

theorem okLoOne_arith {scale shMul q qMulV cMulV E E0 phi jL nzL sumLogL u l cLo linL : ℕ}
    (hsh : 0 < shMul) (hphi : q.totient = phi) (hqM : O08DIntegerNode.qMul q = qMulV) (hcM : O08DIntegerNode.cMul q = cMulV)
    (hqMp : 0 < qMulV)
    (hok : okLoOne scale shMul qMulV cMulV E E0 phi (min u (10 ^ 11)) (Nat.sqrt (max l (10 ^ 10))) cLo nzL sumLogL jL linL = true) :
    targetLo scale shMul q E E0 jL nzL sumLogL u l (cLo : ℤ) ≤ (linL : ℤ) - (2 ^ 86 : ℤ) := by
  unfold okLoOne at hok; rw [Nat.ble_eq] at hok
  have hz : (((Nat.add (Nat.add (Nat.mul (Nat.mul (420 * scale * R0) (Nat.mul FW qMulV)) (min u (10 ^ 11)))
      (Nat.mul (Nat.mul (Nat.mul 420 (Nat.mul FW qMulV)) phi) (Nat.mul (Nat.mul nzL (2 * E)) (Nat.mul shMul (Nat.add jL 1)))))
      (Nat.mul (Nat.mul (Nat.mul FW qMulV) shMul) B86) : ℕ) : ℤ)) ≤
      (((Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul (4 * Nat.mul (420 * scale * R0) (Nat.mul FW qMulV)) phi) (Nat.sqrt (max l (10 ^ 10))))
        (Nat.mul (Nat.mul (420 * scale * phiWheel) cMulV) cLo))
        (Nat.mul (Nat.mul (Nat.mul (420 * scale) (Nat.mul FW qMulV)) phi) (Nat.mul (Nat.sub E E0) (Nat.add (Nat.mul nzL jb0) sumLogL))))
        (Nat.mul (Nat.mul (Nat.mul FW qMulV) shMul) linL) : ℕ) : ℤ)) := by exact_mod_cast hok
  unfold targetLo FWq; rw [hphi, hqM, hcM]
  set fwqZ : ℤ := ((FW * qMulV : ℕ) : ℤ)
  set DZ : ℤ := fwqZ * (shMul : ℤ)
  have hD : (0 : ℤ) < DZ := by
    dsimp only [DZ, fwqZ]; have : 0 < FW := by decide
    have : 0 < FW * qMulV := Nat.mul_pos this hqMp
    positivity
  set num : ℤ := 420 * (scale : ℤ) * R0 * fwqZ * (min u (10 ^ 11) : ℕ)
      - 4 * (Nat.sqrt (max l (10 ^ 10)) : ℤ) * 420 * (scale : ℤ) * R0 * fwqZ * phi
      - 420 * (scale : ℤ) * phiWheel * (cMulV : ℤ) * (cLo : ℤ)
      + (420 * fwqZ * phi * nzL * (2 * E) * ((shMul * (jL + 1) : ℕ) : ℤ)
         - 420 * (scale : ℤ) * fwqZ * phi * (((E - E0) * (nzL * jb0 + sumLogL) : ℕ) : ℤ))
  have hnum : num ≤ DZ * ((linL : ℤ) - (2 ^ 86 : ℤ)) := by
    have hB86 : ((B86 : ℕ) : ℤ) = (2 ^ 86 : ℤ) := by decide
    dsimp only [num, DZ, fwqZ] at hz ⊢
    change (((420 * scale * R0) * (FW * qMulV) * min u (10 ^ 11) +
        (420 * (FW * qMulV) * phi) * (nzL * (2 * E) * (shMul * (jL + 1))) +
        ((FW * qMulV) * shMul) * B86 : ℕ) : ℤ) ≤
      (((4 * ((420 * scale * R0) * (FW * qMulV)) * phi) * Nat.sqrt (max l (10 ^ 10)) +
        ((420 * scale * phiWheel) * cMulV) * cLo +
        ((420 * scale) * (FW * qMulV) * phi) * ((E - E0) * (nzL * jb0 + sumLogL)) +
        ((FW * qMulV) * shMul) * linL : ℕ) : ℤ) at hz
    simp only [Nat.cast_add, Nat.cast_mul, hB86] at hz
    push_cast at hz ⊢; linarith only [hz]
  change (num + DZ - 1) / DZ ≤ (linL : ℤ) - (2 ^ 86 : ℤ)
  have hdiv := Int.ediv_le_ediv hD (by linarith only [hnum] : num + DZ - 1 ≤ DZ * ((linL : ℤ) - (2 ^ 86 : ℤ)) + (DZ - 1))
  have hrhs : (DZ * ((linL : ℤ) - (2 ^ 86 : ℤ)) + (DZ - 1)) / DZ = (linL : ℤ) - (2 ^ 86 : ℤ) := by
    rw [Int.mul_add_ediv_left _ _ hD.ne', Int.ediv_eq_zero_of_lt (by linarith only [hD]) (by linarith only [hD]), add_zero]
  rwa [hrhs] at hdiv

theorem okHiOne_arith {scale shMul q qMulV cMulV E E0 phi jU nzU sumLogU l cHi linH : ℕ}
    (hsh : 0 < shMul) (hphi : q.totient = phi) (hqM : O08DIntegerNode.qMul q = qMulV) (hcM : O08DIntegerNode.cMul q = cMulV)
    (hqMp : 0 < qMulV)
    (hok : okHiOne scale shMul qMulV cMulV E E0 phi (max l (10 ^ 10)) (Nat.sqrt (max l (10 ^ 10))) cHi nzU sumLogU jU linH = true) :
    (linH : ℤ) - (2 ^ 86 : ℤ) ≤ targetHi scale shMul q E E0 jU nzU sumLogU l (cHi : ℤ) := by
  unfold okHiOne at hok; rw [Nat.ble_eq] at hok
  have hz : (((Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul FW qMulV) shMul) linH)
      (Nat.mul (Nat.mul (420 * scale * phiWheel) cMulV) cHi))
      (Nat.mul (Nat.mul (Nat.mul 420 (Nat.mul FW qMulV)) phi) (Nat.mul (Nat.add (Nat.mul nzU (2 * E)) 9) (Nat.mul shMul (Nat.add jU 1)))) : ℕ) : ℤ)) ≤
      (((Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul (420 * scale * R0) (Nat.mul FW qMulV)) (max l (10 ^ 10)))
        (Nat.mul (Nat.mul (4 * Nat.mul (420 * scale * R0) (Nat.mul FW qMulV)) phi) (Nat.sqrt (max l (10 ^ 10)))))
        (Nat.mul (Nat.mul (Nat.mul (420 * scale) (Nat.mul FW qMulV)) phi) (Nat.mul (Nat.sub E E0) (Nat.add (Nat.mul nzU jb0) sumLogU))))
        (Nat.mul (Nat.mul (Nat.mul FW qMulV) shMul) B86) : ℕ) : ℤ)) := by exact_mod_cast hok
  unfold targetHi FWq; rw [hphi, hqM, hcM]
  set fwqZ : ℤ := ((FW * qMulV : ℕ) : ℤ)
  set DZ : ℤ := fwqZ * (shMul : ℤ)
  have hD : (0 : ℤ) < DZ := by
    dsimp only [DZ, fwqZ]; have : 0 < FW := by decide
    have : 0 < FW * qMulV := Nat.mul_pos this hqMp
    positivity
  set num : ℤ := 420 * (scale : ℤ) * R0 * fwqZ * (max l (10 ^ 10) : ℕ)
      + 4 * (Nat.sqrt (max l (10 ^ 10)) : ℤ) * 420 * (scale : ℤ) * R0 * fwqZ * phi
      - 420 * (scale : ℤ) * phiWheel * (cMulV : ℤ) * (cHi : ℤ)
      - (420 * fwqZ * phi * (nzU * (2 * E) + 9) * ((shMul * (jU + 1) : ℕ) : ℤ)
         - 420 * (scale : ℤ) * fwqZ * phi * (((E - E0) * (nzU * jb0 + sumLogU) : ℕ) : ℤ))
  have hnum : DZ * ((linH : ℤ) - (2 ^ 86 : ℤ)) ≤ num := by
    have hB86 : ((B86 : ℕ) : ℤ) = (2 ^ 86 : ℤ) := by decide
    dsimp only [num, DZ, fwqZ] at hz ⊢
    change ((((FW * qMulV) * shMul) * linH +
        ((420 * scale * phiWheel) * cMulV) * cHi +
        (420 * (FW * qMulV) * phi) * ((nzU * (2 * E) + 9) * (shMul * (jU + 1))) : ℕ) : ℤ) ≤
      (((420 * scale * R0) * (FW * qMulV) * max l (10 ^ 10) +
        (4 * ((420 * scale * R0) * (FW * qMulV)) * phi) * Nat.sqrt (max l (10 ^ 10)) +
        ((420 * scale) * (FW * qMulV) * phi) * ((E - E0) * (nzU * jb0 + sumLogU)) +
        ((FW * qMulV) * shMul) * B86 : ℕ) : ℤ) at hz
    simp only [Nat.cast_add, Nat.cast_mul, hB86] at hz
    push_cast at hz ⊢; linarith only [hz]
  change (linH : ℤ) - (2 ^ 86 : ℤ) ≤ num / DZ
  have hdiv := Int.ediv_le_ediv hD hnum
  rwa [Int.mul_ediv_cancel_left _ hD.ne'] at hdiv

def linBlk (linW b r : ℕ) : ℕ :=
  let e := linW >>> (Nat.mul 160 b)
  let a := e &&& M96
  let d := (e >>> 96) &&& M63
  let neg := (e >>> 159) &&& 1
  if neg == 0 then Nat.add a (Nat.mul d r) else Nat.sub a (Nat.mul d r)

def linAt (linL nLin linW lastV k : ℕ) : ℕ :=
  if k < nLin then linBlk linW (k / linL) (k % linL) else lastV

def blkFit (linL nLin linW b : ℕ) : Bool :=
  bindN (linW >>> (Nat.mul 160 b)) fun e =>
  bindN (e &&& M96) fun a =>
  bindN ((e >>> 96) &&& M63) fun d =>
  let neg := (e >>> 159) &&& 1
  let m := min linL (Nat.sub nLin (Nat.mul b linL))
  if neg == 0 then Nat.blt (Nat.add a (Nat.mul d (Nat.sub m 1))) O08DCompare.half
  else Nat.ble (Nat.mul d (Nat.sub m 1)) a && Nat.blt a O08DCompare.half

def ramp96 (ramp_d n : ℕ) : ℕ := packTree 96 ramp_d n 0 id

def blkWord (linL nLin ramp_d onesL rampL linW : ℕ) (b : ℕ) : ℕ :=
  bindN (linW >>> (Nat.mul 160 b)) fun e =>
  bindN (e &&& M96) fun a =>
  bindN ((e >>> 96) &&& M63) fun d =>
  let neg := (e >>> 159) &&& 1
  let m := min linL (Nat.sub nLin (Nat.mul b linL))
  if m == linL then
    if neg == 0 then Nat.add (Nat.mul a onesL) (Nat.mul d rampL)
    else Nat.sub (Nat.mul a onesL) (Nat.mul d rampL)
  else
    bindN (ones 96 m) fun om =>
    bindN (ramp96 ramp_d m) fun rm =>
    if neg == 0 then Nat.add (Nat.mul a om) (Nat.mul d rm)
    else Nat.sub (Nat.mul a om) (Nat.mul d rm)

def buildLinTab (linL nLin nBlks d_blks ramp_d linW lastV : ℕ) : ℕ :=
  bindN (ones 96 linL) fun onesL =>
  bindN (ramp96 ramp_d linL) fun rampL =>
  Nat.add (packTree (96 * linL) d_blks nBlks 0 (blkWord linL nLin ramp_d onesL rampL linW)) (lastV <<< (96 * nLin))

theorem mul_ramp_eq_packed {ramp_d m : ℕ} (hm : m ≤ 2 ^ ramp_d) (d : ℕ) :
    d * ramp96 ramp_d m = packed 96 m (fun r => d * r) := by
  unfold ramp96
  rw [packTree_eq 96 ramp_d m 0 id hm]
  unfold packed O08DWords.word; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp [mul_assoc]

theorem lin_pack_add {ramp_d m : ℕ} (hm : m ≤ 2 ^ ramp_d) (a d : ℕ) :
    Nat.add (Nat.mul a (ones 96 m)) (Nat.mul d (ramp96 ramp_d m)) = packed 96 m (fun r => Nat.add a (Nat.mul d r)) := by
  change a * ones 96 m + d * ramp96 ramp_d m = packed 96 m (fun r => a + d * r)
  rw [mul_ones_eq_packed, mul_ramp_eq_packed hm, pack_add]

theorem lin_pack_sub {ramp_d m : ℕ} (hm : m ≤ 2 ^ ramp_d) {a d : ℕ} (hle : ∀ r < m, d * r ≤ a) :
    Nat.sub (Nat.mul a (ones 96 m)) (Nat.mul d (ramp96 ramp_d m)) = packed 96 m (fun r => Nat.sub a (Nat.mul d r)) := by
  change a * ones 96 m - d * ramp96 ramp_d m = packed 96 m (fun r => a - d * r)
  apply Eq.symm; apply Nat.eq_sub_of_add_eq
  rw [mul_ramp_eq_packed hm, pack_add, mul_ones_eq_packed]
  apply same_pack; intro r hr; exact Nat.sub_add_cancel (hle r hr)

theorem blkFit_spec {linL nLin ramp_d linW b : ℕ} (hLd : linL ≤ 2 ^ ramp_d) (hf : blkFit linL nLin linW b = true) :
    let m := min linL (Nat.sub nLin (Nat.mul b linL))
    (∀ r < m, linBlk linW b r < O08DCompare.half) ∧
    blkWord linL nLin ramp_d (ones 96 linL) (ramp96 ramp_d linL) linW b = packed 96 m (fun r => linBlk linW b r) := by
  unfold blkFit at hf; simp only [bindN_eq] at hf
  set e := linW >>> (Nat.mul 160 b)
  set a := e &&& M96; set d := (e >>> 96) &&& M63; set neg := (e >>> 159) &&& 1
  set m := min linL (Nat.sub nLin (Nat.mul b linL))
  have hm_le : m ≤ 2 ^ ramp_d := (Nat.min_le_left _ _).trans hLd
  have hblk_rw : blkWord linL nLin ramp_d (ones 96 linL) (ramp96 ramp_d linL) linW b =
      if neg == 0 then Nat.add (Nat.mul a (ones 96 m)) (Nat.mul d (ramp96 ramp_d m))
      else Nat.sub (Nat.mul a (ones 96 m)) (Nat.mul d (ramp96 ramp_d m)) := by
    unfold blkWord; simp only [bindN_eq]
    change (if (m == linL) = true then
        if (neg == 0) = true then Nat.add (Nat.mul a (ones 96 linL)) (Nat.mul d (ramp96 ramp_d linL))
        else Nat.sub (Nat.mul a (ones 96 linL)) (Nat.mul d (ramp96 ramp_d linL))
      else
        if (neg == 0) = true then Nat.add (Nat.mul a (ones 96 m)) (Nat.mul d (ramp96 ramp_d m))
        else Nat.sub (Nat.mul a (ones 96 m)) (Nat.mul d (ramp96 ramp_d m))) = _
    by_cases hml : m = linL
    · rw [hml, ite_eq_left (by simp)]
    · rw [ite_eq_right (by simp [hml])]
  rw [hblk_rw]
  by_cases hn0 : (neg == 0) = true
  · simp only [hn0, ↓reduceIte, Nat.blt_eq] at hf ⊢
    change a + d * (m - 1) < O08DCompare.half at hf
    refine ⟨fun r hr => ?_, ?_⟩
    · unfold linBlk
      change (if neg == 0 then Nat.add a (Nat.mul d r) else Nat.sub a (Nat.mul d r)) < O08DCompare.half
      rw [ite_eq_left hn0]
      have hdm : d * r ≤ d * (m - 1) := Nat.mul_le_mul_left d (by omega)
      change a + d * r < O08DCompare.half; omega
    · rw [lin_pack_add hm_le]; apply same_pack; intro r _
      unfold linBlk; rw [ite_eq_left hn0]
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hf ⊢
    obtain ⟨hdle, halt⟩ := hf; change d * (m - 1) ≤ a at hdle
    have hle_all : ∀ r < m, d * r ≤ a := fun r hr => (Nat.mul_le_mul_left d (by omega : r ≤ m - 1)).trans hdle
    refine ⟨fun r hr => ?_, ?_⟩
    · unfold linBlk
      change (if neg == 0 then Nat.add a (Nat.mul d r) else Nat.sub a (Nat.mul d r)) < O08DCompare.half
      rw [ite_eq_right hn0]; change a - d * r < O08DCompare.half; omega
    · rw [lin_pack_sub hm_le hle_all]; apply same_pack; intro r _
      unfold linBlk; rw [ite_eq_right hn0]

theorem blkFit_lt_half {linL nLin linW b : ℕ} (hf : blkFit linL nLin linW b = true) :
    ∀ r < min linL (Nat.sub nLin (Nat.mul b linL)), linBlk linW b r < O08DCompare.half := by
  unfold blkFit at hf; simp only [bindN_eq] at hf
  set e := linW >>> (Nat.mul 160 b)
  set a := e &&& M96; set d := (e >>> 96) &&& M63; set neg := (e >>> 159) &&& 1
  set m := min linL (Nat.sub nLin (Nat.mul b linL))
  intro r hr
  unfold linBlk
  change (if neg == 0 then Nat.add a (Nat.mul d r) else Nat.sub a (Nat.mul d r)) < O08DCompare.half
  by_cases hn0 : (neg == 0) = true
  · simp only [hn0, ↓reduceIte, Nat.blt_eq] at hf ⊢
    have hdm : d * r ≤ d * (m - 1) := Nat.mul_le_mul_left d (by omega)
    change a + d * (m - 1) < O08DCompare.half at hf; change a + d * r < O08DCompare.half; omega
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hf ⊢
    change a - d * r < O08DCompare.half; omega

theorem packed_blocks_eq {linL nLin nBlks : ℕ} (hL : 0 < linL) (hBn : (nBlks - 1) * linL < nLin) (linW : ℕ) :
    ∀ B ≤ nBlks,
      packed (96 * linL) B (fun b => packed 96 (min linL (nLin - b * linL)) (fun r => linBlk linW b r)) =
      packed 96 (min (B * linL) nLin) (fun k => linBlk linW (k / linL) (k % linL))
  | 0, _ => by unfold packed O08DWords.word; simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul, Nat.zero_min]
  | B + 1, hB => by
    have hBL : B * linL < nLin := lt_of_le_of_lt (Nat.mul_le_mul_right linL (by omega : B ≤ nBlks - 1)) hBn
    have hminB : min (B * linL) nLin = B * linL := Nat.min_eq_left hBL.le
    have hminS : min ((B + 1) * linL) nLin = B * linL + min linL (nLin - B * linL) := by
      have : (B + 1) * linL = B * linL + linL := by ring
      rw [this]; omega
    have ih := packed_blocks_eq hL hBn linW B (by omega)
    rw [hminB] at ih
    rw [hminS, packed_split 96 (B * linL) (min linL (nLin - B * linL)), ← ih]
    unfold packed O08DWords.word; rw [Finset.sum_range_succ]
    apply congrArg (fun z => (∑ x ∈ range B, (∑ i ∈ range (min linL (nLin - x * linL)), linBlk linW x i * (2 ^ 96) ^ i) * (2 ^ (96 * linL)) ^ x) + z)
    rw [pow_mul, ← pow_mul, Nat.mul_comm linL B]
    apply congrArg (fun z => z * (2 ^ 96) ^ (B * linL))
    apply Finset.sum_congr rfl; intro r hr; dsimp only
    have hrL : r < linL := lt_of_lt_of_le (mem_range.mp hr) (Nat.min_le_left _ _)
    have hdiv : (B * linL + r) / linL = B := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hrL, Nat.zero_add]
    have hmod : (B * linL + r) % linL = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrL]
    rw [hdiv, hmod]

theorem buildLinTab_eq {linL nLin nBlks d_blks ramp_d nd linW lastV : ℕ}
    (hL : 0 < linL) (hLd : linL ≤ 2 ^ ramp_d) (hBd : nBlks ≤ 2 ^ d_blks)
    (hBn : (nBlks - 1) * linL < nLin) (hcov : nLin ≤ nBlks * linL) (hnd : nd - 1 = nLin + 1)
    (hfit : ∀ b < nBlks, blkFit linL nLin linW b = true) :
    buildLinTab linL nLin nBlks d_blks ramp_d linW lastV = packed 96 (nd - 1) (linAt linL nLin linW lastV) := by
  unfold buildLinTab; simp only [bindN_eq]
  rw [packTree_eq (96 * linL) d_blks nBlks 0 _ hBd]
  have h1 : packed (96 * linL) nBlks (fun b => blkWord linL nLin ramp_d (ones 96 linL) (ramp96 ramp_d linL) linW (0 + b)) =
      packed (96 * linL) nBlks (fun b => packed 96 (min linL (nLin - b * linL)) (fun r => linBlk linW b r)) := by
    apply same_pack; intro b hb; rw [Nat.zero_add]; exact (blkFit_spec hLd (hfit b hb)).2
  rw [h1, packed_blocks_eq hL hBn linW nBlks le_rfl, Nat.min_eq_right hcov, hnd, packed_split 96 nLin 1]
  have hfirst : packed 96 nLin (fun k => linBlk linW (k / linL) (k % linL)) = packed 96 nLin (linAt linL nLin linW lastV) := by
    apply same_pack; intro k hk; unfold linAt; rw [ite_eq_left hk]
  have hlast : packed 96 1 (fun i => linAt linL nLin linW lastV (nLin + i)) = lastV := by
    unfold packed O08DWords.word linAt; simp
  rw [hfirst, hlast]; change packed 96 nLin (linAt linL nLin linW lastV) + lastV <<< (96 * nLin) = _
  rw [shl_mul_eq]

theorem linAt_lt_half {linL nLin nBlks nd linW lastV : ℕ}
    (hL : 0 < linL) (hcov : nLin ≤ nBlks * linL)
    (hfit : ∀ b < nBlks, blkFit linL nLin linW b = true) (hlast : lastV < O08DCompare.half)
    {k : ℕ} (_hk : k < nd - 1) : linAt linL nLin linW lastV k < O08DCompare.half := by
  unfold linAt
  by_cases hkl : k < nLin
  · rw [ite_eq_left hkl]
    have hb : k / linL < nBlks := (Nat.div_lt_iff_lt_mul hL).mpr (lt_of_lt_of_le hkl hcov)
    have hr : k % linL < min linL (Nat.sub nLin (Nat.mul (k / linL) linL)) := by
      have h1 : k % linL < linL := Nat.mod_lt k hL
      have h2 : (k / linL) * linL + k % linL = k := by
        have := Nat.div_add_mod k linL; rw [Nat.mul_comm] at this; exact this
      change k % linL < min linL (nLin - (k / linL) * linL); omega
    exact blkFit_lt_half (hfit (k / linL) hb) (k % linL) hr
  · rw [ite_eq_right hkl]; exact hlast

theorem interval_of_allLe_bound {s shMul q E E0 a nd : ℕ}
    {xNode jNode nzNode sumLogNode : ℕ → ℕ} {cNode : ℕ → O08DScale17Boxes.Box} {shLo shHi : ℕ → ℤ}
    {fLo fHi : ℕ → ℕ}
    (hs : 0 < s) (hsh : 0 < shMul) (hq : 0 < q) (h2 : 2 ≤ nd)
    (hstart : xNode 0 ≤ 10 ^ 10) (hend : 10 ^ 11 ≤ xNode (nd - 1))
    (hsound : ∀ k < nd,
      O08DScale17Boxes.Contains
        (O08DIntegerNode.boxWith s shMul q E E0 (jNode k) (nzNode k) (sumLogNode k) (shLo k) (shHi k) (cNode k))
        ((O08DIntegerNode.den s q : ℝ) * O08DIntegerNode.psi q a (xNode k)))
    (habs : ∀ k < nd, |(q.totient : ℤ) * shLo k| < (2 ^ 86 : ℤ) ∧ |(q.totient : ℤ) * shHi k| < (2 ^ 86 : ℤ))
    (hloHalf : ∀ k < nd - 1, fLo k < O08DCompare.half)
    (hhiHalf : ∀ k < nd - 1, fHi k < O08DCompare.half)
    (hloBnd : ∀ k < nd - 1,
      O08DIntegerNode.targetLo s shMul q E E0 (jNode k) (nzNode k) (sumLogNode k)
        (xNode (k + 1)) (xNode k) (cNode k).lo ≤ (fLo k : ℤ) - (2 ^ 86 : ℤ))
    (hhiBnd : ∀ k < nd - 1,
      (fHi k : ℤ) - (2 ^ 86 : ℤ) ≤
      O08DIntegerNode.targetHi s shMul q E E0 (jNode (k + 1)) (nzNode (k + 1)) (sumLogNode (k + 1))
        (xNode k) (cNode (k + 1)).hi)
    {loTab hiTab shLoW shHiW : ℕ}
    (hloTab : loTab = packed 96 (nd - 1) fLo)
    (hhiTab : hiTab = packed 96 (nd - 1) fHi)
    (hshLoW : shLoW = packed 96 nd (fun k => ((q.totient : ℤ) * shLo k + (2 ^ 86 : ℤ)).toNat))
    (hshHiW : shHiW = packed 96 nd (fun k => ((q.totient : ℤ) * shHi k + (2 ^ 86 : ℤ)).toNat))
    (hLo : O08DCompare.allLe (nd - 1) loTab (md (96 * (nd - 1)) shLoW) = true)
    (hHi : O08DCompare.allLe (nd - 1) (shHiW >>> 96) hiTab = true)
    {x : ℕ} (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |O08DIntegerNode.psi q a x - (x : ℝ) / (q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  have h1 : 1 ≤ nd := by omega
  obtain ⟨k, hk, hlx, hxu⟩ := exists_node_bracket h2 (hstart.trans hx10) (hx11.trans hend)
  have hshLoFit : Fits 96 nd (fun i => ((q.totient : ℤ) * shLo i + (2 ^ 86 : ℤ)).toNat) := fun i hi => by
    have := abs_lt.mp (habs i hi).1; dsimp only; omega
  have hshHiFit : Fits 96 nd (fun i => ((q.totient : ℤ) * shHi i + (2 ^ 86 : ℤ)).toNat) := fun i hi => by
    have := abs_lt.mp (habs i hi).2; dsimp only; omega
  have hshLoHalf : ∀ i < nd - 1, ((q.totient : ℤ) * shLo i + (2 ^ 86 : ℤ)).toNat < O08DCompare.half := fun i hi => by
    have := abs_lt.mp (habs i (by omega)).1; change _ < 2 ^ 95; omega
  have hshHiHalf : ∀ i < nd - 1, ((q.totient : ℤ) * shHi (i + 1) + (2 ^ 86 : ℤ)).toNat < O08DCompare.half := fun i hi => by
    have := abs_lt.mp (habs (i + 1) (by omega)).2; change _ < 2 ^ 95; omega
  rw [hloTab, hshLoW, packed_trunc_96 h1 _ hshLoFit] at hLo
  rw [hhiTab, hshHiW, packed_tail_96 h1 _ hshHiFit] at hHi
  have hlo_k := O08DCompare.of_allLe hloHalf hshLoHalf hLo hk
  have hhi_k := O08DCompare.of_allLe hshHiHalf hhiHalf hHi hk
  have h1L := abs_lt.mp (habs k (by omega)).1
  have h1H := abs_lt.mp (habs (k + 1) (by omega)).2
  have hTLo : O08DIntegerNode.targetLo s shMul q E E0 (jNode k) (nzNode k) (sumLogNode k)
      (xNode (k + 1)) (xNode k) (cNode k).lo ≤ (q.totient : ℤ) * shLo k := by
    have hb := hloBnd k hk
    have hle : (fLo k : ℤ) ≤ (q.totient : ℤ) * shLo k + (2 ^ 86 : ℤ) := by omega
    linarith
  have hTHi : (q.totient : ℤ) * shHi (k + 1) ≤
      O08DIntegerNode.targetHi s shMul q E E0 (jNode (k + 1)) (nzNode (k + 1)) (sumLogNode (k + 1))
        (xNode k) (cNode (k + 1)).hi := by
    have hb := hhiBnd k hk
    have hle : (q.totient : ℤ) * shHi (k + 1) + (2 ^ 86 : ℤ) ≤ (fHi k : ℤ) := by omega
    linarith
  exact O08DIntegerNode.interpolate_int hs hsh hq hlx hxu hx10 hx11 (hsound k (by omega)).1 (hsound (k + 1) (by omega)).2 hTLo hTHi

theorem interval_of_pointwise_bound {s shMul q E E0 a nd : ℕ}
    {xNode jNode nzNode sumLogNode : ℕ → ℕ} {cNode : ℕ → O08DScale17Boxes.Box} {shLo shHi : ℕ → ℤ}
    {fLo fHi : ℕ → ℕ}
    (hs : 0 < s) (hsh : 0 < shMul) (hq : 0 < q) (h2 : 2 ≤ nd)
    (hstart : xNode 0 ≤ 10 ^ 10) (hend : 10 ^ 11 ≤ xNode (nd - 1))
    (hsound : ∀ k < nd,
      O08DScale17Boxes.Contains
        (O08DIntegerNode.boxWith s shMul q E E0 (jNode k) (nzNode k) (sumLogNode k) (shLo k) (shHi k) (cNode k))
        ((O08DIntegerNode.den s q : ℝ) * O08DIntegerNode.psi q a (xNode k)))
    (habs : ∀ k < nd, |(q.totient : ℤ) * shLo k| < (2 ^ 86 : ℤ) ∧ |(q.totient : ℤ) * shHi k| < (2 ^ 86 : ℤ))
    (hloBnd : ∀ k < nd - 1,
      O08DIntegerNode.targetLo s shMul q E E0 (jNode k) (nzNode k) (sumLogNode k)
        (xNode (k + 1)) (xNode k) (cNode k).lo ≤ (fLo k : ℤ) - (2 ^ 86 : ℤ))
    (hhiBnd : ∀ k < nd - 1,
      (fHi k : ℤ) - (2 ^ 86 : ℤ) ≤
      O08DIntegerNode.targetHi s shMul q E E0 (jNode (k + 1)) (nzNode (k + 1)) (sumLogNode (k + 1))
        (xNode k) (cNode (k + 1)).hi)
    (hLoPt : ∀ k < nd - 1, fLo k ≤ ((q.totient : ℤ) * shLo k + (2 ^ 86 : ℤ)).toNat)
    (hHiPt : ∀ k < nd - 1, ((q.totient : ℤ) * shHi (k + 1) + (2 ^ 86 : ℤ)).toNat ≤ fHi k)
    {x : ℕ} (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |O08DIntegerNode.psi q a x - (x : ℝ) / (q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨k, hk, hlx, hxu⟩ := exists_node_bracket h2 (hstart.trans hx10) (hx11.trans hend)
  have hlo_k := hLoPt k hk
  have hhi_k := hHiPt k hk
  have h1L := abs_lt.mp (habs k (by omega)).1
  have h1H := abs_lt.mp (habs (k + 1) (by omega)).2
  have hTLo : O08DIntegerNode.targetLo s shMul q E E0 (jNode k) (nzNode k) (sumLogNode k)
      (xNode (k + 1)) (xNode k) (cNode k).lo ≤ (q.totient : ℤ) * shLo k := by
    have hb := hloBnd k hk
    have hle : (fLo k : ℤ) ≤ (q.totient : ℤ) * shLo k + (2 ^ 86 : ℤ) := by omega
    linarith
  have hTHi : (q.totient : ℤ) * shHi (k + 1) ≤
      O08DIntegerNode.targetHi s shMul q E E0 (jNode (k + 1)) (nzNode (k + 1)) (sumLogNode (k + 1))
        (xNode k) (cNode (k + 1)).hi := by
    have hb := hhiBnd k hk
    have hle : (q.totient : ℤ) * shHi (k + 1) + (2 ^ 86 : ℤ) ≤ (fHi k : ℤ) := by omega
    linarith
  exact O08DIntegerNode.interpolate_int hs hsh hq hlx hxu hx10 hx11 (hsound k (by omega)).1 (hsound (k + 1) (by omega)).2 hTLo hTHi

def mkGroupSpec {q : ℕ} (sz : ℕ) (res dl : ℕ → ℕ) (gop cdiv : ℕ → ℕ → ℕ)
    (hq : 0 < q) (hsz64 : sz ≤ 64) (hq128 : q ≤ 128)
    (h1 : allRange 6 sz 0 (fun c => decide (res c < q)) = true)
    (h2 : allRange 6 sz 0 (fun c => decide ((res c).Coprime q)) = true)
    (h3 : allRange 6 sz 0 (fun a => allRange 6 sz 0 (fun b => !decide (res a = res b) || decide (a = b))) = true)
    (h4 : allRange 7 q 0 (fun r => !decide (r.Coprime q) || (decide (dl r < sz) && decide (res (dl r) = r))) = true)
    (h5 : allRange 6 sz 0 (fun a => allRange 6 sz 0 (fun b => decide (gop a b < sz))) = true)
    (h6 : allRange 6 sz 0 (fun a => allRange 6 sz 0 (fun b => decide (res (gop a b) = (res a * res b) % q))) = true)
    (h7 : allRange 6 sz 0 (fun a => allRange 6 sz 0 (fun b => decide (cdiv a b < sz))) = true)
    (h8 : allRange 6 sz 0 (fun a => allRange 6 sz 0 (fun b => decide (cdiv (gop a b) a = b) && decide (gop a (cdiv b a) = b))) = true) :
    GroupSpec q where
  size := sz; res := res; dl := dl; gop := gop; cdiv := cdiv; hq := hq
  res_lt := fun c hc => by simpa using (allRange_eq 6 sz 0 _ hsz64).mp h1 c hc
  res_cop := fun c hc => by simpa using (allRange_eq 6 sz 0 _ hsz64).mp h2 c hc
  res_inj := fun a ha b hb heq => by
    have ha1 := (allRange_eq 6 sz 0 _ hsz64).mp h3 a ha; rw [Nat.zero_add] at ha1
    have hb1 := (allRange_eq 6 sz 0 _ hsz64).mp ha1 b hb; simp [heq] at hb1; exact hb1
  dl_spec := fun r hr hc => by
    have hr1 := (allRange_eq 7 q 0 _ hq128).mp h4 r hr; simp [hc] at hr1; exact hr1
  gop_lt := fun a ha b hb => by
    have ha1 := (allRange_eq 6 sz 0 _ hsz64).mp h5 a ha; rw [Nat.zero_add] at ha1
    simpa using (allRange_eq 6 sz 0 _ hsz64).mp ha1 b hb
  res_gop := fun a ha b hb => by
    have ha1 := (allRange_eq 6 sz 0 _ hsz64).mp h6 a ha; rw [Nat.zero_add] at ha1
    simpa using (allRange_eq 6 sz 0 _ hsz64).mp ha1 b hb
  cdiv_lt := fun a ha b hb => by
    have ha1 := (allRange_eq 6 sz 0 _ hsz64).mp h7 a ha; rw [Nat.zero_add] at ha1
    simpa using (allRange_eq 6 sz 0 _ hsz64).mp ha1 b hb
  gop_eq_iff := fun a ha b hb c hc => by
    constructor
    · intro h
      have ha1 := (allRange_eq 6 sz 0 _ hsz64).mp h8 a ha; rw [Nat.zero_add] at ha1
      have hb1 := (allRange_eq 6 sz 0 _ hsz64).mp ha1 b hb
      simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hb1
      rw [← h, hb1.1]
    · intro h
      have ha1 := (allRange_eq 6 sz 0 _ hsz64).mp h8 a ha; rw [Nat.zero_add] at ha1
      have hc1 := (allRange_eq 6 sz 0 _ hsz64).mp ha1 c hc
      simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hc1
      rw [h, hc1.2]

/-! ### Fast `bindReg`, `okLoFast`/`okHiFast`, Discrete-Convexity Chord Lemmas & Vectorized `fastScan5` -/

def bindReg {α : Type} (r : RegN) (k : RegN → α) : α :=
  match r with
  | ⟨a, b, c, d, e, f⟩ =>
    bindN a fun a => bindN b fun b => bindN c fun c =>
    bindN d fun d => bindN e fun e => bindN f fun f =>
    k ⟨a, b, c, d, e, f⟩

theorem bindReg_eq {α : Type} (r : RegN) (k : RegN → α) : bindReg r k = k r := by
  cases r; unfold bindReg; simp only [bindN_eq]

def okLoFast (c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D shMul v sq cLo nzL sumLogL jL linL : ℕ) : Bool :=
  Nat.ble
    (Nat.add (Nat.add (Nat.mul c1 v) (Nat.mul c420fp (Nat.mul (Nat.mul nzL c2E) (Nat.mul shMul (Nat.add jL 1))))) DB86)
    (Nat.add (Nat.add (Nat.add (Nat.mul c4c1p sq) (Nat.mul c3 cLo)) (Nat.mul c420sfp (Nat.mul dE (Nat.add (Nat.mul nzL jb0) sumLogL)))) (Nat.mul D linL))

def okHiFast (c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D shMul w sq cHi nzU sumLogU jU linH : ℕ) : Bool :=
  Nat.ble
    (Nat.add (Nat.add (Nat.mul D linH) (Nat.mul c3 cHi)) (Nat.mul c420fp (Nat.mul (Nat.add (Nat.mul nzU c2E) 9) (Nat.mul shMul (Nat.add jU 1)))))
    (Nat.add (Nat.add (Nat.add (Nat.mul c1 w) (Nat.mul c4c1p sq)) (Nat.mul c420sfp (Nat.mul dE (Nat.add (Nat.mul nzU jb0) sumLogU)))) DB86)

theorem okLoFast_eq (scale shMul qMulV cMulV E E0 phi v sq cLo nzL sumLogL jL linL : ℕ) :
    let fwq := Nat.mul FW qMulV
    let D := Nat.mul fwq shMul
    let c1 := Nat.mul (420 * scale * R0) fwq
    let c4c1p := Nat.mul (4 * c1) phi
    let c3 := Nat.mul (420 * scale * phiWheel) cMulV
    let c420fp := Nat.mul (Nat.mul 420 fwq) phi
    let c420sfp := Nat.mul (Nat.mul (420 * scale) fwq) phi
    okLoFast c1 c4c1p c3 c420fp c420sfp (2 * E) (Nat.sub E E0) (Nat.mul D B86) D shMul v sq cLo nzL sumLogL jL linL =
    okLoOne scale shMul qMulV cMulV E E0 phi v sq cLo nzL sumLogL jL linL := rfl

theorem okHiFast_eq (scale shMul qMulV cMulV E E0 phi w sq cHi nzU sumLogU jU linH : ℕ) :
    let fwq := Nat.mul FW qMulV
    let D := Nat.mul fwq shMul
    let c1 := Nat.mul (420 * scale * R0) fwq
    let c4c1p := Nat.mul (4 * c1) phi
    let c3 := Nat.mul (420 * scale * phiWheel) cMulV
    let c420fp := Nat.mul (Nat.mul 420 fwq) phi
    let c420sfp := Nat.mul (Nat.mul (420 * scale) fwq) phi
    okHiFast c1 c4c1p c3 c420fp c420sfp (2 * E) (Nat.sub E E0) (Nat.mul D B86) D shMul w sq cHi nzU sumLogU jU linH =
    okHiOne scale shMul qMulV cMulV E E0 phi w sq cHi nzU sumLogU jU linH := rfl

theorem okLoOne_mono {scale shMul qMulV cMulV E E0 phi v1 v2 sq1 sq2 cLo1 cLo2 nzL sumLogL jL linL : ℕ}
    (hv : v1 ≤ v2) (hsq : sq2 ≤ sq1) (hc : cLo2 ≤ cLo1)
    (hok : okLoOne scale shMul qMulV cMulV E E0 phi v2 sq2 cLo2 nzL sumLogL jL linL = true) :
    okLoOne scale shMul qMulV cMulV E E0 phi v1 sq1 cLo1 nzL sumLogL jL linL = true := by
  unfold okLoOne at hok ⊢; rw [Nat.ble_eq] at hok ⊢
  have hA : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hM : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  simp only [hA, hM] at hok ⊢
  have h1 := Nat.mul_le_mul_left (420 * scale * R0 * (FW * qMulV)) hv
  have h2 := Nat.mul_le_mul_left (4 * (420 * scale * R0 * (FW * qMulV)) * phi) hsq
  have h3 := Nat.mul_le_mul_left (420 * scale * phiWheel * cMulV) hc
  omega

theorem okHiOne_mono {scale shMul qMulV cMulV E E0 phi w1 w2 sq1 sq2 cHi1 cHi2 nzU sumLogU jU linH : ℕ}
    (hw : w2 ≤ w1) (hsq : sq2 ≤ sq1) (hc : cHi1 ≤ cHi2)
    (hok : okHiOne scale shMul qMulV cMulV E E0 phi w2 sq2 cHi2 nzU sumLogU jU linH = true) :
    okHiOne scale shMul qMulV cMulV E E0 phi w1 sq1 cHi1 nzU sumLogU jU linH = true := by
  unfold okHiOne at hok ⊢; rw [Nat.ble_eq] at hok ⊢
  have hA : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hM : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  simp only [hA, hM] at hok ⊢
  have h1 := Nat.mul_le_mul_left (420 * scale * R0 * (FW * qMulV)) hw
  have h2 := Nat.mul_le_mul_left (4 * (420 * scale * R0 * (FW * qMulV)) * phi) hsq
  have h3 := Nat.mul_le_mul_left (420 * scale * phiWheel * cMulV) hc
  omega

private theorem diff_bound_aux {g : ℕ → ℤ} {M : ℕ} {Q2 : ℤ}
    (hstep : ∀ i, i + 1 < M → 0 ≤ g (i + 1) - g i ∧ g (i + 1) - g i ≤ Q2) :
    ∀ k i, i + k < M → 0 ≤ g (i + k) - g i ∧ g (i + k) - g i ≤ (k : ℤ) * Q2
  | 0, i, _ => by simp
  | k + 1, i, hlt => by
    have h1 := diff_bound_aux hstep k i (by omega)
    have h2 := hstep (i + k) (by omega)
    have heq : g (i + (k + 1)) - g i = (g (i + k + 1) - g (i + k)) + (g (i + k) - g i) := by
      rw [show i + (k + 1) = i + k + 1 by omega]; ring
    rw [heq]; push_cast; constructor <;> nlinarith

private theorem sum_range_double (n : ℕ) : 2 * (∑ i ∈ range n, (i : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; push_cast; linarith

private theorem sum_range_rev_double (n : ℕ) : 2 * (∑ i ∈ range n, ((n : ℤ) - 1 - (i : ℤ))) = (n : ℤ) * ((n : ℤ) - 1) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h := sum_range_double n; linarith

theorem discrete_convex_chord {f : ℕ → ℕ} {a M Q2 : ℕ}
    (hconv : ∀ i, i + 1 < M → 2 * f (a + i + 1) ≤ f (a + i) + f (a + i + 2))
    (hquad : ∀ i, i + 1 < M → f (a + i) + f (a + i + 2) ≤ 2 * f (a + i + 1) + Q2) :
    ∀ s ≤ M,
      M * f (a + s) ≤ (M - s) * f a + s * f (a + M) ∧
      2 * ((M - s) * f a + s * f (a + M)) ≤ 2 * M * f (a + s) + Q2 * M * s * (M - s) := by
  intro s hs
  let g : ℕ → ℤ := fun k => (f (a + k + 1) : ℤ) - (f (a + k) : ℤ)
  have hstep : ∀ i, i + 1 < M → 0 ≤ g (i + 1) - g i ∧ g (i + 1) - g i ≤ (Q2 : ℤ) := fun i hi => by
    have h1 := hconv i hi; have h2 := hquad i hi
    dsimp only [g]
    have h1z : (2 * f (a + i + 1) : ℤ) ≤ (f (a + i) : ℤ) + (f (a + i + 2) : ℤ) := by exact_mod_cast h1
    have h2z : (f (a + i) : ℤ) + (f (a + i + 2) : ℤ) ≤ (2 * f (a + i + 1) : ℤ) + (Q2 : ℤ) := by exact_mod_cast h2
    have e1 : a + (i + 1) + 1 = a + i + 2 := by omega
    have e2 : a + (i + 1) = a + i + 1 := by omega
    rw [e1, e2]; constructor <;> linarith
  have hdiff := diff_bound_aux hstep
  have htel : ∀ k, (f (a + k) : ℤ) - (f a : ℤ) = ∑ i ∈ range k, g i := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; dsimp only [g]; rw [show a + (k + 1) = a + k + 1 by omega]; ring
  have htel2 : (f (a + M) : ℤ) - (f (a + s) : ℤ) = ∑ j ∈ range (M - s), g (s + j) := by
    have hM := htel M; have hs' := htel s
    have hsp : ∑ i ∈ range M, g i = (∑ i ∈ range s, g i) + ∑ j ∈ range (M - s), g (s + j) := by
      have : M = s + (M - s) := by omega
      conv_lhs => rw [this, Finset.sum_range_add]
    linarith
  have hident : ((M - s : ℕ) : ℤ) * ((f (a + s) : ℤ) - (f a : ℤ)) - (s : ℤ) * ((f (a + M) : ℤ) - (f (a + s) : ℤ)) =
      ∑ i ∈ range s, ∑ j ∈ range (M - s), (g i - g (s + j)) := by
    rw [htel s, htel2]
    have h1 : ∑ i ∈ range s, ∑ j ∈ range (M - s), (g i - g (s + j)) =
        (∑ i ∈ range s, ∑ _j ∈ range (M - s), g i) - (∑ _i ∈ range s, ∑ j ∈ range (M - s), g (s + j)) := by
      simp only [Finset.sum_sub_distrib]
    rw [h1]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
  have hle0 : ∑ i ∈ range s, ∑ j ∈ range (M - s), (g i - g (s + j)) ≤ 0 := by
    apply Finset.sum_nonpos; intro i hi; apply Finset.sum_nonpos; intro j hj
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    have hd := (hdiff (s + j - i) i (by omega)).1
    rw [show i + (s + j - i) = s + j by omega] at hd; linarith
  have hgeQ : ∑ i ∈ range s, ∑ j ∈ range (M - s), (g (s + j) - g i) ≤
      (Q2 : ℤ) * (∑ i ∈ range s, ∑ j ∈ range (M - s), (((s : ℤ) - 1 - (i : ℤ)) + (j : ℤ) + 1)) := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i hi
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    have hd := (hdiff (s + j - i) i (by omega)).2
    rw [show i + (s + j - i) = s + j by omega] at hd
    have hc : ((s + j - i : ℕ) : ℤ) = ((s : ℤ) - 1 - (i : ℤ)) + (j : ℤ) + 1 := by omega
    rw [hc] at hd; nlinarith
  have hsum_exact : 2 * (∑ i ∈ range s, ∑ j ∈ range (M - s), (((s : ℤ) - 1 - (i : ℤ)) + (j : ℤ) + 1)) =
      (M : ℤ) * (s : ℤ) * ((M - s : ℕ) : ℤ) := by
    have hsplit : ∑ i ∈ range s, ∑ j ∈ range (M - s), (((s : ℤ) - 1 - (i : ℤ)) + (j : ℤ) + 1) =
        ((M - s : ℕ) : ℤ) * (∑ i ∈ range s, ((s : ℤ) - 1 - (i : ℤ))) +
        (s : ℤ) * (∑ j ∈ range (M - s), (j : ℤ)) +
        (s : ℤ) * ((M - s : ℕ) : ℤ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
      ring
    rw [hsplit]
    have hA := sum_range_rev_double s
    have hB := sum_range_double (M - s)
    have hMs : ((M - s : ℕ) : ℤ) = (M : ℤ) - (s : ℤ) := Nat.cast_sub hs
    have hrew : 2 * (((M - s : ℕ) : ℤ) * (∑ i ∈ range s, ((s : ℤ) - 1 - (i : ℤ))) +
        (s : ℤ) * (∑ j ∈ range (M - s), (j : ℤ)) + (s : ℤ) * ((M - s : ℕ) : ℤ)) =
        ((M - s : ℕ) : ℤ) * (2 * ∑ i ∈ range s, ((s : ℤ) - 1 - (i : ℤ))) +
        (s : ℤ) * (2 * ∑ j ∈ range (M - s), (j : ℤ)) + 2 * (s : ℤ) * ((M - s : ℕ) : ℤ) := by ring
    rw [hrew, hA, hB, hMs]; ring
  have hsub_s : ((M - s : ℕ) : ℤ) = (M : ℤ) - (s : ℤ) := Nat.cast_sub hs
  have h1z : (M : ℤ) * (f (a + s) : ℤ) ≤ ((M - s : ℕ) : ℤ) * (f a : ℤ) + (s : ℤ) * (f (a + M) : ℤ) := by
    have hrew : ((M - s : ℕ) : ℤ) * ((f (a + s) : ℤ) - (f a : ℤ)) - (s : ℤ) * ((f (a + M) : ℤ) - (f (a + s) : ℤ)) =
        (M : ℤ) * (f (a + s) : ℤ) - (((M - s : ℕ) : ℤ) * (f a : ℤ) + (s : ℤ) * (f (a + M) : ℤ)) := by
      rw [hsub_s]; ring
    linarith [hident, hle0, hrew]
  have hneg : ∑ i ∈ range s, ∑ j ∈ range (M - s), (g (s + j) - g i) =
      -(∑ i ∈ range s, ∑ j ∈ range (M - s), (g i - g (s + j))) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; ring
  have h2z : 2 * (((M - s : ℕ) : ℤ) * (f a : ℤ) + (s : ℤ) * (f (a + M) : ℤ)) ≤
      2 * (M : ℤ) * (f (a + s) : ℤ) + (Q2 : ℤ) * (M : ℤ) * (s : ℤ) * ((M - s : ℕ) : ℤ) := by
    have hge2 : 2 * (∑ i ∈ range s, ∑ j ∈ range (M - s), (g (s + j) - g i)) ≤
        (Q2 : ℤ) * (2 * ∑ i ∈ range s, ∑ j ∈ range (M - s), (((s : ℤ) - 1 - (i : ℤ)) + (j : ℤ) + 1)) := by
      have := mul_le_mul_of_nonneg_left hgeQ (by decide : (0 : ℤ) ≤ 2)
      linarith
    rw [hsum_exact] at hge2
    have hrew : ((M - s : ℕ) : ℤ) * ((f (a + s) : ℤ) - (f a : ℤ)) - (s : ℤ) * ((f (a + M) : ℤ) - (f (a + s) : ℤ)) =
        (M : ℤ) * (f (a + s) : ℤ) - (((M - s : ℕ) : ℤ) * (f a : ℤ) + (s : ℤ) * (f (a + M) : ℤ)) := by
      rw [hsub_s]; ring
    have hqeq : (Q2 : ℤ) * ((M : ℤ) * (s : ℤ) * ((M - s : ℕ) : ℤ)) = (Q2 : ℤ) * (M : ℤ) * (s : ℤ) * ((M - s : ℕ) : ℤ) := by ring
    linarith [hident, hneg, hge2, hrew, hqeq]
  exact ⟨by exact_mod_cast h1z, by exact_mod_cast h2z⟩

theorem ceilProd_chord_bounds {T : ℕ → ℕ} {anc ia dj W Q2 : ℕ}
    (_hW : 0 < W) (hdj : 0 < dj)
    (hconv : ∀ i, i + 1 < dj * W → 2 * T (ia + i + 1) ≤ T (ia + i) + T (ia + i + 2))
    (hquad : ∀ i, i + 1 < dj * W → T (ia + i) + T (ia + i + 2) ≤ 2 * T (ia + i + 1) + Q2)
    (hE0 : ((anc * ((Q2 * (dj * W) * (dj * W)) / 8 + 1)) >>> 224) + 1 ≤ (anc * T ia) >>> 224)
    (hEW : ((anc * ((Q2 * (dj * W) * (dj * W)) / 8 + 1)) >>> 224) + 1 ≤ (anc * T (ia + dj * W)) >>> 224) :
    let E_T := (Q2 * (dj * W) * (dj * W)) / 8 + 1
    let E_x := ((anc * E_T) >>> 224) + 1
    let L0 := (anc * T ia) >>> 224
    let LW := (anc * T (ia + dj * W)) >>> 224
    ∀ t ≤ W,
      (W - t) * (L0 - E_x) + t * (LW - E_x) ≤ W * O08DEdgeTable.ceilProd anc (T (ia + dj * t)) ∧
      W * O08DEdgeTable.ceilProd anc (T (ia + dj * t)) ≤ (W - t) * (L0 + 2) + t * (LW + 2) := by
  intro E_T E_x L0 LW t ht
  have hch := discrete_convex_chord hconv hquad (dj * t) (Nat.mul_le_mul_left dj ht)
  have hsub_t : dj * W - dj * t = dj * (W - t) := (Nat.mul_sub_left_distrib dj W t).symm
  rw [hsub_t] at hch
  have hup_T : W * T (ia + dj * t) ≤ (W - t) * T ia + t * T (ia + dj * W) := by
    have h1 := hch.1
    have h1' : dj * (W * T (ia + dj * t)) ≤ dj * ((W - t) * T ia + t * T (ia + dj * W)) := by
      calc dj * (W * T (ia + dj * t)) = (dj * W) * T (ia + dj * t) := by ring
        _ ≤ (dj * (W - t)) * T ia + (dj * t) * T (ia + dj * W) := h1
        _ = dj * ((W - t) * T ia + t * T (ia + dj * W)) := by ring
    exact Nat.le_of_mul_le_mul_left h1' hdj
  have hlo_T : (W - t) * T ia + t * T (ia + dj * W) ≤ W * T (ia + dj * t) + W * E_T := by
    have h2 := hch.2
    have h4t : 4 * t * (W - t) ≤ W * W := by
      have hz : (4 : ℤ) * (t : ℤ) * ((W - t : ℕ) : ℤ) ≤ (W : ℤ) * (W : ℤ) := by
        have hs : ((W - t : ℕ) : ℤ) = (W : ℤ) - (t : ℤ) := Nat.cast_sub ht
        rw [hs]; nlinarith [sq_nonneg ((W : ℤ) - 2 * (t : ℤ))]
      exact_mod_cast hz
    have hET : Q2 * (dj * W) * (dj * W) ≤ 8 * E_T := by dsimp only [E_T]; omega
    have hq_bnd : Q2 * (dj * W) * (dj * t) * (dj * (W - t)) ≤ 2 * dj * (W * E_T) := by
      have h2' : 4 * (Q2 * (dj * W) * (dj * t) * (dj * (W - t))) = (Q2 * (dj * W) * dj * dj) * (4 * t * (W - t)) := by ring
      have h3 : (Q2 * (dj * W) * dj * dj) * (4 * t * (W - t)) ≤ (Q2 * (dj * W) * dj * dj) * (W * W) :=
        Nat.mul_le_mul_left _ h4t
      have h4 : (Q2 * (dj * W) * dj * dj) * (W * W) = (dj * W) * (Q2 * (dj * W) * (dj * W)) := by ring
      have h5 : (dj * W) * (Q2 * (dj * W) * (dj * W)) ≤ (dj * W) * (8 * E_T) := Nat.mul_le_mul_left _ hET
      have h6 : (dj * W) * (8 * E_T) = 4 * (2 * dj * (W * E_T)) := by ring
      omega
    have hcomb : 2 * dj * ((W - t) * T ia + t * T (ia + dj * W)) ≤
        2 * dj * (W * T (ia + dj * t) + W * E_T) := by
      calc 2 * dj * ((W - t) * T ia + t * T (ia + dj * W))
          = 2 * ((dj * (W - t)) * T ia + (dj * t) * T (ia + dj * W)) := by ring
        _ ≤ 2 * (dj * W) * T (ia + dj * t) + Q2 * (dj * W) * (dj * t) * (dj * (W - t)) := h2
        _ ≤ 2 * (dj * W) * T (ia + dj * t) + 2 * dj * (W * E_T) := Nat.add_le_add_left hq_bnd _
        _ = 2 * dj * (W * T (ia + dj * t) + W * E_T) := by ring
    exact Nat.le_of_mul_le_mul_left hcomb (by omega)
  have hK2 : (0 : ℕ) < O08DEdgeTable.K2 := by decide
  have hK2_eq : O08DEdgeTable.K2 = 2 ^ 224 := rfl
  have hcp_lo : anc * T (ia + dj * t) ≤ O08DEdgeTable.ceilProd anc (T (ia + dj * t)) * O08DEdgeTable.K2 := by
    unfold O08DEdgeTable.ceilProd; rw [Nat.shiftRight_eq_div_pow, ← hK2_eq]
    have := Nat.div_add_mod (anc * T (ia + dj * t) + (O08DEdgeTable.K2 - 1)) O08DEdgeTable.K2
    have hm := Nat.mod_lt (anc * T (ia + dj * t) + (O08DEdgeTable.K2 - 1)) hK2
    rw [Nat.mul_comm] at this; omega
  have hcp_hi : O08DEdgeTable.ceilProd anc (T (ia + dj * t)) * O08DEdgeTable.K2 ≤ anc * T (ia + dj * t) + (O08DEdgeTable.K2 - 1) := by
    unfold O08DEdgeTable.ceilProd; rw [Nat.shiftRight_eq_div_pow, ← hK2_eq]
    have := Nat.mul_div_le (anc * T (ia + dj * t) + (O08DEdgeTable.K2 - 1)) O08DEdgeTable.K2
    rw [Nat.mul_comm] at this; exact this
  have hL0_le : L0 * O08DEdgeTable.K2 ≤ anc * T ia := by
    dsimp only [L0]; rw [Nat.shiftRight_eq_div_pow, ← hK2_eq, Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hLW_le : LW * O08DEdgeTable.K2 ≤ anc * T (ia + dj * W) := by
    dsimp only [LW]; rw [Nat.shiftRight_eq_div_pow, ← hK2_eq, Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hL0_gt : anc * T ia < (L0 + 1) * O08DEdgeTable.K2 := by
    dsimp only [L0]; rw [Nat.shiftRight_eq_div_pow, ← hK2_eq]
    have := Nat.div_add_mod (anc * T ia) O08DEdgeTable.K2
    have hm := Nat.mod_lt (anc * T ia) hK2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ O08DEdgeTable.K2]; omega
  have hLW_gt : anc * T (ia + dj * W) < (LW + 1) * O08DEdgeTable.K2 := by
    dsimp only [LW]; rw [Nat.shiftRight_eq_div_pow, ← hK2_eq]
    have := Nat.div_add_mod (anc * T (ia + dj * W)) O08DEdgeTable.K2
    have hm := Nat.mod_lt (anc * T (ia + dj * W)) hK2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ O08DEdgeTable.K2]; omega
  have hEx_ge : anc * E_T < E_x * O08DEdgeTable.K2 := by
    dsimp only [E_x]; rw [Nat.shiftRight_eq_div_pow, ← hK2_eq]
    have := Nat.div_add_mod (anc * E_T) O08DEdgeTable.K2
    have hm := Nat.mod_lt (anc * E_T) hK2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ O08DEdgeTable.K2]; omega
  constructor
  · have h1 : ((W - t) * (L0 - E_x) + t * (LW - E_x)) * O08DEdgeTable.K2 ≤ (W * O08DEdgeTable.ceilProd anc (T (ia + dj * t))) * O08DEdgeTable.K2 := by
      have hmul_lo := Nat.mul_le_mul_left anc hlo_T
      have hmul_cp := Nat.mul_le_mul_left W hcp_lo
      have hWsum : (W - t) + t = W := Nat.sub_add_cancel ht
      have hz : (((W - t) * (L0 - E_x) + t * (LW - E_x) : ℕ) : ℤ) * (O08DEdgeTable.K2 : ℤ) ≤
          ((W * O08DEdgeTable.ceilProd anc (T (ia + dj * t)) : ℕ) : ℤ) * (O08DEdgeTable.K2 : ℤ) := by
        have ha1 : ((L0 - E_x : ℕ) : ℤ) * (O08DEdgeTable.K2 : ℤ) ≤ (anc : ℤ) * (T ia : ℤ) - (anc : ℤ) * (E_T : ℤ) := by
          rw [Nat.cast_sub hE0]
          have hA : (L0 : ℤ) * (O08DEdgeTable.K2 : ℤ) ≤ (anc : ℤ) * (T ia : ℤ) := by exact_mod_cast hL0_le
          have hB : (anc : ℤ) * (E_T : ℤ) < (E_x : ℤ) * (O08DEdgeTable.K2 : ℤ) := by exact_mod_cast hEx_ge
          rw [sub_mul]; linarith [hA, hB]
        have ha2 : ((LW - E_x : ℕ) : ℤ) * (O08DEdgeTable.K2 : ℤ) ≤ (anc : ℤ) * (T (ia + dj * W) : ℤ) - (anc : ℤ) * (E_T : ℤ) := by
          rw [Nat.cast_sub hEW]
          have hA : (LW : ℤ) * (O08DEdgeTable.K2 : ℤ) ≤ (anc : ℤ) * (T (ia + dj * W) : ℤ) := by exact_mod_cast hLW_le
          have hB : (anc : ℤ) * (E_T : ℤ) < (E_x : ℤ) * (O08DEdgeTable.K2 : ℤ) := by exact_mod_cast hEx_ge
          rw [sub_mul]; linarith [hA, hB]
        have hloZ : ((W - t : ℕ) : ℤ) * ((anc : ℤ) * (T ia : ℤ)) + (t : ℤ) * ((anc : ℤ) * (T (ia + dj * W) : ℤ)) ≤
            (W : ℤ) * ((anc : ℤ) * (T (ia + dj * t) : ℤ)) + (W : ℤ) * ((anc : ℤ) * (E_T : ℤ)) := by
          have hz' : ((anc * ((W - t) * T ia + t * T (ia + dj * W)) : ℕ) : ℤ) ≤ ((anc * (W * T (ia + dj * t) + W * E_T) : ℕ) : ℤ) := by exact_mod_cast hmul_lo
          push_cast at hz' ⊢; linarith
        have hcpZ : (W : ℤ) * ((anc : ℤ) * (T (ia + dj * t) : ℤ)) ≤
            ((W : ℤ) * (O08DEdgeTable.ceilProd anc (T (ia + dj * t)) : ℤ)) * (O08DEdgeTable.K2 : ℤ) := by
          have hz' : ((W * (anc * T (ia + dj * t)) : ℕ) : ℤ) ≤ ((W * (O08DEdgeTable.ceilProd anc (T (ia + dj * t)) * O08DEdgeTable.K2) : ℕ) : ℤ) := by exact_mod_cast hmul_cp
          push_cast at hz' ⊢; linarith
        have hWsub : ((W - t : ℕ) : ℤ) + (t : ℤ) = (W : ℤ) := by exact_mod_cast hWsum
        have hm1 := mul_le_mul_of_nonneg_left ha1 (Nat.cast_nonneg (α := ℤ) (W - t))
        have hm2 := mul_le_mul_of_nonneg_left ha2 (Nat.cast_nonneg (α := ℤ) t)
        have hWmul : ((W - t : ℕ) : ℤ) * ((anc : ℤ) * (E_T : ℤ)) + (t : ℤ) * ((anc : ℤ) * (E_T : ℤ)) =
            (W : ℤ) * ((anc : ℤ) * (E_T : ℤ)) := by rw [← add_mul, hWsub]
        have hadd : (((W - t) * (L0 - E_x) + t * (LW - E_x) : ℕ) : ℤ) * (O08DEdgeTable.K2 : ℤ) =
            ((W - t : ℕ) : ℤ) * (((L0 - E_x : ℕ) : ℤ) * (O08DEdgeTable.K2 : ℤ)) +
            (t : ℤ) * (((LW - E_x : ℕ) : ℤ) * (O08DEdgeTable.K2 : ℤ)) := by push_cast; ring
        have hmul1 : ((W - t : ℕ) : ℤ) * ((anc : ℤ) * (T ia : ℤ) - (anc : ℤ) * (E_T : ℤ)) =
            ((W - t : ℕ) : ℤ) * ((anc : ℤ) * (T ia : ℤ)) - ((W - t : ℕ) : ℤ) * ((anc : ℤ) * (E_T : ℤ)) := mul_sub _ _ _
        have hmul2 : (t : ℤ) * ((anc : ℤ) * (T (ia + dj * W) : ℤ) - (anc : ℤ) * (E_T : ℤ)) =
            (t : ℤ) * ((anc : ℤ) * (T (ia + dj * W) : ℤ)) - (t : ℤ) * ((anc : ℤ) * (E_T : ℤ)) := mul_sub _ _ _
        rw [hadd, Nat.cast_mul]; linarith [hm1, hm2, hmul1, hmul2, hloZ, hcpZ, hWmul]
      exact_mod_cast hz
    exact Nat.le_of_mul_le_mul_right h1 hK2
  · have h2 : (W * O08DEdgeTable.ceilProd anc (T (ia + dj * t))) * O08DEdgeTable.K2 ≤
        ((W - t) * (L0 + 2) + t * (LW + 2)) * O08DEdgeTable.K2 := by
      have hmul_up := Nat.mul_le_mul_left anc hup_T
      have hmul_cp := Nat.mul_le_mul_left W hcp_hi
      have hWsum : (W - t) + t = W := Nat.sub_add_cancel ht
      have h1a : (W * O08DEdgeTable.ceilProd anc (T (ia + dj * t))) * O08DEdgeTable.K2 ≤
          W * (anc * T (ia + dj * t)) + W * O08DEdgeTable.K2 := by
        calc (W * O08DEdgeTable.ceilProd anc (T (ia + dj * t))) * O08DEdgeTable.K2
            = W * (O08DEdgeTable.ceilProd anc (T (ia + dj * t)) * O08DEdgeTable.K2) := by ring
          _ ≤ W * (anc * T (ia + dj * t) + (O08DEdgeTable.K2 - 1)) := hmul_cp
          _ ≤ W * (anc * T (ia + dj * t) + O08DEdgeTable.K2) := Nat.mul_le_mul_left W (Nat.add_le_add_left (Nat.sub_le _ _) _)
          _ = W * (anc * T (ia + dj * t)) + W * O08DEdgeTable.K2 := Nat.mul_add _ _ _
      have h1b : W * (anc * T (ia + dj * t)) ≤ (W - t) * (anc * T ia) + t * (anc * T (ia + dj * W)) := by
        calc W * (anc * T (ia + dj * t)) = anc * (W * T (ia + dj * t)) := by ring
          _ ≤ anc * ((W - t) * T ia + t * T (ia + dj * W)) := hmul_up
          _ = (W - t) * (anc * T ia) + t * (anc * T (ia + dj * W)) := by ring
      have h1c : (W - t) * (anc * T ia) + t * (anc * T (ia + dj * W)) ≤
          (W - t) * ((L0 + 1) * O08DEdgeTable.K2) + t * ((LW + 1) * O08DEdgeTable.K2) :=
        Nat.add_le_add (Nat.mul_le_mul_left (W - t) hL0_gt.le) (Nat.mul_le_mul_left t hLW_gt.le)
      have h1d : (W - t) * ((L0 + 1) * O08DEdgeTable.K2) + t * ((LW + 1) * O08DEdgeTable.K2) + W * O08DEdgeTable.K2 =
          ((W - t) * (L0 + 2) + t * (LW + 2)) * O08DEdgeTable.K2 := by
        have h' : (W - t) * ((L0 + 1) * O08DEdgeTable.K2) + t * ((LW + 1) * O08DEdgeTable.K2) + ((W - t) + t) * O08DEdgeTable.K2 =
            ((W - t) * (L0 + 2) + t * (LW + 2)) * O08DEdgeTable.K2 := by ring
        rwa [hWsum] at h'
      exact h1a.trans ((Nat.add_le_add_right (h1b.trans h1c) _).trans h1d.le)
    exact Nat.le_of_mul_le_mul_right h2 hK2

theorem sqrt_chord_le {W t A B x sqA sqB : ℕ} (_hW : 0 < W) (ht : t ≤ W)
    (hsqA1 : 1 ≤ sqA) (hsqB1 : 1 ≤ sqB)
    (hsqA : sqA * sqA ≤ A) (hsqB : sqB * sqB ≤ B)
    (hx : (W - t) * A + t * B ≤ W * x) :
    (W - t) * (sqA - 1) + t * (sqB - 1) ≤ W * Nat.sqrt x := by
  have hsq : ((W - t) * sqA + t * sqB) * ((W - t) * sqA + t * sqB) ≤ (W * (Nat.sqrt x + 1)) * (W * (Nat.sqrt x + 1)) := by
    have h1 : (((W - t : ℕ) : ℤ) * (sqA : ℤ) + (t : ℤ) * (sqB : ℤ)) ^ 2 ≤
        (W : ℤ) * ((W - t : ℕ) : ℤ) * ((sqA : ℤ) ^ 2) + (W : ℤ) * (t : ℤ) * ((sqB : ℤ) ^ 2) := by
      have hWsub : ((W - t : ℕ) : ℤ) + (t : ℤ) = (W : ℤ) := by exact_mod_cast Nat.sub_add_cancel ht
      have hdiff : (W : ℤ) * ((W - t : ℕ) : ℤ) * ((sqA : ℤ) ^ 2) + (W : ℤ) * (t : ℤ) * ((sqB : ℤ) ^ 2) -
          (((W - t : ℕ) : ℤ) * (sqA : ℤ) + (t : ℤ) * (sqB : ℤ)) ^ 2 =
          ((W - t : ℕ) : ℤ) * (t : ℤ) * ((sqA : ℤ) - (sqB : ℤ)) ^ 2 := by rw [← hWsub]; ring
      have hnn : (0 : ℤ) ≤ ((W - t : ℕ) : ℤ) * (t : ℤ) * ((sqA : ℤ) - (sqB : ℤ)) ^ 2 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
      linarith [hdiff, hnn]
    have h1n : ((W - t) * sqA + t * sqB) * ((W - t) * sqA + t * sqB) ≤ W * ((W - t) * (sqA * sqA) + t * (sqB * sqB)) := by
      have hz : ((((W - t) * sqA + t * sqB) * ((W - t) * sqA + t * sqB) : ℕ) : ℤ) ≤ ((W * ((W - t) * (sqA * sqA) + t * (sqB * sqB)) : ℕ) : ℤ) := by
        have hL : ((((W - t) * sqA + t * sqB) * ((W - t) * sqA + t * sqB) : ℕ) : ℤ) = (((W - t : ℕ) : ℤ) * (sqA : ℤ) + (t : ℤ) * (sqB : ℤ)) ^ 2 := by push_cast; ring
        have hR : ((W * ((W - t) * (sqA * sqA) + t * (sqB * sqB)) : ℕ) : ℤ) = (W : ℤ) * ((W - t : ℕ) : ℤ) * ((sqA : ℤ) ^ 2) + (W : ℤ) * (t : ℤ) * ((sqB : ℤ) ^ 2) := by push_cast; ring
        rw [hL, hR]; exact h1
      exact_mod_cast hz
    have h2 : W * ((W - t) * (sqA * sqA) + t * (sqB * sqB)) ≤ W * (W * x) :=
      Nat.mul_le_mul_left W ((Nat.add_le_add (Nat.mul_le_mul_left _ hsqA) (Nat.mul_le_mul_left _ hsqB)).trans hx)
    have h3 : x ≤ (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := (Nat.lt_succ_sqrt x).le
    have h4 : W * (W * x) ≤ (W * (Nat.sqrt x + 1)) * (W * (Nat.sqrt x + 1)) := by
      calc W * (W * x) ≤ W * (W * ((Nat.sqrt x + 1) * (Nat.sqrt x + 1))) := Nat.mul_le_mul_left W (Nat.mul_le_mul_left W h3)
        _ = (W * (Nat.sqrt x + 1)) * (W * (Nat.sqrt x + 1)) := by ring
    exact h1n.trans (h2.trans h4)
  have hlin : (W - t) * sqA + t * sqB ≤ W * (Nat.sqrt x + 1) := by
    by_contra! hgt
    have := Nat.mul_lt_mul'' hgt hgt
    omega
  have hWsub : (W - t) + t = W := Nat.sub_add_cancel ht
  have h1 : (W - t) * (sqA - 1) + (W - t) = (W - t) * sqA := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hsqA1]
  have h2 : t * (sqB - 1) + t = t * sqB := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hsqB1]
  rw [Nat.mul_add_one] at hlin; omega

theorem okLoAff_step {scale shMul qMulV cMulV E E0 phi W t v v0 vW sq sq0 sqW l A B
    jS0 djS il oHiNeg nz sumLog jL0 djL linL0 linLW linLt : ℕ}
    (hW : 0 < W) (ht : t ≤ W) (hAB : A ≤ B) (hjS0 : R0 ≤ jS0)
    (hv : W * v ≤ (W - t) * v0 + t * vW)
    (hsq : (W - t) * sq0 + t * sqW ≤ W * sq)
    (hl : (W - t) * A + t * B ≤ W * l)
    (hlin : (W - t) * linL0 + t * linLW ≤ W * linLt)
    (hqp0 : djS * (B - A) * (W / 4 + 1) * il ≤ A * ((jS0 - R0) * il) + oHiNeg)
    (hqpW : djS * (B - A) * (W / 4 + 1) * il ≤ B * ((jS0 + djS * W - R0) * il) + oHiNeg)
    (hok0 : okLoOne scale shMul qMulV cMulV E E0 phi v0 sq0
      (A * ((jS0 - R0) * il) + oHiNeg - djS * (B - A) * (W / 4 + 1) * il) nz sumLog jL0 linL0 = true)
    (hokW : okLoOne scale shMul qMulV cMulV E E0 phi vW sqW
      (B * ((jS0 + djS * W - R0) * il) + oHiNeg - djS * (B - A) * (W / 4 + 1) * il) nz sumLog (jL0 + djL * W) linLW = true) :
    okLoOne scale shMul qMulV cMulV E E0 phi v sq
      (Nat.add (Nat.mul l (Nat.mul (Nat.sub (jS0 + djS * t) R0) il)) oHiNeg) nz sumLog (jL0 + djL * t) linLt = true := by
  unfold okLoOne at hok0 hokW ⊢; rw [Nat.ble_eq] at hok0 hokW ⊢
  set fwq := Nat.mul FW qMulV
  set D := Nat.mul fwq shMul
  set c1 := Nat.mul (420 * scale * R0) fwq
  set c3 := Nat.mul (420 * scale * phiWheel) cMulV
  set qp := djS * (B - A) * (W / 4 + 1) * il
  set cLo0 := A * ((jS0 - R0) * il) + oHiNeg - qp
  set cLoW := B * ((jS0 + djS * W - R0) * il) + oHiNeg - qp
  set cLot := Nat.add (Nat.mul l (Nat.mul (Nat.sub (jS0 + djS * t) R0) il)) oHiNeg
  have hcLo_lin : (W - t) * cLo0 + t * cLoW ≤ W * cLot := by
    have hWsub : ((W - t : ℕ) : ℤ) + (t : ℤ) = (W : ℤ) := by exact_mod_cast Nat.sub_add_cancel ht
    have h4q : (W : ℤ) ≤ 4 * ((W / 4 + 1 : ℕ) : ℤ) := by omega
    have hBA : ((B - A : ℕ) : ℤ) = (B : ℤ) - (A : ℤ) := Nat.cast_sub hAB
    have hj0 : ((jS0 - R0 : ℕ) : ℤ) = (jS0 : ℤ) - (R0 : ℤ) := Nat.cast_sub hjS0
    have hjW : ((jS0 + djS * W - R0 : ℕ) : ℤ) = (jS0 : ℤ) + (djS : ℤ) * (W : ℤ) - (R0 : ℤ) := by
      have : R0 ≤ jS0 + djS * W := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hjt : ((jS0 + djS * t - R0 : ℕ) : ℤ) = (jS0 : ℤ) + (djS : ℤ) * (t : ℤ) - (R0 : ℤ) := by
      have : R0 ≤ jS0 + djS * t := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hsq0 : (0 : ℤ) ≤ (2 * (t : ℤ) - (W : ℤ)) ^ 2 := sq_nonneg _
    have hquad_id : ((W - t : ℕ) : ℤ) * ((A : ℤ) * (((jS0 - R0 : ℕ) : ℤ) * (il : ℤ)) - (qp : ℤ)) +
        (t : ℤ) * ((B : ℤ) * (((jS0 + djS * W - R0 : ℕ) : ℤ) * (il : ℤ)) - (qp : ℤ)) ≤
        (((W - t : ℕ) : ℤ) * (A : ℤ) + (t : ℤ) * (B : ℤ)) * (((jS0 + djS * t - R0 : ℕ) : ℤ) * (il : ℤ)) := by
      have hqpz : (qp : ℤ) = (djS : ℤ) * ((B : ℤ) - (A : ℤ)) * ((W / 4 + 1 : ℕ) : ℤ) * (il : ℤ) := by
        dsimp only [qp]; push_cast [hBA]; ring
      rw [hj0, hjW, hjt, hqpz]
      have hnon : (0 : ℤ) ≤ (djS : ℤ) * ((B : ℤ) - (A : ℤ)) * (il : ℤ) := by
        have h1 : (0 : ℤ) ≤ (B : ℤ) - (A : ℤ) := by omega
        positivity
      have hdiff : (((W - t : ℕ) : ℤ) * (A : ℤ) + (t : ℤ) * (B : ℤ)) * (((jS0 : ℤ) + (djS : ℤ) * (t : ℤ) - (R0 : ℤ)) * (il : ℤ)) -
          (((W - t : ℕ) : ℤ) * ((A : ℤ) * (((jS0 : ℤ) - (R0 : ℤ)) * (il : ℤ)) - (djS : ℤ) * ((B : ℤ) - (A : ℤ)) * ((W / 4 + 1 : ℕ) : ℤ) * (il : ℤ)) +
           (t : ℤ) * ((B : ℤ) * (((jS0 : ℤ) + (djS : ℤ) * (W : ℤ) - (R0 : ℤ)) * (il : ℤ)) - (djS : ℤ) * ((B : ℤ) - (A : ℤ)) * ((W / 4 + 1 : ℕ) : ℤ) * (il : ℤ))) =
          (djS : ℤ) * ((B : ℤ) - (A : ℤ)) * (il : ℤ) * ((W : ℤ) * ((W / 4 + 1 : ℕ) : ℤ) - (t : ℤ) * ((W - t : ℕ) : ℤ)) := by
        rw [← hWsub]; ring
      have hpos : (0 : ℤ) ≤ (W : ℤ) * ((W / 4 + 1 : ℕ) : ℤ) - (t : ℤ) * ((W - t : ℕ) : ℤ) := by
        have h4 : 4 * ((W : ℤ) * ((W / 4 + 1 : ℕ) : ℤ) - (t : ℤ) * ((W - t : ℕ) : ℤ)) =
            (W : ℤ) * (4 * ((W / 4 + 1 : ℕ) : ℤ) - (W : ℤ)) + (2 * (t : ℤ) - (W : ℤ)) ^ 2 := by
          rw [← hWsub]; ring
        have hWnn : (0 : ℤ) ≤ (W : ℤ) * (4 * ((W / 4 + 1 : ℕ) : ℤ) - (W : ℤ)) :=
          mul_nonneg (Nat.cast_nonneg W) (by linarith [h4q])
        linarith [h4, hWnn, hsq0]
      linarith [hdiff, mul_nonneg hnon hpos]
    have hlz : ((W - t : ℕ) : ℤ) * (A : ℤ) + (t : ℤ) * (B : ℤ) ≤ (W : ℤ) * (l : ℤ) := by exact_mod_cast hl
    have hc0z : (cLo0 : ℤ) = (A : ℤ) * (((jS0 - R0 : ℕ) : ℤ) * (il : ℤ)) + (oHiNeg : ℤ) - (qp : ℤ) := by
      dsimp only [cLo0]; rw [Nat.cast_sub hqp0]; push_cast; ring
    have hcWz : (cLoW : ℤ) = (B : ℤ) * (((jS0 + djS * W - R0 : ℕ) : ℤ) * (il : ℤ)) + (oHiNeg : ℤ) - (qp : ℤ) := by
      dsimp only [cLoW]; rw [Nat.cast_sub hqpW]; push_cast; ring
    have hctz : (cLot : ℤ) = (l : ℤ) * (((jS0 + djS * t - R0 : ℕ) : ℤ) * (il : ℤ)) + (oHiNeg : ℤ) := by
      dsimp only [cLot]; change ((l * ((jS0 + djS * t - R0) * il) + oHiNeg : ℕ) : ℤ) = _; push_cast; ring
    have hz : (((W - t) * cLo0 + t * cLoW : ℕ) : ℤ) ≤ ((W * cLot : ℕ) : ℤ) := by
      push_cast; rw [hc0z, hcWz, hctz]
      have hfac : (0 : ℤ) ≤ (((jS0 + djS * t - R0 : ℕ) : ℤ) * (il : ℤ)) := by positivity
      have hm := mul_le_mul_of_nonneg_right hlz hfac
      have ho : ((W - t : ℕ) : ℤ) * (oHiNeg : ℤ) + (t : ℤ) * (oHiNeg : ℤ) = (W : ℤ) * (oHiNeg : ℤ) := by rw [← add_mul, hWsub]
      linarith [hquad_id, hm, ho]
    exact_mod_cast hz
  have hWsub : (W - t) + t = W := Nat.sub_add_cancel ht
  have hjL_lin : (W - t) * (jL0 + 1) + t * (jL0 + djL * W + 1) = W * (jL0 + djL * t + 1) := by
    have hz : (((W - t) * (jL0 + 1) + t * (jL0 + djL * W + 1) : ℕ) : ℤ) = ((W * (jL0 + djL * t + 1) : ℕ) : ℤ) := by
      have hWsubZ : ((W - t : ℕ) : ℤ) + (t : ℤ) = (W : ℤ) := by exact_mod_cast hWsub
      push_cast; rw [← hWsubZ]; ring
    exact_mod_cast hz
  have hcomb : W * (c1 * v + (420 * fwq * phi) * (nz * (2 * E) * (shMul * (jL0 + djL * t + 1))) + D * B86) ≤
      W * ((4 * c1 * phi) * sq + c3 * cLot + ((420 * scale) * fwq * phi) * ((E - E0) * (nz * jb0 + sumLog)) + D * linLt) := by
    have hA : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
    have hM : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
    have hS : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
    have h0' : c1 * v0 + (420 * fwq * phi) * (nz * (2 * E) * (shMul * (jL0 + 1))) + D * B86 ≤
        (4 * c1 * phi) * sq0 + c3 * cLo0 + ((420 * scale) * fwq * phi) * ((E - E0) * (nz * jb0 + sumLog)) + D * linL0 := by
      simpa only [hA, hM, hS, fwq, D, c1, c3, cLo0, qp] using hok0
    have hW' : c1 * vW + (420 * fwq * phi) * (nz * (2 * E) * (shMul * (jL0 + djL * W + 1))) + D * B86 ≤
        (4 * c1 * phi) * sqW + c3 * cLoW + ((420 * scale) * fwq * phi) * ((E - E0) * (nz * jb0 + sumLog)) + D * linLW := by
      simpa only [hA, hM, hS, fwq, D, c1, c3, cLoW, qp] using hokW
    have hsum := Nat.add_le_add (Nat.mul_le_mul_left (W - t) h0') (Nat.mul_le_mul_left t hW')
    have hv' := Nat.mul_le_mul_left c1 hv
    have hsq' := Nat.mul_le_mul_left (4 * c1 * phi) hsq
    have hc' := Nat.mul_le_mul_left c3 hcLo_lin
    have hlin' := Nat.mul_le_mul_left D hlin
    set K_j := (420 * fwq * phi) * (nz * (2 * E) * shMul)
    set K_B := D * B86
    set K_E := ((420 * scale) * fwq * phi) * ((E - E0) * (nz * jb0 + sumLog))
    set K_sq := 4 * c1 * phi
    have hj_t : (420 * fwq * phi) * (nz * (2 * E) * (shMul * (jL0 + djL * t + 1))) = K_j * (jL0 + djL * t + 1) := by dsimp only [K_j]; ring
    have hj_0 : (420 * fwq * phi) * (nz * (2 * E) * (shMul * (jL0 + 1))) = K_j * (jL0 + 1) := by dsimp only [K_j]; ring
    have hj_W : (420 * fwq * phi) * (nz * (2 * E) * (shMul * (jL0 + djL * W + 1))) = K_j * (jL0 + djL * W + 1) := by dsimp only [K_j]; ring
    rw [hj_0, hj_W] at hsum; rw [hj_t]
    have hsum1 : (W - t) * (c1 * v0 + K_j * (jL0 + 1) + K_B) + t * (c1 * vW + K_j * (jL0 + djL * W + 1) + K_B) =
        c1 * ((W - t) * v0 + t * vW) + K_j * ((W - t) * (jL0 + 1) + t * (jL0 + djL * W + 1)) + ((W - t) + t) * K_B := by ring
    have hsum2 : (W - t) * (K_sq * sq0 + c3 * cLo0 + K_E + D * linL0) + t * (K_sq * sqW + c3 * cLoW + K_E + D * linLW) =
        K_sq * ((W - t) * sq0 + t * sqW) + c3 * ((W - t) * cLo0 + t * cLoW) + ((W - t) + t) * K_E + D * ((W - t) * linL0 + t * linLW) := by ring
    rw [hsum1, hsum2, hjL_lin, hWsub] at hsum
    have hL_le : W * (c1 * v + K_j * (jL0 + djL * t + 1) + K_B) ≤
        c1 * ((W - t) * v0 + t * vW) + K_j * (W * (jL0 + djL * t + 1)) + W * K_B := by
      have : W * (c1 * v + K_j * (jL0 + djL * t + 1) + K_B) = c1 * (W * v) + K_j * (W * (jL0 + djL * t + 1)) + W * K_B := by ring
      rw [this]; exact Nat.add_le_add_right (Nat.add_le_add_right hv' _) _
    have hR_le : K_sq * ((W - t) * sq0 + t * sqW) + c3 * ((W - t) * cLo0 + t * cLoW) + W * K_E + D * ((W - t) * linL0 + t * linLW) ≤
        W * (K_sq * sq + c3 * cLot + K_E + D * linLt) := by
      have : W * (K_sq * sq + c3 * cLot + K_E + D * linLt) = K_sq * (W * sq) + c3 * (W * cLot) + W * K_E + D * (W * linLt) := by ring
      rw [this]; exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hsq' hc') _) hlin'
    exact hL_le.trans (hsum.trans hR_le)
  exact Nat.le_of_mul_le_mul_left hcomb hW

theorem okHiAff_step {scale shMul qMulV cMulV E E0 phi W t w w0 wW sq sq0 sqW u C Du
    jUS0 djS iu oLoNeg nz sumLog jU0 djU linH0 linHW linHt : ℕ}
    (hW : 0 < W) (ht : t ≤ W) (hCD : C ≤ Du) (hjU0 : R0 ≤ jUS0 + 1)
    (hw : (W - t) * w0 + t * wW ≤ W * w)
    (hsq : (W - t) * sq0 + t * sqW ≤ W * sq)
    (hu : W * u ≤ (W - t) * C + t * Du)
    (hlin : W * linHt ≤ (W - t) * linH0 + t * linHW)
    (hok0 : okHiOne scale shMul qMulV cMulV E E0 phi w0 sq0
      (C * ((jUS0 + 1 - R0) * iu) + oLoNeg) nz sumLog jU0 linH0 = true)
    (hokW : okHiOne scale shMul qMulV cMulV E E0 phi wW sqW
      (Du * ((jUS0 + djS * W + 1 - R0) * iu) + oLoNeg) nz sumLog (jU0 + djU * W) linHW = true) :
    okHiOne scale shMul qMulV cMulV E E0 phi w sq
      (Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add (jUS0 + djS * t) 1) R0) iu)) oLoNeg) nz sumLog (jU0 + djU * t) linHt = true := by
  unfold okHiOne at hok0 hokW ⊢; rw [Nat.ble_eq] at hok0 hokW ⊢
  set fwq := Nat.mul FW qMulV
  set D := Nat.mul fwq shMul
  set c1 := Nat.mul (420 * scale * R0) fwq
  set c3 := Nat.mul (420 * scale * phiWheel) cMulV
  set cHi0 := C * ((jUS0 + 1 - R0) * iu) + oLoNeg
  set cHiW := Du * ((jUS0 + djS * W + 1 - R0) * iu) + oLoNeg
  set cHit := Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add (jUS0 + djS * t) 1) R0) iu)) oLoNeg
  have hcHi_lin : W * cHit ≤ (W - t) * cHi0 + t * cHiW := by
    have hWsub : ((W - t : ℕ) : ℤ) + (t : ℤ) = (W : ℤ) := by exact_mod_cast Nat.sub_add_cancel ht
    have hj0 : ((jUS0 + 1 - R0 : ℕ) : ℤ) = (jUS0 : ℤ) + 1 - (R0 : ℤ) := Nat.cast_sub hjU0
    have hjW : ((jUS0 + djS * W + 1 - R0 : ℕ) : ℤ) = (jUS0 : ℤ) + (djS : ℤ) * (W : ℤ) + 1 - (R0 : ℤ) := by
      have : R0 ≤ jUS0 + djS * W + 1 := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hjt : ((jUS0 + djS * t + 1 - R0 : ℕ) : ℤ) = (jUS0 : ℤ) + (djS : ℤ) * (t : ℤ) + 1 - (R0 : ℤ) := by
      have : R0 ≤ jUS0 + djS * t + 1 := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have huz : (W : ℤ) * (u : ℤ) ≤ ((W - t : ℕ) : ℤ) * (C : ℤ) + (t : ℤ) * (Du : ℤ) := by exact_mod_cast hu
    have hconv_id : (((W - t : ℕ) : ℤ) * (C : ℤ) + (t : ℤ) * (Du : ℤ)) * (((jUS0 + djS * t + 1 - R0 : ℕ) : ℤ) * (iu : ℤ)) ≤
        ((W - t : ℕ) : ℤ) * ((C : ℤ) * (((jUS0 + 1 - R0 : ℕ) : ℤ) * (iu : ℤ))) +
        (t : ℤ) * ((Du : ℤ) * (((jUS0 + djS * W + 1 - R0 : ℕ) : ℤ) * (iu : ℤ))) := by
      rw [hj0, hjW, hjt]
      have hnon : (0 : ℤ) ≤ (djS : ℤ) * ((Du : ℤ) - (C : ℤ)) * (iu : ℤ) * ((t : ℤ) * ((W - t : ℕ) : ℤ)) := by
        have h1 : (0 : ℤ) ≤ (Du : ℤ) - (C : ℤ) := by omega
        positivity
      have hdiff : ((W - t : ℕ) : ℤ) * ((C : ℤ) * (((jUS0 : ℤ) + 1 - (R0 : ℤ)) * (iu : ℤ))) +
          (t : ℤ) * ((Du : ℤ) * (((jUS0 : ℤ) + (djS : ℤ) * (W : ℤ) + 1 - (R0 : ℤ)) * (iu : ℤ))) -
          (((W - t : ℕ) : ℤ) * (C : ℤ) + (t : ℤ) * (Du : ℤ)) * (((jUS0 : ℤ) + (djS : ℤ) * (t : ℤ) + 1 - (R0 : ℤ)) * (iu : ℤ)) =
          (djS : ℤ) * ((Du : ℤ) - (C : ℤ)) * (iu : ℤ) * ((t : ℤ) * ((W - t : ℕ) : ℤ)) := by
        rw [← hWsub]; ring
      linarith [hdiff, hnon]
    have hctz : (cHit : ℤ) = (u : ℤ) * (((jUS0 + djS * t + 1 - R0 : ℕ) : ℤ) * (iu : ℤ)) + (oLoNeg : ℤ) := by
      dsimp only [cHit]; change ((u * ((jUS0 + djS * t + 1 - R0) * iu) + oLoNeg : ℕ) : ℤ) = _; push_cast; ring
    have hz : ((W * cHit : ℕ) : ℤ) ≤ (((W - t) * cHi0 + t * cHiW : ℕ) : ℤ) := by
      push_cast; rw [hctz]; dsimp only [cHi0, cHiW]; push_cast
      have hfac : (0 : ℤ) ≤ (((jUS0 + djS * t + 1 - R0 : ℕ) : ℤ) * (iu : ℤ)) := by positivity
      have hm := mul_le_mul_of_nonneg_right huz hfac
      have ho : ((W - t : ℕ) : ℤ) * (oLoNeg : ℤ) + (t : ℤ) * (oLoNeg : ℤ) = (W : ℤ) * (oLoNeg : ℤ) := by rw [← add_mul, hWsub]
      linarith [hconv_id, hm, ho]
    exact_mod_cast hz
  have hWsub : (W - t) + t = W := Nat.sub_add_cancel ht
  have hjU_lin : (W - t) * (jU0 + 1) + t * (jU0 + djU * W + 1) = W * (jU0 + djU * t + 1) := by
    have hz : (((W - t) * (jU0 + 1) + t * (jU0 + djU * W + 1) : ℕ) : ℤ) = ((W * (jU0 + djU * t + 1) : ℕ) : ℤ) := by
      have hWsubZ : ((W - t : ℕ) : ℤ) + (t : ℤ) = (W : ℤ) := by exact_mod_cast hWsub
      push_cast; rw [← hWsubZ]; ring
    exact_mod_cast hz
  have hcomb : W * (D * linHt + c3 * cHit + (420 * fwq * phi) * ((nz * (2 * E) + 9) * (shMul * (jU0 + djU * t + 1)))) ≤
      W * (c1 * w + (4 * c1 * phi) * sq + ((420 * scale) * fwq * phi) * ((E - E0) * (nz * jb0 + sumLog)) + D * B86) := by
    have hA : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
    have hM : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
    have hS : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
    have h0' : D * linH0 + c3 * cHi0 + (420 * fwq * phi) * ((nz * (2 * E) + 9) * (shMul * (jU0 + 1))) ≤
        c1 * w0 + (4 * c1 * phi) * sq0 + ((420 * scale) * fwq * phi) * ((E - E0) * (nz * jb0 + sumLog)) + D * B86 := by
      simpa only [hA, hM, hS, fwq, D, c1, c3, cHi0] using hok0
    have hW' : D * linHW + c3 * cHiW + (420 * fwq * phi) * ((nz * (2 * E) + 9) * (shMul * (jU0 + djU * W + 1))) ≤
        c1 * wW + (4 * c1 * phi) * sqW + ((420 * scale) * fwq * phi) * ((E - E0) * (nz * jb0 + sumLog)) + D * B86 := by
      simpa only [hA, hM, hS, fwq, D, c1, c3, cHiW] using hokW
    have hsum := Nat.add_le_add (Nat.mul_le_mul_left (W - t) h0') (Nat.mul_le_mul_left t hW')
    have hw' := Nat.mul_le_mul_left c1 hw
    have hsq' := Nat.mul_le_mul_left (4 * c1 * phi) hsq
    have hc' := Nat.mul_le_mul_left c3 hcHi_lin
    have hlin' := Nat.mul_le_mul_left D hlin
    set K_j := (420 * fwq * phi) * ((nz * (2 * E) + 9) * shMul)
    set K_B := D * B86
    set K_E := ((420 * scale) * fwq * phi) * ((E - E0) * (nz * jb0 + sumLog))
    set K_sq := 4 * c1 * phi
    have hj_t : (420 * fwq * phi) * ((nz * (2 * E) + 9) * (shMul * (jU0 + djU * t + 1))) = K_j * (jU0 + djU * t + 1) := by dsimp only [K_j]; ring
    have hj_0 : (420 * fwq * phi) * ((nz * (2 * E) + 9) * (shMul * (jU0 + 1))) = K_j * (jU0 + 1) := by dsimp only [K_j]; ring
    have hj_W : (420 * fwq * phi) * ((nz * (2 * E) + 9) * (shMul * (jU0 + djU * W + 1))) = K_j * (jU0 + djU * W + 1) := by dsimp only [K_j]; ring
    rw [hj_0, hj_W] at hsum; rw [hj_t]
    have hsum1 : (W - t) * (D * linH0 + c3 * cHi0 + K_j * (jU0 + 1)) + t * (D * linHW + c3 * cHiW + K_j * (jU0 + djU * W + 1)) =
        D * ((W - t) * linH0 + t * linHW) + c3 * ((W - t) * cHi0 + t * cHiW) + K_j * ((W - t) * (jU0 + 1) + t * (jU0 + djU * W + 1)) := by ring
    have hsum2 : (W - t) * (c1 * w0 + K_sq * sq0 + K_E + K_B) + t * (c1 * wW + K_sq * sqW + K_E + K_B) =
        c1 * ((W - t) * w0 + t * wW) + K_sq * ((W - t) * sq0 + t * sqW) + ((W - t) + t) * (K_E + K_B) := by ring
    rw [hsum1, hsum2, hjU_lin, hWsub] at hsum
    have hL_le : W * (D * linHt + c3 * cHit + K_j * (jU0 + djU * t + 1)) ≤
        D * ((W - t) * linH0 + t * linHW) + c3 * ((W - t) * cHi0 + t * cHiW) + K_j * (W * (jU0 + djU * t + 1)) := by
      have : W * (D * linHt + c3 * cHit + K_j * (jU0 + djU * t + 1)) = D * (W * linHt) + c3 * (W * cHit) + K_j * (W * (jU0 + djU * t + 1)) := by ring
      rw [this]; exact Nat.add_le_add_right (Nat.add_le_add hlin' hc') _
    have hR_le : c1 * ((W - t) * w0 + t * wW) + K_sq * ((W - t) * sq0 + t * sqW) + W * (K_E + K_B) ≤
        W * (c1 * w + K_sq * sq + K_E + K_B) := by
      have : W * (c1 * w + K_sq * sq + K_E + K_B) = c1 * (W * w) + K_sq * (W * sq) + W * (K_E + K_B) := by ring
      rw [this]; exact Nat.add_le_add_right (Nat.add_le_add hw' hsq') _
    exact hL_le.trans (hsum.trans hR_le)
  exact Nat.le_of_mul_le_mul_left hcomb hW

theorem lin_affine_eq {a d neg r0 dr W t : ℕ} (ht : t ≤ W)
    (hsub : neg ≠ 0 → d * (r0 + dr * W) ≤ a) :
    let val := fun r => if Nat.beq neg 0 then Nat.add a (Nat.mul d r) else Nat.sub a (Nat.mul d r)
    W * val (r0 + dr * t) = (W - t) * val r0 + t * val (r0 + dr * W) := by
  intro val
  have hWsub : (W - t) + t = W := Nat.sub_add_cancel ht
  by_cases hn : neg = 0
  · subst hn; dsimp only [val]
    have hbt : Nat.beq 0 0 = true := by decide
    simp only [hbt, ↓reduceIte]
    have hz : ((W * (a + d * (r0 + dr * t)) : ℕ) : ℤ) = (((W - t) * (a + d * r0) + t * (a + d * (r0 + dr * W)) : ℕ) : ℤ) := by
      have hWsubZ : ((W - t : ℕ) : ℤ) + (t : ℤ) = (W : ℤ) := by exact_mod_cast hWsub
      push_cast; rw [← hWsubZ]; ring
    exact_mod_cast hz
  · have hbf : Nat.beq neg 0 = false := by cases hc : Nat.beq neg 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hc) hn
    dsimp only [val]; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    have hleW : d * (r0 + dr * W) ≤ a := hsub hn
    have hle0 : d * r0 ≤ a := le_trans (Nat.mul_le_mul_left d (Nat.le_add_right _ _)) hleW
    have hlet : d * (r0 + dr * t) ≤ a := le_trans (Nat.mul_le_mul_left d (Nat.add_le_add_left (Nat.mul_le_mul_left dr ht) r0)) hleW
    have hz : ((W * (a - d * (r0 + dr * t)) : ℕ) : ℤ) = (((W - t) * (a - d * r0) + t * (a - d * (r0 + dr * W)) : ℕ) : ℤ) := by
      have hWsubZ : ((W - t : ℕ) : ℤ) + (t : ℤ) = (W : ℤ) := by exact_mod_cast hWsub
      push_cast [Nat.cast_sub hlet, Nat.cast_sub hle0, Nat.cast_sub hleW]; rw [← hWsubZ]; ring
    exact_mod_cast hz

/-! ### Vectorized 32-bit Packed Prefix-Sum Density Scanner (`fastScan5`) -/

def maskWP (W p N : ℕ) : ℕ :=
  ones (Nat.mul W p) (Nat.div N p)

def invModAux (q p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => if Nat.beq (Nat.mod (Nat.mul q r) p) 1 then r else invModAux q p k (Nat.add r 1)

def prefSumW (maskN : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, sh, x =>
    bindN (Nat.land (Nat.add x (Nat.shiftLeft x sh)) maskN) fun x1 =>
    bindN (Nat.mul 2 sh) fun sh1 =>
    prefSumW maskN k sh1 x1

def allLeW (W a b oN topM : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight (Nat.sub (Nat.add topM b) a) (Nat.sub W 1)) oN) oN

def bindPtabW {α : Type} (W q N : ℕ) : List ℕ → (List (ℕ × ℕ × ℕ) → α) → α
  | [], k => k []
  | p :: ps, k =>
    bindN (maskWP W p N) fun mp =>
    bindN (invModAux q p p 0) fun iqp =>
    bindPtabW W q N ps fun rest => k ((p, mp, iqp) :: rest)

theorem bindPtabW_eq {α : Type} (W q N : ℕ) (ps : List ℕ) (k : List (ℕ × ℕ × ℕ) → α) :
    bindPtabW W q N ps k = k (ps.map fun p => (p, maskWP W p N, invModAux q p p 0)) := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih => unfold bindPtabW; simp only [bindN_eq, ih, List.map_cons]

def badMaskW (W q a : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (p, mp, iqp) :: rest =>
    bindN (Nat.mod (Nat.mul (Nat.sub p (Nat.mod a p)) iqp) p) fun r =>
    Nat.lor (Nat.shiftLeft mp (Nat.mul W r)) (badMaskW W q a rest)

def fastScanW (W d q P : ℕ) (ps : List ℕ) (T E : ℕ) : Bool :=
  bindN (Nat.div P q) fun N =>
  bindN (Nat.sub (Nat.shiftLeft 1 (Nat.mul W N)) 1) fun maskN =>
  bindN (ones W N) fun oN =>
  bindN (Nat.shiftLeft oN (Nat.sub W 1)) fun topM =>
  bindN (packTree W d N 0 id) fun ramp =>
  bindN (Nat.mul (Nat.mul T q) ramp) fun TL =>
  bindN (Nat.mul E oN) fun EO =>
  bindN (Nat.add TL EO) fun TLE =>
  bindN (Nat.add TL (Nat.mul (Nat.mul T q) oN)) fun TLq =>
  bindPtabW W q N ps fun ptab =>
  allRange 7 (Nat.sub q 1) 1 fun a =>
    if !decide (a.Coprime q) then true else
    bindN (badMaskW W q a ptab) fun bad =>
    bindN (Nat.sub oN bad) fun good =>
    bindN (prefSumW maskN d W good) fun V1 =>
    bindN (Nat.land (Nat.shiftLeft V1 W) maskN) fun V0 =>
    bindN (Nat.mul P V0) fun PV0 =>
    bindN (Nat.mul P V1) fun PV1 =>
    bindN (Nat.mul (Nat.mul T a) oN) fun TaO =>
    Nat.beq (Nat.shiftRight V1 (Nat.mul W (Nat.sub N 1))) T &&
    allLeW W PV0 TLE oN topM &&
    allLeW W (Nat.add TL TaO) (Nat.add PV0 EO) oN topM &&
    allLeW W PV1 (Nat.add TLE TaO) oN topM &&
    allLeW W TLq (Nat.add PV1 EO) oN topM

private theorem packedW_bit {W N : ℕ} (hW : 2 ≤ W) {f : ℕ → ℕ} (hf : ∀ j < N, f j ≤ 1) (k : ℕ) :
    (packed W N f).testBit k = (decide (k / W < N) && decide (k % W = 0) && decide (f (k / W) = 1)) := by
  have hW0 : 0 < W := by omega
  have h2W : 2 ≤ 2 ^ W := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW)
  have hfit : Fits W N f := fun j hj => lt_of_le_of_lt (hf j hj) (by omega)
  by_cases hlt : k / W < N
  · have hk : k = W * (k / W) + k % W := by have := Nat.div_add_mod k W; omega
    have htb := lane_word W N f hfit hlt
    have hbit : (packed W N f).testBit k = (lane W (k / W) (packed W N f)).testBit (k % W) := by
      unfold lane
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp only [Nat.mod_lt k hW0, decide_true, Bool.true_and, ← hk]
    rw [hbit, htb]
    have hf1 := hf (k / W) hlt
    by_cases hm0 : k % W = 0
    · rw [hm0]; simp only [hlt, decide_true, Bool.true_and]
      interval_cases (f (k / W)) <;> decide
    · simp only [hlt, hm0, decide_true, decide_false, Bool.true_and, Bool.false_and]
      have hge1 : 1 ≤ k % W := by omega
      interval_cases (f (k / W))
      · simp
      · rw [Nat.testBit_eq_false_of_lt]; calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (k % W) := Nat.pow_le_pow_right (by decide) hge1
  · simp only [hlt, decide_false, Bool.false_and]
    apply Nat.testBit_eq_false_of_lt
    have hbd : packed W N f < 2 ^ (W * N) := packed_bound f hfit
    have hle : W * N ≤ k := by
      have := Nat.div_add_mod k W
      have : N ≤ k / W := by omega
      have : W * N ≤ W * (k / W) := Nat.mul_le_mul_left W this
      omega
    exact hbd.trans_le (Nat.pow_le_pow_right (by decide) hle)

private theorem packedW_lor {W N : ℕ} (hW : 2 ≤ W) {f g : ℕ → ℕ}
    (hf : ∀ j < N, f j ≤ 1) (hg : ∀ j < N, g j ≤ 1) :
    Nat.lor (packed W N f) (packed W N g) = packed W N (fun j => if f j = 1 ∨ g j = 1 then 1 else 0) := by
  have hfg : ∀ j < N, (if f j = 1 ∨ g j = 1 then 1 else 0) ≤ 1 := fun j _ => by split_ifs <;> omega
  apply Nat.eq_of_testBit_eq; intro k
  change ((packed W N f) ||| (packed W N g)).testBit k = _
  rw [Nat.testBit_or, packedW_bit hW hf, packedW_bit hW hg, packedW_bit hW hfg]
  by_cases h1 : k / W < N <;> by_cases h2 : k % W = 0 <;> simp [h1, h2]

private theorem maskWP_shift_eq {W p N r : ℕ} (hW : 2 ≤ W) (hp : 0 < p) (hdvd : p ∣ N) (hr : r < p) :
    Nat.shiftLeft (maskWP W p N) (Nat.mul W r) = packed W N (fun j => if j % p = r then 1 else 0) := by
  unfold maskWP
  have h1 : Nat.shiftLeft (ones (Nat.mul W p) (Nat.div N p)) (Nat.mul W r) =
      (∑ i ∈ range (N / p), (2 ^ (W * p)) ^ i) * (2 ^ W) ^ r := by
    change (ones (W * p) (N / p)) <<< (W * r) = _
    rw [Nat.shiftLeft_eq, pow_mul]; congr 1
    rw [ones_eq (W * p) (N / p) (Nat.mul_pos (by omega) hp)]; unfold packed O08DWords.word
    simp only [one_mul]
  rw [h1, Finset.sum_mul]; unfold packed O08DWords.word
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun j => j % p = r)]
  symm
  refine Finset.sum_bij (fun j _ => j / p) ?_ ?_ ?_ ?_
  · intro j hj; obtain ⟨hjN, _⟩ := mem_filter.mp hj
    rw [mem_range]; exact (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.div_mul_cancel hdvd]; exact mem_range.mp hjN)
  · intro a ha b hb heq
    have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2
    rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, heq, ha', hb']
  · intro i hi
    refine ⟨p * i + r, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩
    · have hi' := mem_range.mp hi
      have hNp : p * (N / p) = N := Nat.mul_div_cancel' hdvd
      have : p * i + p ≤ p * (N / p) := by rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left p (by omega)
      omega
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]
  · intro j hj
    have hmod := (mem_filter.mp hj).2
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    have hdm : p * (j / p) + r = j := by rw [← hmod]; exact Nat.div_add_mod j p
    rw [show W * p * (j / p) + W * r = W * (p * (j / p) + r) by ring, hdm]

private theorem prefSumW_eq {W N : ℕ} {d : ℕ → ℕ}
    (hd : ∀ j < N, d j ≤ 1) (hN_lt : N < 2 ^ W) :
    ∀ k m,
      prefSumW (Nat.sub (Nat.shiftLeft 1 (Nat.mul W N)) 1) k (W * 2 ^ m)
        (packed W N (fun j => ∑ i ∈ range (min (j + 1) (2 ^ m)), d (j - i))) =
      packed W N (fun j => ∑ i ∈ range (min (j + 1) (2 ^ (m + k))), d (j - i))
  | 0, m => by simp [prefSumW]
  | k + 1, m => by
    unfold prefSumW; simp only [bindN_eq]
    have hmask : Nat.sub (Nat.shiftLeft 1 (Nat.mul W N)) 1 = 2 ^ (W * N) - 1 := by
      change (1 <<< (W * N)) - 1 = _; rw [Nat.shiftLeft_eq, one_mul]
    set s := 2 ^ m
    set f := fun j => ∑ i ∈ range (min (j + 1) s), d (j - i)
    set g := fun j => ∑ i ∈ range (min (j + 1) (2 * s)), d (j - i)
    have hsum_bd : ∀ j < N, ∀ t, (∑ i ∈ range (min (j + 1) t), d (j - i)) ≤ N := fun j hj t => by
      calc ∑ i ∈ range (min (j + 1) t), d (j - i)
          ≤ ∑ _i ∈ range (min (j + 1) t), 1 := Finset.sum_le_sum fun i hi => hd _ (by have := mem_range.mp hi; omega)
        _ = min (j + 1) t := by simp
        _ ≤ N := by omega
    have hf_fit : Fits W N f := fun j hj => (hsum_bd j hj s).trans_lt hN_lt
    have hg_fit : Fits W N g := fun j hj => (hsum_bd j hj (2 * s)).trans_lt hN_lt
    have hg_point : ∀ j, g j = f j + if s ≤ j then f (j - s) else 0 := fun j => by
      dsimp only [f, g]
      by_cases hsj : s ≤ j
      · rw [ite_eq_left hsj]
        have hmin1 : min (j + 1) s = s := Nat.min_eq_right (by omega)
        have hmin2 : min (j + 1) (2 * s) = s + min (j - s + 1) s := by omega
        rw [hmin1, hmin2, Finset.sum_range_add]
        congr 1; apply Finset.sum_congr rfl; intro i _; congr 1; omega
      · simp only [hsj, ↓reduceIte, Nat.add_zero]
        have hmin1 : min (j + 1) s = j + 1 := Nat.min_eq_left (by omega)
        have hmin2 : min (j + 1) (2 * s) = j + 1 := Nat.min_eq_left (by omega)
        rw [hmin1, hmin2]
    have hshift : Nat.land (Nat.add (packed W N f) (Nat.shiftLeft (packed W N f) (W * s))) (Nat.sub (Nat.shiftLeft 1 (Nat.mul W N)) 1) =
        packed W N g := by
      have hsh_eq : Nat.land (Nat.add (packed W N f) (Nat.shiftLeft (packed W N f) (W * s))) (Nat.sub (Nat.shiftLeft 1 (Nat.mul W N)) 1) =
          (packed W N f + packed W N f * 2 ^ (W * s)) % 2 ^ (W * N) := by
        rw [hmask]; change ((packed W N f + ((packed W N f) <<< (W * s))) &&& (2 ^ (W * N) - 1)) = _
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
      rw [hsh_eq]
      by_cases hsN : s ≤ N
      · have hdecomp : packed W N f * 2 ^ (W * s) =
            packed W N (fun j => if s ≤ j then f (j - s) else 0) +
            packed W s (fun i => f (N - s + i)) * 2 ^ (W * N) := by
          have h1 : N = (N - s) + s := by omega
          conv_lhs => rw [h1, packed_split W (N - s) s f]
          rw [Nat.add_mul, Nat.mul_assoc, ← pow_mul, ← pow_add, show W * (N - s) + W * s = W * N by rw [← Nat.mul_add, Nat.sub_add_cancel hsN]]
          congr 1
          have h2 : N = s + (N - s) := by omega
          conv_rhs => rw [h2, packed_split W s (N - s)]
          have hleft : packed W s (fun j => if s ≤ j then f (j - s) else 0) = 0 := by
            unfold packed O08DWords.word; apply Finset.sum_eq_zero; intro j hj
            dsimp only; rw [ite_eq_right (by have := mem_range.mp hj; omega), zero_mul]
          have hright : packed W (N - s) (fun i => if s ≤ s + i then f (s + i - s) else 0) = packed W (N - s) f := by
            apply same_pack; intro i _; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
          rw [hleft, Nat.zero_add, hright, ← pow_mul]
        rw [hdecomp, ← Nat.add_assoc, Nat.add_mul_mod_self_right, pack_add W N]
        have hfg : packed W N (fun j => f j + if s ≤ j then f (j - s) else 0) = packed W N g :=
          same_pack fun j _ => (hg_point j).symm
        rw [hfg]
        exact Nat.mod_eq_of_lt (packed_bound g hg_fit)
      · have hpow : 2 ^ (W * s) = 2 ^ (W * (s - N)) * 2 ^ (W * N) := by
          rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (packed_bound f hf_fit)]
        apply same_pack; intro j hj
        rw [hg_point j, ite_eq_right (by omega), Nat.add_zero]
    have hsh2 : Nat.mul 2 (W * 2 ^ m) = W * 2 ^ (m + 1) := by change 2 * (W * 2 ^ m) = W * 2 ^ (m + 1); rw [pow_succ]; ring
    have hg_eq : g = fun j => ∑ i ∈ range (min (j + 1) (2 ^ (m + 1))), d (j - i) := by
      funext j; dsimp only [g, s]; rw [pow_succ]; ring_nf
    rw [hshift, hsh2, hg_eq]
    have hrec := prefSumW_eq hd hN_lt k (m + 1)
    rwa [show m + 1 + k = m + (k + 1) by omega] at hrec

private theorem of_allLeW {W N : ℕ} (hW : 2 ≤ W) {f g : ℕ → ℕ}
    (hf : ∀ j < N, f j < 2 ^ (W - 1)) (hg : ∀ j < N, g j < 2 ^ (W - 1))
    (h : allLeW W (packed W N f) (packed W N g) (ones W N) (Nat.shiftLeft (ones W N) (Nat.sub W 1)) = true)
    {j : ℕ} (hj : j < N) : f j ≤ g j := by
  have hW0 : 0 < W := by omega
  have hpowW : 2 ^ (W - 1) + 2 ^ (W - 1) = 2 ^ W := by
    rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have h1W : 1 < 2 ^ W := lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW)
  have h2W : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
  let values := fun i => 2 ^ (W - 1) + g i - f i
  have hlarge (i : ℕ) (hi : i < N) : f i ≤ 2 ^ (W - 1) + g i := (hf i hi).le.trans (Nat.le_add_right ..)
  have hfit : Fits W N values := fun i hi => by
    have := hg i hi; dsimp only [values]; omega
  unfold allLeW at h
  have hz := Nat.eq_of_beq_eq_true h
  have hsh : Nat.shiftLeft (ones W N) (Nat.sub W 1) = ones W N * 2 ^ (W - 1) := by
    change (ones W N) <<< (W - 1) = _; exact Nat.shiftLeft_eq _ (W - 1)
  have hhm : mask W N 1 = ones W N := by simp [mask]
  have hsub_eq : Nat.sub (Nat.add (Nat.shiftLeft (ones W N) (Nat.sub W 1)) (packed W N g)) (packed W N f) = packed W N values := by
    rw [hsh]; change ones W N * 2 ^ (W - 1) + packed W N g - packed W N f = _
    rw [constant_eq W N (2 ^ (W - 1)) hW0, pack_add, pack_sub W N _ _ hlarge]
  rw [hsub_eq] at hz
  have hsl : O08DLanes.slice W N (W - 1) 1 (packed W N values) = ones W N := by
    unfold O08DLanes.slice; rw [hhm]; exact hz
  rw [slice_eq hW0 (W - 1) 1 values hfit (by omega), ones_eq W N hW0] at hsl
  have he := congrArg (lane W j) hsl
  have hone : Fits W N (fun _ => 1) := fun _ _ => h1W
  rw [lane_word W N _ (fun i _ => (Nat.mod_lt _ (by decide : 0 < 2 ^ 1)).trans_le h2W) hj,
      lane_word W N _ hone hj] at he
  by_contra! hbad
  have hlt : values j < 2 ^ (W - 1) := by dsimp only [values]; have := hf j hj; omega
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.zero_ne_one] at he

private theorem invModAux_spec (q p : ℕ) (hp : 1 < p) (hcop : q.Coprime p) :
    (q * invModAux q p p 0) % p = 1 := by
  have hex : ∃ r < p, (q * r) % p = 1 := by
    have : NeZero p := ⟨by omega⟩
    have : Fact (1 < p) := ⟨hp⟩
    have hu : IsUnit (q : ZMod p) := (ZMod.isUnit_iff_coprime q p).mpr hcop
    obtain ⟨u, hu'⟩ := hu
    refine ⟨(u⁻¹ : (ZMod p)ˣ).val.val, ZMod.val_lt _, ?_⟩
    have hmul : ((q * (u⁻¹ : (ZMod p)ˣ).val.val : ℕ) : ZMod p) = (1 : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val, ← hu']; exact Units.mul_inv u
    have h1 := congrArg ZMod.val hmul
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  have hgen : ∀ k s, (∃ r, s ≤ r ∧ r < s + k ∧ (q * r) % p = 1) → (q * invModAux q p k s) % p = 1 := by
    intro k; induction k with
    | zero => intro s ⟨r, h1, h2, _⟩; omega
    | succ k ih =>
      intro s ⟨r, h1, h2, h3⟩; unfold invModAux
      by_cases hs : (q * s) % p = 1
      · have hb : Nat.beq (Nat.mod (Nat.mul q s) p) 1 = true := by change ((q * s) % p == 1) = true; simp [hs]
        rw [ite_eq_left hb]; exact hs
      · have hb : Nat.beq (Nat.mod (Nat.mul q s) p) 1 = false := by
          cases hc : Nat.beq (Nat.mod (Nat.mul q s) p) 1; rfl; exact absurd (Nat.eq_of_beq_eq_true hc) hs
        rw [ite_eq_right (by rw [hb]; decide)]
        exact ih (s + 1) ⟨r, by have : r ≠ s := fun h => hs (h ▸ h3); omega, by omega, h3⟩
  exact hgen p 0 (by obtain ⟨r, hr1, hr2⟩ := hex; exact ⟨r, Nat.zero_le r, by omega, hr2⟩)

private theorem hdiv_mod_iff {q p iq a : ℕ} (hp : Nat.Prime p) (hiq : (q * iq) % p = 1) (j : ℕ) :
    p ∣ (q * j + a) ↔ j % p = ((p - a % p) * iq) % p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hqiq : ((q : ZMod p) * (iq : ZMod p)) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, hiq, Nat.cast_one]
  have hpa : (((p - a % p : ℕ) : ZMod p)) = -(a : ZMod p) := by
    have hlt : a % p ≤ p := (Nat.mod_lt a hp.pos).le
    have h1 : (((p - a % p) + a % p : ℕ) : ZMod p) = 0 := by rw [Nat.sub_add_cancel hlt, ZMod.natCast_self]
    push_cast at h1; rw [ZMod.natCast_mod] at h1
    exact eq_neg_of_add_eq_zero_left h1
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff', Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hpa]
  constructor
  · intro h0
    have hmul := congrArg (fun z : ZMod p => (iq : ZMod p) * z) h0
    rw [mul_zero, mul_add] at hmul
    have : (iq : ZMod p) * ((q : ZMod p) * (j : ZMod p)) = (j : ZMod p) := by
      rw [← mul_assoc, mul_comm (iq : ZMod p), hqiq, one_mul]
    rw [this] at hmul
    calc (j : ZMod p) = -((iq : ZMod p) * (a : ZMod p)) := eq_neg_of_add_eq_zero_left hmul
      _ = -(a : ZMod p) * (iq : ZMod p) := by ring
  · intro hj
    rw [hj]
    calc (q : ZMod p) * (-(a : ZMod p) * (iq : ZMod p)) + (a : ZMod p)
        = -(((q : ZMod p) * (iq : ZMod p)) * (a : ZMod p)) + (a : ZMod p) := by ring
      _ = 0 := by rw [hqiq, one_mul, neg_add_cancel]

private theorem badMaskW_eq {W q N a : ℕ} (hW : 2 ≤ W) (ps : List ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hc : ∀ p ∈ ps, q.Coprime p) (hdvd : ∀ p ∈ ps, p ∣ N) :
    badMaskW W q a (ps.map fun p => (p, maskWP W p N, invModAux q p p 0)) =
      packed W N (fun j => if ∃ p ∈ ps, p ∣ (q * j + a) then 1 else 0) := by
  induction ps with
  | nil =>
    simp [badMaskW, packed, O08DWords.word]
  | cons p ps ih =>
    have hp0 : Nat.Prime p := hp p (List.mem_cons_self ..)
    have hc0 : q.Coprime p := hc p (List.mem_cons_self ..)
    have hd0 : p ∣ N := hdvd p (List.mem_cons_self ..)
    have hiq := invModAux_spec q p hp0.one_lt hc0
    have hih := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      (fun x hx => hdvd x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, badMaskW, bindN_eq]
    set r := Nat.mod (Nat.mul (Nat.sub p (Nat.mod a p)) (invModAux q p p 0)) p
    have hr_lt : r < p := Nat.mod_lt _ hp0.pos
    rw [hih, maskWP_shift_eq hW hp0.pos hd0 hr_lt,
        packedW_lor hW (fun j _ => by split_ifs <;> omega) (fun j _ => by split_ifs <;> omega)]
    apply same_pack; intro j _
    have hiff : j % p = r ↔ p ∣ (q * j + a) := (hdiv_mod_iff hp0 hiq j).symm
    by_cases h1 : p ∣ (q * j + a) <;> by_cases h2 : ∃ x ∈ ps, x ∣ (q * j + a)
    · have hj : j % p = r := hiff.mpr h1
      simp [hj, h1, h2]
    · have hj : j % p = r := hiff.mpr h1
      simp [hj, h1, h2]
    · have hj : ¬ j % p = r := fun h => h1 (hiff.mp h)
      simp [hj, h1, h2]
    · have hj : ¬ j % p = r := fun h => h1 (hiff.mp h)
      simp [hj, h1, h2]

private theorem coprime_list_prod_iff {x : ℕ} : ∀ (ps : List ℕ),
    (∀ p ∈ ps, Nat.Prime p) → (x.Coprime ps.prod ↔ ¬ ∃ p ∈ ps, p ∣ x)
  | [], _ => by simp
  | p :: ps, hp => by
    have hp0 := hp p (List.mem_cons_self ..)
    have hih := coprime_list_prod_iff (x := x) ps (fun r hr => hp r (List.mem_cons_of_mem _ hr))
    rw [List.prod_cons, Nat.coprime_mul_iff_right, hih, Nat.coprime_comm, hp0.coprime_iff_not_dvd]
    simp only [List.mem_cons, exists_eq_or_imp, not_or]

theorem fastScanW_sound {W d q P T E : ℕ} {ps : List ℕ} {f : ℕ → ℕ → ℕ}
    (hW : 2 ≤ W)
    (hq1 : 1 < q) (hq128 : q - 1 ≤ 2 ^ 7)
    (hP : P = q * ps.prod)
    (hp : ∀ p ∈ ps, Nat.Prime p)
    (hc : ∀ p ∈ ps, q.Coprime p)
    (hN_le : ps.prod ≤ 2 ^ d)
    (hfit : P * ps.prod + T * P + E < 2 ^ (W - 1))
    (hf : O08DEndpointRank.RankCorrect q P f)
    (hok : fastScanW W d q P ps T E = true) :
    O08DSparsePeriod.test q P T E f = true := by
  set N := ps.prod
  have hW0 : 0 < W := by omega
  have hq0 : 0 < q := by omega
  have hN_eq : P / q = N := by rw [hP, Nat.mul_div_cancel_left N hq0]
  have hN_pos : 0 < N := by
    have hpos : ∀ l : List ℕ, (∀ p ∈ l, 0 < p) → 0 < l.prod := fun l hl => by
      induction l with
      | nil => decide
      | cons a t ih => rw [List.prod_cons]; exact Nat.mul_pos (hl a (List.mem_cons_self ..)) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact hpos ps (fun p hpm => (hp p hpm).pos)
  have hP_pos : 0 < P := by rw [hP]; exact Nat.mul_pos hq0 hN_pos
  have hN_le_PN : N ≤ P * N := Nat.le_mul_of_pos_left N hP_pos
  have h2Wm1_lt : 2 ^ (W - 1) < 2 ^ W := Nat.pow_lt_pow_right (by decide) (by omega)
  have hN_lt : N < 2 ^ W := by omega
  unfold fastScanW at hok; simp only [bindN_eq, bindPtabW_eq] at hok
  have hDiv : Nat.div P q = N := hN_eq
  rw [hDiv] at hok
  have hall := (allRange_eq 7 (Nat.sub q 1) 1 _ hq128).mp hok
  apply List.all_eq_true.mpr; intro a ha_mem
  have ha : a < q := List.mem_range.mp ha_mem
  change (!decide (a.Coprime q) || (_ && _)) = true
  by_cases hcop : a.Coprime q
  · have hap : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0; have : q = 1 := by simpa using hcop
      omega
    have ha_ok := hall (a - 1) (by change a - 1 < q - 1; omega)
    have ha_eq : 1 + (a - 1) = a := by omega
    rw [ha_eq] at ha_ok
    have hncop : (!decide (a.Coprime q)) = false := by rw [decide_eq_true hcop]; rfl
    rw [hncop] at ha_ok; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ha_ok
    obtain ⟨⟨⟨⟨hEnd, hL1⟩, hL2⟩, hL3⟩, hL4⟩ := ha_ok
    have hdvd_all : ∀ p ∈ ps, p ∣ N := fun p hpm => List.dvd_prod hpm
    have hbad_eq : badMaskW W q a (ps.map fun p => (p, maskWP W p N, invModAux q p p 0)) =
        packed W N (fun j => 1 - O08DSparseScan.delta q P a j) := by
      rw [badMaskW_eq hW ps hp hc hdvd_all]
      apply same_pack; intro j _
      unfold O08DSparseScan.delta
      have hcq : (q * j + a).Coprime q := by
        rw [Nat.coprime_comm, Nat.coprime_mul_left_add_right]; exact hcop.symm
      have hcop_iff : (q * j + a).Coprime P ↔ ¬ ∃ p ∈ ps, p ∣ (q * j + a) := by
        rw [hP, Nat.coprime_mul_iff_right, coprime_list_prod_iff ps hp]
        exact ⟨fun h => h.2, fun h => ⟨hcq, h⟩⟩
      by_cases h : (q * j + a).Coprime P
      · rw [ite_eq_left h, Nat.sub_self, ite_eq_right (hcop_iff.mp h)]
      · rw [ite_eq_right h, Nat.sub_zero, ite_eq_left (by by_contra he; exact h (hcop_iff.mpr he))]
    have hgood_eq : Nat.sub (ones W N) (packed W N (fun j => 1 - O08DSparseScan.delta q P a j)) =
        packed W N (O08DSparseScan.delta q P a) := by
      change ones W N - packed W N (fun j => 1 - O08DSparseScan.delta q P a j) = _
      rw [ones_eq W N hW0, pack_sub W N _ _ (fun j _ => by unfold O08DSparseScan.delta; split_ifs <;> omega)]
      apply same_pack; intro j _; unfold O08DSparseScan.delta; split_ifs <;> omega
    have hV1_eq : prefSumW (Nat.sub (Nat.shiftLeft 1 (Nat.mul W N)) 1) d W (packed W N (O08DSparseScan.delta q P a)) =
        packed W N (fun j => O08DSparseScan.apCount q P a (j + 1)) := by
      have h0 := prefSumW_eq (W := W) (N := N) (d := O08DSparseScan.delta q P a)
        (fun j _ => by unfold O08DSparseScan.delta; split_ifs <;> omega) hN_lt d 0
      have hl0 : packed W N (fun j => ∑ i ∈ range (min (j + 1) (2 ^ 0)), O08DSparseScan.delta q P a (j - i)) =
          packed W N (O08DSparseScan.delta q P a) := by
        apply same_pack; intro j _; simp
      rw [show (W * 2 ^ 0 : ℕ) = W by ring, hl0] at h0
      rw [h0]; apply same_pack; intro j hj
      rw [Nat.zero_add, Nat.min_eq_left (by omega : j + 1 ≤ 2 ^ d)]
      have hap_sum : ∀ k, O08DSparseScan.apCount q P a k = ∑ i ∈ range k, O08DSparseScan.delta q P a i := fun k => by
        induction k with
        | zero => simp [O08DSparseScan.apCount]
        | succ k ih => rw [O08DSparseScan.step_ap, ih, Finset.sum_range_succ]
      rw [hap_sum (j + 1)]
      refine Finset.sum_bij (fun i _ => j - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_range]; have := mem_range.mp hi; omega
      · intro i1 h1 i2 h2 heq; have := mem_range.mp h1; have := mem_range.mp h2; omega
      · intro i hi; refine ⟨j - i, mem_range.mpr (by have := mem_range.mp hi; omega), by have := mem_range.mp hi; omega⟩
      · intro _ _; rfl
    have hV0_eq : Nat.land (Nat.shiftLeft (packed W N (fun j => O08DSparseScan.apCount q P a (j + 1))) W)
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul W N)) 1) =
        packed W N (fun j => O08DSparseScan.apCount q P a j) := by
      have hmask : Nat.sub (Nat.shiftLeft 1 (Nat.mul W N)) 1 = 2 ^ (W * N) - 1 := by
        change (1 <<< (W * N)) - 1 = _; rw [Nat.shiftLeft_eq, one_mul]
      rw [hmask]; change (((packed W N (fun j => O08DSparseScan.apCount q P a (j + 1))) <<< W) &&& (2 ^ (W * N) - 1)) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
      have hsp1 : N = (N - 1) + 1 := by omega
      have hps1 := packed_split W (N - 1) 1 (fun j => O08DSparseScan.apCount q P a (j + 1))
      rw [← hsp1] at hps1
      rw [hps1, Nat.add_mul, Nat.mul_assoc, ← pow_mul, ← pow_add, show W * (N - 1) + W = W * N by rw [← Nat.mul_add_one, Nat.sub_add_cancel hN_pos], Nat.add_mul_mod_self_right]
      have h0 : O08DSparseScan.apCount q P a 0 = 0 := by simp [O08DSparseScan.apCount]
      have hrhs : packed W N (fun j => O08DSparseScan.apCount q P a j) =
          packed W (N - 1) (fun j => O08DSparseScan.apCount q P a (j + 1)) * 2 ^ W := by
        have hsp2 : N = 1 + (N - 1) := by omega
        conv_lhs => rw [hsp2, packed_split W 1 (N - 1)]
        have hhead : packed W 1 (fun j => O08DSparseScan.apCount q P a j) = 0 := by
          unfold packed O08DWords.word; simp [h0]
        rw [hhead, Nat.zero_add, pow_one]; congr 1; apply same_pack; intro i _; rw [Nat.add_comm]
      rw [← hrhs]; apply Nat.mod_eq_of_lt
      exact packed_bound _ fun j hj => by
        have : O08DSparseScan.apCount q P a j ≤ j := Finset.card_filter_le _ _ |>.trans (by simp)
        exact this.trans_lt (by omega : j < 2 ^ W)
    change _ at hEnd hL1 hL2 hL3 hL4
    rw [hbad_eq, hgood_eq, hV1_eq] at hEnd hL1 hL2 hL3 hL4
    rw [hV0_eq] at hL1 hL2
    have hap_le : ∀ j ≤ N, O08DSparseScan.apCount q P a j ≤ N := fun j hj =>
      (Finset.card_filter_le _ _).trans (by simp; omega)
    have hrepr : ∀ n, f a n = O08DSparseScan.apCount q P a (O08DEndpointRank.rank0 q a n) := fun n =>
      (hf a ha hcop n).symm.trans (O08DSparseScan.ap_correct hq1 a ha hcop n)
    have hEnd_eq : O08DSparseScan.apCount q P a N = T := by
      have he := Nat.eq_of_beq_eq_true hEnd
      have hfit1 : Fits W N (fun j => O08DSparseScan.apCount q P a (j + 1)) := fun j hj =>
        (hap_le (j + 1) (by omega)).trans_lt hN_lt
      have hlast : Nat.shiftRight (packed W N (fun j => O08DSparseScan.apCount q P a (j + 1))) (Nat.mul W (Nat.sub N 1)) =
          O08DSparseScan.apCount q P a N := by
        have hsp : N = (N - 1) + 1 := by omega
        have h1 := packed_split W (N - 1) 1 (fun j => O08DSparseScan.apCount q P a (j + 1))
        rw [← hsp] at h1
        change (packed W N (fun j => O08DSparseScan.apCount q P a (j + 1))) >>> (W * (N - 1)) = _
        rw [h1, Nat.shiftRight_eq_div_pow, ← pow_mul]
        have hlt : packed W (N - 1) (fun j => O08DSparseScan.apCount q P a (j + 1)) < 2 ^ (W * (N - 1)) :=
          packed_bound _ (fun j hj => hfit1 j (by omega))
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]
        unfold packed O08DWords.word; simp [Nat.sub_add_cancel hN_pos]
      rwa [hlast] at he
    have hf_last : f a (P - 1) = T := by
      rw [hrepr (P - 1)]
      have hidx : O08DEndpointRank.rank0 q a (P - 1) = N := by
        unfold O08DEndpointRank.rank0
        have hqN : 1 ≤ q * N := Nat.mul_pos hq0 hN_pos
        have hP1 : P - 1 + q - a = q * N + (q - 1 - a) := by rw [hP]; omega
        rw [hP1, Nat.mul_add_div hq0, Nat.div_eq_of_lt (by omega : q - 1 - a < q), Nat.add_zero]
      rwa [hidx]
    have hramp_eq : packTree W d N 0 id = packed W N id := by
      rw [packTree_eq W d N 0 id hN_le]; apply same_pack; intro j _; simp
    have hmul_p (c : ℕ) (g : ℕ → ℕ) : Nat.mul c (packed W N g) = packed W N (fun j => c * g j) := by
      change c * packed W N g = _; unfold packed O08DWords.word; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hadd_p (g1 g2 : ℕ → ℕ) : Nat.add (packed W N g1) (packed W N g2) = packed W N (fun j => g1 j + g2 j) := by
      change packed W N g1 + packed W N g2 = _; exact pack_add W N g1 g2
    have hones_p : ones W N = packed W N (fun _ => 1) := ones_eq W N hW0
    have hTL_eq : Nat.mul (Nat.mul T q) (packTree W d N 0 id) = packed W N (fun j => T * q * j) := by
      rw [hramp_eq, hmul_p]; apply same_pack; intro j _; rfl
    have hEO_eq : Nat.mul E (ones W N) = packed W N (fun _ => E) := by
      rw [hones_p, hmul_p]; apply same_pack; intro j _; exact Nat.mul_one _
    have hTaO_eq : Nat.mul (Nat.mul T a) (ones W N) = packed W N (fun _ => T * a) := by
      rw [hones_p, hmul_p]; apply same_pack; intro j _; exact Nat.mul_one _
    have hTqO_eq : Nat.mul (Nat.mul T q) (ones W N) = packed W N (fun _ => T * q) := by
      rw [hones_p, hmul_p]; apply same_pack; intro j _; exact Nat.mul_one _
    have hPV0_eq : Nat.mul P (packed W N (fun j => O08DSparseScan.apCount q P a j)) = packed W N (fun j => P * O08DSparseScan.apCount q P a j) := hmul_p P _
    have hPV1_eq : Nat.mul P (packed W N (fun j => O08DSparseScan.apCount q P a (j + 1))) = packed W N (fun j => P * O08DSparseScan.apCount q P a (j + 1)) := hmul_p P _
    have hTLE_eq : Nat.add (Nat.mul (Nat.mul T q) (packTree W d N 0 id)) (Nat.mul E (ones W N)) = packed W N (fun j => T * q * j + E) := by
      rw [hTL_eq, hEO_eq, hadd_p]
    have hTLq_eq : Nat.add (Nat.mul (Nat.mul T q) (packTree W d N 0 id)) (Nat.mul (Nat.mul T q) (ones W N)) = packed W N (fun j => T * q * j + T * q) := by
      rw [hTL_eq, hTqO_eq, hadd_p]
    rw [hPV0_eq, hTLE_eq] at hL1
    rw [hTL_eq, hTaO_eq, hPV0_eq, hEO_eq, hadd_p, hadd_p] at hL2
    rw [hPV1_eq, hTLE_eq, hTaO_eq, hadd_p] at hL3
    rw [hTLq_eq, hPV1_eq, hEO_eq, hadd_p] at hL4
    have hbd_PV0 : ∀ j < N, P * O08DSparseScan.apCount q P a j < 2 ^ (W - 1) := fun j hj => by
      have := Nat.mul_le_mul_left P (hap_le j (by omega)); omega
    have hbd_PV1 : ∀ j < N, P * O08DSparseScan.apCount q P a (j + 1) < 2 ^ (W - 1) := fun j hj => by
      have := Nat.mul_le_mul_left P (hap_le (j + 1) (by omega)); omega
    have hbd_PV0E : ∀ j < N, P * O08DSparseScan.apCount q P a j + E < 2 ^ (W - 1) := fun j hj => by
      have := Nat.mul_le_mul_left P (hap_le j (by omega)); omega
    have hbd_PV1E : ∀ j < N, P * O08DSparseScan.apCount q P a (j + 1) + E < 2 ^ (W - 1) := fun j hj => by
      have := Nat.mul_le_mul_left P (hap_le (j + 1) (by omega)); omega
    have hbd_Tq (j : ℕ) (hj : j < N) : T * q * j + T * q ≤ T * P := by
      rw [hP]; calc T * q * j + T * q = T * (q * (j + 1)) := by ring
        _ ≤ T * (q * N) := Nat.mul_le_mul_left T (Nat.mul_le_mul_left q (by omega))
    have hbd_TLE : ∀ j < N, T * q * j + E < 2 ^ (W - 1) := fun j hj => by have := hbd_Tq j hj; omega
    have hbd_TLTa : ∀ j < N, T * q * j + T * a < 2 ^ (W - 1) := fun j hj => by
      have h1 : T * a ≤ T * q := Nat.mul_le_mul_left T ha.le
      have := hbd_Tq j hj; omega
    have hbd_TLETa : ∀ j < N, T * q * j + E + T * a < 2 ^ (W - 1) := fun j hj => by
      have h1 : T * a ≤ T * q := Nat.mul_le_mul_left T ha.le
      have := hbd_Tq j hj; omega
    have hbd_TLq : ∀ j < N, T * q * j + T * q < 2 ^ (W - 1) := fun j hj => by have := hbd_Tq j hj; omega
    apply Bool.or_eq_true_iff.mpr ∘ Or.inr ∘ Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true hf_last, List.all_eq_true.mpr fun j hj_mem => ?_⟩
    have hj : j < N := by rw [← hN_eq]; exact List.mem_range.mp hj_mem
    have h1 := of_allLeW hW hbd_PV0 hbd_TLE hL1 hj
    have h2 := of_allLeW hW hbd_TLTa hbd_PV0E hL2 hj
    have h3 := of_allLeW hW hbd_PV1 hbd_TLETa hL3 hj
    have h4 := of_allLeW hW hbd_TLq hbd_PV1E hL4 hj
    unfold O08DSparsePeriod.rowOK O08DSparsePeriod.pairOK
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    have r0_1 : O08DEndpointRank.rank0 q a (q * j) = j := by
      unfold O08DEndpointRank.rank0; rw [show q * j + q - a = q * j + (q - a) by omega, Nat.mul_add_div hq0, Nat.div_eq_of_lt (by omega : q - a < q), Nat.add_zero]
    have r0_2 : O08DEndpointRank.rank0 q a (q * j + a - 1) = j := by
      unfold O08DEndpointRank.rank0; rw [show q * j + a - 1 + q - a = q * j + (q - 1) by omega, Nat.mul_add_div hq0, Nat.div_eq_of_lt (by omega : q - 1 < q), Nat.add_zero]
    have r0_3 : O08DEndpointRank.rank0 q a (q * j + a) = j + 1 := by
      unfold O08DEndpointRank.rank0; rw [show q * j + a + q - a = q * (j + 1) + 0 by rw [Nat.mul_add_one]; omega, Nat.mul_add_div hq0, Nat.div_eq_of_lt hq0, Nat.add_zero]
    have r0_4 : O08DEndpointRank.rank0 q a (q * j + q - 1) = j + 1 := by
      unfold O08DEndpointRank.rank0; rw [show q * j + q - 1 + q - a = q * (j + 1) + (q - 1 - a) by rw [Nat.mul_add_one]; omega, Nat.mul_add_div hq0, Nat.div_eq_of_lt (by omega : q - 1 - a < q), Nat.add_zero]
    rw [hrepr (q * j), hrepr (q * j + a - 1), hrepr (q * j + a), hrepr (q * j + q - 1), r0_1, r0_2, r0_3, r0_4]
    have e1 : q * j + a - 1 + 1 = q * j + a := by omega
    have e2 : q * j + q - 1 + 1 = q * j + q := by omega
    rw [e1, e2]
    refine ⟨⟨by rwa [← Nat.mul_assoc], by rw [Nat.mul_add, ← Nat.mul_assoc]; exact h2⟩,
            ⟨by rw [Nat.mul_add, ← Nat.mul_assoc]; omega, by rw [Nat.mul_add, ← Nat.mul_assoc]; exact h4⟩⟩
  · exact Bool.or_eq_true_iff.mpr (Or.inl (by rw [decide_eq_false hcop]; rfl))

end
end O08DModCommon
