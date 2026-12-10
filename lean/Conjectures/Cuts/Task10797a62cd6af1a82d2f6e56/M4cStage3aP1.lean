import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M3SplitCyclic
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4aStage01
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4bStage2

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv Bmor10797aCore.FastMu Bmor10797aCore.Center
open Bmor10797aCore.SharpLong Bmor10797aCore.WheelCert Bmor10797aCore


-- ============================================================
-- 4. Stage 3A: Moebius Register & RefTree3 Bounds (Zero-PWL)
-- ============================================================

def winSumU (u : ℕ) : ℕ := u * (u + 1) / 2
def B_A : ℕ := 536870912
def B_C : ℕ := 4294967296
def B_ref : ℕ := 73786976294838206464
def B_winLo (winBase u : ℕ) : ℕ := (u + 1) * (winBase * B_A + B_C) + winSumU u * B_A
def B_winHi (winBase u : ℕ) : ℕ := (u + 1) * (winBase * B_A) + winSumU u * B_A


theorem winSumU_succ (u : ℕ) : winSumU (u + 1) = winSumU u + (u + 1) := by
  unfold winSumU
  have h : (u + 1) * (u + 2) = u * (u + 1) + 2 * (u + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by decide)]


theorem B_winLo_succ (winBase u : ℕ) :
    B_winLo winBase (u + 1) = B_winLo winBase u + (winBase + (u + 1)) * B_A + B_C := by
  unfold B_winLo; rw [winSumU_succ]; ring


theorem B_winHi_succ (winBase u : ℕ) :
    B_winHi winBase (u + 1) = B_winHi winBase u + (winBase + (u + 1)) * B_A := by
  unfold B_winHi; rw [winSumU_succ]; ring


def sInt (s : Bool) (v : ℕ) : ℤ := if s then -(v : ℤ) else (v : ℤ)


def signedAddNat (s : Bool) (v : ℕ) (ds : Bool) (dv : ℕ) : Bool × ℕ :=
  if s == ds then (s, Nat.add v dv)
  else if Nat.ble dv v then (s, Nat.sub v dv)
  else (ds, Nat.sub dv v)


theorem signedAddNat_eq (s : Bool) (v : ℕ) (ds : Bool) (dv : ℕ) :
    sInt (signedAddNat s v ds dv).1 (signedAddNat s v ds dv).2 = sInt s v + sInt ds dv := by
  unfold signedAddNat
  by_cases h : s = ds
  · subst h; cases s <;> simp [sInt] <;> ring
  · have hb : (s == ds) = false := by cases s <;> cases ds <;> simp_all
    rw [ite_eq_right (by simp [hb])]
    by_cases hle : dv ≤ v
    · rw [ite_eq_left (by simp [Nat.ble_eq.mpr hle])]
      cases s <;> cases ds <;> simp_all [sInt, Nat.cast_sub hle] <;> omega
    · rw [ite_eq_right (by simp [Nat.ble_eq, hle])]
      have hge : v ≤ dv := by omega
      cases s <;> cases ds <;> simp_all [sInt, Nat.cast_sub hge] <;> omega


def recomputeT23 (c420FphiB bMLo : ℕ) (mNeg : Bool) (mMag : ℕ)
    (logLoNeg : Bool) (logLoMag : ℕ) (logHiNeg : Bool) (logHiMag : ℕ) :
    ℕ × ℕ × ℕ × ℕ :=
  let t2LoMag := Nat.mul (Nat.mul c420FphiB mMag) (if mNeg then bMLo else Nat.add bMLo 1)
  let t3LoMag := Nat.mul c420FphiB logHiMag
  let sLo := signedAddNat (!mNeg) t2LoMag (!logHiNeg) t3LoMag
  let posLo := if sLo.1 then 0 else sLo.2
  let negLo := if sLo.1 then sLo.2 else 0
  let t2HiMag := Nat.mul (Nat.mul c420FphiB mMag) (if mNeg then Nat.add bMLo 1 else bMLo)
  let t3HiMag := Nat.mul c420FphiB logLoMag
  let sHi := signedAddNat (!mNeg) t2HiMag (!logLoNeg) t3HiMag
  let posHi := if sHi.1 then 0 else sHi.2
  let negHi := if sHi.1 then sHi.2 else 0
  (posLo, negLo, posHi, negHi)


theorem pair_to_sInt (p : Bool × ℕ) :
    ((if p.1 then (0 : ℕ) else p.2 : ℕ) : ℤ) - ((if p.1 then p.2 else (0 : ℕ) : ℕ) : ℤ) = sInt p.1 p.2 := by
  cases p.1 <;> simp [sInt]


theorem recomputeT23_eq (c420FphiB bMLo : ℕ) (mNeg : Bool) (mMag : ℕ)
    (logLoNeg : Bool) (logLoMag : ℕ) (logHiNeg : Bool) (logHiMag : ℕ) :
    let res := recomputeT23 c420FphiB bMLo mNeg mMag logLoNeg logLoMag logHiNeg logHiMag
    (res.1 : ℤ) - res.2.1 =
      (-(c420FphiB : ℤ) * sInt mNeg mMag) * (if sInt mNeg mMag < 0 then (bMLo : ℤ) else ((bMLo : ℤ) + 1)) -
      (c420FphiB : ℤ) * sInt logHiNeg logHiMag ∧
    (res.2.2.1 : ℤ) - res.2.2.2 =
      (-(c420FphiB : ℤ) * sInt mNeg mMag) * (if sInt mNeg mMag < 0 then ((bMLo : ℤ) + 1) else (bMLo : ℤ)) -
      (c420FphiB : ℤ) * sInt logLoNeg logLoMag := by
  unfold recomputeT23
  dsimp only
  have h1 : sInt (!mNeg) ((c420FphiB * mMag) * (if mNeg then bMLo else bMLo + 1)) =
      (-(c420FphiB : ℤ) * sInt mNeg mMag) * (if sInt mNeg mMag < 0 then (bMLo : ℤ) else (bMLo : ℤ) + 1) := by
    cases mNeg
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, sInt]
      by_cases hm0 : mMag = 0
      · subst hm0; simp
      · have hpos : ¬ (mMag : ℤ) < 0 := by omega
        simp only [hpos, ↓reduceIte]; push_cast; ring
    · simp only [Bool.not_true, ↓reduceIte, sInt]
      by_cases hm0 : mMag = 0
      · subst hm0; simp
      · have hneg : -(mMag : ℤ) < 0 := by omega
        simp only [hneg, ↓reduceIte]; push_cast; ring
  have h2 : sInt (!mNeg) ((c420FphiB * mMag) * (if mNeg then bMLo + 1 else bMLo)) =
      (-(c420FphiB : ℤ) * sInt mNeg mMag) * (if sInt mNeg mMag < 0 then (bMLo : ℤ) + 1 else (bMLo : ℤ)) := by
    cases mNeg
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, sInt]
      by_cases hm0 : mMag = 0
      · subst hm0; simp
      · have hpos : ¬ (mMag : ℤ) < 0 := by omega
        simp only [hpos, ↓reduceIte]; push_cast; ring
    · simp only [Bool.not_true, ↓reduceIte, sInt]
      by_cases hm0 : mMag = 0
      · subst hm0; simp
      · have hneg : -(mMag : ℤ) < 0 := by omega
        simp only [hneg, ↓reduceIte]; push_cast; ring
  have hlh : sInt (!logHiNeg) (c420FphiB * logHiMag) = -(c420FphiB : ℤ) * sInt logHiNeg logHiMag := by
    cases logHiNeg <;> simp [sInt] <;> ring
  have hll : sInt (!logLoNeg) (c420FphiB * logLoMag) = -(c420FphiB : ℤ) * sInt logLoNeg logLoMag := by
    cases logLoNeg <;> simp [sInt] <;> ring
  constructor
  · rw [pair_to_sInt, signedAddNat_eq]
    change sInt (!mNeg) (c420FphiB * mMag * (if mNeg then bMLo else bMLo + 1)) + sInt (!logHiNeg) (c420FphiB * logHiMag) = _
    rw [h1, hlh]; ring
  · rw [pair_to_sInt, signedAddNat_eq]
    change sInt (!mNeg) (c420FphiB * mMag * (if mNeg then bMLo + 1 else bMLo)) + sInt (!logLoNeg) (c420FphiB * logLoMag) = _
    rw [h2, hll]; ring


structure RegNat where
  c : ℕ
  mNeg : Bool
  mMag : ℕ
  invLo : ℕ
  invHi : ℕ
  logLoNeg : Bool
  logLoMag : ℕ
  logHiNeg : Bool
  logHiMag : ℕ
  t23PosLo : ℕ
  t23NegLo : ℕ
  t23PosHi : ℕ
  t23NegHi : ℕ


def RegNat.empty : RegNat := ⟨0, false, 0, 0, 0, false, 0, false, 0, 0, 0, 0, 0⟩


def RegNat.toReg (r : RegNat) : Reg :=
  ⟨r.c, sInt r.mNeg r.mMag, r.invLo, r.invHi, sInt r.logLoNeg r.logLoMag, sInt r.logHiNeg r.logHiMag⟩


def RegNat.Inv (c420FphiB bMLo : ℕ) (r : RegNat) : Prop :=
  0 ≤ (r.invLo : ℤ) ∧
  (r.t23PosLo : ℤ) - r.t23NegLo =
    (-(c420FphiB : ℤ) * sInt r.mNeg r.mMag) * (if sInt r.mNeg r.mMag < 0 then (bMLo : ℤ) else ((bMLo : ℤ) + 1)) -
    (c420FphiB : ℤ) * sInt r.logHiNeg r.logHiMag ∧
  (r.t23PosHi : ℤ) - r.t23NegHi =
    (-(c420FphiB : ℤ) * sInt r.mNeg r.mMag) * (if sInt r.mNeg r.mMag < 0 then ((bMLo : ℤ) + 1) else (bMLo : ℤ)) -
    (c420FphiB : ℤ) * sInt r.logLoNeg r.logLoMag


theorem RegNat.empty_inv (c420FphiB bMLo : ℕ) : RegNat.empty.Inv c420FphiB bMLo := by
  simp [RegNat.Inv, RegNat.empty, sInt]


theorem RegNat.empty_toReg : RegNat.empty.toReg = Reg.empty := by
  simp [RegNat.toReg, RegNat.empty, Reg.empty, sInt]


def forceBool3a {α : Type} (b : Bool) (f : Bool → α) : α :=
  match b with
  | true => f true
  | false => f false


theorem forceBool3a_eq {α : Type} (b : Bool) (f : Bool → α) : forceBool3a b f = f b := by
  cases b <;> rfl


def forceReg {α : Type} (r : RegNat) (f : RegNat → α) : α :=
  match r with
  | ⟨c, mNeg, mMag, invLo, invHi, logLoNeg, logLoMag, logHiNeg, logHiMag, t23PosLo, t23NegLo, t23PosHi, t23NegHi⟩ =>
    forceN c fun c =>
    forceN mMag fun mMag =>
    forceN invLo fun invLo =>
    forceN invHi fun invHi =>
    forceN logLoMag fun logLoMag =>
    forceN logHiMag fun logHiMag =>
    forceN t23PosLo fun t23PosLo =>
    forceN t23NegLo fun t23NegLo =>
    forceN t23PosHi fun t23PosHi =>
    forceN t23NegHi fun t23NegHi =>
    forceBool3a mNeg fun mNeg =>
    forceBool3a logLoNeg fun logLoNeg =>
    forceBool3a logHiNeg fun logHiNeg =>
    f ⟨c, mNeg, mMag, invLo, invHi, logLoNeg, logLoMag, logHiNeg, logHiMag, t23PosLo, t23NegLo, t23PosHi, t23NegHi⟩


theorem forceReg_eq {α : Type} (r : RegNat) (f : RegNat → α) : forceReg r f = f r := by
  unfold forceReg
  simp only [forceN_eq, forceBool3a_eq]


def RegNat.step (W c420FphiB bMLo d logBinD : ℕ) (r : RegNat) : Option RegNat :=
  if Nat.beq (Nat.gcd d W) 1 then
    let mu := fastMuWheel d
    if mu == 0 then some r
    else if mu == 1 then
      let m' := signedAddNat r.mNeg r.mMag false 1
      let sh := if Nat.beq d 1 then 0 else logBinD
      let sh1 := if Nat.beq d 1 then 0 else Nat.add logBinD 1
      let ll' := signedAddNat r.logLoNeg r.logLoMag false sh
      let lh' := signedAddNat r.logHiNeg r.logHiMag false sh1
      let t23 := recomputeT23 c420FphiB bMLo m'.1 m'.2 ll'.1 ll'.2 lh'.1 lh'.2
      forceReg ⟨Nat.add r.c 1, m'.1, m'.2, Nat.add r.invLo (Nat.div F d),
        Nat.add r.invHi (Nat.div (Nat.sub (Nat.add F d) 1) d),
        ll'.1, ll'.2, lh'.1, lh'.2, t23.1, t23.2.1, t23.2.2.1, t23.2.2.2⟩ fun r' => some r'
    else
      let subLo := Nat.div (Nat.sub (Nat.add F d) 1) d
      let subHi := Nat.div F d
      if Nat.ble subLo r.invLo && Nat.ble subHi r.invHi then
        let m' := signedAddNat r.mNeg r.mMag true 1
        let sh := if Nat.beq d 1 then 0 else logBinD
        let sh1 := if Nat.beq d 1 then 0 else Nat.add logBinD 1
        let ll' := signedAddNat r.logLoNeg r.logLoMag true sh1
        let lh' := signedAddNat r.logHiNeg r.logHiMag true sh
        let t23 := recomputeT23 c420FphiB bMLo m'.1 m'.2 ll'.1 ll'.2 lh'.1 lh'.2
        forceReg ⟨Nat.add r.c 1, m'.1, m'.2, Nat.sub r.invLo subLo, Nat.sub r.invHi subHi,
          ll'.1, ll'.2, lh'.1, lh'.2, t23.1, t23.2.1, t23.2.2.1, t23.2.2.2⟩ fun r' => some r'
      else none
  else some r


theorem RegNat.step_sound {M W N : ℕ} (hM : 0 < M) (hW : wheel ∣ W) (hN : N + 1 < 9409)
    (c420FphiB bMLo : ℕ) {r r' : RegNat} (hinv : r.Inv c420FphiB bMLo)
    (hcor : Reg.Correct M W N r.toReg) (logBinD : ℕ)
    (hlog : ¬ (N + 1).Coprime W ∨ N + 1 = 1 ∨ logBinD = Bmor10797aCore.Edges.logBin M (N + 1))
    (hst : RegNat.step W c420FphiB bMLo (N + 1) logBinD r = some r') :
    r'.Inv c420FphiB bMLo ∧ Reg.Correct M W (N + 1) r'.toReg := by
  have hcs := Reg.step_correct hM hW hN hcor logBinD hlog
  suffices hsub : r'.Inv c420FphiB bMLo ∧ r'.toReg = Reg.step M W (N + 1) logBinD r.toReg by
    exact ⟨hsub.1, hsub.2 ▸ hcs⟩
  unfold RegNat.step at hst
  unfold Reg.step
  set d := N + 1
  by_cases hcop : Nat.gcd d W = 1
  · have hbc : Nat.beq (Nat.gcd d W) 1 = true := Nat.beq_eq.mpr hcop
    have hcop_t : d.Coprime W := Nat.coprime_iff_gcd_eq_one.mpr hcop
    rw [ite_eq_left hbc] at hst
    rw [ite_eq_left hcop_t]
    set mu := fastMuWheel d
    by_cases hmu0 : mu = 0
    · have hb0 : (mu == 0) = true := beq_iff_eq.mpr hmu0
      rw [ite_eq_left hb0] at hst
      rw [ite_eq_left hmu0]
      injection hst with hrr; subst hrr; exact ⟨hinv, rfl⟩
    · have hb0 : (mu == 0) = false := by rw [Bool.eq_false_iff]; intro h; exact hmu0 (beq_iff_eq.mp h)
      rw [ite_eq_right (by simp [hb0])] at hst
      rw [ite_eq_right hmu0]
      by_cases hmu1 : mu = 1
      · have hb1 : (mu == 1) = true := beq_iff_eq.mpr hmu1
        rw [ite_eq_left hb1] at hst
        rw [ite_eq_left hmu1]
        rw [forceReg_eq] at hst
        injection hst with hrr; subst hrr
        have hr23 := recomputeT23_eq c420FphiB bMLo
          (signedAddNat r.mNeg r.mMag false 1).1 (signedAddNat r.mNeg r.mMag false 1).2
          (signedAddNat r.logLoNeg r.logLoMag false (if Nat.beq d 1 then 0 else logBinD)).1
          (signedAddNat r.logLoNeg r.logLoMag false (if Nat.beq d 1 then 0 else logBinD)).2
          (signedAddNat r.logHiNeg r.logHiMag false (if Nat.beq d 1 then 0 else Nat.add logBinD 1)).1
          (signedAddNat r.logHiNeg r.logHiMag false (if Nat.beq d 1 then 0 else Nat.add logBinD 1)).2
        refine ⟨⟨Int.natCast_nonneg _, hr23.1, hr23.2⟩, ?_⟩
        dsimp [RegNat.toReg]
        congr 1
        · rw [signedAddNat_eq]; simp [sInt]
        · rw [signedAddNat_eq]; simp only [sInt]; by_cases hd1 : d = 1 <;> simp [hd1]
        · rw [signedAddNat_eq]; simp only [sInt]; by_cases hd1 : d = 1 <;> simp [hd1]
      · have hb1 : (mu == 1) = false := by rw [Bool.eq_false_iff]; intro h; exact hmu1 (beq_iff_eq.mp h)
        rw [ite_eq_right (by simp [hb1])] at hst
        rw [ite_eq_right hmu1]
        set subLo := Nat.div (Nat.sub (Nat.add F d) 1) d
        set subHi := Nat.div F d
        by_cases hbl : subLo ≤ r.invLo ∧ subHi ≤ r.invHi
        · have hbl_b : (Nat.ble subLo r.invLo && Nat.ble subHi r.invHi) = true :=
            Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hbl.1, Nat.ble_eq.mpr hbl.2⟩
          rw [ite_eq_left hbl_b] at hst
          rw [forceReg_eq] at hst
          injection hst with hrr; subst hrr
          have hr23 := recomputeT23_eq c420FphiB bMLo
            (signedAddNat r.mNeg r.mMag true 1).1 (signedAddNat r.mNeg r.mMag true 1).2
            (signedAddNat r.logLoNeg r.logLoMag true (if Nat.beq d 1 then 0 else Nat.add logBinD 1)).1
            (signedAddNat r.logLoNeg r.logLoMag true (if Nat.beq d 1 then 0 else Nat.add logBinD 1)).2
            (signedAddNat r.logHiNeg r.logHiMag true (if Nat.beq d 1 then 0 else logBinD)).1
            (signedAddNat r.logHiNeg r.logHiMag true (if Nat.beq d 1 then 0 else logBinD)).2
          refine ⟨⟨Int.natCast_nonneg _, hr23.1, hr23.2⟩, ?_⟩
          dsimp [RegNat.toReg]
          congr 1
          · rw [signedAddNat_eq]; simp [sInt]; ring
          · rw [Nat.cast_sub hbl.1, sub_eq_add_neg]; rfl
          · rw [Nat.cast_sub hbl.2, sub_eq_add_neg]; rfl
          · rw [signedAddNat_eq]; simp only [sInt]; by_cases hd1 : d = 1 <;> simp [hd1, sub_eq_add_neg]
          · rw [signedAddNat_eq]; simp only [sInt]; by_cases hd1 : d = 1 <;> simp [hd1, sub_eq_add_neg]
        · have hbl_b : (Nat.ble subLo r.invLo && Nat.ble subHi r.invHi) = false := by
            rw [Bool.eq_false_iff]; intro h
            have h' := Bool.and_eq_true_iff.mp h
            exact hbl ⟨Nat.ble_eq.mp h'.1, Nat.ble_eq.mp h'.2⟩
          simp only [hbl_b, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  · have hbc : Nat.beq (Nat.gcd d W) 1 = false := by
      rw [Bool.eq_false_iff]; intro h; exact hcop (Nat.beq_eq.mp h)
    have hncop : ¬ d.Coprime W := fun h => hcop h.gcd_eq_one
    rw [ite_eq_right (by simp [hbc])] at hst
    rw [ite_eq_right hncop]
    injection hst with hrr; subst hrr; exact ⟨hinv, rfl⟩


private theorem minFac_mem_wheelPrimes_3a {n : ℕ} (hn0 : 0 < n) (hn1 : n ≠ 1) (hn2 : n < 37) (hpr : n.minFac.Prime) :
    n.minFac ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] := by
  have hml : n.minFac ≤ 36 := (Nat.minFac_le hn0).trans (by omega)
  have h2 : 2 ≤ n.minFac := hpr.two_le
  interval_cases p : n.minFac <;> simp_all <;> exact absurd hpr (by decide)


def advanceRegNat (W c420FphiB bMLo : ℕ) (k dCur : ℕ) (dLogs : List ℕ) (r : RegNat) : Option (ℕ × List ℕ × RegNat) :=
  @Nat.rec (fun _ => ℕ → List ℕ → RegNat → Option (ℕ × List ℕ × RegNat))
    (fun dCur dLogs r => some (dCur, dLogs, r))
    (fun _ ih dCur dLogs r =>
      match dLogs with
      | [] => none
      | lb :: rest =>
        forceN (Nat.add dCur 1) fun dNext =>
        match RegNat.step W c420FphiB bMLo dNext lb r with
        | none => none
        | some r' => ih dNext rest r')
    k dCur dLogs r


theorem advanceRegNat_sound {M W c420FphiB bMLo dMaxBatch : ℕ} (hM : 0 < M) (hW : wheel ∣ W)
    (hdMax_lt : dMaxBatch < 9409) (dLogList : List ℕ)
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M d) :
    ∀ k dCur dLogs r rOut dOut dLogsOut,
      dCur + k ≤ dMaxBatch →
      dLogs = dLogList.drop (dCur + 1) →
      r.Inv c420FphiB bMLo →
      Reg.Correct M W dCur r.toReg →
      advanceRegNat W c420FphiB bMLo k dCur dLogs r = some (dOut, dLogsOut, rOut) →
      dOut = dCur + k ∧
      dLogsOut = dLogList.drop (dOut + 1) ∧
      rOut.Inv c420FphiB bMLo ∧
      Reg.Correct M W dOut rOut.toReg := by
  intro k
  induction k with
  | zero =>
    intro dCur dLogs r rOut dOut dLogsOut _ hdLogs hinv hcor hok
    unfold advanceRegNat at hok
    injection hok with h1; cases h1
    exact ⟨rfl, hdLogs, hinv, hcor⟩
  | succ k ih =>
    intro dCur dLogs r rOut dOut dLogsOut hbound hdLogs hinv hcor hok
    unfold advanceRegNat at hok
    cases dLogs with
    | nil => simp at hok
    | cons lb rest =>
      dsimp only at hok
      rw [forceN_eq] at hok
      have hdrop_len : 0 < (dLogList.drop (dCur + 1)).length := by rw [← hdLogs]; simp
      rw [List.length_drop, hdLen] at hdrop_len
      have hlb_eq : lb = dLogList.getD (dCur + 1) 0 := by
        have : (dLogList.drop (dCur + 1)).getD 0 0 = lb := by rw [← hdLogs]; rfl
        rw [← this, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getD_eq_getElem?_getD]
      have hlog : ¬ (dCur + 1).Coprime W ∨ dCur + 1 = 1 ∨ lb = Bmor10797aCore.Edges.logBin M (dCur + 1) := by
        by_cases h1 : dCur + 1 = 1
        · right; left; exact h1
        · by_cases hcop : (dCur + 1).Coprime W
          · right; right
            have hge37 : 37 ≤ dCur + 1 := by
              by_contra hlt
              have hge2 : 2 ≤ dCur + 1 := by omega
              have hlt37 : dCur + 1 < 37 := by omega
              have hpr := Nat.minFac_prime h1
              have hdvd_wh : (dCur + 1).minFac ∣ wheel := by
                have hm := minFac_mem_wheelPrimes_3a (by omega) h1 hlt37 hpr
                simpa [wheel] using List.dvd_prod hm
              have hdv := Nat.dvd_gcd (Nat.minFac_dvd (dCur + 1)) (dvd_trans hdvd_wh hW)
              rw [hcop.gcd_eq_one] at hdv
              exact hpr.ne_one (Nat.dvd_one.mp hdv)
            rw [hlb_eq, hdGet _ hge37 (by omega)]
          · left; exact hcop
      cases hst : RegNat.step W c420FphiB bMLo (dCur + 1) lb r with
      | none => rw [hst] at hok; cases hok
      | some r' =>
        rw [hst] at hok
        dsimp only at hok
        obtain ⟨hinv', hcor'⟩ := RegNat.step_sound hM hW (by omega) c420FphiB bMLo hinv hcor lb hlog hst
        have htail : rest = dLogList.drop (dCur + 1 + 1) := by
          rw [← List.drop_drop, ← hdLogs]; rfl
        have hrec := ih (dCur + 1) rest r' rOut dOut dLogsOut (by omega) htail hinv' hcor' hok
        exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩


def leafRefHoist (M0v D phiQ dDen fWd c420phi resv : ℕ)
    (xPrev x xNext j : ℕ)
    (rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi : ℕ) :
    Bool × ℕ × ℕ :=
  let jM_lo := Nat.sub j M0v
  let jM_hi := Nat.add jM_lo 1
  let c1 := Nat.mul c420phi x
  let pLo := Nat.mul c1 (Nat.mul invLo jM_lo)
  let pHi := Nat.mul c1 (Nat.mul invHi jM_hi)
  let dx := Nat.mul dDen x
  let t4NegLo := Nat.div (Nat.sub (Nat.add dx phiQ) 1) phiQ
  let t4NegHi := Nat.div dx phiQ
  let cbLoPos := Nat.add pLo t23PosLo
  let cbLoNeg := Nat.add t23NegLo t4NegLo
  let cbHiPos := Nat.add pHi t23PosHi
  let cbHiNeg := Nat.add t23NegHi t4NegHi
  let aLo := Nat.mul (Nat.mul 840 (Nat.add j 2)) phiQ
  let bLo := Nat.mul aLo fWd
  let errLo := Nat.mul (Nat.mul 420 fWd) (Nat.mul (Nat.mul rc D) (Nat.add j 1))
  let numLoPos := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul 840 (Nat.add j 2)) (Nat.add (Nat.sub xNext x) (Nat.mul resv phiQ))))
    (Nat.add (Nat.mul aLo (Nat.add cbLoNeg errLo)) (Nat.add (Nat.mul bLo biasLo) (Nat.sub bLo 1)))
  let numLoNeg := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul phiQ M0v) x)) (Nat.mul aLo cbLoPos)
  let rLo := Nat.div (Nat.sub numLoPos numLoNeg) bLo
  let aHi := Nat.mul (Nat.mul 840 (Nat.add j 1)) phiQ
  let bHi := Nat.mul aHi fWd
  let errHi := Nat.mul (Nat.mul 420 fWd) (Nat.mul (Nat.add (Nat.mul rc D) 11) (Nat.add j 1))
  let numHiPos := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul phiQ M0v) xPrev))
    (Nat.add (Nat.mul bHi biasHi) (Nat.mul aHi cbHiNeg))
  let numHiNeg := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul 840 (Nat.add j 1)) (Nat.add (Nat.sub x xPrev) (Nat.mul resv phiQ))))
    (Nat.mul aHi (Nat.add cbHiPos errHi))
  let okHi := Nat.ble numHiNeg numHiPos
  let rHi := Nat.div (Nat.sub numHiPos numHiNeg) bHi
  (okHi, rLo, rHi)


theorem int_ediv_neg_nat (a d : ℕ) (hd : 0 < d) :
    (-(a : ℤ)) / (d : ℤ) = -(((a + d - 1) / d : ℕ) : ℤ) := by
  have hd0 : (0 : ℤ) < d := by exact_mod_cast hd
  have hlt : 0 ≤ (a + d - 1) / d * d + d - 1 - a ∨ True := Or.inr trivial
  have h1 : -(((a + d - 1) / d : ℕ) : ℤ) * d ≤ -(a : ℤ) := by
    have hmul : (a : ℤ) ≤ ((a + d - 1) / d : ℕ) * d := by
      have : a ≤ (a + d - 1) / d * d := by
        have hdm := Nat.div_add_mod (a + d - 1) d
        have hm := Nat.mod_lt (a + d - 1) hd
        rw [Nat.mul_comm] at hdm; omega
      exact_mod_cast this
    linarith
  have h2 : -(a : ℤ) < (-(((a + d - 1) / d : ℕ) : ℤ) + 1) * d := by
    have hmul : (((a + d - 1) / d : ℕ) : ℤ) * d - d < a := by
      have : (a + d - 1) / d * d ≤ a + d - 1 := Nat.div_mul_le_self _ _
      have : ((a + d - 1) / d : ℕ) * d - d < (a : ℤ) := by
        have h1' : ((a + d - 1) / d : ℕ) * d ≤ a + d - 1 := this
        omega
      exact this
    linarith
  set qv := -(((a + d - 1) / d : ℕ) : ℤ)
  set rv := -(a : ℤ) - (d : ℤ) * qv
  have h1' : (d : ℤ) * qv ≤ -(a : ℤ) := by rw [mul_comm]; exact h1
  have h2' : -(a : ℤ) < (d : ℤ) * qv + d := by rw [add_mul, one_mul, mul_comm qv ↑d] at h2; exact h2
  have hr0 : 0 ≤ rv := by dsimp [rv]; linarith
  have hr1 : rv < d := by dsimp [rv]; linarith
  rw [show -(a : ℤ) = (d : ℤ) * qv + rv by dsimp [rv]; ring,
    Int.mul_add_ediv_left qv rv hd0.ne', Int.ediv_eq_zero_of_lt hr0 hr1, add_zero]


theorem leafRefHoist_sound {M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB resv : ℕ}
    (hM : 0 < M0v) (hwd : 0 < wd) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (xPrev x xNext j biasLo biasHi : ℕ)
    (hj_ge : M0v ≤ j) (hxp_le : xPrev ≤ x) (hx_le : x ≤ xNext)
    (hbLo : biasLo < bias) (hbHi : biasHi < bias)
    {r : RegNat} (hinv : r.Inv c420FphiB (bLog - M0v)) (hbMLo : M0v ≤ bLog) (hord : r.invLo ≤ r.invHi)
    (hok_sub : (leafRefHoist M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi).1 = true) :
    let pr := leafRefHoist M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi
    nodeCheckR M0v B0 bLog wd D q resv xPrev x xNext j r.toReg
      ((pr.2.1 : ℤ) - biasLo + bias).toNat ((pr.2.2 : ℤ) - biasHi + bias).toNat = true := by
  dsimp only
  unfold leafRefHoist at hok_sub
  dsimp only at hok_sub
  set jM_lo := j - M0v
  set jM_hi := jM_lo + 1
  set pLo := c420phi * x * (r.invLo * jM_lo)
  set pHi := c420phi * x * (r.invHi * jM_hi)
  set t4NegLo := (dDen * x + phiQ - 1) / phiQ
  set t4NegHi := (dDen * x) / phiQ
  set cbLoPos := pLo + r.t23PosLo
  set cbLoNeg := r.t23NegLo + t4NegLo
  set cbHiPos := pHi + r.t23PosHi
  set cbHiNeg := r.t23NegHi + t4NegHi
  set aLo := 840 * (j + 2) * phiQ
  set bLo := aLo * fWd
  set errLo := 420 * fWd * (r.c * D * (j + 1))
  set numLoPos := dDen * (840 * (j + 2) * (xNext - x + resv * phiQ)) + (aLo * (cbLoNeg + errLo) + (bLo * biasLo + (bLo - 1)))
  set numLoNeg := dDen * (phiQ * M0v * x) + aLo * cbLoPos
  set rLo := (numLoPos - numLoNeg) / bLo
  set aHi := 840 * (j + 1) * phiQ
  set bHi := aHi * fWd
  set errHi := 420 * fWd * ((r.c * D + 11) * (j + 1))
  set numHiPos := dDen * (phiQ * M0v * xPrev) + (bHi * biasHi + aHi * cbHiNeg)
  set numHiNeg := dDen * (840 * (j + 1) * (x - xPrev + resv * phiQ)) + aHi * (cbHiPos + errHi)
  set rHi := (numHiPos - numHiNeg) / bHi
  have hphi_pos : 0 < phiQ := by rw [hphi]; exact Nat.totient_pos.mpr hq
  have hF_pos : 0 < F := by decide
  have hbLo_pos : 0 < bLo := by
    dsimp [bLo, aLo]; rw [hfWd]; exact mul_pos (mul_pos (by positivity) hphi_pos) (mul_pos hF_pos hwd)
  have hbHi_pos : 0 < bHi := by
    dsimp [bHi, aHi]; rw [hfWd]; exact mul_pos (mul_pos (by positivity) hphi_pos) (mul_pos hF_pos hwd)
  have hcb_bounds :
      let cb := centerBox M0v B0 bLog wd q x j r.toReg
      cb.lo = (cbLoPos : ℤ) - cbLoNeg ∧ cb.hi = (cbHiPos : ℤ) - cbHiNeg := by
    dsimp only
    unfold centerBox
    dsimp only [RegNat.toReg]
    have h1_lo : 0 ≤ ((j : ℤ) + 1) - (M0v : ℤ) := by omega
    have h1_s : (j : ℤ) - (M0v : ℤ) = (jM_lo : ℤ) := by omega
    have h1_s2 : ((j : ℤ) + 1) - (M0v : ℤ) = (jM_hi : ℤ) := by omega
    have ht1 : (times (420 * (phiWheel : ℤ) * x)
        (posProd (sub ⟨j, (j : ℤ) + 1⟩ (point M0v)) ⟨r.invLo, r.invHi⟩)) =
        ⟨(pLo : ℤ), (pHi : ℤ)⟩ := by
      have h0c : 0 ≤ (420 * (phiWheel : ℤ) * x) := by positivity
      have hiL : 0 ≤ (r.invLo : ℤ) := Int.natCast_nonneg _
      have hiH : 0 ≤ (r.invHi : ℤ) := Int.natCast_nonneg _
      have hpp : posProd (sub ⟨j, (j : ℤ) + 1⟩ (point M0v)) ⟨r.invLo, r.invHi⟩ =
          ⟨(r.invLo : ℤ) * jM_lo, (r.invHi : ℤ) * jM_hi⟩ := by
        unfold posProd sub Bmor10797aCore.Boxes.add Bmor10797aCore.Boxes.neg Bmor10797aCore.Boxes.point Bmor10797aCore.Boxes.times
        simp only [hiL, hiH, ↓reduceIte]
        congr 1 <;> (simp only [jM_lo, jM_hi, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj_ge]; ring)
      rw [hpp]
      unfold times
      rw [ite_eq_left h0c]
      dsimp [pLo, pHi]
      rw [hc1]
      congr 1 <;> push_cast <;> ring
    have hb_sub : sub ⟨bLog, (bLog : ℤ) + 1⟩ (Bmor10797aCore.Boxes.point M0v) =
        ⟨((bLog - M0v : ℕ) : ℤ), ((bLog - M0v : ℕ) : ℤ) + 1⟩ := by
      unfold sub Bmor10797aCore.Boxes.add Bmor10797aCore.Boxes.neg Bmor10797aCore.Boxes.point
      congr 1 <;> (rw [Nat.cast_sub hbMLo]; ring)
    have ht23 : (Bmor10797aCore.Boxes.add (times (-420 * (F : ℤ) * phiWheel * B0 * r.toReg.m)
          (sub ⟨bLog, (bLog : ℤ) + 1⟩ (point M0v)))
          (times (-420 * (F : ℤ) * phiWheel * B0) ⟨r.toReg.logLo, r.toReg.logHi⟩)) =
        ⟨(r.t23PosLo : ℤ) - r.t23NegLo, (r.t23PosHi : ℤ) - r.t23NegHi⟩ := by
      have hcnz : ¬ 0 ≤ (-420 * (F : ℤ) * phiWheel * B0) := by
        have hpos0 : (0 : ℤ) < 420 * (F : ℤ) * phiWheel * B0 :=
          mul_pos (mul_pos (mul_pos (by decide) (Int.natCast_pos.mpr hF_pos)) (by decide)) (by decide)
        have heq : -420 * (F : ℤ) * phiWheel * B0 = -(420 * (F : ℤ) * phiWheel * B0) := by ring
        rw [heq]; linarith
      rw [hb_sub]
      unfold Bmor10797aCore.Boxes.add times
      rw [ite_eq_right hcnz]
      have hm_eq : -420 * (F : ℤ) * phiWheel * B0 * r.toReg.m = -(c420FphiB : ℤ) * sInt r.mNeg r.mMag := by
        unfold RegNat.toReg; rw [hc2]; push_cast; ring
      have hcf_eq : (-420 * (F : ℤ) * phiWheel * B0) = -(c420FphiB : ℤ) := by
        rw [hc2]; push_cast; ring
      rw [hm_eq, hcf_eq]
      have hc2_pos : 0 < (c420FphiB : ℤ) := Int.natCast_pos.mpr (by
        rw [hc2]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hF_pos) (by decide)) (by decide))
      by_cases hm_neg : sInt r.mNeg r.mMag < 0
      · have hmul_pos : 0 ≤ -(c420FphiB : ℤ) * sInt r.mNeg r.mMag :=
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc2_pos.le) hm_neg.le
        rw [ite_eq_left hmul_pos]
        congr 1 <;> dsimp only [RegNat.toReg]
        · have hi1 := hinv.2.1; rw [ite_eq_left hm_neg] at hi1; linarith
        · have hi2 := hinv.2.2; rw [ite_eq_left hm_neg] at hi2; linarith
      · by_cases hm0 : sInt r.mNeg r.mMag = 0
        · have hmul0 : -(c420FphiB : ℤ) * sInt r.mNeg r.mMag = 0 := by rw [hm0, mul_zero]
          have h0le : 0 ≤ -(c420FphiB : ℤ) * sInt r.mNeg r.mMag := by rw [hmul0]
          rw [ite_eq_left h0le]
          congr 1 <;> dsimp only [RegNat.toReg]
          · have hi1 := hinv.2.1; simp only [hm0, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, sub_zero, zero_sub] at hi1
            rw [hm0, mul_zero, zero_mul, zero_add]; linarith
          · have hi2 := hinv.2.2; simp only [hm0, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, sub_zero, zero_sub] at hi2
            rw [hm0, mul_zero, zero_mul, zero_add]; linarith
        · have hpos : 0 < sInt r.mNeg r.mMag := by omega
          have hmul_neg : ¬ 0 ≤ -(c420FphiB : ℤ) * sInt r.mNeg r.mMag :=
            not_le.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc2_pos) hpos)
          rw [ite_eq_right hmul_neg]
          congr 1 <;> dsimp only [RegNat.toReg]
          · have : ¬ sInt r.mNeg r.mMag < 0 := by omega
            have hi1 := hinv.2.1; rw [ite_eq_right this] at hi1; linarith
          · have : ¬ sInt r.mNeg r.mMag < 0 := by omega
            have hi2 := hinv.2.2; rw [ite_eq_right this] at hi2; linarith
    have ht4 : (Bmor10797aCore.Boxes.reciprocal (-((den M0v wd : ℤ) * x)) q.totient) =
        ⟨-(t4NegLo : ℤ), -(t4NegHi : ℤ)⟩ := by
      have hden_eq : den M0v wd = dDen := by
        rw [hdDen]; unfold den; rfl
      rw [hden_eq, ← hphi]
      unfold Bmor10797aCore.Boxes.reciprocal
      dsimp only [t4NegLo, t4NegHi]
      have hneg_cast : -(((dDen : ℤ) * x)) = -(((dDen * x : ℕ) : ℤ)) := by push_cast; ring
      have hl := int_ediv_neg_nat (dDen * x) phiQ hphi_pos
      have hh : -((-(-(((dDen * x : ℕ) : ℤ)))) / (phiQ : ℤ)) = -(((dDen * x / phiQ : ℕ) : ℤ)) := by
        rw [neg_neg, ← Int.natCast_ediv]
      exact congrArg₂ Box.mk (by rw [hneg_cast, hl]) (by rw [hneg_cast, hh])
    rw [ht1, ht4]
    have h23 := congrArg Box.lo ht23
    have h23h := congrArg Box.hi ht23
    dsimp only [Bmor10797aCore.Boxes.add, RegNat.toReg] at h23 h23h ⊢
    constructor
    · dsimp only [cbLoPos, cbLoNeg]
      rw [Nat.cast_add, Nat.cast_add, show ∀ a b c d : ℤ, a + b + (c + -d) = a + (b + c) - d from fun _ _ _ _ => by ring, h23]
      ring
    · dsimp only [cbHiPos, cbHiNeg]
      rw [Nat.cast_add, Nat.cast_add, show ∀ a b c d : ℤ, a + b + (c + -d) = a + (b + c) - d from fun _ _ _ _ => by ring, h23h]
      ring
  have hokHi_le : numHiNeg ≤ numHiPos := Nat.ble_eq.mp hok_sub
  have hrLo_le_bias : (0 : ℤ) ≤ (rLo : ℤ) - biasLo + bias := by
    have hbl : (biasLo : ℤ) ≤ bias := Int.ofNat_le.mpr hbLo.le
    linarith [Int.natCast_nonneg rLo]
  have hrHi_le_bias : (0 : ℤ) ≤ (rHi : ℤ) - biasHi + bias := by
    have hbh : (biasHi : ℤ) ≤ bias := Int.ofNat_le.mpr hbHi.le
    linarith [Int.natCast_nonneg rHi]
  have hrefLo_eq : (((((rLo : ℤ) - biasLo + bias).toNat : ℕ) : ℤ) - bias) = (rLo : ℤ) - biasLo := by
    rw [Int.toNat_of_nonneg hrLo_le_bias]; ring
  have hrefHi_eq : (((((rHi : ℤ) - biasHi + bias).toNat : ℕ) : ℤ) - bias) = (rHi : ℤ) - biasHi := by
    rw [Int.toNat_of_nonneg hrHi_le_bias]; ring
  have hpr1 : (leafRefHoist M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi).2.1 = rLo := by
    unfold leafRefHoist; rfl
  have hpr2 : (leafRefHoist M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi).2.2 = rHi := by
    unfold leafRefHoist; rfl
  rw [hpr1, hpr2]
  unfold nodeCheckR
  dsimp only
  rw [hcb_bounds.1, hcb_bounds.2, hrefLo_eq, hrefHi_eq, decide_eq_true_eq]
  have hden_eq : (den M0v wd : ℤ) = dDen := by
    rw [hdDen]; unfold den; push_cast; ring
  have hphi_eq : (q.totient : ℤ) = phiQ := by rw [hphi]
  have hrc_eq : (r.toReg.c : ℤ) = r.c := rfl
  rw [hden_eq, hphi_eq, hrc_eq]
  have hxNext_sub : ((xNext : ℤ) - x) = ((xNext - x : ℕ) : ℤ) := (Nat.cast_sub hx_le).symm
  have hxPrev_sub : ((x : ℤ) - xPrev) = ((x - xPrev : ℕ) : ℤ) := (Nat.cast_sub hxp_le).symm
  rw [hxNext_sub, hxPrev_sub]
  have hlo_bound : (numLoPos : ℤ) - numLoNeg ≤ (rLo : ℤ) * bLo + (bLo - 1) := by
    by_cases hle : numLoNeg ≤ numLoPos
    · have hdiv := Nat.lt_div_mul_add hbLo_pos (a := numLoPos - numLoNeg)
      have hz : ((numLoPos - numLoNeg : ℕ) : ℤ) = (numLoPos : ℤ) - numLoNeg := Nat.cast_sub hle
      have h_z : ((numLoPos - numLoNeg : ℕ) : ℤ) ≤ (((numLoPos - numLoNeg) / bLo : ℕ) : ℤ) * bLo + ((bLo : ℤ) - 1) := by
        have hnat : numLoPos - numLoNeg ≤ ((numLoPos - numLoNeg) / bLo) * bLo + (bLo - 1) := by omega
        have hz' : ((bLo - 1 : ℕ) : ℤ) = (bLo : ℤ) - 1 := Nat.cast_sub hbLo_pos
        rw [← hz']
        exact_mod_cast hnat
      rw [hz] at h_z; exact h_z
    · have hb1 : 0 ≤ (rLo : ℤ) * bLo + (bLo - 1) := by
        have : (0 : ℤ) ≤ (rLo : ℤ) * bLo := by positivity
        omega
      omega
  have hhi_bound : (rHi : ℤ) * bHi ≤ (numHiPos : ℤ) - numHiNeg := by
    have hnat : rHi * bHi ≤ numHiPos - numHiNeg := Nat.div_mul_le_self _ _
    have hz : ((numHiPos - numHiNeg : ℕ) : ℤ) = (numHiPos : ℤ) - numHiNeg := Nat.cast_sub hokHi_le
    have h_z : ((rHi * bHi : ℕ) : ℤ) ≤ ((numHiPos - numHiNeg : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [hz] at h_z; push_cast at h_z; exact h_z
  have h2_numLoPos : (numLoPos : ℤ) = (dDen : ℤ) * (840 * ((j : ℤ) + 2) * (((xNext - x : ℕ) : ℤ) + (resv : ℤ) * phiQ)) +
      (aLo : ℤ) * ((cbLoNeg : ℤ) + errLo) + (bLo : ℤ) * biasLo + ((bLo : ℤ) - 1) := by
    dsimp [numLoPos]
    rw [Nat.cast_sub (by omega : 1 ≤ bLo)]; push_cast; ring
  have h2_numLoNeg : (numLoNeg : ℤ) = dDen * (phiQ * M0v * x) + aLo * (cbLoPos : ℤ) := by dsimp [numLoNeg]
  have haLo_def : (aLo : ℤ) = 840 * ((j : ℤ) + 2) * phiQ := by dsimp [aLo]
  have hbLo_def : (bLo : ℤ) = (aLo : ℤ) * fWd := by dsimp [bLo]
  have hfWd_def : (fWd : ℤ) = (F : ℤ) * (wd : ℤ) := by rw [hfWd]; push_cast; try ring
  have herrLo_def : (errLo : ℤ) = 420 * (F : ℤ) * (wd : ℤ) * ((r.c : ℤ) * D * ((j : ℤ) + 1)) := by
    dsimp [errLo]; rw [hfWd]; push_cast; ring
  have h2_numHiPos : (numHiPos : ℤ) = dDen * (phiQ * M0v * xPrev) + (bHi : ℤ) * biasHi + aHi * (cbHiNeg : ℤ) := by
    dsimp [numHiPos]; push_cast; ring
  have h2_numHiNeg : (numHiNeg : ℤ) = dDen * (840 * ((j : ℤ) + 1) * (((x - xPrev : ℕ) : ℤ) + (resv : ℤ) * phiQ)) +
      aHi * ((cbHiPos : ℤ) + errHi) := by dsimp [numHiNeg]
  have haHi_def : (aHi : ℤ) = 840 * ((j : ℤ) + 1) * phiQ := by dsimp [aHi]
  have hbHi_def : (bHi : ℤ) = (aHi : ℤ) * fWd := by dsimp [bHi]
  have herrHi_def : (errHi : ℤ) = 420 * (F : ℤ) * (wd : ℤ) * (((r.c : ℤ) * D + 11) * ((j : ℤ) + 1)) := by
    dsimp [errHi]; rw [hfWd]; push_cast; ring
  constructor
  · have hlhs : (840 * ((j : ℤ) + 2) * phiQ) * (((rLo : ℤ) - biasLo) * (F : ℤ) * wd +
        ((cbLoPos : ℤ) - cbLoNeg) - 420 * (F : ℤ) * wd * (r.c * D * (j + 1))) =
        (rLo : ℤ) * bLo - (bLo : ℤ) * biasLo + (aLo : ℤ) * cbLoPos - (aLo : ℤ) * ((cbLoNeg : ℤ) + errLo) := by
      rw [← haLo_def, mul_assoc ((rLo : ℤ) - biasLo), ← hfWd_def, hbLo_def, ← herrLo_def]; ring
    have hrhs : (dDen : ℤ) * (840 * ((j : ℤ) + 2) * (((xNext - x : ℕ) : ℤ) + (resv : ℤ) * phiQ) - phiQ * M0v * x) =
        (numLoPos : ℤ) - (numLoNeg : ℤ) + (aLo : ℤ) * cbLoPos - (aLo : ℤ) * ((cbLoNeg : ℤ) + errLo) -
        (bLo : ℤ) * biasLo - ((bLo : ℤ) - 1) := by
      rw [h2_numLoPos, h2_numLoNeg]; ring
    rw [hlhs, hrhs]; linarith
  · have hlhs : (840 * ((j : ℤ) + 1) * phiQ) * (((rHi : ℤ) - biasHi) * (F : ℤ) * wd +
        ((cbHiPos : ℤ) - cbHiNeg) + 420 * (F : ℤ) * wd * ((r.c * D + 11) * (j + 1))) =
        (rHi : ℤ) * bHi - (bHi : ℤ) * biasHi + (aHi : ℤ) * ((cbHiPos : ℤ) + errHi) - (aHi : ℤ) * cbHiNeg := by
      rw [← haHi_def, mul_assoc ((rHi : ℤ) - biasHi), ← hfWd_def, hbHi_def, ← herrHi_def]; ring
    have hrhs : (dDen : ℤ) * (phiQ * M0v * xPrev - 840 * ((j : ℤ) + 1) * (((x - xPrev : ℕ) : ℤ) + (resv : ℤ) * phiQ)) =
        (numHiPos : ℤ) - (numHiNeg : ℤ) - (bHi : ℤ) * biasHi + (aHi : ℤ) * ((cbHiPos : ℤ) + errHi) - (aHi : ℤ) * cbHiNeg := by
      rw [h2_numHiPos, h2_numHiNeg]; ring
    rw [hlhs, hrhs]; linarith


theorem B_winLo_lt_bias {winBase u : ℕ} (hwb : winBase < 2 ^ 22) (hu : u < 2 ^ 19) :
    B_ref + B_winLo winBase u < bias := by
  have h1 : winSumU u ≤ u * (u + 1) := by
    unfold winSumU; exact Nat.div_le_self _ 2
  have h2 : u * (u + 1) ≤ 2 ^ 38 := by
    have : u + 1 ≤ 2 ^ 19 := hu
    nlinarith
  have hBA : B_A = 2 ^ 29 := by decide
  have hBC : B_C = 2 ^ 32 := by decide
  have hBr : B_ref = 2 ^ 66 := by decide
  have hbi : bias = 2 ^ 77 := by decide
  unfold B_winLo
  rw [hBA, hBC, hBr, hbi]
  have hmul : (u + 1) * (winBase * 2 ^ 29 + 2 ^ 32) ≤ 2 ^ 19 * (2 ^ 22 * 2 ^ 29 + 2 ^ 32) :=
    Nat.mul_le_mul (by omega) (by gcongr)
  have hmul2 : winSumU u * 2 ^ 29 ≤ 2 ^ 38 * 2 ^ 29 := Nat.mul_le_mul_right _ (h1.trans h2)
  omega


theorem B_winHi_lt_bias {winBase u : ℕ} (hwb : winBase < 2 ^ 22) (hu : u < 2 ^ 19) :
    B_ref + B_winHi winBase u < bias := by
  have hle : B_winHi winBase u ≤ B_winLo winBase u := by
    unfold B_winHi B_winLo; gcongr; exact Nat.le_add_right _ _
  have h := B_winLo_lt_bias hwb hu
  omega


def leafOkFlag (jMin jMax hiBound xPrev x xNext j rLo rHi pow72 : ℕ) : Bool :=
  Nat.ble 100000 x && Nat.ble x 1200000000000 && Nat.ble 100000 xNext &&
  Nat.ble xPrev x && Nat.ble x xNext &&
  Nat.blt 0 rLo && Nat.blt rLo pow72 && Nat.blt 0 rHi && Nat.blt rHi pow72 &&
  (if Nat.beq j jMin then Nat.ble x 10000000000 else true) &&
  (if Nat.beq j jMax then Nat.ble hiBound x else true)


def leafNode3 (M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 u : ℕ)
    (esTail : List ℕ) (dCur : ℕ) (dLogsTail : List ℕ) (rCur : RegNat) :
    Bool × ℕ × ℕ × List ℕ × ℕ × List ℕ × RegNat :=
  if Nat.blt u 7 || Nat.blt jMax (Nat.add winBase u) then
    (true, 0, Nat.shiftLeft 1 73, esTail, dCur, dLogsTail, rCur)
  else
    match esTail with
    | xPrev :: x :: xNext :: rest =>
      let j := Nat.add winBase u
      let dTarget := Nat.div x B0
      if Nat.blt dTarget dCur || Nat.blt dMaxBatch dTarget then
        (false, 0, 0, x :: xNext :: rest, dCur, dLogsTail, rCur)
      else
        match advanceRegNat W c420FphiB bMLo (Nat.sub dTarget dCur) dCur dLogsTail rCur with
        | none => (false, 0, 0, x :: xNext :: rest, dCur, dLogsTail, rCur)
        | some (d', dLogs', r') =>
          match leafRefHoist M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
            r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
            (Nat.add B_ref (B_winLo winBase u)) (Nat.add B_ref (B_winHi winBase u)) with
          | (okLeaf, rLo, rHi) =>
            forceN rLo fun rLoF =>
            forceN rHi fun rHiF =>
            if okLeaf && leafOkFlag jMin jMax hiBound xPrev x xNext j rLoF rHiF pow72 then
              (true, rLoF, rHiF, x :: xNext :: rest, d', dLogs', r')
            else (false, 0, 0, x :: xNext :: rest, d', dLogs', r')
    | _ => (false, 0, 0, esTail, dCur, dLogsTail, rCur)


structure RefTreeState where
  ok : Bool
  lo0 : ℕ
  lo1 : ℕ
  lo2 : ℕ
  hi0 : ℕ
  hi1 : ℕ
  hi2 : ℕ
  es : List ℕ
  dCur : ℕ
  dLogs : List ℕ
  rCur : RegNat


def leafTriple3 (M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 m0 : ℕ)
    (es : List ℕ) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat) : RefTreeState :=
  let u0 := Nat.mul 3 m0
  match leafNode3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 u0 es dCur dLogs rCur with
  | (ok0, l0, h0, es1, d1, dl1, r1) =>
  if !ok0 then ⟨false, 0, 0, 0, 0, 0, 0, es1, d1, dl1, r1⟩
  else
  match leafNode3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 (Nat.add u0 1) es1 d1 dl1 r1 with
  | (ok1, l1, h1, es2, d2, dl2, r2) =>
  if !ok1 then ⟨false, 0, 0, 0, 0, 0, 0, es2, d2, dl2, r2⟩
  else
  match leafNode3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 (Nat.add u0 2) es2 d2 dl2 r2 with
  | (ok2, l2, h2, es3, d3, dl3, r3) =>
  if !ok2 then ⟨false, 0, 0, 0, 0, 0, 0, es3, d3, dl3, r3⟩
  else ⟨true, l0, l1, l2, h0, h1, h2, es3, d3, dl3, r3⟩


def buildRefTree3 (M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → ℕ → List ℕ → RegNat → RefTreeState
  | 0, m0, cnt, es, dCur, dLogs, rCur =>
    if Nat.beq cnt 0 then ⟨true, 0, 0, 0, 0, 0, 0, es, dCur, dLogs, rCur⟩
    else leafTriple3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 m0 es dCur dLogs rCur
  | fuel + 1, m0, cnt, es, dCur, dLogs, rCur =>
    if Nat.ble cnt 1 then
      if Nat.beq cnt 0 then ⟨true, 0, 0, 0, 0, 0, 0, es, dCur, dLogs, rCur⟩
      else leafTriple3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 m0 es dCur dLogs rCur
    else
      let nL := Nat.div cnt 2
      let nR := Nat.sub cnt nL
      match buildRefTree3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 fuel m0 nL es dCur dLogs rCur with
      | ⟨okL, lL0, lL1, lL2, hL0, hL1, hL2, esL, dL, dlL, rL⟩ =>
        if !okL then ⟨false, lL0, lL1, lL2, hL0, hL1, hL2, esL, dL, dlL, rL⟩
        else
          match buildRefTree3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 fuel (Nat.add m0 nL) nR esL dL dlL rL with
          | ⟨okR, lR0, lR1, lR2, hR0, hR1, hR2, esR, dR, dlR, rR⟩ =>
            if !okR then ⟨false, lR0, lR1, lR2, hR0, hR1, hR2, esR, dR, dlR, rR⟩
            else
              let sh := Nat.mul 81 nL
              forceN (Nat.add lL0 (Nat.shiftLeft lR0 sh)) fun lo0 =>
              forceN (Nat.add lL1 (Nat.shiftLeft lR1 sh)) fun lo1 =>
              forceN (Nat.add lL2 (Nat.shiftLeft lR2 sh)) fun lo2 =>
              forceN (Nat.add hL0 (Nat.shiftLeft hR0 sh)) fun hi0 =>
              forceN (Nat.add hL1 (Nat.shiftLeft hR1 sh)) fun hi1 =>
              forceN (Nat.add hL2 (Nat.shiftLeft hR2 sh)) fun hi2 =>
              ⟨true, lo0, lo1, lo2, hi0, hi1, hi2, esR, dR, dlR, rR⟩


theorem of_if_leaf {b : Bool} {a1 a2 b1 b2 : ℕ} {es1 es2 : List ℕ}
    {d1 d2 : ℕ} {dl1 dl2 : List ℕ} {r1 r2 : RegNat}
    (h : (if b then (true, a1, b1, es1, d1, dl1, r1) else (false, a2, b2, es2, d2, dl2, r2)).1 = true) :
    b = true := by
  cases b <;> simp_all


theorem word_merge_81 (nL nR : ℕ) (f : ℕ → ℕ) :
    word (2 ^ 81) nL f + (word (2 ^ 81) nR (fun j => f (nL + j)) <<< (81 * nL)) =
      word (2 ^ 81) (nL + nR) f := by
  rw [Nat.shiftLeft_eq, mul_comm _ (2 ^ (81 * nL)), pow_mul 2 81 nL, ← word_split (2 ^ 81) nL nR f]


theorem leafNode3_sound {M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch winLen : ℕ}
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hdMax_lt : dMaxBatch < 9409)
    (hwb_lt : winBase < 2 ^ 22) (hwinLen : winLen < 2 ^ 19) (hM_wb : M0v ≤ winBase)
    (hjMin : jMin = winBase + 7) (hjMax : jMax + 1 ≤ winBase + winLen) (hjLt : jMin < jMax)
    (unit : ℕ × ℕ) (hu : Covers M0v 1 unit) (seed : ℕ → ℕ × ℕ)
    (edgesWin dLogList : List ℕ)
    (hedLen : jMax + 2 - (winBase + 6) ≤ edgesWin.length)
    (hedGet : ∀ i < jMax + 2 - (winBase + 6), edgesWin.getD i 0 = fastEdge unit seed (winBase + 6 + i))
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d)
    (u : ℕ) (hu_lt : u < winLen)
    (esTail : List ℕ) (dCur : ℕ) (dLogsTail : List ℕ) (rCur : RegNat)
    (hes : winBase + u ≤ jMax + 1 → esTail = edgesWin.drop (u - 7))
    (hdl : dLogsTail = dLogList.drop (dCur + 1))
    (hinv : rCur.Inv c420FphiB (bLog - M0v))
    (hcor : Reg.Correct M0v W dCur rCur.toReg)
    (hcur_le : dCur ≤ dMaxBatch)
    (hok : (leafNode3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) u esTail dCur dLogsTail rCur).1 = true) :
    let res := leafNode3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) u esTail dCur dLogsTail rCur
    res.2.1 < 2 ^ 74 ∧ res.2.2.1 < 2 ^ 74 ∧
    (winBase + (u + 1) ≤ jMax + 1 → res.2.2.2.1 = edgesWin.drop (u + 1 - 7)) ∧
    res.2.2.2.2.2.1 = dLogList.drop (res.2.2.2.2.1 + 1) ∧
    res.2.2.2.2.2.2.Inv c420FphiB (bLog - M0v) ∧
    Reg.Correct M0v W res.2.2.2.2.1 res.2.2.2.2.2.2.toReg ∧
    res.2.2.2.2.1 ≤ dMaxBatch ∧
    (jMin ≤ winBase + u → winBase + u ≤ jMax →
      let j := winBase + u
      let xPrev := fastEdge unit seed (j - 1)
      let x := fastEdge unit seed j
      let xNext := fastEdge unit seed (j + 1)
      let biasLo := B_ref + B_winLo winBase u
      let biasHi := B_ref + B_winHi winBase u
      100000 ≤ x ∧ x ≤ 1200000000000 ∧ 100000 ≤ xNext ∧ xPrev ≤ x ∧ x ≤ xNext ∧
      res.2.1 < 2 ^ 72 ∧ res.2.2.1 < 2 ^ 72 ∧
      (j = jMin → x ≤ 10000000000) ∧
      (j = jMax → hiBound ≤ x) ∧
      Reg.Correct M0v W (x / B0) res.2.2.2.2.2.2.toReg ∧
      nodeCheckR M0v B0 bLog wd D q resv xPrev x xNext j res.2.2.2.2.2.2.toReg
        ((res.2.1 : ℤ) - biasLo + bias).toNat ((res.2.2.1 : ℤ) - biasHi + bias).toNat = true) := by
  dsimp only
  unfold leafNode3 at hok ⊢
  by_cases hskip : (Nat.blt u 7 || Nat.blt jMax (Nat.add winBase u)) = true
  · rw [ite_eq_left hskip] at hok ⊢
    dsimp only
    have hlt74_0 : (0 : ℕ) < 2 ^ 74 := by decide
    have hsh73 : Nat.shiftLeft 1 73 < 2 ^ 74 := by decide
    have hskip' : u < 7 ∨ jMax < winBase + u := by
      simpa [Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] using hskip
    refine ⟨hlt74_0, hsh73, ?_, hdl, hinv, hcor, hcur_le, ?_⟩
    · intro hle
      rcases hskip' with hu7 | hgt
      · have hsub0 : u - 7 = 0 := by omega
        have hsub1 : u + 1 - 7 = 0 := by omega
        have h0 := hes (by omega)
        rw [hsub0] at h0; rw [hsub1, h0]
      · exfalso; omega
    · intro hj1 hj2
      rcases hskip' with hu7 | hgt <;> omega
  · have hskip_f : (Nat.blt u 7 || Nat.blt jMax (Nat.add winBase u)) = false := Bool.eq_false_iff.mpr hskip
    rw [ite_eq_right (by rw [hskip_f]; decide)] at hok ⊢
    have hno : ¬ (u < 7 ∨ jMax < winBase + u) := by
      intro h; exact hskip (by simpa [Bool.or_eq_true, Nat.blt_eq] using h)
    have hu7 : 7 ≤ u := by omega
    have hle_j : winBase + u ≤ jMax := by omega
    have hes_eq : esTail = edgesWin.drop (u - 7) := hes (by omega)
    have hdrop_len : 3 ≤ esTail.length := by
      rw [hes_eq, List.length_drop]; omega
    rcases hes_split : esTail with _ | ⟨xPrev, _ | ⟨x, _ | ⟨xNext, rest⟩⟩⟩
    · rw [hes_split] at hdrop_len; simp at hdrop_len
    · rw [hes_split] at hdrop_len; simp at hdrop_len
    · rw [hes_split] at hdrop_len; simp at hdrop_len
    · try rw [hes_split] at hok
      dsimp only at hok ⊢
      have hxPrev_eq : xPrev = fastEdge unit seed (winBase + u - 1) := by
        have h0 : esTail.getD 0 0 = xPrev := by rw [hes_split]; rfl
        have h1 : (edgesWin.drop (u - 7)).getD 0 0 = edgesWin.getD (u - 7) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [← h0, hes_eq, h1, hedGet (u - 7) (by omega)]
        congr 1; omega
      have hx_eq : x = fastEdge unit seed (winBase + u) := by
        have h0 : esTail.getD 1 0 = x := by rw [hes_split]; rfl
        have h1 : (edgesWin.drop (u - 7)).getD 1 0 = edgesWin.getD (u - 7 + 1) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [← h0, hes_eq, h1, hedGet (u - 7 + 1) (by omega)]
        congr 1; omega
      have hxNext_eq : xNext = fastEdge unit seed (winBase + u + 1) := by
        have h0 : esTail.getD 2 0 = xNext := by rw [hes_split]; rfl
        have h1 : (edgesWin.drop (u - 7)).getD 2 0 = edgesWin.getD (u - 7 + 2) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [← h0, hes_eq, h1, hedGet (u - 7 + 2) (by omega)]
        congr 1; omega
      by_cases hbad : (Nat.blt (Nat.div x B0) dCur || Nat.blt dMaxBatch (Nat.div x B0)) = true
      · rw [ite_eq_left (by simp [hbad])] at hok; simp at hok
      · have hbad_f : (Nat.blt (Nat.div x B0) dCur || Nat.blt dMaxBatch (Nat.div x B0)) = false :=
          Bool.eq_false_iff.mpr hbad
        rw [ite_eq_right (by simp [hbad_f])] at hok ⊢
        have hd_rng : dCur ≤ x / B0 ∧ x / B0 ≤ dMaxBatch := by
          have hnot : ¬ (x / B0 < dCur ∨ dMaxBatch < x / B0) := fun h => by
            apply hbad
            change (Nat.blt (x / B0) dCur || Nat.blt dMaxBatch (x / B0)) = true
            simpa [Bool.or_eq_true, Nat.blt_eq] using h
          omega
        have hadv_eq : (Nat.div x B0).sub dCur = x / B0 - dCur := rfl
        rw [hadv_eq] at hok ⊢
        cases hadv : advanceRegNat W c420FphiB (bLog - M0v) (x / B0 - dCur) dCur dLogsTail rCur with
        | none => rw [hadv] at hok; simp at hok
        | some resAdv =>
          rcases resAdv with ⟨d', dLogs', r'⟩
          rw [hadv] at hok
          dsimp only at hok ⊢
          have hadd_wb : Nat.add winBase u = winBase + u := rfl
          have hadd_bLo : Nat.add B_ref (B_winLo winBase u) = B_ref + B_winLo winBase u := rfl
          have hadd_bHi : Nat.add B_ref (B_winHi winBase u) = B_ref + B_winHi winBase u := rfl
          rw [hadd_wb, hadd_bLo, hadd_bHi] at hok ⊢
          set rp := leafRefHoist M0v D phiQ dDen fWd c420phi resv xPrev x xNext (winBase + u)
            r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
            (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u)
          rcases hrlp : rp with ⟨okLeaf, rLo, rHi⟩
          simp only [hrlp] at hok ⊢
          simp only [forceN_eq] at hok ⊢
          have hpair := of_if_leaf hok
          rw [ite_eq_left hpair] at hok ⊢
          dsimp only
          simp only [Bool.and_eq_true] at hpair
          rcases hpair with ⟨hrp1_b, hlok⟩
          have hrp1 : rp.1 = true := by rw [hrlp]; exact hrp1_b
          have hrp_ok := hlok
          unfold leafOkFlag at hlok
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hlok
          rcases hlok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx8193, hx12e11⟩, hxn8193⟩, hxp_le⟩, hx_le⟩, hrl0⟩, hrl_pow⟩, hrh0⟩, hrh_pow⟩, hjmin_f⟩, hjmax_f⟩
          have hpow72 : Nat.shiftLeft 1 72 = 2 ^ 72 := by decide
          rw [hpow72] at hrl_pow hrh_pow
          obtain ⟨hd'_eq, hdl'_eq, hinv', hcor'⟩ := advanceRegNat_sound hM (dvd_mul_right wheel q |> fun _ => hW)
            hdMax_lt dLogList hdLen hdGet (x / B0 - dCur) dCur dLogsTail rCur r' d' dLogs'
            (by omega) hdl hinv hcor hadv
          have hd'_val : d' = x / B0 := by omega
          have hcor'' : Reg.Correct M0v W (x / B0) r'.toReg := hd'_val ▸ hcor'
          have hrest_drop : x :: xNext :: rest = edgesWin.drop (u + 1 - 7) := by
            have hd1 : esTail.drop 1 = x :: xNext :: rest := by rw [hes_split]; rfl
            rw [← hd1, hes_eq, List.drop_drop]
            congr 1; omega
          have hbiasLo_lt : B_ref + B_winLo winBase u < bias := B_winLo_lt_bias hwb_lt (by omega)
          have hbiasHi_lt : B_ref + B_winHi winBase u < bias := B_winHi_lt_bias hwb_lt (by omega)
          have hord' : r'.invLo ≤ r'.invHi := by
            have hct := hcor''.2.2.1
            have hleR : (r'.toReg.invLo : ℝ) ≤ (r'.toReg.invHi : ℝ) := hct.1.trans hct.2
            exact_mod_cast (by simpa [RegNat.toReg] using hleR : (r'.invLo : ℝ) ≤ (r'.invHi : ℝ))
          have hnc := leafRefHoist_sound (M0v := M0v) (bLog := bLog) (wd := wd) (D := D) (q := q)
            (phiQ := phiQ) (dDen := dDen) (fWd := fWd) (c420phi := c420phi) (c420FphiB := c420FphiB)
            (resv := resv) hM hwd hq hphi hdDen hfWd hc1 hc2
            xPrev x xNext (winBase + u) (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u)
            (by omega) hxp_le hx_le hbiasLo_lt hbiasHi_lt hinv' hbM hord' hrp1
          dsimp only at hnc
          have hrlp' := hrlp
          dsimp only [rp] at hrlp'
          rw [hrlp'] at hnc
          dsimp only at hnc
          refine ⟨hrl_pow.trans (by decide), hrh_pow.trans (by decide), fun _ => hrest_drop, hdl'_eq, hinv', hcor', by omega, fun _ _ => ?_⟩
          have hjm : (winBase + u = jMin) → x ≤ 10000000000 := fun h => by
            have hbeq : Nat.beq (winBase + u) jMin = true := Nat.beq_eq.mpr h
            rw [hbeq] at hjmin_f; simpa [Nat.ble_eq] using hjmin_f
          have hjM : (winBase + u = jMax) → hiBound ≤ x := fun h => by
            have hbeq : Nat.beq (winBase + u) jMax = true := Nat.beq_eq.mpr h
            rw [hbeq] at hjmax_f; simpa [Nat.ble_eq] using hjmax_f
          rw [← hxPrev_eq, ← hx_eq, ← hxNext_eq]
          exact ⟨hx8193, hx12e11, hxn8193, hxp_le, hx_le, hrl_pow, hrh_pow, hjm, hjM, hcor'', hnc⟩


theorem leafTriple3_sound {M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch winLen : ℕ}
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hdMax_lt : dMaxBatch < 9409)
    (hwb_lt : winBase < 2 ^ 22) (hwinLen : winLen < 2 ^ 19) (hM_wb : M0v ≤ winBase)
    (hjMin : jMin = winBase + 7) (hjMax : jMax + 1 ≤ winBase + winLen) (hjLt : jMin < jMax)
    (unit : ℕ × ℕ) (hu : Covers M0v 1 unit) (seed : ℕ → ℕ × ℕ)
    (edgesWin dLogList : List ℕ)
    (hedLen : jMax + 2 - (winBase + 6) ≤ edgesWin.length)
    (hedGet : ∀ i < jMax + 2 - (winBase + 6), edgesWin.getD i 0 = fastEdge unit seed (winBase + 6 + i))
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d)
    (m0 : ℕ) (hm0 : 3 * m0 + 2 < winLen)
    (es : List ℕ) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat)
    (hes : winBase + 3 * m0 ≤ jMax + 1 → es = edgesWin.drop (3 * m0 - 7))
    (hdl : dLogs = dLogList.drop (dCur + 1))
    (hinv : rCur.Inv c420FphiB (bLog - M0v))
    (hcor : Reg.Correct M0v W dCur rCur.toReg)
    (hcur_le : dCur ≤ dMaxBatch)
    (hok : (leafTriple3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) m0 es dCur dLogs rCur).ok = true) :
    let st := leafTriple3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) m0 es dCur dLogs rCur
    st.lo0 < 2 ^ 74 ∧ st.lo1 < 2 ^ 74 ∧ st.lo2 < 2 ^ 74 ∧
    st.hi0 < 2 ^ 74 ∧ st.hi1 < 2 ^ 74 ∧ st.hi2 < 2 ^ 74 ∧
    (winBase + (3 * m0 + 3) ≤ jMax + 1 → st.es = edgesWin.drop (3 * m0 + 3 - 7)) ∧
    st.dLogs = dLogList.drop (st.dCur + 1) ∧
    st.rCur.Inv c420FphiB (bLog - M0v) ∧
    Reg.Correct M0v W st.dCur st.rCur.toReg ∧
    st.dCur ≤ dMaxBatch ∧
    (∀ d < 3, jMin ≤ winBase + (3 * m0 + d) → winBase + (3 * m0 + d) ≤ jMax →
      let u := 3 * m0 + d
      let j := winBase + u
      let xPrev := fastEdge unit seed (j - 1)
      let x := fastEdge unit seed j
      let xNext := fastEdge unit seed (j + 1)
      let lv := if d = 0 then st.lo0 else if d = 1 then st.lo1 else st.lo2
      let hv := if d = 0 then st.hi0 else if d = 1 then st.hi1 else st.hi2
      let biasLo := B_ref + B_winLo winBase u
      let biasHi := B_ref + B_winHi winBase u
      100000 ≤ x ∧ x ≤ 1200000000000 ∧ 100000 ≤ xNext ∧ xPrev ≤ x ∧ x ≤ xNext ∧
      lv < 2 ^ 72 ∧ hv < 2 ^ 72 ∧
      (j = jMin → x ≤ 10000000000) ∧
      (j = jMax → hiBound ≤ x) ∧
      ∃ rNode : Reg, Reg.Correct M0v W (x / B0) rNode ∧
        nodeCheckR M0v B0 bLog wd D q resv xPrev x xNext j rNode
          ((lv : ℤ) - biasLo + bias).toNat ((hv : ℤ) - biasHi + bias).toNat = true) := by
  dsimp only
  unfold leafTriple3 at hok ⊢
  dsimp only at hok ⊢
  rcases hlt0 : leafNode3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) (Nat.mul 3 m0) es dCur dLogs rCur with ⟨ok0, l0, h0, es1, d1, dl1, r1⟩
  rw [hlt0] at hok
  have hok0_t : ok0 = true := by
    cases ok0 <;> simp at hok ⊢
  subst hok0_t
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  rcases hlt1 : leafNode3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) (Nat.add (Nat.mul 3 m0) 1) es1 d1 dl1 r1 with ⟨ok1, l1, h1, es2, d2, dl2, r2⟩
  rw [hlt1] at hok
  have hok1_t : ok1 = true := by
    cases ok1 <;> simp at hok ⊢
  subst hok1_t
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  rcases hlt2 : leafNode3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) (Nat.add (Nat.mul 3 m0) 2) es2 d2 dl2 r2 with ⟨ok2, l2, h2, es3, d3, dl3, r3⟩
  rw [hlt2] at hok
  have hok2_t : ok2 = true := by
    cases ok2 <;> simp at hok ⊢
  subst hok2_t
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ⊢
  have s0 := leafNode3_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hdMax_lt hwb_lt hwinLen hM_wb hjMin hjMax hjLt
    unit hu seed edgesWin dLogList hedLen hedGet hdLen hdGet (Nat.mul 3 m0) (by change 3 * m0 < winLen; omega)
    es dCur dLogs rCur hes hdl hinv hcor hcur_le (by rw [hlt0])
  rw [hlt0] at s0
  have s1 := leafNode3_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hdMax_lt hwb_lt hwinLen hM_wb hjMin hjMax hjLt
    unit hu seed edgesWin dLogList hedLen hedGet hdLen hdGet (Nat.add (Nat.mul 3 m0) 1) (by change 3 * m0 + 1 < winLen; omega)
    es1 d1 dl1 r1 (fun h => s0.2.2.1 (by omega)) s0.2.2.2.1 s0.2.2.2.2.1 s0.2.2.2.2.2.1 s0.2.2.2.2.2.2.1 (by rw [hlt1])
  rw [hlt1] at s1
  have s2 := leafNode3_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hdMax_lt hwb_lt hwinLen hM_wb hjMin hjMax hjLt
    unit hu seed edgesWin dLogList hedLen hedGet hdLen hdGet (Nat.add (Nat.mul 3 m0) 2) (by change 3 * m0 + 2 < winLen; omega)
    es2 d2 dl2 r2 (fun h => s1.2.2.1 (by omega)) s1.2.2.2.1 s1.2.2.2.2.1 s1.2.2.2.2.2.1 s1.2.2.2.2.2.2.1 (by rw [hlt2])
  rw [hlt2] at s2
  refine ⟨s0.1, s1.1, s2.1, s0.2.1, s1.2.1, s2.2.1, s2.2.2.1, s2.2.2.2.1, s2.2.2.2.2.1, s2.2.2.2.2.2.1, s2.2.2.2.2.2.2.1, fun d hd hj1 hj2 => ?_⟩
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hc0, hn0⟩ :=
      s0.2.2.2.2.2.2.2 (by simpa [Nat.add_zero] using hj1) (by simpa [Nat.add_zero] using hj2)
    simpa [Nat.add_zero] using And.intro a1 (And.intro a2 (And.intro a3 (And.intro a4
      (And.intro a5 (And.intro a6 (And.intro a7 (And.intro a8 (And.intro a9 ⟨r1.toReg, hc0, hn0⟩))))))))
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hc1, hn1⟩ := s1.2.2.2.2.2.2.2 hj1 hj2
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, r2.toReg, hc1, hn1⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hc2, hn2⟩ := s2.2.2.2.2.2.2.2 hj1 hj2
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, r3.toReg, hc2, hn2⟩


theorem buildRefTree3_sound {M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch mBlk : ℕ}
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hdMax_lt : dMaxBatch < 9409)
    (hwb_lt : winBase < 2 ^ 22) (hwinLen : 3 * mBlk < 2 ^ 19) (hM_wb : M0v ≤ winBase)
    (hjMin : jMin = winBase + 7) (hjMax : jMax + 1 ≤ winBase + 3 * mBlk) (hjLt : jMin < jMax)
    (unit : ℕ × ℕ) (hu : Covers M0v 1 unit) (seed : ℕ → ℕ × ℕ)
    (edgesWin dLogList : List ℕ)
    (hedLen : jMax + 2 - (winBase + 6) ≤ edgesWin.length)
    (hedGet : ∀ i < jMax + 2 - (winBase + 6), edgesWin.getD i 0 = fastEdge unit seed (winBase + 6 + i))
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d) :
    ∀ fuel m0 cnt es dCur dLogs rCur,
      cnt ≤ 2 ^ fuel →
      m0 + cnt ≤ mBlk →
      (winBase + 3 * m0 ≤ jMax + 1 → es = edgesWin.drop (3 * m0 - 7)) →
      dLogs = dLogList.drop (dCur + 1) →
      rCur.Inv c420FphiB (bLog - M0v) →
      Reg.Correct M0v W dCur rCur.toReg →
      dCur ≤ dMaxBatch →
      (buildRefTree3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) fuel m0 cnt es dCur dLogs rCur).ok = true →
      ∃ loFn0 loFn1 loFn2 hiFn0 hiFn1 hiFn2 : ℕ → ℕ,
        let st := buildRefTree3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) fuel m0 cnt es dCur dLogs rCur
        (∀ m < cnt, loFn0 m < 2 ^ 74 ∧ loFn1 m < 2 ^ 74 ∧ loFn2 m < 2 ^ 74 ∧
                     hiFn0 m < 2 ^ 74 ∧ hiFn1 m < 2 ^ 74 ∧ hiFn2 m < 2 ^ 74) ∧
        st.lo0 = word (2 ^ 81) cnt loFn0 ∧ st.lo1 = word (2 ^ 81) cnt loFn1 ∧ st.lo2 = word (2 ^ 81) cnt loFn2 ∧
        st.hi0 = word (2 ^ 81) cnt hiFn0 ∧ st.hi1 = word (2 ^ 81) cnt hiFn1 ∧ st.hi2 = word (2 ^ 81) cnt hiFn2 ∧
        (winBase + 3 * (m0 + cnt) ≤ jMax + 1 → st.es = edgesWin.drop (3 * (m0 + cnt) - 7)) ∧
        st.dLogs = dLogList.drop (st.dCur + 1) ∧
        st.rCur.Inv c420FphiB (bLog - M0v) ∧
        Reg.Correct M0v W st.dCur st.rCur.toReg ∧
        st.dCur ≤ dMaxBatch ∧
        (∀ m < cnt, ∀ d < 3, jMin ≤ winBase + (3 * (m0 + m) + d) → winBase + (3 * (m0 + m) + d) ≤ jMax →
          let u := 3 * (m0 + m) + d
          let j := winBase + u
          let xPrev := fastEdge unit seed (j - 1)
          let x := fastEdge unit seed j
          let xNext := fastEdge unit seed (j + 1)
          let lv := if d = 0 then loFn0 m else if d = 1 then loFn1 m else loFn2 m
          let hv := if d = 0 then hiFn0 m else if d = 1 then hiFn1 m else hiFn2 m
          let biasLo := B_ref + B_winLo winBase u
          let biasHi := B_ref + B_winHi winBase u
          100000 ≤ x ∧ x ≤ 1200000000000 ∧ 100000 ≤ xNext ∧ xPrev ≤ x ∧ x ≤ xNext ∧
          lv < 2 ^ 72 ∧ hv < 2 ^ 72 ∧
          (j = jMin → x ≤ 10000000000) ∧
          (j = jMax → hiBound ≤ x) ∧
          ∃ rNode : Reg, Reg.Correct M0v W (x / B0) rNode ∧
            nodeCheckR M0v B0 bLog wd D q resv xPrev x xNext j rNode
              ((lv : ℤ) - biasLo + bias).toNat ((hv : ℤ) - biasHi + bias).toNat = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m0 cnt es dCur dLogs rCur hpow hmc hes hdl hinv hcor hcur hok
    unfold buildRefTree3 at hok ⊢
    by_cases h0 : cnt = 0
    · subst h0
      simp only [Nat.beq_refl, ↓reduceIte] at ⊢
      refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun m hm => by omega, by simp [word], by simp [word], by simp [word], by simp [word], by simp [word], by simp [word],
        fun h => by simpa using hes h, hdl, hinv, hcor, hcur, fun m hm => by omega⟩
    · have h1 : cnt = 1 := by simp at hpow; omega
      subst h1
      have hbf : Nat.beq 1 0 = false := by decide
      rw [hbf] at hok ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hs := leafTriple3_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hdMax_lt hwb_lt hwinLen hM_wb hjMin hjMax hjLt
        unit hu seed edgesWin dLogList hedLen hedGet hdLen hdGet m0 (by omega) es dCur dLogs rCur hes hdl hinv hcor hcur hok
      set st := leafTriple3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) m0 es dCur dLogs rCur
      refine ⟨fun _ => st.lo0, fun _ => st.lo1, fun _ => st.lo2, fun _ => st.hi0, fun _ => st.hi1, fun _ => st.hi2,
        fun m hm => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩,
        by simp [word], by simp [word], by simp [word], by simp [word], by simp [word], by simp [word],
        fun h => hs.2.2.2.2.2.2.1 (by omega), hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.2.2.1, fun m hm d hd hj1 hj2 => ?_⟩
      have hm0' : m = 0 := by omega
      subst hm0'; simpa using hs.2.2.2.2.2.2.2.2.2.2.2 d hd hj1 hj2
  | succ fuel ih =>
    intro m0 cnt es dCur dLogs rCur hpow hmc hes hdl hinv hcor hcur hok
    unfold buildRefTree3 at hok ⊢
    by_cases hle1 : cnt ≤ 1
    · have hble : Nat.ble cnt 1 = true := Nat.ble_eq.mpr hle1
      rw [hble] at hok ⊢
      simp only [↓reduceIte] at hok ⊢
      by_cases h0 : cnt = 0
      · subst h0
        simp only [Nat.beq_refl, ↓reduceIte] at ⊢
        refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
          fun m hm => by omega, by simp [word], by simp [word], by simp [word], by simp [word], by simp [word], by simp [word],
          fun h => by simpa using hes h, hdl, hinv, hcor, hcur, fun m hm => by omega⟩
      · have h1 : cnt = 1 := by omega
        subst h1
        have hbf : Nat.beq 1 0 = false := by decide
        rw [hbf] at hok ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hs := leafTriple3_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hdMax_lt hwb_lt hwinLen hM_wb hjMin hjMax hjLt
          unit hu seed edgesWin dLogList hedLen hedGet hdLen hdGet m0 (by omega) es dCur dLogs rCur hes hdl hinv hcor hcur hok
        set st := leafTriple3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) m0 es dCur dLogs rCur
        refine ⟨fun _ => st.lo0, fun _ => st.lo1, fun _ => st.lo2, fun _ => st.hi0, fun _ => st.hi1, fun _ => st.hi2,
          fun m hm => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩,
          by simp [word], by simp [word], by simp [word], by simp [word], by simp [word], by simp [word],
          fun h => hs.2.2.2.2.2.2.1 (by omega), hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
          hs.2.2.2.2.2.2.2.2.2.2.1, fun m hm d hd hj1 hj2 => ?_⟩
        have hm0' : m = 0 := by omega
        subst hm0'; simpa using hs.2.2.2.2.2.2.2.2.2.2.2 d hd hj1 hj2
    · have hble : Nat.ble cnt 1 = false := by rw [Bool.eq_false_iff]; intro h; exact hle1 (Nat.ble_eq.mp h)
      rw [hble] at hok ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      set nL := Nat.div cnt 2
      set nR := Nat.sub cnt nL
      have hnL_eq : nL = cnt / 2 := rfl
      have hnR_eq : nR = cnt - nL := rfl
      have hcnt_ge2 : 2 ≤ cnt := by omega
      have hnL_pos : 0 < nL := by rw [hnL_eq]; omega
      have hnR_pos : 0 < nR := by rw [hnR_eq, hnL_eq]; omega
      have hnLR : nL + nR = cnt := by omega
      have hnL_pow : nL ≤ 2 ^ fuel := by rw [Nat.pow_succ'] at hpow; omega
      have hnR_pow : nR ≤ 2 ^ fuel := by rw [Nat.pow_succ'] at hpow; omega
      rcases hstL : buildRefTree3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) fuel m0 nL es dCur dLogs rCur with
        ⟨okL, loL0_v, loL1_v, loL2_v, hiL0_v, hiL1_v, hiL2_v, esL_v, dL_v, dlL_v, rL_v⟩
      simp only [hstL] at hok ⊢
      have hLok_b : okL = true := by cases okL <;> simp at hok ⊢
      subst hLok_b
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨lL0, lL1, lL2, hL0, hL1, hL2, hbL, hwL0, hwL1, hwL2, hwhL0, hwhL1, hwhL2, hesL, hdlL, hinvL, hcorL, hcurL, hnodesL⟩ :=
        ih m0 nL es dCur dLogs rCur hnL_pow (by omega) hes hdl hinv hcor hcur (by rw [hstL])
      simp only [hstL] at hwL0 hwL1 hwL2 hwhL0 hwhL1 hwhL2 hesL hdlL hinvL hcorL hcurL hnodesL
      have hadd_m0 : Nat.add m0 nL = m0 + nL := rfl
      simp only [hadd_m0] at hok ⊢
      rcases hstR : buildRefTree3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) fuel (m0 + nL) nR esL_v dL_v dlL_v rL_v with
        ⟨okR, loR0_v, loR1_v, loR2_v, hiR0_v, hiR1_v, hiR2_v, esR_v, dR_v, dlR_v, rR_v⟩
      simp only [hstR] at hok ⊢
      have hRok_b : okR = true := by cases okR <;> simp at hok ⊢
      subst hRok_b
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨lR0, lR1, lR2, hR0, hR1, hR2, hbR, hwR0, hwR1, hwR2, hwhR0, hwhR1, hwhR2, hesR, hdlR, hinvR, hcorR, hcurR, hnodesR⟩ :=
        ih (m0 + nL) nR esL_v dL_v dlL_v rL_v hnR_pow (by omega) hesL hdlL hinvL hcorL hcurL (by rw [hstR])
      simp only [hstR] at hwR0 hwR1 hwR2 hwhR0 hwhR1 hwhR2 hesR hdlR hinvR hcorR hcurR hnodesR
      simp only [forceN_eq]
      let fnMerge (fL fR : ℕ → ℕ) : ℕ → ℕ := fun m => if m < nL then fL m else fR (m - nL)
      have hmerge_w (sL sR : ℕ) (fL fR : ℕ → ℕ) (hL : sL = word (2 ^ 81) nL fL) (hR : sR = word (2 ^ 81) nR fR) :
          Nat.add sL (Nat.shiftLeft sR (Nat.mul 81 nL)) = word (2 ^ 81) cnt (fnMerge fL fR) := by
        change sL + (sR <<< (81 * nL)) = _
        have hcn : cnt = nL + nR := by dsimp [nR, nL]; omega
        rw [hcn, ← word_merge_81 nL nR (fnMerge fL fR), hL, hR]
        congr 1
        · apply word_congr; intro m hm; dsimp [fnMerge]; rw [ite_eq_left hm]
        · refine congrArg (fun x => x <<< (81 * nL)) ?_
          apply word_congr; intro m _; dsimp [fnMerge]
          rw [ite_eq_right (by omega), show nL + m - nL = m by omega]
      refine ⟨fnMerge lL0 lR0, fnMerge lL1 lR1, fnMerge lL2 lR2,
        fnMerge hL0 hR0, fnMerge hL1 hR1, fnMerge hL2 hR2,
        fun m hm => ?_, hmerge_w _ _ _ _ hwL0 hwR0, hmerge_w _ _ _ _ hwL1 hwR1, hmerge_w _ _ _ _ hwL2 hwR2,
        hmerge_w _ _ _ _ hwhL0 hwhR0, hmerge_w _ _ _ _ hwhL1 hwhR1, hmerge_w _ _ _ _ hwhL2 hwhR2,
        fun h => by have h1 := hesR (by omega); rw [show m0 + cnt = m0 + nL + nR by omega]; exact h1,
        hdlR, hinvR, hcorR, hcurR, fun m hm d hd hj1 hj2 => ?_⟩
      · dsimp [fnMerge]
        by_cases hmL : m < nL
        · simp only [hmL, ↓reduceIte]; exact hbL m hmL
        · simp only [hmL, ↓reduceIte]; exact hbR (m - nL) (by omega)
      · dsimp [fnMerge]
        by_cases hmL : m < nL
        · simp only [hmL, ↓reduceIte]; exact hnodesL m hmL d hd hj1 hj2
        · simp only [hmL, ↓reduceIte]
          have hidx : m0 + nL + (m - nL) = m0 + m := by omega
          have hr := hnodesR (m - nL) (by omega) d hd (by simpa [hidx] using hj1) (by simpa [hidx] using hj2)
          simpa [hidx] using hr


-- ============================================================
-- 5. Strided Stage 3A: Sparse Ref Tree with Exact Step Bounds
-- ============================================================

def nodeCheckRStride (S M B bLog wd D q resv xPrev x xNext j : ℕ) (r : Reg) (refLo refHi : ℕ) : Bool :=
  let cb := centerBox M B bLog wd q x j r
  let d := den M wd
  let sLo : ℤ := (refLo : ℤ) - bias
  let sHi : ℤ := (refHi : ℤ) - bias
  let lhsLo : ℤ := (840 * ((j : ℤ) + S + 1) * q.totient) *
    (sLo * F * wd + cb.lo - 420 * F * wd * (r.c * D * (j + 1)))
  let rhsLo : ℤ := (d : ℤ) *
    (840 * ((j : ℤ) + S + 1) * (((xNext : ℤ) - x) + (resv : ℤ) * q.totient) - q.totient * M * x)
  let lhsHi : ℤ := (840 * ((j : ℤ) + 1) * q.totient) *
    (sHi * F * wd + cb.hi + 420 * F * wd * ((r.c * D + 11) * (j + 1)))
  let rhsHi : ℤ := (d : ℤ) *
    (q.totient * M * xPrev - 840 * ((j : ℤ) + 1) * (((x : ℤ) - xPrev) + (resv : ℤ) * q.totient))
  decide (rhsLo ≤ lhsLo ∧ lhsHi ≤ rhsHi)


theorem nodeCheckRStride_sound {S M W B bLog wd D q resv a xPrev x xNext j refLo refHi : ℕ}
    (hM : 0 < M) (hB : 0 < B) (hW : wheel ∣ W) (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (hw1 : 1 < W) (hwd : 0 < wd) (hq : 0 < q) (hdiv : q ∣ W ^ 6)
    (ha : a < q) (hc : a.Coprime q) (hx3 : 3 ≤ x)
    (ht : x < (B + 1) * (B + 1)) (hx37 : x < 37 ^ 8) (hpow : x ^ 2 ≤ B ^ 3)
    {E E₀ : ℝ} (hden : ErrorBound q W ((phiWheel : ℝ) / wd) E)
    (ep : AtEndpoint q W ((phiWheel : ℝ) / wd) B E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    {r : Reg} (hr : Reg.Correct M W (x / B) r)
    (hj : Contains ⟨j, (j : ℤ) + 1⟩ ((M : ℝ) * Real.log x))
    (hb : Contains ⟨bLog, (bLog : ℤ) + 1⟩ ((M : ℝ) * Real.log B))
    (hshortLo : (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) ≤
      ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n)
    (hshortHi : (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n) ≤
      (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M))
    (hok : nodeCheckRStride S M B bLog wd D q resv xPrev x xNext j r refLo refHi = true) :
    let ψ := ∑ n ∈ (range (x + 1)).filter (fun n : ℕ => n % q = a % q), ArithmeticFunction.vonMangoldt n;
    -((M : ℝ) * x / (840 * ((j : ℝ) + S + 1))) + (resv : ℝ) ≤ (ψ - x / q.totient) - ((xNext : ℝ) - x) / q.totient ∧
    (ψ - x / q.totient) + ((x : ℝ) - xPrev) / q.totient + (resv : ℝ) ≤ (M : ℝ) * xPrev / (840 * (j + 1)) := by
  intro ψ
  have hx1 : 1 ≤ x := by omega
  obtain ⟨hmLo, hmHi⟩ := full_mass_bounds_of_coprime W B q a x hW hWeq hc hB hx1 ht hx37
  have hlong := long_bound hw1 hq hdiv ha hc hden hB ep hE he hD hx1 hpow (x := x)
  conv at hlong => rhs; rw [show Long.divs W B x = divsN W (x / B) from rfl, ← hr.1]
  have hlog_ub : Real.log x ≤ ((j : ℝ) + 1) / M := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    exact (le_div_iff₀ hM0).mpr (by rw [mul_comm]; exact_mod_cast hj.2)
  have hcenter := centerBox_sound hM hB hwd hq hx3 hr hj hb
  have hlong_abs := abs_le.mp hlong
  have hshort_eq : mass W B q a x =
      (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short W B n) +
      (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), (long W B n : ℝ)) := by
    unfold mass; rw [Finset.sum_add_distrib]
  have hD0 : 0 ≤ (D : ℝ) := by
    have : 0 ≤ 4 * E + 3 * E₀ := by linarith
    linarith
  have hrc0 : 0 ≤ (r.c : ℝ) := Nat.cast_nonneg _
  have herrL : (r.c : ℝ) * D * Real.log x ≤ (r.c : ℝ) * D * (((j : ℝ) + 1) / M) :=
    mul_le_mul_of_nonneg_left hlog_ub (mul_nonneg hrc0 hD0)
  have herrL11 : ((r.c : ℝ) * D + 11) * Real.log x ≤ ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) :=
    mul_le_mul_of_nonneg_left hlog_ub (by linarith [mul_nonneg hrc0 hD0])
  have hden_pos : (0 : ℝ) < den M wd := by unfold den F; positivity
  have hF_pos : (0 : ℝ) < F := by unfold F; norm_num
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hwd_pos : (0 : ℝ) < wd := by exact_mod_cast hwd
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hden_eq : (den M wd : ℝ) = 420 * (M : ℝ) * (F : ℝ) * (wd : ℝ) := by
    unfold den; push_cast; ring
  have hψ_lo : ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
      420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd ≤ ψ - x / q.totient := by
    have h1 : (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).lo / den M wd - (r.c : ℝ) * D * (((j : ℝ) + 1) / M) ≤
        mass W B q a x - x / q.totient := by
      have hcv : centerVal W B wd q x =
          ((phiWheel : ℝ) / wd) * (∑ d ∈ Long.divs W B x, (ArithmeticFunction.moebius d : ℝ) * Long.mainTerm B x d) -
            (x : ℝ) / q.totient := rfl
      have hcb_lo : (centerBox M B bLog wd q x j r).lo / (den M wd : ℝ) ≤ centerVal W B wd q x :=
        (div_le_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hcenter.1)
      linarith [hshort_eq, hlong_abs.1, herrL, hcb_lo, hcv]
    have h2 : (((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
        420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd) =
        (((refLo : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).lo / den M wd - (r.c : ℝ) * D * (((j : ℝ) + 1) / M) := by
      rw [hden_eq]; field_simp [hM_pos.ne', hF_pos.ne', hwd_pos.ne']
    linarith [hmLo, h1, h2]
  have hψ_hi : ψ - x / q.totient ≤
      ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
        420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd := by
    have h1 : mass W B q a x + 11 * Real.log x - x / q.totient ≤
        (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).hi / den M wd + ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) := by
      have hcv : centerVal W B wd q x =
          ((phiWheel : ℝ) / wd) * (∑ d ∈ Long.divs W B x, (ArithmeticFunction.moebius d : ℝ) * Long.mainTerm B x d) -
            (x : ℝ) / q.totient := rfl
      have hcb_hi : centerVal W B wd q x ≤ (centerBox M B bLog wd q x j r).hi / (den M wd : ℝ) :=
        (le_div_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hcenter.2)
      linarith [hshort_eq, hlong_abs.2, herrL11, hcb_hi, hcv]
    have h2 : (((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
        420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd) =
        (((refHi : ℤ) - bias : ℤ) : ℝ) / (420 * M) +
        (centerBox M B bLog wd q x j r).hi / den M wd + ((r.c : ℝ) * D + 11) * (((j : ℝ) + 1) / M) := by
      rw [hden_eq]; field_simp [hM_pos.ne', hF_pos.ne', hwd_pos.ne']
    linarith [hmHi, h1, h2]
  unfold nodeCheckRStride at hok
  simp only [decide_eq_true_eq] at hok
  obtain ⟨hokLo, hokHi⟩ := hok
  have hokLo_r : (den M wd : ℝ) * (840 * ((j : ℝ) + S + 1) * (((xNext : ℝ) - x) + (resv : ℝ) * q.totient) - q.totient * M * x) ≤
      (840 * ((j : ℝ) + S + 1) * q.totient) *
        ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
          420 * (F : ℝ) * wd * (r.c * D * (j + 1))) := by
    exact_mod_cast hokLo
  have hokHi_r : (840 * ((j : ℝ) + 1) * q.totient) *
        ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
          420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) ≤
      (den M wd : ℝ) * (q.totient * M * xPrev - 840 * ((j : ℝ) + 1) * (((x : ℝ) - xPrev) + (resv : ℝ) * q.totient)) := by
    exact_mod_cast hokHi
  constructor
  · have hm : 0 < 840 * ((j : ℝ) + S + 1) * q.totient * den M wd := by positivity
    have hd' : -((M : ℝ) * x / (840 * ((j : ℝ) + S + 1))) + (resv : ℝ) + ((xNext : ℝ) - x) / q.totient ≤
        ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
          420 * (F : ℝ) * wd * (r.c * D * (j + 1))) / den M wd := by
      rw [← sub_nonneg]
      have hnum : 0 ≤ (840 * ((j : ℝ) + S + 1) * q.totient) *
          ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
            420 * (F : ℝ) * wd * (r.c * D * (j + 1))) -
          (den M wd : ℝ) * (840 * ((j : ℝ) + S + 1) * (((xNext : ℝ) - x) + (resv : ℝ) * q.totient) - q.totient * M * x) := by linarith
      have hdiv_nn : 0 ≤ ((840 * ((j : ℝ) + S + 1) * q.totient) *
          ((((refLo : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).lo -
            420 * (F : ℝ) * wd * (r.c * D * (j + 1))) -
          (den M wd : ℝ) * (840 * ((j : ℝ) + S + 1) * (((xNext : ℝ) - x) + (resv : ℝ) * q.totient) - q.totient * M * x)) /
          (840 * ((j : ℝ) + S + 1) * q.totient * den M wd) := div_nonneg hnum hm.le
      convert hdiv_nn using 1
      field_simp [hden_pos.ne', hphi_pos.ne', show (j : ℝ) + (S : ℝ) + 1 ≠ 0 by positivity]; ring
    linarith
  · have hm : 0 < 840 * ((j : ℝ) + 1) * q.totient * den M wd := by positivity
    have hd' : ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
          420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) / den M wd ≤
        (M : ℝ) * xPrev / (840 * (j + 1)) - ((x : ℝ) - xPrev) / q.totient - (resv : ℝ) := by
      rw [← sub_nonneg]
      have hnum : 0 ≤ (den M wd : ℝ) * (q.totient * M * xPrev - 840 * ((j : ℝ) + 1) * (((x : ℝ) - xPrev) + (resv : ℝ) * q.totient)) -
          (840 * ((j : ℝ) + 1) * q.totient) *
            ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
              420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1))) := by linarith
      have hdiv_nn : 0 ≤ ((den M wd : ℝ) * (q.totient * M * xPrev - 840 * ((j : ℝ) + 1) * (((x : ℝ) - xPrev) + (resv : ℝ) * q.totient)) -
          (840 * ((j : ℝ) + 1) * q.totient) *
            ((((refHi : ℤ) - bias : ℤ) : ℝ) * F * wd + (centerBox M B bLog wd q x j r).hi +
              420 * (F : ℝ) * wd * ((r.c * D + 11) * (j + 1)))) /
          (840 * ((j : ℝ) + 1) * q.totient * den M wd) := div_nonneg hnum hm.le
      convert hdiv_nn using 1
      field_simp [hden_pos.ne', hphi_pos.ne', show (j : ℝ) + 1 ≠ 0 by positivity]; ring
    linarith


def leafRefHoistStride (S M0v D phiQ dDen fWd c420phi resv : ℕ)
    (xPrev x xNext j : ℕ)
    (rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi : ℕ) :
    Bool × ℕ × ℕ :=
  let jM_lo := Nat.sub j M0v
  let jM_hi := Nat.add jM_lo 1
  let c1 := Nat.mul c420phi x
  let pLo := Nat.mul c1 (Nat.mul invLo jM_lo)
  let pHi := Nat.mul c1 (Nat.mul invHi jM_hi)
  let dx := Nat.mul dDen x
  let t4NegLo := Nat.div (Nat.sub (Nat.add dx phiQ) 1) phiQ
  let t4NegHi := Nat.div dx phiQ
  let cbLoPos := Nat.add pLo t23PosLo
  let cbLoNeg := Nat.add t23NegLo t4NegLo
  let cbHiPos := Nat.add pHi t23PosHi
  let cbHiNeg := Nat.add t23NegHi t4NegHi
  let jS1 := Nat.add (Nat.add j S) 1
  let aLo := Nat.mul (Nat.mul 840 jS1) phiQ
  let bLo := Nat.mul aLo fWd
  let errLo := Nat.mul (Nat.mul 420 fWd) (Nat.mul (Nat.mul rc D) (Nat.add j 1))
  let numLoPos := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul 840 jS1) (Nat.add (Nat.sub xNext x) (Nat.mul resv phiQ))))
    (Nat.add (Nat.mul aLo (Nat.add cbLoNeg errLo)) (Nat.add (Nat.mul bLo biasLo) (Nat.sub bLo 1)))
  let numLoNeg := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul phiQ M0v) x)) (Nat.mul aLo cbLoPos)
  let rLo := Nat.div (Nat.sub numLoPos numLoNeg) bLo
  let aHi := Nat.mul (Nat.mul 840 (Nat.add j 1)) phiQ
  let bHi := Nat.mul aHi fWd
  let errHi := Nat.mul (Nat.mul 420 fWd) (Nat.mul (Nat.add (Nat.mul rc D) 11) (Nat.add j 1))
  let numHiPos := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul phiQ M0v) xPrev))
    (Nat.add (Nat.mul bHi biasHi) (Nat.mul aHi cbHiNeg))
  let numHiNeg := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul 840 (Nat.add j 1)) (Nat.add (Nat.sub x xPrev) (Nat.mul resv phiQ))))
    (Nat.mul aHi (Nat.add cbHiPos errHi))
  let okHi := Nat.ble numHiNeg numHiPos
  let rHi := Nat.div (Nat.sub numHiPos numHiNeg) bHi
  (okHi, rLo, rHi)


theorem leafRefHoistStride_sound {S M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB resv : ℕ}
    (hM : 0 < M0v) (hwd : 0 < wd) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (xPrev x xNext j biasLo biasHi : ℕ)
    (hj_ge : M0v ≤ j) (hxp_le : xPrev ≤ x) (hx_le : x ≤ xNext)
    (hbLo : biasLo < bias) (hbHi : biasHi < bias)
    {r : RegNat} (hinv : r.Inv c420FphiB (bLog - M0v)) (hbMLo : M0v ≤ bLog) (hord : r.invLo ≤ r.invHi)
    (hok_sub : (leafRefHoistStride S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi).1 = true) :
    let pr := leafRefHoistStride S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi
    nodeCheckRStride S M0v B0 bLog wd D q resv xPrev x xNext j r.toReg
      ((pr.2.1 : ℤ) - biasLo + bias).toNat ((pr.2.2 : ℤ) - biasHi + bias).toNat = true := by
  dsimp only
  unfold leafRefHoistStride at hok_sub
  dsimp only at hok_sub
  set jM_lo := j - M0v
  set jM_hi := jM_lo + 1
  set pLo := c420phi * x * (r.invLo * jM_lo)
  set pHi := c420phi * x * (r.invHi * jM_hi)
  set t4NegLo := (dDen * x + phiQ - 1) / phiQ
  set t4NegHi := (dDen * x) / phiQ
  set cbLoPos := pLo + r.t23PosLo
  set cbLoNeg := r.t23NegLo + t4NegLo
  set cbHiPos := pHi + r.t23PosHi
  set cbHiNeg := r.t23NegHi + t4NegHi
  set jS1 := j + S + 1
  set aLo := 840 * jS1 * phiQ
  set bLo := aLo * fWd
  set errLo := 420 * fWd * (r.c * D * (j + 1))
  set numLoPos := dDen * (840 * jS1 * (xNext - x + resv * phiQ)) + (aLo * (cbLoNeg + errLo) + (bLo * biasLo + (bLo - 1)))
  set numLoNeg := dDen * (phiQ * M0v * x) + aLo * cbLoPos
  set rLo := (numLoPos - numLoNeg) / bLo
  set aHi := 840 * (j + 1) * phiQ
  set bHi := aHi * fWd
  set errHi := 420 * fWd * ((r.c * D + 11) * (j + 1))
  set numHiPos := dDen * (phiQ * M0v * xPrev) + (bHi * biasHi + aHi * cbHiNeg)
  set numHiNeg := dDen * (840 * (j + 1) * (x - xPrev + resv * phiQ)) + aHi * (cbHiPos + errHi)
  set rHi := (numHiPos - numHiNeg) / bHi
  have hphi_pos : 0 < phiQ := by rw [hphi]; exact Nat.totient_pos.mpr hq
  have hF_pos : 0 < F := by decide
  have hbLo_pos : 0 < bLo := by
    dsimp [bLo, aLo, jS1]; rw [hfWd]; exact mul_pos (mul_pos (by positivity) hphi_pos) (mul_pos hF_pos hwd)
  have hbHi_pos : 0 < bHi := by
    dsimp [bHi, aHi]; rw [hfWd]; exact mul_pos (mul_pos (by positivity) hphi_pos) (mul_pos hF_pos hwd)
  have hcb_bounds :
      let cb := centerBox M0v B0 bLog wd q x j r.toReg
      cb.lo = (cbLoPos : ℤ) - cbLoNeg ∧ cb.hi = (cbHiPos : ℤ) - cbHiNeg := by
    dsimp only
    unfold centerBox
    dsimp only [RegNat.toReg]
    have ht1 : (times (420 * (phiWheel : ℤ) * x)
        (posProd (sub ⟨j, (j : ℤ) + 1⟩ (point M0v)) ⟨r.invLo, r.invHi⟩)) =
        ⟨(pLo : ℤ), (pHi : ℤ)⟩ := by
      have h0c : 0 ≤ (420 * (phiWheel : ℤ) * x) := by positivity
      have hiL : 0 ≤ (r.invLo : ℤ) := Int.natCast_nonneg _
      have hiH : 0 ≤ (r.invHi : ℤ) := Int.natCast_nonneg _
      have hpp : posProd (sub ⟨j, (j : ℤ) + 1⟩ (point M0v)) ⟨r.invLo, r.invHi⟩ =
          ⟨(r.invLo : ℤ) * jM_lo, (r.invHi : ℤ) * jM_hi⟩ := by
        unfold posProd sub Bmor10797aCore.Boxes.add Bmor10797aCore.Boxes.neg Bmor10797aCore.Boxes.point Bmor10797aCore.Boxes.times
        simp only [hiL, hiH, ↓reduceIte]
        congr 1 <;> (simp only [jM_lo, jM_hi, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj_ge]; ring)
      rw [hpp]
      unfold times
      rw [ite_eq_left h0c]
      dsimp [pLo, pHi]
      rw [hc1]
      congr 1 <;> push_cast <;> ring
    have hb_sub : sub ⟨bLog, (bLog : ℤ) + 1⟩ (Bmor10797aCore.Boxes.point M0v) =
        ⟨((bLog - M0v : ℕ) : ℤ), ((bLog - M0v : ℕ) : ℤ) + 1⟩ := by
      unfold sub Bmor10797aCore.Boxes.add Bmor10797aCore.Boxes.neg Bmor10797aCore.Boxes.point
      congr 1 <;> (rw [Nat.cast_sub hbMLo]; ring)
    have ht23 : (Bmor10797aCore.Boxes.add (times (-420 * (F : ℤ) * phiWheel * B0 * r.toReg.m)
          (sub ⟨bLog, (bLog : ℤ) + 1⟩ (point M0v)))
          (times (-420 * (F : ℤ) * phiWheel * B0) ⟨r.toReg.logLo, r.toReg.logHi⟩)) =
        ⟨(r.t23PosLo : ℤ) - r.t23NegLo, (r.t23PosHi : ℤ) - r.t23NegHi⟩ := by
      have hcnz : ¬ 0 ≤ (-420 * (F : ℤ) * phiWheel * B0) := by
        have hpos0 : (0 : ℤ) < 420 * (F : ℤ) * phiWheel * B0 :=
          mul_pos (mul_pos (mul_pos (by decide) (Int.natCast_pos.mpr hF_pos)) (by decide)) (by decide)
        have heq : -420 * (F : ℤ) * phiWheel * B0 = -(420 * (F : ℤ) * phiWheel * B0) := by ring
        rw [heq]; linarith
      rw [hb_sub]
      unfold Bmor10797aCore.Boxes.add times
      rw [ite_eq_right hcnz]
      have hm_eq : -420 * (F : ℤ) * phiWheel * B0 * r.toReg.m = -(c420FphiB : ℤ) * sInt r.mNeg r.mMag := by
        unfold RegNat.toReg; rw [hc2]; push_cast; ring
      have hcf_eq : (-420 * (F : ℤ) * phiWheel * B0) = -(c420FphiB : ℤ) := by
        rw [hc2]; push_cast; ring
      rw [hm_eq, hcf_eq]
      have hc2_pos : 0 < (c420FphiB : ℤ) := Int.natCast_pos.mpr (by
        rw [hc2]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hF_pos) (by decide)) (by decide))
      by_cases hm_neg : sInt r.mNeg r.mMag < 0
      · have hmul_pos : 0 ≤ -(c420FphiB : ℤ) * sInt r.mNeg r.mMag :=
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc2_pos.le) hm_neg.le
        rw [ite_eq_left hmul_pos]
        congr 1 <;> dsimp only [RegNat.toReg]
        · have hi1 := hinv.2.1; rw [ite_eq_left hm_neg] at hi1; linarith
        · have hi2 := hinv.2.2; rw [ite_eq_left hm_neg] at hi2; linarith
      · by_cases hm0 : sInt r.mNeg r.mMag = 0
        · have hmul0 : -(c420FphiB : ℤ) * sInt r.mNeg r.mMag = 0 := by rw [hm0, mul_zero]
          have h0le : 0 ≤ -(c420FphiB : ℤ) * sInt r.mNeg r.mMag := by rw [hmul0]
          rw [ite_eq_left h0le]
          congr 1 <;> dsimp only [RegNat.toReg]
          · have hi1 := hinv.2.1; simp only [hm0, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, sub_zero, zero_sub] at hi1
            rw [hm0, mul_zero, zero_mul, zero_add]; linarith
          · have hi2 := hinv.2.2; simp only [hm0, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, sub_zero, zero_sub] at hi2
            rw [hm0, mul_zero, zero_mul, zero_add]; linarith
        · have hpos : 0 < sInt r.mNeg r.mMag := by omega
          have hmul_neg : ¬ 0 ≤ -(c420FphiB : ℤ) * sInt r.mNeg r.mMag :=
            not_le.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc2_pos) hpos)
          rw [ite_eq_right hmul_neg]
          congr 1 <;> dsimp only [RegNat.toReg]
          · have : ¬ sInt r.mNeg r.mMag < 0 := by omega
            have hi1 := hinv.2.1; rw [ite_eq_right this] at hi1; linarith
          · have : ¬ sInt r.mNeg r.mMag < 0 := by omega
            have hi2 := hinv.2.2; rw [ite_eq_right this] at hi2; linarith
    have ht4 : (Bmor10797aCore.Boxes.reciprocal (-((den M0v wd : ℤ) * x)) q.totient) =
        ⟨-(t4NegLo : ℤ), -(t4NegHi : ℤ)⟩ := by
      have hden_eq : den M0v wd = dDen := by
        rw [hdDen]; unfold den; rfl
      rw [hden_eq, ← hphi]
      unfold Bmor10797aCore.Boxes.reciprocal
      dsimp only [t4NegLo, t4NegHi]
      have hneg_cast : -(((dDen : ℤ) * x)) = -(((dDen * x : ℕ) : ℤ)) := by push_cast; ring
      have hl := int_ediv_neg_nat (dDen * x) phiQ hphi_pos
      have hh : -((-(-(((dDen * x : ℕ) : ℤ)))) / (phiQ : ℤ)) = -(((dDen * x / phiQ : ℕ) : ℤ)) := by
        rw [neg_neg, ← Int.natCast_ediv]
      exact congrArg₂ Box.mk (by rw [hneg_cast, hl]) (by rw [hneg_cast, hh])
    rw [ht1, ht4]
    have h23 := congrArg Box.lo ht23
    have h23h := congrArg Box.hi ht23
    dsimp only [Bmor10797aCore.Boxes.add, RegNat.toReg] at h23 h23h ⊢
    constructor
    · dsimp only [cbLoPos, cbLoNeg]
      rw [Nat.cast_add, Nat.cast_add, show ∀ a b c d : ℤ, a + b + (c + -d) = a + (b + c) - d from fun _ _ _ _ => by ring, h23]
      ring
    · dsimp only [cbHiPos, cbHiNeg]
      rw [Nat.cast_add, Nat.cast_add, show ∀ a b c d : ℤ, a + b + (c + -d) = a + (b + c) - d from fun _ _ _ _ => by ring, h23h]
      ring
  have hokHi_le : numHiNeg ≤ numHiPos := Nat.ble_eq.mp hok_sub
  have hrLo_le_bias : (0 : ℤ) ≤ (rLo : ℤ) - biasLo + bias := by
    have hbl : (biasLo : ℤ) ≤ bias := Int.ofNat_le.mpr hbLo.le
    linarith [Int.natCast_nonneg rLo]
  have hrHi_le_bias : (0 : ℤ) ≤ (rHi : ℤ) - biasHi + bias := by
    have hbh : (biasHi : ℤ) ≤ bias := Int.ofNat_le.mpr hbHi.le
    linarith [Int.natCast_nonneg rHi]
  have hrefLo_eq : (((((rLo : ℤ) - biasLo + bias).toNat : ℕ) : ℤ) - bias) = (rLo : ℤ) - biasLo := by
    rw [Int.toNat_of_nonneg hrLo_le_bias]; ring
  have hrefHi_eq : (((((rHi : ℤ) - biasHi + bias).toNat : ℕ) : ℤ) - bias) = (rHi : ℤ) - biasHi := by
    rw [Int.toNat_of_nonneg hrHi_le_bias]; ring
  have hpr1 : (leafRefHoistStride S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi).2.1 = rLo := rfl
  have hpr2 : (leafRefHoistStride S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
      r.c r.invLo r.invHi r.t23PosLo r.t23NegLo r.t23PosHi r.t23NegHi biasLo biasHi).2.2 = rHi := rfl
  rw [hpr1, hpr2]
  unfold nodeCheckRStride
  dsimp only
  rw [hcb_bounds.1, hcb_bounds.2, hrefLo_eq, hrefHi_eq, decide_eq_true_eq]
  have hden_eq : (den M0v wd : ℤ) = dDen := by
    rw [hdDen]; unfold den; push_cast; ring
  have hphi_eq : (q.totient : ℤ) = phiQ := by rw [hphi]
  have hrc_eq : (r.toReg.c : ℤ) = r.c := rfl
  rw [hden_eq, hphi_eq, hrc_eq]
  have hxNext_sub : ((xNext : ℤ) - x) = ((xNext - x : ℕ) : ℤ) := (Nat.cast_sub hx_le).symm
  have hxPrev_sub : ((x : ℤ) - xPrev) = ((x - xPrev : ℕ) : ℤ) := (Nat.cast_sub hxp_le).symm
  rw [hxNext_sub, hxPrev_sub]
  have hlo_bound : (numLoPos : ℤ) - numLoNeg ≤ (rLo : ℤ) * bLo + (bLo - 1) := by
    by_cases hle : numLoNeg ≤ numLoPos
    · have hz : ((numLoPos - numLoNeg : ℕ) : ℤ) = (numLoPos : ℤ) - numLoNeg := Nat.cast_sub hle
      have h_z : ((numLoPos - numLoNeg : ℕ) : ℤ) ≤ (((numLoPos - numLoNeg) / bLo : ℕ) : ℤ) * bLo + ((bLo : ℤ) - 1) := by
        have hlt := Nat.lt_div_mul_add hbLo_pos (a := numLoPos - numLoNeg)
        have hnat : numLoPos - numLoNeg ≤ ((numLoPos - numLoNeg) / bLo) * bLo + (bLo - 1) := by omega
        have hz' : ((bLo - 1 : ℕ) : ℤ) = (bLo : ℤ) - 1 := Nat.cast_sub hbLo_pos
        rw [← hz']
        exact_mod_cast hnat
      rw [hz] at h_z; exact h_z
    · have hb1 : 0 ≤ (rLo : ℤ) * bLo + (bLo - 1) := by
        have : (0 : ℤ) ≤ (rLo : ℤ) * bLo := by positivity
        omega
      omega
  have hhi_bound : (rHi : ℤ) * bHi ≤ (numHiPos : ℤ) - numHiNeg := by
    have hnat : rHi * bHi ≤ numHiPos - numHiNeg := Nat.div_mul_le_self _ _
    have hz : ((numHiPos - numHiNeg : ℕ) : ℤ) = (numHiPos : ℤ) - numHiNeg := Nat.cast_sub hokHi_le
    have h_z : ((rHi * bHi : ℕ) : ℤ) ≤ ((numHiPos - numHiNeg : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [hz] at h_z; push_cast at h_z; exact h_z
  have h2_numLoPos : (numLoPos : ℤ) = (dDen : ℤ) * (840 * ((j : ℤ) + S + 1) * (((xNext - x : ℕ) : ℤ) + (resv : ℤ) * phiQ)) +
      (aLo : ℤ) * ((cbLoNeg : ℤ) + errLo) + (bLo : ℤ) * biasLo + ((bLo : ℤ) - 1) := by
    dsimp [numLoPos, jS1]
    rw [Nat.cast_sub (by omega : 1 ≤ bLo)]; push_cast; ring
  have h2_numLoNeg : (numLoNeg : ℤ) = dDen * (phiQ * M0v * x) + aLo * (cbLoPos : ℤ) := by dsimp [numLoNeg]
  have haLo_def : (aLo : ℤ) = 840 * ((j : ℤ) + S + 1) * phiQ := by dsimp [aLo, jS1]
  have hbLo_def : (bLo : ℤ) = (aLo : ℤ) * fWd := by dsimp [bLo]
  have hfWd_def : (fWd : ℤ) = (F : ℤ) * (wd : ℤ) := by rw [hfWd]; push_cast; try ring
  have herrLo_def : (errLo : ℤ) = 420 * (F : ℤ) * (wd : ℤ) * ((r.c : ℤ) * D * ((j : ℤ) + 1)) := by
    dsimp [errLo]; rw [hfWd]; push_cast; ring
  have h2_numHiPos : (numHiPos : ℤ) = dDen * (phiQ * M0v * xPrev) + (bHi : ℤ) * biasHi + aHi * (cbHiNeg : ℤ) := by
    dsimp [numHiPos]; push_cast; ring
  have h2_numHiNeg : (numHiNeg : ℤ) = dDen * (840 * ((j : ℤ) + 1) * (((x - xPrev : ℕ) : ℤ) + (resv : ℤ) * phiQ)) +
      aHi * ((cbHiPos : ℤ) + errHi) := by dsimp [numHiNeg]
  have haHi_def : (aHi : ℤ) = 840 * ((j : ℤ) + 1) * phiQ := by dsimp [aHi]
  have hbHi_def : (bHi : ℤ) = (aHi : ℤ) * fWd := by dsimp [bHi]
  have herrHi_def : (errHi : ℤ) = 420 * (F : ℤ) * (wd : ℤ) * (((r.c : ℤ) * D + 11) * ((j : ℤ) + 1)) := by
    dsimp [errHi]; rw [hfWd]; push_cast; ring
  constructor
  · have hlhs : (840 * ((j : ℤ) + S + 1) * phiQ) * (((rLo : ℤ) - biasLo) * (F : ℤ) * wd +
        ((cbLoPos : ℤ) - cbLoNeg) - 420 * (F : ℤ) * wd * (r.c * D * (j + 1))) =
        (rLo : ℤ) * bLo - (bLo : ℤ) * biasLo + (aLo : ℤ) * cbLoPos - (aLo : ℤ) * ((cbLoNeg : ℤ) + errLo) := by
      rw [← haLo_def, mul_assoc ((rLo : ℤ) - biasLo), ← hfWd_def, hbLo_def, ← herrLo_def]; ring
    have hrhs : (dDen : ℤ) * (840 * ((j : ℤ) + S + 1) * (((xNext - x : ℕ) : ℤ) + (resv : ℤ) * phiQ) - phiQ * M0v * x) =
        (numLoPos : ℤ) - (numLoNeg : ℤ) + (aLo : ℤ) * cbLoPos - (aLo : ℤ) * ((cbLoNeg : ℤ) + errLo) -
        (bLo : ℤ) * biasLo - ((bLo : ℤ) - 1) := by
      rw [h2_numLoPos, h2_numLoNeg]; ring
    rw [hlhs, hrhs]; linarith
  · have hlhs : (840 * ((j : ℤ) + 1) * phiQ) * (((rHi : ℤ) - biasHi) * (F : ℤ) * wd +
        ((cbHiPos : ℤ) - cbHiNeg) + 420 * (F : ℤ) * wd * ((r.c * D + 11) * (j + 1))) =
        (rHi : ℤ) * bHi - (bHi : ℤ) * biasHi + (aHi : ℤ) * ((cbHiPos : ℤ) + errHi) - (aHi : ℤ) * cbHiNeg := by
      rw [← haHi_def, mul_assoc ((rHi : ℤ) - biasHi), ← hfWd_def, hbHi_def, ← herrHi_def]; ring
    have hrhs : (dDen : ℤ) * (phiQ * M0v * xPrev - 840 * ((j : ℤ) + 1) * (((x - xPrev : ℕ) : ℤ) + (resv : ℤ) * phiQ)) =
        (numHiPos : ℤ) - (numHiNeg : ℤ) - (bHi : ℤ) * biasHi + (aHi : ℤ) * ((cbHiPos : ℤ) + errHi) - (aHi : ℤ) * cbHiNeg := by
      rw [h2_numHiPos, h2_numHiNeg]; ring
    rw [hlhs, hrhs]; linarith


def dropN (n : ℕ) (xs : List ℕ) : List ℕ :=
  @Nat.rec (fun _ => List ℕ → List ℕ)
    (fun l => l)
    (fun _ ih l => match l with | [] => [] | _ :: tl => ih tl)
    n xs


theorem dropN_eq (n : ℕ) (xs : List ℕ) : dropN n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => simp [dropN]
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons _ xs => change dropN n xs = _; exact ih xs


def takeStride (S n : ℕ) (xs : List ℕ) : List ℕ :=
  @Nat.rec (fun _ => List ℕ → List ℕ)
    (fun _ => [])
    (fun _ ih l => match l with | [] => [] | x :: tl => x :: ih (dropN (Nat.sub S 1) tl))
    n xs


theorem takeStride_drop_spec (S : ℕ) (hS : 0 < S) (xs : List ℕ) :
    ∀ cnt off, (cnt = 0 ∨ off + (cnt - 1) * S < xs.length) →
      (takeStride S cnt (xs.drop off)).length = cnt ∧
      ∀ t < cnt, (takeStride S cnt (xs.drop off)).getD t 0 = xs.getD (off + t * S) 0 := by
  intro cnt
  induction cnt with
  | zero =>
    intro off _; simp [takeStride]
  | succ cnt ih =>
    intro off hbd
    have hbd' : off + cnt * S < xs.length := by
      rcases hbd with h0 | h1
      · cases h0
      · simpa using h1
    have hdrop_ne : off < xs.length := by nlinarith
    cases hxs : xs.drop off with
    | nil =>
      have : (xs.drop off).length = 0 := by rw [hxs]; rfl
      rw [List.length_drop] at this; omega
    | cons hd tl =>
      have hhd_eq : hd = xs.getD off 0 := by
        have h0 : (xs.drop off).getD 0 0 = hd := by rw [hxs]; rfl
        rw [← h0, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getD_eq_getElem?_getD]
      have htl_drop : dropN (Nat.sub S 1) tl = xs.drop (off + S) := by
        rw [dropN_eq]
        have htl : tl = xs.drop (off + 1) := by
          have := congrArg List.tail hxs
          simpa [List.tail_drop] using this.symm
        rw [htl, List.drop_drop, Nat.add_assoc, show 1 + Nat.sub S 1 = S from by change 1 + (S - 1) = S; omega]
      have hrec := ih (off + S) (if h0 : cnt = 0 then Or.inl h0 else
        Or.inr (by
          have hc : (cnt - 1) + 1 = cnt := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
          rw [show off + S + (cnt - 1) * S = off + ((cnt - 1) + 1) * S by ring, hc]
          exact hbd'))
      have hts : takeStride S (cnt + 1) (hd :: tl) = hd :: takeStride S cnt (dropN (Nat.sub S 1) tl) := rfl
      rw [hts, htl_drop]
      refine ⟨by simp [hrec.1], fun t ht => ?_⟩
      cases t with
      | zero => simpa [List.getD_cons_zero] using hhd_eq
      | succ t' =>
        simp only [List.getD_cons_succ]
        rw [hrec.2 t' (by omega), show off + S + t' * S = off + (t' + 1) * S by ring]


structure RefTreeStateStride where
  ok : Bool
  loW : ℕ
  hiDiffW : ℕ
  es : List ℕ
  dCur : ℕ
  dLogs : List ℕ
  rCur : RegNat


def leafStrideNode (stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73 t : ℕ)
    (esTail : List ℕ) (dCur : ℕ) (dLogsTail : List ℕ) (rCur : RegNat) : RefTreeStateStride :=
  let S := Nat.mul 3 stride3
  let u := Nat.add 8 (Nat.mul t S)
  let j := Nat.add winBase u
  match esTail with
  | xPrev :: x :: xNext :: rest =>
    let dTarget := Nat.div x B0
    if Nat.blt dTarget dCur || Nat.blt dMaxBatch dTarget then
      ⟨false, 0, 0, x :: xNext :: rest, dCur, dLogsTail, rCur⟩
    else
      match advanceRegNat W c420FphiB bMLo (Nat.sub dTarget dCur) dCur dLogsTail rCur with
      | none => ⟨false, 0, 0, x :: xNext :: rest, dCur, dLogsTail, rCur⟩
      | some (d', dLogs', r') =>
        match leafRefHoistStride S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
          r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
          (Nat.add B_ref (B_winLo winBase u)) (Nat.add B_ref (B_winHi winBase u)) with
        | (okLeaf, rLo, rHi) =>
          forceN rLo fun rLoF =>
          forceN rHi fun rHiF =>
          if okLeaf && leafOkFlag jMin jMax hiBound xPrev x xNext j rLoF rHiF pow72 then
            ⟨true, rLoF, Nat.sub pow73 rHiF, x :: xNext :: rest, d', dLogs', r'⟩
          else ⟨false, 0, 0, x :: xNext :: rest, d', dLogs', r'⟩
  | _ => ⟨false, 0, 0, esTail, dCur, dLogsTail, rCur⟩


theorem beq_merge_add_3a (lo hi sh : ℕ) :
    (if Nat.beq hi 0 then lo else Nat.add lo (Nat.shiftLeft hi sh)) =
    Nat.add lo (Nat.shiftLeft hi sh) := by
  by_cases h : Nat.beq hi 0 = true
  · have hh := Nat.beq_eq.mp h; subst hh; simp
  · simp [h]


def buildRefTreeStride (stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73 : ℕ)
    (fuel t0 cnt : ℕ) (es : List ℕ) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat) : RefTreeStateStride :=
  @Nat.rec (fun _ => ℕ → ℕ → List ℕ → ℕ → List ℕ → RegNat → RefTreeStateStride)
    (fun t0 cnt es dCur dLogs rCur =>
      if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
      else leafStrideNode stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73
        t0 es dCur dLogs rCur)
    (fun _ ih t0 cnt es dCur dLogs rCur =>
      if Nat.ble cnt 1 then
        if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
        else leafStrideNode stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73
          t0 es dCur dLogs rCur
      else
        let nL := Nat.div cnt 2
        let nR := Nat.sub cnt nL
        match ih t0 nL es dCur dLogs rCur with
        | ⟨okL, loL, hiL, esL, dL, dlL, rL⟩ =>
          if !okL then ⟨false, loL, hiL, esL, dL, dlL, rL⟩
          else
            match ih (Nat.add t0 nL) nR esL dL dlL rL with
            | ⟨okR, loR, hiR, esR, dR, dlR, rR⟩ =>
              if !okR then ⟨false, loR, hiR, esR, dR, dlR, rR⟩
              else
                let sh := Nat.mul (Nat.mul 81 stride3) nL
                let loM := if Nat.beq loR 0 then loL else Nat.add loL (Nat.shiftLeft loR sh)
                let hiM := if Nat.beq hiR 0 then hiL else Nat.add hiL (Nat.shiftLeft hiR sh)
                fBeq loM fun loM' =>
                fBeq hiM fun hiM' =>
                ⟨true, loM', hiM', esR, dR, dlR, rR⟩)
    fuel t0 cnt es dCur dLogs rCur


theorem leafStrideNode_sound {stride3 M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch nSteps : ℕ}
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hdMax_lt : dMaxBatch < 9409)
    (hwb_lt : winBase < 2 ^ 22) (hwinLen_ub : 8 + nSteps * (3 * stride3) < 2 ^ 19) (hM_wb : M0v ≤ winBase)
    (hS : 0 < stride3) (hS_le : 3 * stride3 ≤ jMin) (hjMin : jMin = winBase + 8) (hjMax : jMax = jMin + nSteps * (3 * stride3))
    (hjLt : jMin < jMax)
    (unit : ℕ × ℕ) (hu : Covers M0v 1 unit) (seed : ℕ → ℕ × ℕ)
    (esMod dLogList : List ℕ)
    (hesLen : esMod.length = nSteps + 3)
    (hesGet : ∀ i < nSteps + 3, esMod.getD i 0 = fastEdge unit seed (jMin - 3 * stride3 + i * (3 * stride3)))
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d)
    (t : ℕ) (ht_le : t ≤ nSteps)
    (esTail : List ℕ) (dCur : ℕ) (dLogsTail : List ℕ) (rCur : RegNat)
    (hes : esTail = esMod.drop t)
    (hdl : dLogsTail = dLogList.drop (dCur + 1))
    (hinv : rCur.Inv c420FphiB (bLog - M0v))
    (hcor : Reg.Correct M0v W dCur rCur.toReg)
    (hcur_le : dCur ≤ dMaxBatch)
    (hok : (leafStrideNode stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t esTail dCur dLogsTail rCur).ok = true) :
    let st := leafStrideNode stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t esTail dCur dLogsTail rCur
    let S := 3 * stride3
    let j := jMin + t * S
    let xPrev := fastEdge unit seed (j - S)
    let x := fastEdge unit seed j
    let xNext := fastEdge unit seed (j + S)
    let u := 8 + t * S
    let biasLo := B_ref + B_winLo winBase u
    let biasHi := B_ref + B_winHi winBase u
    let rHi := 2 ^ 73 - st.hiDiffW
    st.loW < 2 ^ 72 ∧ rHi < 2 ^ 72 ∧ st.hiDiffW + rHi = 2 ^ 73 ∧ st.loW < 2 ^ 81 ∧ st.hiDiffW < 2 ^ 81 ∧
    st.es = esMod.drop (t + 1) ∧
    st.dLogs = dLogList.drop (st.dCur + 1) ∧
    st.rCur.Inv c420FphiB (bLog - M0v) ∧
    Reg.Correct M0v W st.dCur st.rCur.toReg ∧
    st.dCur ≤ dMaxBatch ∧
    100000 ≤ x ∧ x ≤ 1200000000000 ∧ 100000 ≤ xNext ∧ xPrev ≤ x ∧ x ≤ xNext ∧
    (j = jMin → x ≤ 10000000000) ∧
    (j = jMax → hiBound ≤ x) ∧
    Reg.Correct M0v W (x / B0) st.rCur.toReg ∧
    nodeCheckRStride S M0v B0 bLog wd D q resv xPrev x xNext j st.rCur.toReg
      ((st.loW : ℤ) - biasLo + bias).toNat ((rHi : ℤ) - biasHi + bias).toNat = true := by
  dsimp only
  unfold leafStrideNode at hok ⊢
  dsimp only at hok ⊢
  have hdrop_len : 3 ≤ esTail.length := by rw [hes, List.length_drop, hesLen]; omega
  rcases hes_split : esTail with _ | ⟨xPrev, _ | ⟨x, _ | ⟨xNext, rest⟩⟩⟩
  · rw [hes_split] at hdrop_len; simp at hdrop_len
  · rw [hes_split] at hdrop_len; simp at hdrop_len
  · rw [hes_split] at hdrop_len; simp at hdrop_len
  · simp only [hes_split] at hok ⊢
    have hxPrev_eq : xPrev = fastEdge unit seed (jMin + t * (3 * stride3) - 3 * stride3) := by
      have h0 : (esMod.drop t).getD 0 0 = xPrev := by rw [← hes, hes_split]; rfl
      have h1 : (esMod.drop t).getD 0 0 = esMod.getD t 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [← h0, h1, hesGet t (by omega)]
      congr 1; omega
    have hx_eq : x = fastEdge unit seed (jMin + t * (3 * stride3)) := by
      have h0 : (esMod.drop t).getD 1 0 = x := by rw [← hes, hes_split]; rfl
      have h1 : (esMod.drop t).getD 1 0 = esMod.getD (t + 1) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [← h0, h1, hesGet (t + 1) (by omega)]
      congr 1
      have hmul : (t + 1) * (3 * stride3) = 3 * stride3 + t * (3 * stride3) := by ring
      rw [hmul]; omega
    have hxNext_eq : xNext = fastEdge unit seed (jMin + t * (3 * stride3) + 3 * stride3) := by
      have h0 : (esMod.drop t).getD 2 0 = xNext := by rw [← hes, hes_split]; rfl
      have h1 : (esMod.drop t).getD 2 0 = esMod.getD (t + 2) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [← h0, h1, hesGet (t + 2) (by omega)]
      congr 1
      have hmul : (t + 2) * (3 * stride3) = 3 * stride3 + 3 * stride3 + t * (3 * stride3) := by ring
      rw [hmul]; omega
    by_cases hbad : (Nat.blt (Nat.div x B0) dCur || Nat.blt dMaxBatch (Nat.div x B0)) = true
    · rw [ite_eq_left hbad] at hok; simp at hok
    · have hbad_f : (Nat.blt (Nat.div x B0) dCur || Nat.blt dMaxBatch (Nat.div x B0)) = false :=
        Bool.eq_false_iff.mpr hbad
      rw [ite_eq_right (by simp [hbad_f])] at hok ⊢
      have hd_rng : dCur ≤ x / B0 ∧ x / B0 ≤ dMaxBatch := by
        have hnot : ¬ (x / B0 < dCur ∨ dMaxBatch < x / B0) := fun h => by
          apply hbad; change (Nat.blt (x / B0) dCur || Nat.blt dMaxBatch (x / B0)) = true
          simpa [Bool.or_eq_true, Nat.blt_eq] using h
        omega
      cases hadv : advanceRegNat W c420FphiB (bLog - M0v) (Nat.sub (Nat.div x B0) dCur) dCur dLogsTail rCur with
      | none => rw [hadv] at hok; simp at hok
      | some resAdv =>
        rcases resAdv with ⟨d', dLogs', r'⟩
        rw [hadv] at hok
        dsimp only at hok ⊢
        set S := Nat.mul 3 stride3
        set u := Nat.add 8 (Nat.mul t S)
        set j := Nat.add winBase u
        have hj_eq : j = jMin + t * (3 * stride3) := by dsimp [j, u, S]; rw [hjMin]; omega
        set rp := leafRefHoistStride S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
          r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
          (Nat.add B_ref (B_winLo winBase u)) (Nat.add B_ref (B_winHi winBase u))
        rcases hrlp : rp with ⟨okLeaf, rLo, rHi⟩
        simp only [hrlp, forceN_eq] at hok ⊢
        have hpair : (okLeaf && leafOkFlag jMin jMax hiBound xPrev x xNext j rLo rHi (Nat.shiftLeft 1 72)) = true := by
          cases hcond : (okLeaf && leafOkFlag jMin jMax hiBound xPrev x xNext j rLo rHi (Nat.shiftLeft 1 72))
          · rw [hcond] at hok; simp at hok
          · rfl
        rw [ite_eq_left hpair]
        dsimp only
        simp only [Bool.and_eq_true] at hpair
        rcases hpair with ⟨hrp1_b, hlok⟩
        have hrp1 : rp.1 = true := by rw [hrlp]; exact hrp1_b
        unfold leafOkFlag at hlok
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hlok
        rcases hlok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx8193, hx12e11⟩, hxn8193⟩, hxp_le⟩, hx_le⟩, hrl0⟩, hrl_pow⟩, hrh0⟩, hrh_pow⟩, hjmin_f⟩, hjmax_f⟩
        have hpow72 : Nat.shiftLeft 1 72 = 2 ^ 72 := by decide
        have hpow73 : Nat.shiftLeft 1 73 = 2 ^ 73 := by decide
        rw [hpow72] at hrl_pow hrh_pow
        rw [hpow73]
        have hrHi_sum : 2 ^ 73 - rHi + rHi = 2 ^ 73 := Nat.sub_add_cancel (hrh_pow.le.trans (by decide))
        have hrHi_eq : 2 ^ 73 - (2 ^ 73 - rHi) = rHi := by omega
        obtain ⟨hd'_eq, hdl'_eq, hinv', hcor'⟩ := advanceRegNat_sound hM hW
          hdMax_lt dLogList hdLen hdGet (x / B0 - dCur) dCur dLogsTail rCur r' d' dLogs'
          (by omega) hdl hinv hcor hadv
        have hd'_val : d' = x / B0 := by omega
        have hcor'' : Reg.Correct M0v W (x / B0) r'.toReg := hd'_val ▸ hcor'
        have hrest_drop : x :: xNext :: rest = esMod.drop (t + 1) := by
          have hd1 : esTail.drop 1 = x :: xNext :: rest := by rw [hes_split]; rfl
          rw [← hd1, hes, List.drop_drop]
        have hu_lt : u < 2 ^ 19 := by
          dsimp [u, S]
          have hmul : t * (3 * stride3) ≤ nSteps * (3 * stride3) := Nat.mul_le_mul_right _ ht_le
          omega
        have hbiasLo_lt : Nat.add B_ref (B_winLo winBase u) < bias := B_winLo_lt_bias hwb_lt hu_lt
        have hbiasHi_lt : Nat.add B_ref (B_winHi winBase u) < bias := B_winHi_lt_bias hwb_lt hu_lt
        have hord' : r'.invLo ≤ r'.invHi := by
          have hct := hcor''.2.2.1
          have hleR : (r'.toReg.invLo : ℝ) ≤ (r'.toReg.invHi : ℝ) := hct.1.trans hct.2
          exact_mod_cast (by simpa [RegNat.toReg] using hleR : (r'.invLo : ℝ) ≤ (r'.invHi : ℝ))
        have hnc := leafRefHoistStride_sound (S := S) (M0v := M0v) (bLog := bLog) (wd := wd) (D := D) (q := q)
          (phiQ := phiQ) (dDen := dDen) (fWd := fWd) (c420phi := c420phi) (c420FphiB := c420FphiB)
          (resv := resv) hM hwd hq hphi hdDen hfWd hc1 hc2
          xPrev x xNext j (Nat.add B_ref (B_winLo winBase u)) (Nat.add B_ref (B_winHi winBase u))
          (by omega) hxp_le hx_le hbiasLo_lt hbiasHi_lt hinv' hbM hord' hrp1
        dsimp only at hnc
        have hrlp' := hrlp
        dsimp only [rp] at hrlp'
        rw [hrlp'] at hnc
        dsimp only at hnc
        have hrHi_sub : Nat.sub (2 ^ 73) rHi = 2 ^ 73 - rHi := rfl
        simp only [hrHi_sub, hrHi_eq]
        refine ⟨hrl_pow, hrh_pow, hrHi_sum, hrl_pow.trans (by decide), by omega, hrest_drop, hdl'_eq,
          hinv', hcor', by omega, ?_⟩
        have hjm : (j = jMin) → x ≤ 10000000000 := fun h => by
          have hbeq : Nat.beq j jMin = true := Nat.beq_eq.mpr h
          rw [hbeq] at hjmin_f; simpa [Nat.ble_eq] using hjmin_f
        have hjM : (j = jMax) → hiBound ≤ x := fun h => by
          have hbeq : Nat.beq j jMax = true := Nat.beq_eq.mpr h
          rw [hbeq] at hjmax_f; simpa [Nat.ble_eq] using hjmax_f
        rw [← hxPrev_eq, ← hx_eq, ← hxNext_eq, ← hj_eq]
        exact ⟨hx8193, hx12e11, hxn8193, hxp_le, hx_le, hjm, hjM, hcor'', hnc⟩


theorem word_merge_stride (stride3 nL nR : ℕ) (f : ℕ → ℕ) :
    word (2 ^ (81 * stride3)) nL f + (word (2 ^ (81 * stride3)) nR (fun t => f (nL + t)) <<< (81 * stride3 * nL)) =
      word (2 ^ (81 * stride3)) (nL + nR) f := by
  rw [Nat.shiftLeft_eq, mul_comm _ (2 ^ (81 * stride3 * nL)), pow_mul 2 (81 * stride3) nL,
    ← word_split (2 ^ (81 * stride3)) nL nR f]


theorem buildRefTreeStride_zero (stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73 : ℕ)
    (t0 cnt : ℕ) (es : List ℕ) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat) :
    buildRefTreeStride stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73
      0 t0 cnt es dCur dLogs rCur =
    (if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
     else leafStrideNode stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73
       t0 es dCur dLogs rCur) := rfl


theorem buildRefTreeStride_succ (stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73 : ℕ)
    (fuel t0 cnt : ℕ) (es : List ℕ) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat) :
    buildRefTreeStride stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73
      (fuel + 1) t0 cnt es dCur dLogs rCur =
    (if Nat.ble cnt 1 then
       if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
       else leafStrideNode stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73
         t0 es dCur dLogs rCur
     else
       let nL := Nat.div cnt 2
       let nR := Nat.sub cnt nL
       match buildRefTreeStride stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73
           fuel t0 nL es dCur dLogs rCur with
       | ⟨okL, loL, hiL, esL, dL, dlL, rL⟩ =>
         if !okL then ⟨false, loL, hiL, esL, dL, dlL, rL⟩
         else
           match buildRefTreeStride stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch pow72 pow73
               fuel (Nat.add t0 nL) nR esL dL dlL rL with
           | ⟨okR, loR, hiR, esR, dR, dlR, rR⟩ =>
             if !okR then ⟨false, loR, hiR, esR, dR, dlR, rR⟩
             else
               let sh := Nat.mul (Nat.mul 81 stride3) nL
               let loM := if Nat.beq loR 0 then loL else Nat.add loL (Nat.shiftLeft loR sh)
               let hiM := if Nat.beq hiR 0 then hiL else Nat.add hiL (Nat.shiftLeft hiR sh)
               fBeq loM fun loM' =>
               fBeq hiM fun hiM' =>
               ⟨true, loM', hiM', esR, dR, dlR, rR⟩) := rfl

end Bmor10797aEngine
end
