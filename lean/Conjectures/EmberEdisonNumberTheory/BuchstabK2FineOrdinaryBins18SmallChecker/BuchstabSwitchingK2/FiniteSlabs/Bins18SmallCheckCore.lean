import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18SmallCheck.lean
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

def S28Nat : Nat := 10000000000000000000000000000

def SMALL_MASK_W : Nat := 11013

def extractPrimesGo (pm : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, n + 1 =>
    let rest := extractPrimesGo pm (i + 1) n
    if pm.testBit (i - 1) then (2 * i + 1) :: rest else rest

def extractPrimes (pm L0 L1 : Nat) : List Nat :=
  extractPrimesGo pm L0 (L1 - L0)

def checkSciCount18 (c : Nat) (h : SciHi18) : Bool :=
  if bleInt 0 h.mant then
    if bleInt 0 h.exp10 then
      Nat.ble c (h.mant.toNat * (10 ^ h.exp10.toNat))
    else
      Nat.ble (c * (10 ^ (-h.exp10).toNat)) h.mant.toNat
  else false

def restMass28Loop : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => restMass28Loop ps (acc + ceilDivNat S28Nat (p - 1))

def surv28Loop : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => surv28Loop ps ((acc * (p - 2)) / (p - 1))

def checkSmallBin (pm stride j : Nat) (b : PrimeBin18) : Bool :=
  let A := eps16 ((j - 1) * stride)
  let B := eps16 (j * stride)
  let L0 := (A + 1) / 2
  let L1 := (B + 1) / 2
  let ps := extractPrimes pm L0 L1
  let smallP := ps.filter (fun p => Nat.ble p 8191)
  let restP := ps.filter (fun p => Nat.blt 8191 p)
  let okSmall := b.smallPrimes == smallP
  let okCnt := checkSciCount18 restP.length b.restCountHi
  let rm := restMass28Loop restP 0
  let okMassNN := bleInt 0 b.restMassHi
  let okMass := bleInt (rm : Int) b.restMassHi
  let sv := surv28Loop ps S28Nat
  let okSurvPos := bleInt 1 b.survLo18
  let okSurv := bleInt b.survLo18 (sv : Int)
  okSmall && okCnt && okMassNN && okMass && okSurvPos && okSurv

def checkSmallRange (pm si stride : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, j =>
    if checkSmallBin pm stride j (bins18For si j) then
      checkSmallRange pm si stride n (j + 1)
    else false

theorem checkSmallRange_spec (pm si stride : Nat) :
    ∀ (n j0 : Nat), checkSmallRange pm si stride n j0 = true →
      ∀ j, j0 ≤ j → j < j0 + n → checkSmallBin pm stride j (bins18For si j) = true
  | 0, _, _, _, hj1, hj2 => False.elim (Nat.not_lt.mpr hj1 hj2)
  | n + 1, j0, hchk, j, hj1, hj2 => by
    unfold checkSmallRange at hchk
    cases hb : checkSmallBin pm stride j0 (bins18For si j0) with
    | false =>
      rw [hb] at hchk
      cases hchk
    | true =>
      rw [hb] at hchk
      simp only [↓reduceIte] at hchk
      cases Nat.eq_or_lt_of_le hj1 with
      | inl heq =>
        subst heq
        exact hb
      | inr hlt =>
        have hrec := checkSmallRange_spec pm si stride n (j0 + 1) hchk j hlt (by
          rw [Nat.add_right_comm]
          exact hj2)
        exact hrec

theorem eps16_160_eq : eps16 160 = 22026 := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small
