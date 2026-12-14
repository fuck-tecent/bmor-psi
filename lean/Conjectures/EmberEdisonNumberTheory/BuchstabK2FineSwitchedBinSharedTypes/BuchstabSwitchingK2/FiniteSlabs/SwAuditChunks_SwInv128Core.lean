import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQuadSieveCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Core (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

def scanExactInv18Word (baseP : Nat) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | n + 1, w, acc =>
    if w == 0 then acc
    else
      let acc' := if (w &&& 1) == 1 then acc + ceilDiv SW18 (baseP : Int) else acc
      scanExactInv18Word (baseP + 2) n (w >>> 1) acc'

def scanExactInv18Words (baseP : Nat) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | n + 1, pm, acc =>
    if pm == 0 then acc
    else
      let w := pm &&& MASK64
      let acc' := if w == 0 then acc else scanExactInv18Word baseP 64 w acc
      scanExactInv18Words (baseP + 128) n (pm >>> 64) acc'

def evalExactInv18Seg (L0 W : Nat) : Int :=
  if W == 0 then 0
  else
    let pm := segPrimeMask L0 W
    let nWords := (W + 63) / 64
    scanExactInv18Words (2 * L0 + 1) nWords pm 0

def chInv128ForBin (k : Nat) : Nat :=
  if k ≤ 1920 then 16
  else if k ≤ 2144 then 64
  else if k ≤ 2320 then 256
  else 512

def segWInv128ForCh (ch : Nat) : Nat :=
  if ch == 16 then 131072 else if ch == 64 then 262144 else 524288

def certInv128FromL (k L0 L1 : Nat) : Int :=
  if L1 ≤ L0 then 0
  else if k ≤ 1536 then
    evalExactInv18Seg L0 (L1 - L0)
  else
    let ch := chInv128ForBin k
    let sw := segWInv128ForCh ch
    ceilDiv (runQuadMassHi28 ch sw ((L1 - L0) / sw + 2) L0 L1 0) SCALE

theorem certInv128FromL_quad_eq {k L0 L1 ch sw fuel : Nat} {m28 res : Int}
    (hk : 1536 < k) (hlt : L0 < L1)
    (hch : chInv128ForBin k = ch) (hsw : segWInv128ForCh ch = sw)
    (hf : (L1 - L0) / sw + 2 = fuel)
    (hrun : runQuadMassHi28 ch sw fuel L0 L1 0 = m28)
    (hres : ceilDiv m28 SCALE = res) :
    certInv128FromL k L0 L1 = res := by
  unfold certInv128FromL
  have h1 : ¬ L1 ≤ L0 := by lia
  have h2 : ¬ k ≤ 1536 := by lia
  simp only [h1, h2, ↓reduceIte, hch, hsw, hf, hrun, hres]

def checkEps128Batch (ks : List (Nat × Nat)) : Bool :=
  ks.all fun (k, e) => expFloorNatLo k 128 == e && expCeilNatHi k 128 == e

theorem checkEps128Batch_sound {ks : List (Nat × Nat)}
    (h : checkEps128Batch ks = true) :
    ∀ p ∈ ks, expFloorNatLo p.1 128 = p.2 ∧ expCeilNatHi p.1 128 = p.2 := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

def checkInv128SmallBatch (items : List (Nat × Nat × Nat × Int)) : Bool :=
  items.all fun (k, L0, L1, v) => certInv128FromL k L0 L1 == v

theorem checkInv128SmallBatch_sound {items : List (Nat × Nat × Nat × Int)}
    (h : checkInv128SmallBatch items = true) :
    ∀ p ∈ items, certInv128FromL p.1 p.2.1 p.2.2.1 = p.2.2.2 := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [beq_iff_eq] at h1
  exact h1

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
