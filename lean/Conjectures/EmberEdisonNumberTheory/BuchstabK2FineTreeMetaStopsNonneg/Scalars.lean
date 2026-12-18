import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaEngine.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaEngine


/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/TreeMetaTabCheck.lean
Lines 20-127 of that file, copied verbatim except that `private` is removed so the entry
module can state the bridge. No upstream declaration is weakened or renamed.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

def listAllNonneg : List Int → Bool
  | [] => true
  | x :: xs => bleInt 0 x && listAllNonneg xs

theorem listAllNonneg_sound : ∀ (xs : List Int), listAllNonneg xs = true → ∀ s ∈ xs, 0 ≤ s
  | [], _, _, h => nomatch h
  | x :: xs, h, s, hs => by
    simp only [listAllNonneg, Bool.and_eq_true, bleInt_eq_true_iff] at h
    cases hs with
    | head => exact h.1
    | tail _ ht => exact listAllNonneg_sound xs h.2 s ht

def checkStopsNN : List Nat → Bool
  | [] => true
  | m :: ms => listAllNonneg (computeTreeStops18 m) && checkStopsNN ms

theorem checkStopsNN_sound : ∀ (ms : List Nat), checkStopsNN ms = true →
    ∀ m ∈ ms, ∀ s ∈ computeTreeStops18 m, 0 ≤ s
  | [], _, _, hm => nomatch hm
  | m0 :: ms, h, m, hm => by
    simp only [checkStopsNN, Bool.and_eq_true] at h
    cases hm with
    | head => exact listAllNonneg_sound _ h.1
    | tail _ ht => exact checkStopsNN_sound ms h.2 m ht

def distinctTreeMs : List Nat := [15, 17, 18, 20, 21, 22, 23, 25, 27, 29, 30, 33, 38, 41, 46, 52]
theorem distinctTreeMs_nn : checkStopsNN distinctTreeMs = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs
