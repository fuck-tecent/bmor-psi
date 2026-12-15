import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwF1CheckCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGroupDisjointCore (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

def checkGroupDisjointAndBnd (k : Nat) (c : FiniteCellCert) (g : SwitchGroupCert) : Bool :=
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let limQ : RatQ := RatQ.ofNat 10000
  let rec goPairs (ps : List (FamilyWitness × FamilyWitness))
      (hasOne : Bool) (prevHi : RatQ) (hasZero : Bool) : Bool :=
    match ps with
    | [] => true
    | (f0, f1) :: rest =>
      match (qrTreeOfChunk k).get (fwQrIdx f0),
            envLookupBMax k (fwSWinIdx f0),
            envLookupBMax k (fwSWinIdx f1) with
      | some (sp, _), some (w0, _, _), some (w1, _, _) =>
        let okBnd :=
          RatQ.le sp.qHi limQ &&
          RatQ.le sp.rHi limQ &&
          RatQ.le (w0.2.2.1.add w0.2.2.2.2) limQ &&
          RatQ.le w1.2.1 limQ
        if !okBnd then false
        else if ratEq sp.qLo yQ then
          if hasZero then false
          else goPairs rest hasOne prevHi true
        else
          if hasOne && !RatQ.le prevHi sp.qLo then false
          else goPairs rest true sp.qHi hasZero
      | _, _, _ => false
  let okDbl := g.families.all (fun f =>
    match f with
    | .double _ _ rIdx _ _ =>
      match envLookupBMax k rIdx with
      | some (wR, _, _) => RatQ.le (wR.2.2.1.add wR.2.2.2.2) limQ
      | none => false
    | _ => true)
  goPairs (pairsOfFW g.families) false ⟨0, 1⟩ false && okDbl

def checkCellDisjointAndBnd (k : Nat) (c : FiniteCellCert) : Bool :=
  c.switchGroups.all (checkGroupDisjointAndBnd k c)

theorem mem_pairsOfFW_of_mem : ∀ {l : List FamilyWitness}, l.length % 2 = 0 →
    ∀ f ∈ l, ∃ pr ∈ pairsOfFW l, f = pr.1 ∨ f = pr.2
  | [], _, _, hf => nomatch hf
  | [_], hlen, _, _ => by simp at hlen
  | a :: b :: rest, hlen, f, hf => by
    have hrest : rest.length % 2 = 0 := by simp at hlen; lia
    rcases List.mem_cons.mp hf with rfl | hf1
    · exact ⟨(f, b), by simp [pairsOfFW], Or.inl rfl⟩
    · rcases List.mem_cons.mp hf1 with rfl | hf2
      · exact ⟨(a, f), by simp [pairsOfFW], Or.inr rfl⟩
      · obtain ⟨pr, hpr, hor⟩ := mem_pairsOfFW_of_mem hrest f hf2
        exact ⟨pr, List.mem_cons_of_mem (a, b) hpr, hor⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
