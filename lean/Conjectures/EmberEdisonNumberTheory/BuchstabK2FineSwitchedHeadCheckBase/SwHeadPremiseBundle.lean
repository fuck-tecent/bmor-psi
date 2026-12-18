import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditData
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwHeadInterface
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajCore#L271-L275 + BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomSound#L54-L111 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-- Principal mass lower bound subtracted at `cap` (`SW18` = exactly `1` when there is no head). -/
def momPrincLo (si fp : Nat) (prim : Bool) (sn cap : Nat) : Int :=
  match SwAuditData.getSwHeadSeed si fp prim sn cap with
  | none => SW18
  | some sd => sd.princLo

/-- Abstract soundness bundle for the 4 folded-head configurations `(16,47,T)`, `(8,47,T)`,
    `(8,47,F)`, `(8,19,F)` across `sn ∈ 0..4` (discharged by `SwHeadSound`). -/
structure AllSwHeadSeedsValid : Prop where
  h16_47_T : ∀ sn ≤ 4, ∃ sd, SwAuditData.getSwHeadSeed 16 47 true sn 290 = some sd ∧
    SwHeadSeedValid 16 47 true sn 290 sd.rows0 sd.rows1 (momPrincLo 16 47 true sn)
  h8_47_T : ∀ sn ≤ 4, ∃ sd, SwAuditData.getSwHeadSeed 8 47 true sn 270 = some sd ∧
    SwHeadSeedValid 8 47 true sn 270 sd.rows0 sd.rows1 (momPrincLo 8 47 true sn)
  h8_47_F : ∀ sn ≤ 4, ∃ sd, SwAuditData.getSwHeadSeed 8 47 false sn 286 = some sd ∧
    SwHeadSeedValid 8 47 false sn 286 sd.rows0 sd.rows1 (momPrincLo 8 47 false sn)
  h8_19_F : ∀ sn ≤ 4, ∃ sd, SwAuditData.getSwHeadSeed 8 19 false sn 566 = some sd ∧
    SwHeadSeedValid 8 19 false sn 566 sd.rows0 sd.rows1 (momPrincLo 8 19 false sn)

theorem getSwHeadSeed_isSome_of_cfg {si fp sn : ℕ} {prim : Bool}
    (hcfg : (si, fp, prim) = (16, 47, true) ∨ (si, fp, prim) = (8, 47, true) ∨
            (si, fp, prim) = (8, 47, false) ∨ (si, fp, prim) = (8, 19, false))
    (hsn : sn ≤ 4) (k : ℕ) :
    ∃ sd, SwAuditData.getSwHeadSeed si fp prim sn k = some sd := by
  rcases hcfg with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;>
    (match sn, hsn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact ⟨_, rfl⟩ | _ + 5, h => lia)

/-- One-step constructor discharging `AllSwHeadSeedsValid` directly from `swHeadSeed_all_valid`
    (works for any `princLoOf` agreeing with `sd.princLo` on `getSwHeadSeed = some sd`). -/
theorem AllSwHeadSeedsValid.of_forall
    (princLoOf : ℕ → ℕ → Bool → ℕ → ℕ → ℤ)
    (hprinc : ∀ si fp prim sn cap sd, SwAuditData.getSwHeadSeed si fp prim sn cap = some sd →
      sd.princLo = princLoOf si fp prim sn cap)
    (hvalid : ∀ si fp prim sn cap sd, SwAuditData.getSwHeadSeed si fp prim sn cap = some sd →
      SwHeadSeedValid si fp prim sn
        (if si == 16 && fp == 47 && prim then 290
         else if si == 8 && fp == 47 && prim then 270
         else if si == 8 && fp == 47 && !prim then 286
         else if si == 8 && fp == 19 && !prim then 566 else 0)
        sd.rows0 sd.rows1 (princLoOf si fp prim sn)) :
    AllSwHeadSeedsValid := by
  have mk : ∀ si fp prim cap,
      ((si, fp, prim) = (16, 47, true) ∨ (si, fp, prim) = (8, 47, true) ∨
       (si, fp, prim) = (8, 47, false) ∨ (si, fp, prim) = (8, 19, false)) →
      (if si == 16 && fp == 47 && prim then 290
       else if si == 8 && fp == 47 && prim then 270
       else if si == 8 && fp == 47 && !prim then 286
       else if si == 8 && fp == 19 && !prim then 566 else 0) = cap →
      ∀ sn ≤ 4, ∃ sd, SwAuditData.getSwHeadSeed si fp prim sn cap = some sd ∧
        SwHeadSeedValid si fp prim sn cap sd.rows0 sd.rows1 (momPrincLo si fp prim sn) := by
    intro si fp prim cap hcfg hcapEq sn hsn
    obtain ⟨sd, hsd⟩ := getSwHeadSeed_isSome_of_cfg hcfg hsn cap
    have hpeq : princLoOf si fp prim sn = momPrincLo si fp prim sn := by
      funext k
      obtain ⟨sd', hsd'⟩ := getSwHeadSeed_isSome_of_cfg hcfg hsn k
      rw [← hprinc si fp prim sn k sd' hsd']
      simp [momPrincLo, hsd']
    have hv := hvalid si fp prim sn cap sd hsd
    rw [hcapEq, hpeq] at hv
    exact ⟨sd, hsd, hv⟩
  exact ⟨mk 16 47 true 290 (Or.inl rfl) rfl,
         mk 8 47 true 270 (Or.inr (Or.inl rfl)) rfl,
         mk 8 47 false 286 (Or.inr (Or.inr (Or.inl rfl))) rfl,
         mk 8 19 false 566 (Or.inr (Or.inr (Or.inr rfl))) rfl⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
