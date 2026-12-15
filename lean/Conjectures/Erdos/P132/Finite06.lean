import Mathlib
import Conjectures.Erdos.P132.Finite05
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
def FlatRow (r : Pigment) (k b c : ℕ) : Prop :=
  (∀ i, i < k → r i (i+1) = b) ∧ (∀ i, i+1 < k → r i (i+2) = c)

set_option maxHeartbeats 9500000 in
set_option maxRecDepth 4000 in

theorem ColorLaw.six {r : Pigment} (L : ColorLaw 6 r) (hend : r 0 6 = 7) :
    FlatRow r 6 1 2 ∨ FlatRow r 6 1 3 ∨ FlatRow r 6 2 3 ∨ RigidRun r 6 := by
  rcases L.slot 1 3 (by decide) with h13|h13
  · rcases L.slot 1 4 (by decide) with h14|h14
    · rcases L.slot 4 6 (by decide) with h46|h46
      · rcases L.slot 0 3 (by decide) with h03|h03
        · rcases L.slot 1 5 (by decide) with h15|h15
          · rcases L.slot 2 6 (by decide) with h26|h26
            · rcases L.slot 0 4 (by decide) with h04|h04
              · rcases L.slot 0 5 (by decide) with h05|h05
                · rcases L.slot 1 6 (by decide) with h16|h16
                  · rcases L.slot 0 6 (by decide) with h06|h06
                    · exact ((by decide : 6 ≠ 7) (h06.symm.trans hend)).elim
                    · have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
                      have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                      have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                      have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                      have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                      have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                      have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                      have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                      have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
                      left
                      constructor
                      · intro i hi
                        have h : i ≤ 5 := by omega
                        interval_cases i
                        · exact h01
                        · exact h12
                        · exact h23
                        · exact h34
                        · exact h45
                        · exact h56
                      intro i hi
                      have h : i ≤ 4 := by omega
                      interval_cases i
                      · exact h02
                      · exact h13
                      · exact h24
                      · exact h35
                      · exact h46
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                    have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
                    have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                    have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                    have h25 : r 2 5 = 3 := L.low 2 5 1 5 (by decide) h15
                    exact mismatch (L.matchPair 1 2 0 5 5 4 6 1 (by decide)
                      (through h12 h45) (through h01 h56) (through h02 h46) rfl (through h25 h14)) h05 h16 (by decide)
                · rcases L.slot 1 6 (by decide) with h16|h16
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                    have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
                    have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                    have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                    have h25 : r 2 5 = 3 := L.low 2 5 1 5 (by decide) h15
                    exact mismatch (L.matchPair 1 2 0 5 5 4 6 1 (by decide)
                      (through h12 h45) (through h01 h56) (through h02 h46) rfl (through h25 h14)) h05 h16 (by decide)
                  · have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
                    have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                    have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                    have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
                    left
                    constructor
                    · intro i hi
                      have h : i ≤ 5 := by omega
                      interval_cases i
                      · exact h01
                      · exact h12
                      · exact h23
                      · exact h34
                      · exact h45
                      · exact h56
                    intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact h02
                    · exact h13
                    · exact h24
                    · exact h35
                    · exact h46
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
                have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
                have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                exact mismatch (L.matchPair 1 2 0 4 4 3 5 1 (by decide)
                  (through h12 h34) (through h01 h45) (through h02 h35) rfl (through h24 h13)) h04 h15 (by decide)
            · have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
              have h35 : r 3 5 = 2 := L.low 3 5 1 5 (by decide) h15
              have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
              exact mismatch (L.matchPair 2 3 1 5 5 4 6 2 (by decide)
                (through h23 h45) (through h12 h56) (through h13 h46) rfl (through h35 h24)) h15 h26 (by decide)
          · rcases L.slot 2 5 (by decide) with h25|h25
            · rcases L.slot 0 4 (by decide) with h04|h04
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
                have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                exact mismatch (L.matchPair 1 2 0 4 4 3 5 1 (by decide)
                  (through h12 h34) (through h01 h45) (through h02 h35) rfl (through h24 h13)) h04 h15 (by decide)
              · rcases L.slot 3 6 (by decide) with h36|h36
                · rcases L.slot 2 6 (by decide) with h26|h26
                  · have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                    have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                    have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    exact mismatch (L.matchPair 2 3 1 5 5 4 6 2 (by decide)
                      (through h23 h45) (through h12 h56) (through h13 h46) rfl (through h35 h24)) h15 h26 (by decide)
                  · have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
                    have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                    have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                    have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                    left
                    constructor
                    · intro i hi
                      have h : i ≤ 5 := by omega
                      interval_cases i
                      · exact h01
                      · exact h12
                      · exact h23
                      · exact h34
                      · exact h45
                      · exact h56
                    intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact h02
                    · exact h13
                    · exact h24
                    · exact h35
                    · exact h46
                · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                  have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                  have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                  have h16 : r 1 6 = 6 := L.high 1 5 1 6 (by decide) h15
                  have h05 : r 0 5 = 6 := L.high 1 5 0 5 (by decide) h15
                  have h26 : r 2 6 = 5 := L.high 3 6 2 6 (by decide) h36
                  exact mismatch (L.matchPair 1 2 3 6 5 4 3 0 (by decide)
                    (through h12 h45) (through h13 h35) (through h23 h34) (through h16 h05) (through h26 h04)) h36 h03 (by decide)
            · have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
              have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
              have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
              have h05 : r 0 5 = 6 := L.high 1 5 0 5 (by decide) h15
              have h16 : r 1 6 = 6 := L.high 1 5 1 6 (by decide) h15
              exact mismatch (L.matchPair 0 1 2 5 6 5 4 1 (by decide)
                (through h01 h56) (through h02 h46) (through h12 h45) (through h05 h16) rfl) h25 h14 (by decide)
        · rcases L.slot 0 2 (by decide) with h02|h02
          · have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
            have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
            have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
            have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
            exact mismatch (L.matchPair 0 2 1 4 4 2 3 0 (by decide)
              (through h02 h24) (through h01 h34) (through h12 h23) rfl (through h24 h02)) h14 h03 (by decide)
          · rcases L.slot 3 6 (by decide) with h36|h36
            · rcases L.slot 1 5 (by decide) with h15|h15
              · rcases L.slot 0 1 (by decide) with h01|h01
                · have h25 : r 2 5 = 3 := L.low 2 5 1 5 (by decide) h15
                  have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h35 : r 3 5 = 2 := L.low 3 5 3 6 (by decide) h36
                  exact mismatch (L.matchPair 0 2 3 5 5 2 1 0 (by decide)
                    (through h02 h25) (through h03 h15) (through h23 h12) rfl (through h25 h02)) h35 h01 (by decide)
                · rcases L.slot 1 6 (by decide) with h16|h16
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                    have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    have h35 : r 3 5 = 2 := L.low 3 5 3 6 (by decide) h36
                    right; right; right
                    refine ⟨Or.inl ⟨1,by decide,h12,h23,h34,h13,h24,h14⟩,?_⟩
                    intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact Or.inr (Or.inr ⟨h01,h12,h02⟩)
                    · exact Or.inl ⟨h12,h23,h13⟩
                    · exact Or.inl ⟨h23,h34,h24⟩
                    · exact Or.inl ⟨h34,h45,h35⟩
                    · exact Or.inl ⟨h45,h56,h46⟩
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
                    exact mismatch (L.matchPair 1 2 0 4 4 3 6 1 (by decide)
                      (through h12 h34) (through h01 h46) (through h02 h36) rfl (through h24 h13)) h04 h16 (by decide)
              · have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
                have h05 : r 0 5 = 6 := L.high 0 3 0 5 (by decide) h03
                have h16 : r 1 6 = 6 := L.high 1 5 1 6 (by decide) h15
                have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                have h35 : r 3 5 = 2 := L.low 3 5 3 6 (by decide) h36
                exact mismatch (L.matchPair 4 5 0 3 5 6 1 4 (by decide)
                  (through h45 h56) (through h04 h15) (through h05 h16) (through h34 h45) (through h35 h46)) h03 h14 (by decide)
            · have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
              have h26 : r 2 6 = 5 := L.high 3 6 2 6 (by decide) h36
              have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              exact mismatch (L.matchPair 0 3 4 6 6 3 2 0 (by decide)
                (through h03 h36) (through h04 h26) (through h34 h23) rfl (through h36 h03)) h46 h02 (by decide)
      · rcases L.slot 5 6 (by decide) with h56|h56
        · rcases L.slot 1 5 (by decide) with h15|h15
          · have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
            have h45 : r 4 5 = 1 := L.low 4 5 1 5 (by decide) h15
            have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
            exact mismatch (L.matchPair 1 4 5 6 6 4 3 1 (by decide)
              (through h14 h46) (through h15 h36) (through h45 h34) rfl (through h46 h14)) h56 h13 (by decide)
          · rcases L.slot 3 5 (by decide) with h35|h35
            · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
              exact mismatch (L.matchPair 2 5 1 3 5 2 6 4 (by decide)
                rfl (through h12 h56) (through h15 h26) (through h23 h45) (through h35 h24)) h13 h46 (by decide)
            · rcases L.slot 4 5 (by decide) with h45|h45
              · have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                exact mismatch (L.matchPair 3 5 2 4 5 3 6 4 (by decide)
                  rfl (through h23 h56) (through h25 h36) (through h34 h45) (through h45 h34)) h24 h46 (by decide)
              · rcases L.slot 0 2 (by decide) with h02|h02
                · rcases L.slot 0 4 (by decide) with h04|h04
                  · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                    have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    have h03 : r 0 3 = 3 := L.low 0 3 0 4 (by decide) h04
                    right; right; right
                    refine ⟨Or.inl ⟨0,by decide,h01,h12,h23,h02,h13,h03⟩,?_⟩
                    intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact Or.inl ⟨h01,h12,h02⟩
                    · exact Or.inl ⟨h12,h23,h13⟩
                    · exact Or.inl ⟨h23,h34,h24⟩
                    · exact Or.inr (Or.inl ⟨h34,h45,h35⟩)
                    · exact Or.inr (Or.inr ⟨h45,h56,h46⟩)
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                    exact mismatch (L.matchPair 1 2 0 4 3 4 2 5 (by decide)
                      (through h12 h34) (through h01 h23) (through h02 h24) (through h14 h35) (through h24 h45)) h04 h25 (by decide)
                · rcases L.slot 0 1 (by decide) with h01|h01
                  · have h16 : r 1 6 = 6 := L.high 4 6 1 6 (by decide) h46
                    have h05 : r 0 5 = 6 := L.high 1 5 0 5 (by decide) h15
                    have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
                    have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                    exact mismatch (L.matchPair 0 6 1 3 6 0 5 3 (by decide)
                      rfl (through h01 h56) (through h16 h05) (through h03 h36) (through h36 h03)) h13 h35 (by decide)
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    right; right; right
                    refine ⟨Or.inl ⟨1,by decide,h12,h23,h34,h13,h24,h14⟩,?_⟩
                    intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact Or.inr (Or.inr ⟨h01,h12,h02⟩)
                    · exact Or.inl ⟨h12,h23,h13⟩
                    · exact Or.inl ⟨h23,h34,h24⟩
                    · exact Or.inr (Or.inl ⟨h34,h45,h35⟩)
                    · exact Or.inr (Or.inr ⟨h45,h56,h46⟩)
        · rcases L.slot 0 3 (by decide) with h03|h03
          · rcases L.slot 2 5 (by decide) with h25|h25
            · rcases L.slot 0 4 (by decide) with h04|h04
              · rcases L.slot 0 5 (by decide) with h05|h05
                · have h01 : r 0 1 = 1 := L.low 0 1 0 3 (by decide) h03
                  have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                  have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                  have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                  have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                  have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                  right; right; right
                  refine ⟨Or.inl ⟨0,by decide,h01,h12,h23,h02,h13,h03⟩,?_⟩
                  intro i hi
                  have h : i ≤ 4 := by omega
                  interval_cases i
                  · exact Or.inl ⟨h01,h12,h02⟩
                  · exact Or.inl ⟨h12,h23,h13⟩
                  · exact Or.inl ⟨h23,h34,h24⟩
                  · exact Or.inl ⟨h34,h45,h35⟩
                  · exact Or.inr (Or.inl ⟨h45,h56,h46⟩)
                · have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                  have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                  have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                  have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                  have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                  exact mismatch (L.matchPair 2 3 0 5 5 4 6 2 (by decide)
                    (through h23 h45) (through h02 h56) (through h03 h46) rfl (through h35 h24)) h05 h26 (by decide)
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h45 : r 4 5 = 1 := L.low 4 5 2 5 (by decide) h25
                have h16 : r 1 6 = 6 := L.high 4 6 1 6 (by decide) h46
                have h05 : r 0 5 = 6 := L.high 0 4 0 5 (by decide) h04
                have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                have h02 : r 0 2 = 2 := L.low 0 2 0 3 (by decide) h03
                exact mismatch (L.matchPair 1 2 4 6 5 4 2 0 (by decide)
                  (through h12 h45) (through h14 h25) rfl (through h16 h05) (through h26 h04)) h46 h02 (by decide)
            · rcases L.slot 4 5 (by decide) with h45|h45
              · have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                have h15 : r 1 5 = 5 := L.high 2 5 1 5 (by decide) h25
                exact mismatch (L.matchPair 1 4 3 6 6 4 5 1 (by decide)
                  (through h14 h46) (through h13 h56) (through h34 h45) rfl (through h46 h14)) h36 h15 (by decide)
              · have h15 : r 1 5 = 5 := L.high 2 5 1 5 (by decide) h25
                have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                exact mismatch (L.matchPair 1 4 5 6 6 4 2 1 (by decide)
                  (through h14 h46) (through h15 h26) (through h45 h24) rfl (through h46 h14)) h56 h12 (by decide)
          · rcases L.slot 0 2 (by decide) with h02|h02
            · have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
              have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
              have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
              have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              exact mismatch (L.matchPair 0 3 4 6 6 3 2 0 (by decide)
                (through h03 h36) (through h04 h26) (through h34 h23) rfl (through h36 h03)) h46 h02 (by decide)
            · rcases L.slot 0 1 (by decide) with h01|h01
              · rcases L.slot 3 5 (by decide) with h35|h35
                · have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                  have h05 : r 0 5 = 6 := L.high 0 3 0 5 (by decide) h03
                  have h16 : r 1 6 = 6 := L.high 4 6 1 6 (by decide) h46
                  exact mismatch (L.matchPair 0 3 5 6 6 3 1 0 (by decide)
                    (through h03 h36) (through h05 h16) (through h35 h13) rfl (through h36 h03)) h56 h01 (by decide)
                · have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
                  have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                  have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h05 : r 0 5 = 6 := L.high 0 3 0 5 (by decide) h03
                  have h16 : r 1 6 = 6 := L.high 4 6 1 6 (by decide) h46
                  have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                  have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                  exact mismatch (L.matchPair 1 5 0 2 2 6 1 3 (by decide)
                    (through h15 h26) (through h01 h12) (through h05 h16) (through h12 h23) (through h25 h36)) h02 h13 (by decide)
              · rcases L.slot 3 5 (by decide) with h35|h35
                · rcases L.slot 1 5 (by decide) with h15|h15
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                    have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
                    right; right; right
                    refine ⟨Or.inl ⟨1,by decide,h12,h23,h34,h13,h24,h14⟩,?_⟩
                    intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact Or.inr (Or.inr ⟨h01,h12,h02⟩)
                    · exact Or.inl ⟨h12,h23,h13⟩
                    · exact Or.inl ⟨h23,h34,h24⟩
                    · exact Or.inl ⟨h34,h45,h35⟩
                    · exact Or.inr (Or.inl ⟨h45,h56,h46⟩)
                  · have h34 : r 3 4 = 1 := L.low 3 4 1 4 (by decide) h14
                    have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                    have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                    exact mismatch (L.matchPair 1 4 3 6 6 4 5 1 (by decide)
                      (through h14 h46) (through h13 h56) (through h34 h45) rfl (through h46 h14)) h36 h15 (by decide)
                · have h16 : r 1 6 = 6 := L.high 4 6 1 6 (by decide) h46
                  have h05 : r 0 5 = 6 := L.high 0 3 0 5 (by decide) h03
                  have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                  exact mismatch (L.matchPair 0 6 1 3 6 0 5 3 (by decide)
                    rfl (through h01 h56) (through h16 h05) (through h03 h36) (through h36 h03)) h13 h35 (by decide)
    · rcases L.slot 0 2 (by decide) with h02|h02
      · rcases L.slot 2 4 (by decide) with h24|h24
        · rcases L.slot 0 3 (by decide) with h03|h03
          · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
            have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
            have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
            exact mismatch (L.matchPair 0 2 1 4 4 2 3 0 (by decide)
              (through h02 h24) (through h01 h34) (through h12 h23) rfl (through h24 h02)) h14 h03 (by decide)
          · rcases L.slot 4 6 (by decide) with h46|h46
            · rcases L.slot 2 5 (by decide) with h25|h25
              · have h35 : r 3 5 = 2 := L.low 3 5 2 5 (by decide) h25
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                exact mismatch (L.matchPair 1 3 2 5 5 3 4 1 (by decide)
                  (through h13 h35) (through h12 h45) (through h23 h34) rfl (through h35 h13)) h25 h14 (by decide)
              · rcases L.slot 3 5 (by decide) with h35|h35
                · rcases L.slot 3 6 (by decide) with h36|h36
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                    have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                    have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                    have h26 : r 2 6 = 5 := L.high 2 5 2 6 (by decide) h25
                    have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
                    exact mismatch (L.matchPair 1 2 3 6 5 4 3 0 (by decide)
                      (through h12 h45) (through h13 h35) (through h23 h34) (through h16 h05) (through h26 h04)) h36 h03 (by decide)
                  · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                    have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                    have h45 : r 4 5 = 1 := L.low 4 5 4 6 (by decide) h46
                    have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                    left
                    constructor
                    · intro i hi
                      have h : i ≤ 5 := by omega
                      interval_cases i
                      · exact h01
                      · exact h12
                      · exact h23
                      · exact h34
                      · exact h45
                      · exact h56
                    intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact h02
                    · exact h13
                    · exact h24
                    · exact h35
                    · exact h46
                · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                  have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                  have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                  have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                  have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                  exact mismatch (L.matchPair 0 6 1 3 6 0 5 3 (by decide)
                    rfl (through h01 h56) (through h16 h05) (through h03 h36) (through h36 h03)) h13 h35 (by decide)
            · have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
              have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
              have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
              have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              exact mismatch (L.matchPair 0 3 4 6 6 3 2 0 (by decide)
                (through h03 h36) (through h04 h26) (through h34 h23) rfl (through h36 h03)) h46 h02 (by decide)
        · rcases L.slot 3 5 (by decide) with h35|h35
          · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
            have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
            have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
            have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
            have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
            exact mismatch (L.matchPair 0 1 2 4 1 2 3 5 (by decide)
              (through h01 h12) (through h02 h13) (through h12 h23) (through h04 h15) (through h14 h25)) h24 h35 (by decide)
          · rcases L.slot 3 4 (by decide) with h34|h34
            · rcases L.slot 4 5 (by decide) with h45|h45
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                exact mismatch (L.matchPair 2 4 1 3 4 2 5 3 (by decide)
                  rfl (through h12 h45) (through h14 h25) (through h23 h34) (through h34 h23)) h13 h35 (by decide)
              · have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
                have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                have h46 : r 4 6 = 3 := L.high 4 5 4 6 (by decide) h45
                exact mismatch (L.matchPair 2 5 1 3 3 6 2 4 (by decide)
                  (through h25 h36) (through h12 h23) (through h15 h26) (through h23 h34) (through h35 h46)) h13 h24 (by decide)
            · rcases L.slot 0 3 (by decide) with h03|h03
              · rcases L.slot 4 5 (by decide) with h45|h45
                · rcases L.slot 4 6 (by decide) with h46|h46
                  · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                    have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                    have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                    right; right; right
                    refine ⟨Or.inl ⟨0,by decide,h01,h12,h23,h02,h13,h03⟩,?_⟩
                    intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact Or.inl ⟨h01,h12,h02⟩
                    · exact Or.inl ⟨h12,h23,h13⟩
                    · exact Or.inr (Or.inl ⟨h23,h34,h24⟩)
                    · exact Or.inr (Or.inr ⟨h34,h45,h35⟩)
                    · exact Or.inl ⟨h45,h56,h46⟩
                  · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                    have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                    have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                    have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                    have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                    have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
                    exact mismatch (L.matchPair 1 2 4 6 5 4 2 0 (by decide)
                      (through h12 h45) (through h14 h25) rfl (through h16 h05) (through h26 h04)) h46 h02 (by decide)
                · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                  have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
                  have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                  have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                  have h46 : r 4 6 = 3 := L.high 4 5 4 6 (by decide) h45
                  exact mismatch (L.matchPair 0 1 3 4 2 3 4 6 (by decide)
                    (through h01 h23) (through h03 h24) (through h13 h34) (through h04 h26) (through h14 h36)) h34 h46 (by decide)
              · rcases L.slot 4 5 (by decide) with h45|h45
                · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                  have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
                  have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
                  exact mismatch (L.matchPair 1 4 0 3 4 1 5 3 (by decide)
                    rfl (through h01 h45) (through h04 h15) (through h13 h34) (through h34 h13)) h03 h35 (by decide)
                · have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                  have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                  have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                  have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
                  have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                  have h46 : r 4 6 = 3 := L.high 4 5 4 6 (by decide) h45
                  exact mismatch (L.matchPair 0 5 1 3 1 6 2 4 (by decide)
                    (through h05 h16) (through h01 h12) (through h15 h26) (through h03 h14) (through h35 h46)) h13 h24 (by decide)
      · rcases L.slot 0 1 (by decide) with h01|h01
        · rcases L.slot 2 4 (by decide) with h24|h24
          · have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
            have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
            have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
            exact mismatch (L.matchPair 1 3 0 2 3 1 4 2 (by decide)
              rfl (through h01 h34) (through h03 h14) (through h12 h23) (through h23 h12)) h02 h24 (by decide)
          · rcases L.slot 3 5 (by decide) with h35|h35
            · have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
              have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
              have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
              have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
              have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              exact mismatch (L.matchPair 0 4 3 5 5 1 2 0 (by decide)
                (through h04 h15) (through h03 h25) (through h34 h12) rfl (through h45 h01)) h35 h02 (by decide)
            · have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
              have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
              have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
              have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
              exact mismatch (L.matchPair 1 5 0 2 2 6 1 3 (by decide)
                (through h15 h26) (through h01 h12) (through h05 h16) (through h12 h23) (through h25 h36)) h02 h13 (by decide)
        · rcases L.slot 2 4 (by decide) with h24|h24
          · rcases L.slot 3 5 (by decide) with h35|h35
            · have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
              have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
              have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              exact mismatch (L.matchPair 3 4 0 2 4 5 1 3 (by decide)
                (through h34 h45) (through h03 h14) (through h04 h15) (through h23 h34) (through h24 h35)) h02 h13 (by decide)
            · rcases L.slot 4 5 (by decide) with h45|h45
              · have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
                have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
                have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                exact mismatch (L.matchPair 0 4 3 5 6 2 3 1 (by decide)
                  (through h04 h26) (through h03 h36) (through h34 h23) (through h05 h16) (through h45 h12)) h35 h13 (by decide)
              · have h46 : r 4 6 = 3 := L.high 4 5 4 6 (by decide) h45
                have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
                have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                exact mismatch (L.matchPair 0 2 4 5 6 4 2 1 (by decide)
                  (through h02 h46) (through h04 h26) rfl (through h05 h16) (through h25 h14)) h45 h12 (by decide)
          · rcases L.slot 3 4 (by decide) with h34|h34
            · have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              exact mismatch (L.matchPair 0 2 3 4 4 2 1 0 (by decide)
                (through h02 h24) (through h03 h14) (through h23 h12) rfl (through h24 h02)) h34 h01 (by decide)
            · rcases L.slot 4 5 (by decide) with h45|h45
              · rcases L.slot 5 6 (by decide) with h56|h56
                · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                  have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                  have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                  have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                  have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
                  exact mismatch (L.matchPair 1 2 5 6 5 4 1 0 (by decide)
                    (through h12 h45) rfl (through h25 h14) (through h16 h05) (through h26 h04)) h56 h01 (by decide)
                · have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                  have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                  have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
                  have h36 : r 3 6 = 4 := L.high 3 4 3 6 (by decide) h34
                  have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
                  exact mismatch (L.matchPair 0 6 1 3 6 0 5 3 (by decide)
                    rfl (through h01 h56) (through h16 h05) (through h03 h36) (through h36 h03)) h13 h35 (by decide)
              · have h46 : r 4 6 = 3 := L.high 4 5 4 6 (by decide) h45
                have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
                have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                have h05 : r 0 5 = 6 := L.high 1 4 0 5 (by decide) h14
                have h16 : r 1 6 = 6 := L.high 1 4 1 6 (by decide) h14
                have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                exact mismatch (L.matchPair 0 2 4 5 6 4 2 1 (by decide)
                  (through h02 h46) (through h04 h26) rfl (through h05 h16) (through h25 h14)) h45 h12 (by decide)
  · rcases L.slot 3 5 (by decide) with h35|h35
    · rcases L.slot 2 4 (by decide) with h24|h24
      · rcases L.slot 4 6 (by decide) with h46|h46
        · rcases L.slot 2 5 (by decide) with h25|h25
          · rcases L.slot 3 6 (by decide) with h36|h36
            · rcases L.slot 2 6 (by decide) with h26|h26
              · rcases L.slot 0 1 (by decide) with h01|h01
                · rcases L.slot 1 2 (by decide) with h12|h12
                  · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                    have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                    have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                    exact mismatch (L.matchPair 1 3 4 6 6 3 2 1 (by decide)
                      (through h13 h36) (through h14 h26) (through h34 h23) rfl (through h36 h13)) h46 h12 (by decide)
                  · have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                    have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                    have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                    have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                    have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
                    right; right; right
                    refine ⟨Or.inl ⟨2,by decide,h23,h34,h45,h24,h35,h25⟩,?_⟩
                    intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact Or.inr (Or.inl ⟨h01,h12,h02⟩)
                    · exact Or.inr (Or.inr ⟨h12,h23,h13⟩)
                    · exact Or.inl ⟨h23,h34,h24⟩
                    · exact Or.inl ⟨h34,h45,h35⟩
                    · exact Or.inl ⟨h45,h56,h46⟩
                · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                  have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                  have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                  have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                  have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                  exact mismatch (L.matchPair 0 2 5 6 6 3 1 0 (by decide)
                    (through h02 h36) (through h05 h16) (through h25 h13) rfl (through h26 h03)) h56 h01 (by decide)
              · rcases L.slot 1 2 (by decide) with h12|h12
                · have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  exact mismatch (L.matchPair 2 5 1 3 5 2 6 4 (by decide)
                    rfl (through h12 h56) (through h15 h26) (through h23 h45) (through h35 h24)) h13 h46 (by decide)
                · have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                  have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                  have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  exact mismatch (L.matchPair 1 3 2 6 6 3 4 1 (by decide)
                    (through h13 h36) (through h12 h46) (through h23 h34) rfl (through h36 h13)) h26 h14 (by decide)
            · have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h26 : r 2 6 = 5 := L.high 3 6 2 6 (by decide) h36
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              exact mismatch (L.matchPair 2 3 4 6 5 4 3 1 (by decide)
                (through h23 h45) (through h24 h35) rfl (through h26 h15) (through h36 h14)) h46 h13 (by decide)
          · have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
            have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
            have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
            have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
            have h26 : r 2 6 = 5 := L.high 2 5 2 6 (by decide) h25
            have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
            exact mismatch (L.matchPair 4 5 1 3 5 6 2 4 (by decide)
              (through h45 h56) (through h14 h25) (through h15 h26) (through h34 h45) (through h35 h46)) h13 h24 (by decide)
        · rcases L.slot 5 6 (by decide) with h56|h56
          · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
            have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
            have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
            have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
            have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
            have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
            have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
            have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
            exact mismatch (L.matchPair 0 4 3 5 1 5 4 6 (by decide)
              (through h04 h15) (through h03 h14) (through h34 h45) (through h05 h16) (through h45 h56)) h35 h46 (by decide)
          · rcases L.slot 0 1 (by decide) with h01|h01
            · rcases L.slot 1 2 (by decide) with h12|h12
              · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                exact mismatch (L.matchPair 0 4 3 5 6 2 3 1 (by decide)
                  (through h04 h26) (through h03 h36) (through h34 h23) (through h05 h16) (through h45 h12)) h35 h13 (by decide)
              · rcases L.slot 2 5 (by decide) with h25|h25
                · have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                  have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
                  right; right; right
                  refine ⟨Or.inl ⟨2,by decide,h23,h34,h45,h24,h35,h25⟩,?_⟩
                  intro i hi
                  have h : i ≤ 4 := by omega
                  interval_cases i
                  · exact Or.inr (Or.inl ⟨h01,h12,h02⟩)
                  · exact Or.inr (Or.inr ⟨h12,h23,h13⟩)
                  · exact Or.inl ⟨h23,h34,h24⟩
                  · exact Or.inl ⟨h34,h45,h35⟩
                  · exact Or.inr (Or.inl ⟨h45,h56,h46⟩)
                · have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
                  have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                  have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                  have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  have h26 : r 2 6 = 5 := L.high 4 6 2 6 (by decide) h46
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  exact mismatch (L.matchPair 0 2 5 6 6 4 1 0 (by decide)
                    (through h02 h46) (through h05 h16) (through h25 h14) rfl (through h26 h04)) h56 h01 (by decide)
            · have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
              have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
              exact mismatch (L.matchPair 0 6 1 3 6 0 5 3 (by decide)
                rfl (through h01 h56) (through h16 h05) (through h03 h36) (through h36 h03)) h13 h35 (by decide)
      · rcases L.slot 2 3 (by decide) with h23|h23
        · rcases L.slot 1 2 (by decide) with h12|h12
          · have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
            have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
            have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
            have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
            exact mismatch (L.matchPair 2 4 1 3 4 2 5 3 (by decide)
              rfl (through h12 h45) (through h14 h25) (through h23 h34) (through h34 h23)) h13 h35 (by decide)
          · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
            have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
            have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
            have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
            have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
            have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
            have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
            exact mismatch (L.matchPair 0 3 2 4 1 4 3 5 (by decide)
              (through h03 h14) (through h02 h13) (through h23 h34) (through h04 h15) (through h34 h45)) h24 h35 (by decide)
        · rcases L.slot 4 6 (by decide) with h46|h46
          · rcases L.slot 3 6 (by decide) with h36|h36
            · rcases L.slot 0 1 (by decide) with h01|h01
              · rcases L.slot 0 2 (by decide) with h02|h02
                · have h12 : r 1 2 = 1 := L.low 1 2 0 2 (by decide) h02
                  have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                  right; right; right
                  refine ⟨Or.inl ⟨3,by decide,h34,h45,h56,h35,h46,h36⟩,?_⟩
                  intro i hi
                  have h : i ≤ 4 := by omega
                  interval_cases i
                  · exact Or.inl ⟨h01,h12,h02⟩
                  · exact Or.inr (Or.inl ⟨h12,h23,h13⟩)
                  · exact Or.inr (Or.inr ⟨h23,h34,h24⟩)
                  · exact Or.inl ⟨h34,h45,h35⟩
                  · exact Or.inl ⟨h45,h56,h46⟩
                · have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                  have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                  have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                  have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                  exact mismatch (L.matchPair 0 1 4 6 6 5 2 0 (by decide)
                    (through h01 h56) (through h04 h26) (through h14 h25) rfl (through h16 h05)) h46 h02 (by decide)
              · have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                exact mismatch (L.matchPair 3 4 0 2 5 6 2 3 (by decide)
                  (through h34 h56) (through h03 h25) (through h04 h26) (through h23 h35) (through h24 h36)) h02 h23 (by decide)
            · rcases L.slot 0 1 (by decide) with h01|h01
              · have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                exact mismatch (L.matchPair 0 6 1 3 6 0 5 3 (by decide)
                  rfl (through h01 h56) (through h16 h05) (through h03 h36) (through h36 h03)) h13 h35 (by decide)
              · have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                have h56 : r 5 6 = 1 := L.low 5 6 4 6 (by decide) h46
                exact mismatch (L.matchPair 0 5 2 4 1 6 3 5 (by decide)
                  (through h05 h16) (through h02 h13) (through h25 h36) (through h04 h15) (through h45 h56)) h24 h35 (by decide)
          · rcases L.slot 5 6 (by decide) with h56|h56
            · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
              have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
              exact mismatch (L.matchPair 0 4 3 5 1 5 4 6 (by decide)
                (through h04 h15) (through h03 h14) (through h34 h45) (through h05 h16) (through h45 h56)) h35 h46 (by decide)
            · rcases L.slot 0 1 (by decide) with h01|h01
              · rcases L.slot 1 2 (by decide) with h12|h12
                · have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                  have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                  have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                  have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  exact mismatch (L.matchPair 1 2 5 6 5 4 1 0 (by decide)
                    (through h12 h45) rfl (through h25 h14) (through h16 h05) (through h26 h04)) h56 h01 (by decide)
                · have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
                  have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                  have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                  have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                  have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  have h26 : r 2 6 = 5 := L.high 2 4 2 6 (by decide) h24
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  exact mismatch (L.matchPair 0 2 5 6 6 4 1 0 (by decide)
                    (through h02 h46) (through h05 h16) (through h25 h14) rfl (through h26 h04)) h56 h01 (by decide)
              · have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h36 : r 3 6 = 4 := L.high 4 6 3 6 (by decide) h46
                exact mismatch (L.matchPair 0 6 1 3 6 0 5 3 (by decide)
                  rfl (through h01 h56) (through h16 h05) (through h03 h36) (through h36 h03)) h13 h35 (by decide)
    · rcases L.slot 0 1 (by decide) with h01|h01
      · rcases L.slot 5 6 (by decide) with h56|h56
        · rcases L.slot 2 3 (by decide) with h23|h23
          · rcases L.slot 3 4 (by decide) with h34|h34
            · rcases L.slot 0 2 (by decide) with h02|h02
              · have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                have h12 : r 1 2 = 1 := L.low 1 2 0 2 (by decide) h02
                have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                exact mismatch (L.matchPair 1 5 0 2 2 6 1 3 (by decide)
                  (through h15 h26) (through h01 h12) (through h05 h16) (through h12 h23) (through h25 h36)) h02 h13 (by decide)
              · rcases L.slot 4 6 (by decide) with h46|h46
                · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                  have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                  exact mismatch (L.matchPair 0 3 4 6 6 3 2 0 (by decide)
                    (through h03 h36) (through h04 h26) (through h34 h23) rfl (through h36 h03)) h46 h02 (by decide)
                · rcases L.slot 1 2 (by decide) with h12|h12
                  · rcases L.slot 4 5 (by decide) with h45|h45
                    · rcases L.slot 2 4 (by decide) with h24|h24
                      · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                        have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                        exact mismatch (L.matchPair 1 3 0 2 3 1 4 2 (by decide)
                          rfl (through h01 h34) (through h03 h14) (through h12 h23) (through h23 h12)) h02 h24 (by decide)
                      · right; left
                        constructor
                        · intro i hi
                          have h : i ≤ 5 := by omega
                          interval_cases i
                          · exact h01
                          · exact h12
                          · exact h23
                          · exact h34
                          · exact h45
                          · exact h56
                        intro i hi
                        have h : i ≤ 4 := by omega
                        interval_cases i
                        · exact h02
                        · exact h13
                        · exact h24
                        · exact h35
                        · exact h46
                    · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                      have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                      have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                      have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                      have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                      have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                      have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                      exact mismatch (L.matchPair 0 1 4 5 1 2 5 6 (by decide)
                        (through h01 h12) (through h04 h15) (through h14 h25) (through h05 h16) (through h15 h26)) h45 h56 (by decide)
                  · rcases L.slot 4 5 (by decide) with h45|h45
                    · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                      have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                      have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                      have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                      have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                      have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                      have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                      exact mismatch (L.matchPair 4 5 0 1 5 6 1 2 (by decide)
                        (through h45 h56) (through h04 h15) (through h05 h16) (through h14 h25) (through h15 h26)) h01 h12 (by decide)
                    · rcases L.slot 2 4 (by decide) with h24|h24
                      · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                        have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                        right; right; right
                        refine ⟨Or.inr ⟨4,3,2,1,0,by decide,h34,h23,h12,h01,h24,h13,h02,h14,h03⟩,?_⟩
                        intro i hi
                        have h : i ≤ 4 := by omega
                        interval_cases i
                        · exact Or.inr (Or.inl ⟨h01,h12,h02⟩)
                        · exact Or.inr (Or.inr ⟨h12,h23,h13⟩)
                        · exact Or.inl ⟨h23,h34,h24⟩
                        · exact Or.inr (Or.inl ⟨h34,h45,h35⟩)
                        · exact Or.inr (Or.inr ⟨h45,h56,h46⟩)
                      · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                        have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                        have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                        have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                        exact mismatch (L.matchPair 0 2 4 5 5 3 1 0 (by decide)
                          (through h02 h35) (through h04 h15) (through h24 h13) rfl (through h25 h03)) h45 h01 (by decide)
            · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
              exact mismatch (L.matchPair 0 1 3 4 2 3 5 6 (by decide)
                (through h01 h23) (through h03 h25) (through h13 h35) (through h04 h26) (through h14 h36)) h34 h56 (by decide)
          · rcases L.slot 3 4 (by decide) with h34|h34
            · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
              exact mismatch (L.matchPair 3 4 0 1 5 6 2 3 (by decide)
                (through h34 h56) (through h03 h25) (through h04 h26) (through h13 h35) (through h14 h36)) h01 h23 (by decide)
            · rcases L.slot 1 2 (by decide) with h12|h12
              · rcases L.slot 0 2 (by decide) with h02|h02
                · rcases L.slot 4 5 (by decide) with h45|h45
                  · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                    have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                    have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                    have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                    have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
                    have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                    have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                    exact mismatch (L.matchPair 4 5 0 2 5 6 1 3 (by decide)
                      (through h45 h56) (through h04 h15) (through h05 h16) (through h24 h35) (through h25 h36)) h02 h13 (by decide)
                  · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                    have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                    have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                    have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                    have h46 : r 4 6 = 3 := L.high 4 5 4 6 (by decide) h45
                    exact mismatch (L.matchPair 0 3 4 6 6 3 2 0 (by decide)
                      (through h03 h36) (through h04 h26) (through h34 h23) rfl (through h36 h03)) h46 h02 (by decide)
                · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                  have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
                  exact mismatch (L.matchPair 0 2 3 4 5 3 2 1 (by decide)
                    (through h02 h35) (through h03 h25) rfl (through h04 h15) (through h24 h13)) h34 h12 (by decide)
              · have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
                have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                exact mismatch (L.matchPair 0 2 3 4 4 2 1 0 (by decide)
                  (through h02 h24) (through h03 h14) (through h23 h12) rfl (through h24 h02)) h34 h01 (by decide)
        · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
          have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
          have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
          have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
          exact mismatch (L.matchPair 0 3 5 6 6 3 1 0 (by decide)
            (through h03 h36) (through h05 h16) (through h35 h13) rfl (through h36 h03)) h56 h01 (by decide)
      · rcases L.slot 5 6 (by decide) with h56|h56
        · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
          have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
          have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
          have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
          exact mismatch (L.matchPair 0 3 5 6 6 3 1 0 (by decide)
            (through h03 h36) (through h05 h16) (through h35 h13) rfl (through h36 h03)) h56 h01 (by decide)
        · rcases L.slot 1 2 (by decide) with h12|h12
          · rcases L.slot 2 3 (by decide) with h23|h23
            · have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
              have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
              have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
              have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
              exact mismatch (L.matchPair 2 5 0 1 3 6 1 2 (by decide)
                (through h25 h36) (through h02 h13) (through h05 h16) (through h12 h23) (through h15 h26)) h01 h12 (by decide)
            · have h46 : r 4 6 = 3 := L.high 5 6 4 6 (by decide) h56
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
              have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
              have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              exact mismatch (L.matchPair 1 3 5 6 6 4 2 1 (by decide)
                (through h13 h46) (through h15 h26) (through h35 h24) rfl (through h36 h14)) h56 h12 (by decide)
          · rcases L.slot 4 5 (by decide) with h45|h45
            · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
              have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
              have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
              exact mismatch (L.matchPair 0 1 4 5 1 2 5 6 (by decide)
                (through h01 h12) (through h04 h15) (through h14 h25) (through h05 h16) (through h15 h26)) h45 h56 (by decide)
            · rcases L.slot 2 3 (by decide) with h23|h23
              · have h05 : r 0 5 = 6 := L.high 1 3 0 5 (by decide) h13
                have h16 : r 1 6 = 6 := L.high 1 3 1 6 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                exact mismatch (L.matchPair 0 5 1 2 1 6 2 3 (by decide)
                  (through h05 h16) (through h01 h12) (through h15 h26) (through h02 h13) (through h25 h36)) h12 h23 (by decide)
              · rcases L.slot 3 4 (by decide) with h34|h34
                · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                  have h46 : r 4 6 = 3 := L.high 5 6 4 6 (by decide) h56
                  have h26 : r 2 6 = 5 := L.high 3 5 2 6 (by decide) h35
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                  have h36 : r 3 6 = 4 := L.high 3 5 3 6 (by decide) h35
                  exact mismatch (L.matchPair 0 6 2 3 6 0 4 3 (by decide)
                    rfl (through h02 h46) (through h26 h04) (through h03 h36) (through h36 h03)) h23 h34 (by decide)
                · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                  have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
                  have h46 : r 4 6 = 3 := L.high 5 6 4 6 (by decide) h56
                  right; right; left
                  constructor
                  · intro i hi
                    have h : i ≤ 5 := by omega
                    interval_cases i
                    · exact h01
                    · exact h12
                    · exact h23
                    · exact h34
                    · exact h45
                    · exact h56
                  intro i hi
                  have h : i ≤ 4 := by omega
                  interval_cases i
                  · exact h02
                  · exact h13
                  · exact h24
                  · exact h35
                  · exact h46
end

section
variable {X : Finset Pt} {D s a b c d : ℝ} {u v : Pt} {p : ℕ → Pt} {m i j : ℕ}

section
namespace MarkedRow
variable (M : MarkedRow X D s p m)
include M

lemma last_color : tint (subPalette X D) p 0 m = m+1 := by
  unfold tint
  rw [M.base,← M.card]
  apply le_antisymm (rank_cap _ _)
  by_contra! h
  exact (lt_irrefl s) (M.top.below (M.top.kept (mem_erase.mpr ⟨M.top.gap.ne,M.top.runner⟩) h).1)

lemma nonflat (H : FlatRow (tint (subPalette X D) p) m i j) : False := by
  have := M.long
  apply M.nonuniform (A := dist (p 0) (p 1)) (B := dist (p 0) (p 2))
  exact ⟨fun k hk => rank_eq (M.bowed.color (by omega) (by omega))
      (M.bowed.color (by omega) (by omega)) ((H.1 k hk).trans (H.1 0 (by omega)).symm),
    fun k hk => rank_eq (M.bowed.color (by omega) (by omega))
      (M.bowed.color (by omega) (by omega)) ((H.2 k hk).trans (H.2 0 (by omega)).symm)⟩

lemma six (h : m=6) : False := by
  subst m
  rcases M.law.six M.last_color with h|h|h|h
  · exact M.nonflat h
  · exact M.nonflat h
  · exact M.nonflat h
  obtain ⟨_,_,_,_,F⟩ := M.colors
  exact F.rigid h

end MarkedRow

theorem Bridge.fifteen (G : Bridge X D s u v) : X.card = 13 ∨ X.card = 15 := by
  obtain ⟨_,H⟩ := G.marked
  have : (smaller X D s).card ≠ 6 := H.six
  have := G.odd_size
  have := G.seventeen
  omega
end
end

section
def Row11111 (r : Pigment) : Prop :=
  r 0 1 = 1 ∧ r 1 2 = 1 ∧ r 2 3 = 1 ∧ r 3 4 = 1 ∧ r 4 5 = 1 ∧
  r 0 2 = 3 ∧ r 1 3 = 2 ∧ r 2 4 = 2 ∧ r 3 5 = 3 ∧
  r 0 3 = 4 ∧ r 1 4 = 3 ∧ r 2 5 = 4 ∧
  r 0 4 = 5 ∧ r 1 5 = 5

def Row12121 (r : Pigment) : Prop :=
  r 0 1 = 1 ∧ r 1 2 = 2 ∧ r 2 3 = 1 ∧ r 3 4 = 2 ∧ r 4 5 = 1 ∧
  r 0 2 = 3 ∧ r 1 3 = 3 ∧ r 2 4 = 3 ∧ r 3 5 = 3 ∧
  r 0 3 = 4 ∧ r 1 4 = 4 ∧ r 2 5 = 4 ∧
  r 0 4 = 5 ∧ r 1 5 = 5

def Row21112 (r : Pigment) : Prop :=
  r 0 1 = 2 ∧ r 1 2 = 1 ∧ r 2 3 = 1 ∧ r 3 4 = 1 ∧ r 4 5 = 2 ∧
  r 0 2 = 3 ∧ r 1 3 = 2 ∧ r 2 4 = 2 ∧ r 3 5 = 3 ∧
  r 0 3 = 4 ∧ r 1 4 = 4 ∧ r 2 5 = 4 ∧
  r 0 4 = 5 ∧ r 1 5 = 5

def Row21212 (r : Pigment) : Prop :=
  r 0 1 = 2 ∧ r 1 2 = 1 ∧ r 2 3 = 2 ∧ r 3 4 = 1 ∧ r 4 5 = 2 ∧
  r 0 2 = 3 ∧ r 1 3 = 3 ∧ r 2 4 = 3 ∧ r 3 5 = 3 ∧
  r 0 3 = 4 ∧ r 1 4 = 4 ∧ r 2 5 = 4 ∧
  r 0 4 = 5 ∧ r 1 5 = 5

set_option maxHeartbeats 9500000 in
set_option maxRecDepth 4000 in

theorem ColorLaw.five {r : Pigment} (L : ColorLaw 5 r) (hend : r 0 5 = 6) :
    FlatRow r 5 1 2 ∨ FlatRow r 5 1 3 ∨ FlatRow r 5 2 3 ∨ RigidRun r 5 ∨
      Row12121 r ∨ Row21212 r ∨ Row11111 r ∨ Row21112 r := by
  rcases L.slot 1 3 (by decide) with h13|h13
  · rcases L.slot 0 2 (by decide) with h02|h02
    · rcases L.slot 3 5 (by decide) with h35|h35
      · rcases L.slot 2 5 (by decide) with h25|h25
        · rcases L.slot 0 3 (by decide) with h03|h03
          · rcases L.slot 0 4 (by decide) with h04|h04
            · rcases L.slot 1 5 (by decide) with h15|h15
              · rcases L.slot 0 5 (by decide) with h05|h05
                · exact ((by decide : 5 ≠ 6) (h05.symm.trans hend)).elim
                · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                  have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h24 : r 2 4 = 2 := L.low 2 4 2 5 (by decide) h25
                  left
                  constructor
                  · intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact h01
                    · exact h12
                    · exact h23
                    · exact h34
                    · exact h45
                  intro i hi
                  have h : i ≤ 3 := by omega
                  interval_cases i
                  · exact h02
                  · exact h13
                  · exact h24
                  · exact h35
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                have h24 : r 2 4 = 2 := L.low 2 4 2 5 (by decide) h25
                exact mismatch (L.matchPair 1 2 0 4 4 3 5 1 (by decide)
                  (through h12 h34) (through h01 h45) (through h02 h35) rfl (through h24 h13)) h04 h15 (by decide)
            · rcases L.slot 1 4 (by decide) with h14|h14
              · rcases L.slot 1 5 (by decide) with h15|h15
                · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                  have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h24 : r 2 4 = 2 := L.low 2 4 2 5 (by decide) h25
                  exact mismatch (L.matchPair 1 2 0 4 4 3 5 1 (by decide)
                    (through h12 h34) (through h01 h45) (through h02 h35) rfl (through h24 h13)) h04 h15 (by decide)
                · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                  have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                  have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                  have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h24 : r 2 4 = 2 := L.low 2 4 2 5 (by decide) h25
                  left
                  constructor
                  · intro i hi
                    have h : i ≤ 4 := by omega
                    interval_cases i
                    · exact h01
                    · exact h12
                    · exact h23
                    · exact h34
                    · exact h45
                  intro i hi
                  have h : i ≤ 3 := by omega
                  interval_cases i
                  · exact h02
                  · exact h13
                  · exact h24
                  · exact h35
              · have h24 : r 2 4 = 2 := L.low 2 4 2 5 (by decide) h25
                have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                exact mismatch (L.matchPair 0 2 1 4 4 2 3 0 (by decide)
                  (through h02 h24) (through h01 h34) (through h12 h23) rfl (through h24 h02)) h14 h03 (by decide)
          · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
            have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
            have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
            have h24 : r 2 4 = 2 := L.low 2 4 2 5 (by decide) h25
            exact mismatch (L.matchPair 1 2 0 3 4 3 5 2 (by decide)
              (through h12 h34) (through h01 h45) (through h02 h35) (through h13 h24) rfl) h03 h25 (by decide)
        · rcases L.slot 1 4 (by decide) with h14|h14
          · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
            have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
            have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
            exact mismatch (L.matchPair 1 3 2 5 5 3 4 1 (by decide)
              (through h13 h35) (through h12 h45) (through h23 h34) rfl (through h35 h13)) h25 h14 (by decide)
          · rcases L.slot 2 4 (by decide) with h24|h24
            · rcases L.slot 0 3 (by decide) with h03|h03
              · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                exact mismatch (L.matchPair 0 2 1 4 4 2 3 0 (by decide)
                  (through h02 h24) (through h01 h34) (through h12 h23) rfl (through h24 h02)) h14 h03 (by decide)
              · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
                have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                left
                constructor
                · intro i hi
                  have h : i ≤ 4 := by omega
                  interval_cases i
                  · exact h01
                  · exact h12
                  · exact h23
                  · exact h34
                  · exact h45
                intro i hi
                have h : i ≤ 3 := by omega
                interval_cases i
                · exact h02
                · exact h13
                · exact h24
                · exact h35
            · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h04 : r 0 4 = 5 := L.high 1 4 0 4 (by decide) h14
              have h15 : r 1 5 = 5 := L.high 2 5 1 5 (by decide) h25
              exact mismatch (L.matchPair 0 1 2 4 1 2 3 5 (by decide)
                (through h01 h12) (through h02 h13) (through h12 h23) (through h04 h15) (through h14 h25)) h24 h35 (by decide)
      · rcases L.slot 4 5 (by decide) with h45|h45
        · rcases L.slot 2 4 (by decide) with h24|h24
          · rcases L.slot 0 3 (by decide) with h03|h03
            · rcases L.slot 0 4 (by decide) with h04|h04
              · have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                exact mismatch (L.matchPair 0 3 4 5 5 3 2 0 (by decide)
                  (through h03 h35) (through h04 h25) (through h34 h23) rfl (through h35 h03)) h45 h02 (by decide)
              · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                exact mismatch (L.matchPair 1 4 0 2 4 1 5 3 (by decide)
                  rfl (through h01 h45) (through h04 h15) (through h12 h34) (through h24 h13)) h02 h35 (by decide)
            · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
              have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
              have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              exact mismatch (L.matchPair 1 2 3 5 4 3 2 0 (by decide)
                (through h12 h34) (through h13 h24) rfl (through h15 h04) (through h25 h03)) h35 h02 (by decide)
          · rcases L.slot 3 4 (by decide) with h34|h34
            · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h14 : r 1 4 = 4 := L.high 2 4 1 4 (by decide) h24
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              exact mismatch (L.matchPair 2 4 1 3 4 2 5 3 (by decide)
                rfl (through h12 h45) (through h14 h25) (through h23 h34) (through h34 h23)) h13 h35 (by decide)
            · rcases L.slot 0 3 (by decide) with h03|h03
              · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                right; right; right; left
                refine ⟨Or.inl ⟨0,by decide,h01,h12,h23,h02,h13,h03⟩,?_⟩
                intro i hi
                have h : i ≤ 3 := by omega
                interval_cases i
                · exact Or.inl ⟨h01,h12,h02⟩
                · exact Or.inl ⟨h12,h23,h13⟩
                · exact Or.inr (Or.inl ⟨h23,h34,h24⟩)
                · exact Or.inr (Or.inr ⟨h34,h45,h35⟩)
              · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h04 : r 0 4 = 5 := L.high 2 4 0 4 (by decide) h24
                have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
                exact mismatch (L.matchPair 1 4 0 3 4 1 5 3 (by decide)
                  rfl (through h01 h45) (through h04 h15) (through h13 h34) (through h34 h13)) h03 h35 (by decide)
        · rcases L.slot 2 4 (by decide) with h24|h24
          · rcases L.slot 0 3 (by decide) with h03|h03
            · rcases L.slot 0 4 (by decide) with h04|h04
              · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                right; right; right; left
                refine ⟨Or.inl ⟨0,by decide,h01,h12,h23,h02,h13,h03⟩,?_⟩
                intro i hi
                have h : i ≤ 3 := by omega
                interval_cases i
                · exact Or.inl ⟨h01,h12,h02⟩
                · exact Or.inl ⟨h12,h23,h13⟩
                · exact Or.inl ⟨h23,h34,h24⟩
                · exact Or.inr (Or.inl ⟨h34,h45,h35⟩)
              · have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                exact mismatch (L.matchPair 0 3 2 5 5 3 4 0 (by decide)
                  (through h03 h35) (through h02 h45) (through h23 h34) rfl (through h35 h03)) h25 h04 (by decide)
            · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
              have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
              have h04 : r 0 4 = 5 := L.high 0 3 0 4 (by decide) h03
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
              exact mismatch (L.matchPair 1 2 4 5 4 3 1 0 (by decide)
                (through h12 h34) rfl (through h24 h13) (through h15 h04) (through h25 h03)) h45 h01 (by decide)
          · rcases L.slot 3 4 (by decide) with h34|h34
            · rcases L.slot 0 3 (by decide) with h03|h03
              · have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h04 : r 0 4 = 5 := L.high 2 4 0 4 (by decide) h24
                exact mismatch (L.matchPair 0 3 2 5 5 3 4 0 (by decide)
                  (through h03 h35) (through h02 h45) (through h23 h34) rfl (through h35 h03)) h25 h04 (by decide)
              · have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h14 : r 1 4 = 4 := L.high 2 4 1 4 (by decide) h24
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                exact mismatch (L.matchPair 1 3 0 2 3 1 4 2 (by decide)
                  rfl (through h01 h34) (through h03 h14) (through h12 h23) (through h23 h12)) h02 h24 (by decide)
            · rcases L.slot 0 3 (by decide) with h03|h03
              · have h04 : r 0 4 = 5 := L.high 2 4 0 4 (by decide) h24
                have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
                have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                exact mismatch (L.matchPair 0 3 4 5 5 3 1 0 (by decide)
                  (through h03 h35) (through h04 h15) (through h34 h13) rfl (through h35 h03)) h45 h01 (by decide)
              · have h04 : r 0 4 = 5 := L.high 2 4 0 4 (by decide) h24
                have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
                have h01 : r 0 1 = 1 := L.low 0 1 0 2 (by decide) h02
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 2 4 1 4 (by decide) h24
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                exact mismatch (L.matchPair 0 4 1 3 1 5 2 4 (by decide)
                  (through h04 h15) (through h01 h12) (through h14 h25) (through h03 h14) (through h34 h45)) h13 h24 (by decide)
    · rcases L.slot 0 1 (by decide) with h01|h01
      · rcases L.slot 3 5 (by decide) with h35|h35
        · rcases L.slot 2 5 (by decide) with h25|h25
          · rcases L.slot 1 5 (by decide) with h15|h15
            · have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              exact mismatch (L.matchPair 0 2 3 5 5 2 1 0 (by decide)
                (through h02 h25) (through h03 h15) (through h23 h12) rfl (through h25 h02)) h35 h01 (by decide)
            · have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
              have h24 : r 2 4 = 2 := L.low 2 4 2 5 (by decide) h25
              exact mismatch (L.matchPair 1 4 0 2 4 1 5 3 (by decide)
                rfl (through h01 h45) (through h04 h15) (through h12 h34) (through h24 h13)) h02 h35 (by decide)
          · have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
            have h15 : r 1 5 = 5 := L.high 2 5 1 5 (by decide) h25
            have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
            have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
            have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
            exact mismatch (L.matchPair 0 4 3 5 5 1 2 0 (by decide)
              (through h04 h15) (through h03 h25) (through h34 h12) rfl (through h45 h01)) h35 h02 (by decide)
        · rcases L.slot 2 4 (by decide) with h24|h24
          · rcases L.slot 4 5 (by decide) with h45|h45
            · rcases L.slot 1 4 (by decide) with h14|h14
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
                have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
                right; right; right; right; right; right; left
                exact ⟨h01,h12,h23,h34,h45,h02,h13,h24,h35,h03,h14,h25,h04,h15⟩
              · have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                exact mismatch (L.matchPair 1 3 0 2 3 1 4 2 (by decide)
                  rfl (through h01 h34) (through h03 h14) (through h12 h23) (through h23 h12)) h02 h24 (by decide)
            · have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
              have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
              exact mismatch (L.matchPair 0 2 4 5 5 3 1 0 (by decide)
                (through h02 h35) (through h04 h15) (through h24 h13) rfl (through h25 h03)) h45 h01 (by decide)
          · have h14 : r 1 4 = 4 := L.high 2 4 1 4 (by decide) h24
            have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
            have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
            have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
            have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
            have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
            exact mismatch (L.matchPair 1 4 0 2 2 5 1 3 (by decide)
              (through h14 h25) (through h01 h12) (through h04 h15) (through h12 h23) (through h24 h35)) h02 h13 (by decide)
      · rcases L.slot 3 5 (by decide) with h35|h35
        · rcases L.slot 1 4 (by decide) with h14|h14
          · rcases L.slot 1 5 (by decide) with h15|h15
            · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h24 : r 2 4 = 2 := L.low 2 4 1 4 (by decide) h14
              right; right; right; left
              refine ⟨Or.inl ⟨1,by decide,h12,h23,h34,h13,h24,h14⟩,?_⟩
              intro i hi
              have h : i ≤ 3 := by omega
              interval_cases i
              · exact Or.inr (Or.inr ⟨h01,h12,h02⟩)
              · exact Or.inl ⟨h12,h23,h13⟩
              · exact Or.inl ⟨h23,h34,h24⟩
              · exact Or.inl ⟨h34,h45,h35⟩
            · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
              exact mismatch (L.matchPair 1 2 0 3 3 4 1 5 (by decide)
                (through h12 h34) (through h01 h13) (through h02 h14) (through h13 h35) (through h23 h45)) h03 h15 (by decide)
          · rcases L.slot 2 4 (by decide) with h24|h24
            · have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
              have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
              have h15 : r 1 5 = 5 := L.high 1 4 1 5 (by decide) h14
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              exact mismatch (L.matchPair 3 4 0 2 4 5 1 3 (by decide)
                (through h34 h45) (through h03 h14) (through h04 h15) (through h23 h34) (through h24 h35)) h02 h13 (by decide)
            · have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
              have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
              have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
              have h34 : r 3 4 = 1 := L.low 3 4 3 5 (by decide) h35
              exact mismatch (L.matchPair 0 2 3 4 4 2 1 0 (by decide)
                (through h02 h24) (through h03 h14) (through h23 h12) rfl (through h24 h02)) h34 h01 (by decide)
        · rcases L.slot 4 5 (by decide) with h45|h45
          · rcases L.slot 2 4 (by decide) with h24|h24
            · have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
              have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
              exact mismatch (L.matchPair 0 2 4 5 5 3 1 0 (by decide)
                (through h02 h35) (through h04 h15) (through h24 h13) rfl (through h25 h03)) h45 h01 (by decide)
            · rcases L.slot 3 4 (by decide) with h34|h34
              · have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
                have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
                have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                exact mismatch (L.matchPair 0 3 4 5 5 2 1 0 (by decide)
                  (through h03 h25) (through h04 h15) (through h34 h12) rfl (through h35 h02)) h45 h01 (by decide)
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 2 4 1 4 (by decide) h24
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                right; right; right; left
                refine ⟨Or.inr ⟨1,2,3,4,5,by decide,h12,h23,h34,h45,h13,h24,h35,h14,h25⟩,?_⟩
                intro i hi
                have h : i ≤ 3 := by omega
                interval_cases i
                · exact Or.inr (Or.inr ⟨h01,h12,h02⟩)
                · exact Or.inl ⟨h12,h23,h13⟩
                · exact Or.inr (Or.inl ⟨h23,h34,h24⟩)
                · exact Or.inr (Or.inr ⟨h34,h45,h35⟩)
          · rcases L.slot 2 4 (by decide) with h24|h24
            · rcases L.slot 1 4 (by decide) with h14|h14
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                right; right; right; left
                refine ⟨Or.inl ⟨1,by decide,h12,h23,h34,h13,h24,h14⟩,?_⟩
                intro i hi
                have h : i ≤ 3 := by omega
                interval_cases i
                · exact Or.inr (Or.inr ⟨h01,h12,h02⟩)
                · exact Or.inl ⟨h12,h23,h13⟩
                · exact Or.inl ⟨h23,h34,h24⟩
                · exact Or.inr (Or.inl ⟨h34,h45,h35⟩)
              · have h12 : r 1 2 = 1 := L.low 1 2 1 3 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 1 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
                have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
                right; right; right; right; right; right; right
                exact ⟨h01,h12,h23,h34,h45,h02,h13,h24,h35,h03,h14,h25,h04,h15⟩
            · have h15 : r 1 5 = 5 := L.high 3 5 1 5 (by decide) h35
              have h04 : r 0 4 = 5 := L.high 0 2 0 4 (by decide) h02
              have h03 : r 0 3 = 4 := L.high 0 2 0 3 (by decide) h02
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              exact mismatch (L.matchPair 0 5 1 3 5 0 4 2 (by decide)
                rfl (through h01 h45) (through h15 h04) (through h03 h25) (through h35 h02)) h13 h24 (by decide)
  · rcases L.slot 0 1 (by decide) with h01|h01
    · rcases L.slot 2 3 (by decide) with h23|h23
      · rcases L.slot 2 4 (by decide) with h24|h24
        · rcases L.slot 3 5 (by decide) with h35|h35
          · rcases L.slot 0 2 (by decide) with h02|h02
            · have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
              have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              exact mismatch (L.matchPair 3 4 0 2 4 5 1 3 (by decide)
                (through h34 h45) (through h03 h14) (through h04 h15) (through h23 h34) (through h24 h35)) h02 h13 (by decide)
            · rcases L.slot 1 2 (by decide) with h12|h12
              · have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                exact mismatch (L.matchPair 1 3 0 2 3 1 4 2 (by decide)
                  rfl (through h01 h34) (through h03 h14) (through h12 h23) (through h23 h12)) h02 h24 (by decide)
              · rcases L.slot 2 5 (by decide) with h25|h25
                · have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                  have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  right; right; right; left
                  refine ⟨Or.inl ⟨2,by decide,h23,h34,h45,h24,h35,h25⟩,?_⟩
                  intro i hi
                  have h : i ≤ 3 := by omega
                  interval_cases i
                  · exact Or.inr (Or.inl ⟨h01,h12,h02⟩)
                  · exact Or.inr (Or.inr ⟨h12,h23,h13⟩)
                  · exact Or.inl ⟨h23,h34,h24⟩
                  · exact Or.inl ⟨h34,h45,h35⟩
                · have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  exact mismatch (L.matchPair 1 4 0 2 4 1 5 2 (by decide)
                    rfl (through h01 h45) (through h04 h15) (through h12 h24) (through h24 h12)) h02 h25 (by decide)
          · rcases L.slot 4 5 (by decide) with h45|h45
            · rcases L.slot 1 2 (by decide) with h12|h12
              · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                exact mismatch (L.matchPair 0 4 1 3 1 5 2 4 (by decide)
                  (through h04 h15) (through h01 h12) (through h14 h25) (through h03 h14) (through h34 h45)) h13 h24 (by decide)
              · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                exact mismatch (L.matchPair 1 3 4 5 5 3 2 1 (by decide)
                  (through h13 h35) (through h14 h25) (through h34 h23) rfl (through h35 h13)) h45 h12 (by decide)
            · rcases L.slot 1 2 (by decide) with h12|h12
              · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                exact mismatch (L.matchPair 1 3 4 5 5 3 2 1 (by decide)
                  (through h13 h35) (through h14 h25) (through h34 h23) rfl (through h35 h13)) h45 h12 (by decide)
              · have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                right; right; right; left
                refine ⟨Or.inr ⟨4,3,2,1,0,by decide,h34,h23,h12,h01,h24,h13,h02,h14,h03⟩,?_⟩
                intro i hi
                have h : i ≤ 3 := by omega
                interval_cases i
                · exact Or.inr (Or.inl ⟨h01,h12,h02⟩)
                · exact Or.inr (Or.inr ⟨h12,h23,h13⟩)
                · exact Or.inl ⟨h23,h34,h24⟩
                · exact Or.inr (Or.inl ⟨h34,h45,h35⟩)
        · rcases L.slot 3 4 (by decide) with h34|h34
          · rcases L.slot 1 2 (by decide) with h12|h12
            · rcases L.slot 0 2 (by decide) with h02|h02
              · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                exact mismatch (L.matchPair 1 3 0 2 3 1 4 2 (by decide)
                  rfl (through h01 h34) (through h03 h14) (through h12 h23) (through h23 h12)) h02 h24 (by decide)
              · rcases L.slot 4 5 (by decide) with h45|h45
                · rcases L.slot 3 5 (by decide) with h35|h35
                  · have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                    have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                    have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                    have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                    exact mismatch (L.matchPair 1 2 3 5 4 3 2 0 (by decide)
                      (through h12 h34) (through h13 h24) rfl (through h15 h04) (through h25 h03)) h35 h02 (by decide)
                  · right; left
                    constructor
                    · intro i hi
                      have h : i ≤ 4 := by omega
                      interval_cases i
                      · exact h01
                      · exact h12
                      · exact h23
                      · exact h34
                      · exact h45
                    intro i hi
                    have h : i ≤ 3 := by omega
                    interval_cases i
                    · exact h02
                    · exact h13
                    · exact h24
                    · exact h35
                · have h35 : r 3 5 = 3 := L.high 4 5 3 5 (by decide) h45
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                  have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                  exact mismatch (L.matchPair 0 2 4 5 5 3 1 0 (by decide)
                    (through h02 h35) (through h04 h15) (through h24 h13) rfl (through h25 h03)) h45 h01 (by decide)
            · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
              exact mismatch (L.matchPair 0 4 1 2 4 0 3 2 (by decide)
                rfl (through h01 h34) (through h14 h03) (through h02 h24) (through h24 h02)) h12 h23 (by decide)
          · rcases L.slot 0 2 (by decide) with h02|h02
            · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
              have h12 : r 1 2 = 1 := L.low 1 2 0 2 (by decide) h02
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
              exact mismatch (L.matchPair 1 4 0 2 2 5 1 3 (by decide)
                (through h14 h25) (through h01 h12) (through h04 h15) (through h12 h23) (through h24 h35)) h02 h13 (by decide)
            · rcases L.slot 1 2 (by decide) with h12|h12
              · have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                exact mismatch (L.matchPair 0 2 3 4 5 3 2 1 (by decide)
                  (through h02 h35) (through h03 h25) rfl (through h04 h15) (through h24 h13)) h34 h12 (by decide)
              · rcases L.slot 4 5 (by decide) with h45|h45
                · have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
                  have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                  have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                  have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  right; right; right; right; left
                  exact ⟨h01,h12,h23,h34,h45,h02,h13,h24,h35,h03,h14,h25,h04,h15⟩
                · have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
                  have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                  have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                  have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                  have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                  exact mismatch (L.matchPair 0 2 4 5 5 3 1 0 (by decide)
                    (through h02 h35) (through h04 h15) (through h24 h13) rfl (through h25 h03)) h45 h01 (by decide)
      · rcases L.slot 3 4 (by decide) with h34|h34
        · rcases L.slot 1 2 (by decide) with h12|h12
          · rcases L.slot 0 2 (by decide) with h02|h02
            · rcases L.slot 3 5 (by decide) with h35|h35
              · have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                right; right; right; left
                refine ⟨Or.inr ⟨0,1,2,3,4,by decide,h01,h12,h23,h34,h02,h13,h24,h03,h14⟩,?_⟩
                intro i hi
                have h : i ≤ 3 := by omega
                interval_cases i
                · exact Or.inl ⟨h01,h12,h02⟩
                · exact Or.inr (Or.inl ⟨h12,h23,h13⟩)
                · exact Or.inr (Or.inr ⟨h23,h34,h24⟩)
                · exact Or.inl ⟨h34,h45,h35⟩
              · have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 2 3 2 5 (by decide) h23
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                exact mismatch (L.matchPair 1 2 3 5 4 3 2 0 (by decide)
                  (through h12 h34) (through h13 h24) rfl (through h15 h04) (through h25 h03)) h35 h02 (by decide)
            · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
              exact mismatch (L.matchPair 0 4 1 2 4 0 3 2 (by decide)
                rfl (through h01 h34) (through h14 h03) (through h02 h24) (through h24 h02)) h12 h23 (by decide)
          · rcases L.slot 4 5 (by decide) with h45|h45
            · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
              have h25 : r 2 5 = 4 := L.high 2 3 2 5 (by decide) h23
              exact mismatch (L.matchPair 3 4 0 1 4 5 1 2 (by decide)
                (through h34 h45) (through h03 h14) (through h04 h15) (through h13 h24) (through h14 h25)) h01 h12 (by decide)
            · have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
              have h35 : r 3 5 = 3 := L.high 4 5 3 5 (by decide) h45
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
              have h25 : r 2 5 = 4 := L.high 2 3 2 5 (by decide) h23
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              exact mismatch (L.matchPair 0 2 4 5 5 3 1 0 (by decide)
                (through h02 h35) (through h04 h15) (through h24 h13) rfl (through h25 h03)) h45 h01 (by decide)
        · rcases L.slot 1 2 (by decide) with h12|h12
          · rcases L.slot 4 5 (by decide) with h45|h45
            · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h25 : r 2 5 = 4 := L.high 2 3 2 5 (by decide) h23
              exact mismatch (L.matchPair 0 1 3 4 1 2 4 5 (by decide)
                (through h01 h12) (through h03 h14) (through h13 h24) (through h04 h15) (through h14 h25)) h34 h45 (by decide)
            · have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h25 : r 2 5 = 4 := L.high 2 3 2 5 (by decide) h23
              exact mismatch (L.matchPair 1 3 4 5 5 3 2 1 (by decide)
                (through h13 h35) (through h14 h25) (through h34 h23) rfl (through h35 h13)) h45 h12 (by decide)
          · have h02 : r 0 2 = 3 := L.high 1 2 0 2 (by decide) h12
            have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
            have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
            have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
            exact mismatch (L.matchPair 0 2 3 4 4 2 1 0 (by decide)
              (through h02 h24) (through h03 h14) (through h23 h12) rfl (through h24 h02)) h34 h01 (by decide)
    · rcases L.slot 1 2 (by decide) with h12|h12
      · rcases L.slot 3 4 (by decide) with h34|h34
        · rcases L.slot 2 4 (by decide) with h24|h24
          · rcases L.slot 3 5 (by decide) with h35|h35
            · rcases L.slot 2 5 (by decide) with h25|h25
              · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                exact mismatch (L.matchPair 0 2 1 5 5 2 3 0 (by decide)
                  (through h02 h25) (through h01 h35) (through h12 h23) rfl (through h25 h02)) h15 h03 (by decide)
              · have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h23 : r 2 3 = 1 := L.low 2 3 2 4 (by decide) h24
                exact mismatch (L.matchPair 2 4 1 3 4 2 5 3 (by decide)
                  rfl (through h12 h45) (through h14 h25) (through h23 h34) (through h34 h23)) h13 h35 (by decide)
            · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
              have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              exact mismatch (L.matchPair 0 3 2 4 5 2 3 1 (by decide)
                (through h03 h25) (through h02 h35) rfl (through h04 h15) (through h34 h12)) h24 h13 (by decide)
          · rcases L.slot 2 3 (by decide) with h23|h23
            · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              exact mismatch (L.matchPair 0 2 3 4 4 2 1 0 (by decide)
                (through h02 h24) (through h03 h14) (through h23 h12) rfl (through h24 h02)) h34 h01 (by decide)
            · rcases L.slot 4 5 (by decide) with h45|h45
              · have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                exact mismatch (L.matchPair 1 2 4 5 4 3 1 0 (by decide)
                  (through h12 h34) rfl (through h24 h13) (through h15 h04) (through h25 h03)) h45 h01 (by decide)
              · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                have h35 : r 3 5 = 3 := L.high 4 5 3 5 (by decide) h45
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 2 4 2 5 (by decide) h24
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                right; right; right; right; right; left
                exact ⟨h01,h12,h23,h34,h45,h02,h13,h24,h35,h03,h14,h25,h04,h15⟩
        · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
          have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
          have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
          have h25 : r 2 5 = 4 := L.high 3 4 2 5 (by decide) h34
          have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
          have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
          have h24 : r 2 4 = 3 := L.high 3 4 2 4 (by decide) h34
          exact mismatch (L.matchPair 0 2 3 4 5 3 2 1 (by decide)
            (through h02 h35) (through h03 h25) rfl (through h04 h15) (through h24 h13)) h34 h12 (by decide)
      · rcases L.slot 2 3 (by decide) with h23|h23
        · rcases L.slot 2 4 (by decide) with h24|h24
          · rcases L.slot 3 5 (by decide) with h35|h35
            · rcases L.slot 2 5 (by decide) with h25|h25
              · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                exact mismatch (L.matchPair 0 2 4 5 5 2 1 0 (by decide)
                  (through h02 h25) (through h04 h15) (through h24 h12) rfl (through h25 h02)) h45 h01 (by decide)
              · have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                have h45 : r 4 5 = 1 := L.low 4 5 3 5 (by decide) h35
                exact mismatch (L.matchPair 0 4 1 3 1 5 2 4 (by decide)
                  (through h04 h15) (through h01 h12) (through h14 h25) (through h03 h14) (through h34 h45)) h13 h24 (by decide)
            · rcases L.slot 4 5 (by decide) with h45|h45
              · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                exact mismatch (L.matchPair 1 3 4 5 5 3 2 1 (by decide)
                  (through h13 h35) (through h14 h25) (through h34 h23) rfl (through h35 h13)) h45 h12 (by decide)
              · have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
                have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
                have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
                have h25 : r 2 5 = 4 := L.high 3 5 2 5 (by decide) h35
                have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
                have h34 : r 3 4 = 1 := L.low 3 4 2 4 (by decide) h24
                exact mismatch (L.matchPair 0 5 1 2 5 0 4 3 (by decide)
                  rfl (through h01 h45) (through h15 h04) (through h02 h35) (through h25 h03)) h12 h34 (by decide)
          · rcases L.slot 3 4 (by decide) with h34|h34
            · have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
              exact mismatch (L.matchPair 0 3 1 2 1 4 2 3 (by decide)
                (through h03 h14) (through h01 h12) (through h13 h24) (through h02 h13) (through h23 h34)) h12 h23 (by decide)
            · have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
              exact mismatch (L.matchPair 0 4 1 2 4 0 3 2 (by decide)
                rfl (through h01 h34) (through h14 h03) (through h02 h24) (through h24 h02)) h12 h23 (by decide)
        · rcases L.slot 3 4 (by decide) with h34|h34
          · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
            have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
            have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
            have h14 : r 1 4 = 4 := L.high 1 3 1 4 (by decide) h13
            exact mismatch (L.matchPair 0 2 3 4 4 2 1 0 (by decide)
              (through h02 h24) (through h03 h14) (through h23 h12) rfl (through h24 h02)) h34 h01 (by decide)
          · rcases L.slot 4 5 (by decide) with h45|h45
            · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
              have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
              have h04 : r 0 4 = 5 := L.high 1 3 0 4 (by decide) h13
              have h15 : r 1 5 = 5 := L.high 1 3 1 5 (by decide) h13
              have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
              have h25 : r 2 5 = 4 := L.high 2 3 2 5 (by decide) h23
              have h03 : r 0 3 = 4 := L.high 1 3 0 3 (by decide) h13
              exact mismatch (L.matchPair 0 2 4 5 5 3 1 0 (by decide)
                (through h02 h35) (through h04 h15) (through h24 h13) rfl (through h25 h03)) h45 h01 (by decide)
            · have h02 : r 0 2 = 3 := L.high 0 1 0 2 (by decide) h01
              have h24 : r 2 4 = 3 := L.high 2 3 2 4 (by decide) h23
              have h35 : r 3 5 = 3 := L.high 3 4 3 5 (by decide) h34
              right; right; left
              constructor
              · intro i hi
                have h : i ≤ 4 := by omega
                interval_cases i
                · exact h01
                · exact h12
                · exact h23
                · exact h34
                · exact h45
              intro i hi
              have h : i ≤ 3 := by omega
              interval_cases i
              · exact h02
              · exact h13
              · exact h24
              · exact h35
end

end
end Erdos132.First
