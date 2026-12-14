import Conjectures.EmberEdisonNumberTheory.BuchstabGridBounds.BuchstabGridProof

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9
Adapted for Goldbach Proofs.
-/

namespace OnePlusA.Numerics

theorem FCell_sound {i : Nat} (hi : 0 < i) (hiN : i < gridN) {s : ℝ}
    (hs1 : gridS i ≤ s) (hs2 : s ≤ gridS (i + 1)) :
    (FCellLoNat i : ℝ) / (scaleS : ℝ) ≤ buchstabF cBuchstab s ∧
    buchstabF cBuchstab s ≤ (FCellHiNat i : ℝ) / (scaleS : ℝ) := by
  exact BuchstabGridProof.FCell_sound_aux hi hiN hs1 hs2

theorem fCell_sound {i : Nat} (hi : 0 < i) (hiN : i < gridN) {s : ℝ}
    (hs1 : gridS i ≤ s) (hs2 : s ≤ gridS (i + 1)) :
    (fCellLoNat i : ℝ) / (scaleS : ℝ) ≤ buchstabf cBuchstab s ∧
    buchstabf cBuchstab s ≤ (fCellHiNat i : ℝ) / (scaleS : ℝ) := by
  exact BuchstabGridProof.fCell_sound_aux hi hiN hs1 hs2

theorem wCell_sound {i : Nat} (hiM : gridM ≤ i) (hiN : i < gridN) {u : ℝ}
    (hu1 : gridS i ≤ u) (hu2 : u ≤ gridS (i + 1)) (hgt1 : 1 < u) :
    (wCellLoNat i : ℝ) / (scaleS : ℝ) ≤ buchstabW u ∧
    buchstabW u ≤ (wCellHiNat i : ℝ) / (scaleS : ℝ) := by
  exact BuchstabGridProof.wCell_sound_aux hiM hiN hu1 hu2 hgt1

theorem F_tail_nine {s : ℝ} (hs : 9 ≤ s) :
    buchstabF cBuchstab s ≤ (1000148 / 1000000 : ℝ) := by
  exact BuchstabGridProof.F_tail_nine_aux hs

theorem f_tail_nine {s : ℝ} (hs : 9 ≤ s) :
    (999882 / 1000000 : ℝ) ≤ buchstabf cBuchstab s := by
  exact BuchstabGridProof.f_tail_nine_aux hs

theorem buchstabW_tail_eight {u : ℝ} (hu : 8 ≤ u) :
    (561053 / 1000000 : ℝ) ≤ buchstabW u ∧ buchstabW u ≤ (561867 / 1000000 : ℝ) := by
  exact BuchstabGridProof.buchstabW_tail_eight_aux hu

end OnePlusA.Numerics
