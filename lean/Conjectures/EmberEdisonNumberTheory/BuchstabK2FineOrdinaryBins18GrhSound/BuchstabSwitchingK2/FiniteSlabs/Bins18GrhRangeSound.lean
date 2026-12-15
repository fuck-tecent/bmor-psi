import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhSound.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhBoxSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh8
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh4
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh1

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas. Adapted for Goldbach Proofs.
Source BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean, release/v3.0.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

lemma checkGrh18Range_sound {stepInv jStart eHi omHi em2Hi em2Lo : ℕ}
    (hPsi : PsiSchoenfeldBound19)
    (hc : GrhStepConsts36 stepInv eHi omHi em2Hi em2Lo)
    (hjStart : 19 * stepInv + 1 ≤ jStart) :
    ∀ (rem j0 : ℕ) (evPrev emu : Sci36),
      1 ≤ j0 →
      Real.exp (binLo stepInv j0) ≤ sci36Val evPrev →
      Real.exp (-(binLo stepInv j0 / 2)) ≤ sci36Val emu →
      checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo rem j0 evPrev emu = true →
      ∀ j, jStart ≤ j → j0 ≤ j → j < j0 + rem →
        PrimeBin18Valid stepInv j (bins18For stepInv j)
  | 0, _, _, _, _, _, _, _, _, _, hj1, hj2 => by lia
  | rem + 1, j0, evPrev, emu, hj0, hEvPrev, hEmu, hchk, j, hjs, hj1, hj2 => by
    unfold checkGrh18Range at hchk
    have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hc.hstep
    have hhi_eq : binHi stepInv j0 = binLo stepInv j0 + 1 / (stepInv : ℝ) := by
      unfold binHi binLo
      have : (j0 : ℝ) = ((j0 - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hj0, Nat.cast_one]; ring
      rw [this, add_div]
    have hEv : Real.exp (binHi stepInv j0) ≤ sci36Val (stepEv36 eHi evPrev) := by
      rw [hhi_eq]; exact stepEv36_le hEvPrev hc.hE
    have hEmv : Real.exp (-(binHi stepInv j0 / 2)) ≤ sci36Val (stepEm36 em2Hi emu) := by
      have heq : -(binHi stepInv j0 / 2) = -(binLo stepInv j0 / 2) + -(1 / (2 * (stepInv : ℝ))) := by
        rw [hhi_eq]; field_simp [hsR.ne']; ring
      rw [heq]; exact stepEm36_le hEmu hc.hEmHi
    have hlo_next : binLo stepInv (j0 + 1) = binHi stepInv j0 := by
      unfold binLo binHi; simp
    dsimp only at hchk
    by_cases hge : jStart ≤ j0
    · have hgeb : Nat.ble jStart j0 = true := Nat.ble_eq.mpr hge
      rw [hgeb] at hchk
      simp only [↓reduceIte] at hchk
      split_ifs at hchk with hbox
      · rcases eq_or_lt_of_le hj1 with rfl | hlt
        · have hlo19 : 19 ≤ binLo stepInv j0 := by
            unfold binLo; rw [le_div_iff₀ hsR]
            exact_mod_cast (show 19 * stepInv ≤ j0 - 1 by lia)
          exact checkGrh18Box_sound hPsi hc hlo19 hEv hEmu hEmv hbox
        · exact checkGrh18Range_sound hPsi hc hjStart rem (j0 + 1)
            (stepEv36 eHi evPrev) (stepEm36 em2Hi emu) (by lia)
            (by rwa [hlo_next]) (by rwa [hlo_next]) hchk j hjs hlt (by lia)
    · have hgeb : Nat.ble jStart j0 = false := by
        cases h : Nat.ble jStart j0
        · rfl
        · exact False.elim (hge (Nat.ble_eq.mp h))
      rw [hgeb] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hlt : j0 < j := by lia
      exact checkGrh18Range_sound hPsi hc hjStart rem (j0 + 1)
        (stepEv36 eHi evPrev) (stepEm36 em2Hi emu) (by lia)
        (by rwa [hlo_next]) (by rwa [hlo_next]) hchk j hjs hlt (by lia)

lemma initSci36_val : sci36Val initSci36 = 1 := by
  unfold sci36Val initSci36 M36
  norm_num

lemma bins18_grh_valid_of_range {stepInv jStart jEnd eHi omHi em2Hi em2Lo : ℕ}
    (hPsi : PsiSchoenfeldBound19)
    (hc : GrhStepConsts36 stepInv eHi omHi em2Hi em2Lo)
    (hjStart : 19 * stepInv + 1 ≤ jStart)
    (hchk : checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo jEnd 1 initSci36 initSci36 = true) :
    ∀ j, jStart ≤ j → j ≤ jEnd → PrimeBin18Valid stepInv j (bins18For stepInv j) := by
  intro j hjs hje
  have hlo1 : binLo stepInv 1 = 0 := by unfold binLo; simp
  exact checkGrh18Range_sound hPsi hc hjStart jEnd 1 initSci36 initSci36 le_rfl
    (by rw [hlo1, Real.exp_zero, initSci36_val])
    (by rw [hlo1, zero_div, neg_zero, Real.exp_zero, initSci36_val])
    hchk j hjs (by lia) (by lia)

/-- The 539 bins whose lower log endpoint is at least 19, under the upstream GRH premise. -/
theorem bins18_grh_tail_valid_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) :
    (∀ j, 153 ≤ j → j ≤ 174 → PrimeBin18Valid 8 j (bins18For 8 j)) ∧
    (∀ j, 77 ≤ j → j ≤ 132 → PrimeBin18Valid 4 j (bins18For 4 j)) ∧
    (∀ j, 39 ≤ j → j ≤ 170 → PrimeBin18Valid 2 j (bins18For 2 j)) ∧
    (∀ j, 20 ≤ j → j ≤ 348 → PrimeBin18Valid 1 j (bins18For 1 j)) := by
  have hPsi : PsiSchoenfeldBound19 := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bins18_grh_valid_of_range (stepInv := 8) hPsi consts36_8 (by decide) check_bins18_grh_8
  · exact bins18_grh_valid_of_range (stepInv := 4) hPsi consts36_4 (by decide) check_bins18_grh_4
  · exact bins18_grh_valid_of_range (stepInv := 2) hPsi consts36_2 (by decide) check_bins18_grh_2
  · exact bins18_grh_valid_of_range (stepInv := 1) hPsi consts36_1 (by decide) check_bins18_grh_1


end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
