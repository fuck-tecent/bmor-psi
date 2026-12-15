import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCount
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallPrimeExtraction
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallMassLoop
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallSurvivalLoop

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

private lemma checkSmallBin_sound {pm stepInv stride j : ℕ} {b : PrimeBin18}
    (hpm : ∀ k < SMALL_MASK_W, pm.testBit k = decide (2 * (1 + k) + 1).Prime)
    (hs : 0 < stepInv) (hprod : stepInv * stride = 16)
    (hj160 : j * stride ≤ 160)
    (hchk : checkSmallBin pm stride j b = true) :
    PrimeBin18Valid stepInv j b := by
  have hj304 : j * stride ≤ 304 := by lia
  have hbin := bin_eps16_eq hs hprod hj304
  set A := eps16 ((j - 1) * stride)
  set B := eps16 (j * stride)
  have hjm : (j - 1) * stride ≤ j * stride := Nat.mul_le_mul_right stride (Nat.sub_le j 1)
  have hA1 : 1 ≤ A := eps16_ge_one (hjm.trans hj304)
  have hAB : A ≤ B := eps16_mono_le hjm hj304
  have hB22 : B ≤ 22026 := by
    have := eps16_mono_le hj160 (by decide : 160 ≤ 304)
    rwa [eps16_160_eq] at this
  have hps := extractPrimes_spec hpm hA1 hAB hB22
  set ps := extractPrimes pm ((A + 1) / 2) ((B + 1) / 2)
  set smallP := ps.filter (fun p => Nat.ble p 8191)
  set restP := ps.filter (fun p => Nat.blt 8191 p)
  unfold checkSmallBin at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hsmall_eq, hcnt⟩, hmassNN⟩, hmass⟩, hsurvPos⟩, hsurv⟩
  have hsmall_nd : smallP.Nodup := hps.1.filter _
  have hrest_nd : restP.Nodup := hps.1.filter _
  have hsdiff : oddPrimesIoc A B \ b.smallPrimes.toFinset = restP.toFinset := by
    rw [hsmall_eq, ← hps.2]
    ext p
    simp only [Finset.mem_sdiff, List.mem_toFinset, restP, List.mem_filter,
      Nat.ble_eq, Nat.blt]
    constructor
    · rintro ⟨hp, hnot⟩
      refine ⟨hp, ?_⟩
      by_contra hle
      exact hnot ⟨hp, by lia⟩
    · rintro ⟨hp, hgt⟩
      exact ⟨hp, fun h => by lia⟩
  have hall3 : ∀ p ∈ ps, 3 ≤ p := by
    intro p hp
    have hm : p ∈ oddPrimesIoc A B := by rw [← hps.2]; exact List.mem_toFinset.mpr hp
    simp only [oddPrimesIoc, Finset.mem_filter] at hm
    lia
  have hrest3 : ∀ p ∈ restP, 1 < p := fun p hp => by
    have := hall3 p (List.mem_of_mem_filter hp); lia
  refine ⟨?_, ?_, ?_, ?_, hmassNN, by lia, ?_⟩
  · rw [hsmall_eq]; exact hsmall_nd
  · intro p hp
    rw [hbin, ← hps.2, List.mem_toFinset]
    rw [hsmall_eq] at hp
    exact List.mem_of_mem_filter hp
  · rw [hbin, hsdiff, List.toFinset_card_of_nodup hrest_nd]
    exact checkSciCount18_sound hcnt
  · rw [hbin, hsdiff]
    have hrm := restMass28Loop_sound restP 0 hrest_nd hrest3
    simp only [Nat.cast_zero, zero_div, zero_add] at hrm
    have hmR : ((restMass28Loop restP 0 : ℕ) : ℝ) ≤ (b.restMassHi : ℝ) := by exact_mod_cast hmass
    exact hrm.trans (div_le_div_of_nonneg_right hmR S28_real_pos.le)
  · unfold oddPrimeBinSurvival
    rw [hbin, ← hps.2]
    have hsv := surv28Loop_sound ps S28Nat hps.1 hall3
    have hS28_eq : ((S28Nat : ℕ) : ℝ) = (S28 : ℝ) := by unfold S28Nat S28; norm_num
    rw [hS28_eq, div_self S28_real_pos.ne', one_mul] at hsv
    have hsR : (b.survLo18 : ℝ) ≤ ((surv28Loop ps S28Nat : ℕ) : ℝ) := by exact_mod_cast hsurv
    exact (div_le_div_of_nonneg_right hsR S28_real_pos.le).trans hsv

lemma bins18_small_valid_of_range {pm stepInv stride n : ℕ}
    (hpm : ∀ k < SMALL_MASK_W, pm.testBit k = decide (2 * (1 + k) + 1).Prime)
    (hs : 0 < stepInv) (hprod : stepInv * stride = 16) (hn : n * stride ≤ 160)
    (hchk : checkSmallRange pm stepInv stride n 1 = true) :
    ∀ j, 1 ≤ j → j ≤ n → PrimeBin18Valid stepInv j (bins18For stepInv j) := by
  intro j hj1 hjn
  have hb := checkSmallRange_spec pm stepInv stride n 1 hchk j hj1 (by lia)
  exact checkSmallBin_sound hpm hs hprod (by nlinarith) hb

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
