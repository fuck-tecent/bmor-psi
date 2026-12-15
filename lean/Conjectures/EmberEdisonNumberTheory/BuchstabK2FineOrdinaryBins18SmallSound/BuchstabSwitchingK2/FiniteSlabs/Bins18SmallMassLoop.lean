import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCount

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

lemma restMass28Loop_sound :
    ∀ (ps : List ℕ) (acc : ℕ), ps.Nodup → (∀ p ∈ ps, 1 < p) →
      (acc : ℝ) / (S28 : ℝ) + ∑ p ∈ ps.toFinset, (1 : ℝ) / ((p : ℝ) - 1) ≤
        (restMass28Loop ps acc : ℝ) / (S28 : ℝ)
  | [], acc, _, _ => by simp [restMass28Loop]
  | p :: ps, acc, hnd, hgt => by
    rw [List.nodup_cons] at hnd
    have hp1 : 1 < p := hgt p List.mem_cons_self
    have hps_gt : ∀ q ∈ ps, 1 < q := fun q hq => hgt q (List.mem_cons_of_mem p hq)
    have hS28_eq : ((S28Nat : ℕ) : ℝ) = (S28 : ℝ) := by unfold S28Nat S28; norm_num
    have hS28_pos : (0 : ℝ) < (S28 : ℝ) := S28_real_pos
    have hterm : (1 : ℝ) / ((p : ℝ) - 1) ≤ (ceilDivNat S28Nat (p - 1) : ℝ) / (S28 : ℝ) := by
      have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      have hcd := le_ceilDivNat_real S28Nat (p - 1) (by lia)
      rw [hp_sub, hS28_eq] at hcd
      have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
        linarith
      rw [div_le_div_iff₀ hp_pos hS28_pos, one_mul]
      rwa [div_le_iff₀ hp_pos] at hcd
    have hih := restMass28Loop_sound ps (acc + ceilDivNat S28Nat (p - 1)) hnd.2 hps_gt
    have hmem : p ∉ ps.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [List.toFinset_cons, Finset.sum_insert hmem]
    unfold restMass28Loop
    have hadd : ((acc + ceilDivNat S28Nat (p - 1) : ℕ) : ℝ) / (S28 : ℝ) =
        (acc : ℝ) / (S28 : ℝ) + (ceilDivNat S28Nat (p - 1) : ℝ) / (S28 : ℝ) := by
      push_cast; ring
    linarith

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
