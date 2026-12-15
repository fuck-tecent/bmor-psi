import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCount

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

lemma surv28Loop_sound :
    ∀ (ps : List ℕ) (acc : ℕ), ps.Nodup → (∀ p ∈ ps, 3 ≤ p) →
      (surv28Loop ps acc : ℝ) / (S28 : ℝ) ≤
        ((acc : ℝ) / (S28 : ℝ)) * ∏ p ∈ ps.toFinset, (1 - (1 : ℝ) / ((p : ℝ) - 1))
  | [], acc, _, _ => by simp [surv28Loop]
  | p :: ps, acc, hnd, h3 => by
    rw [List.nodup_cons] at hnd
    have hp3 : 3 ≤ p := h3 p List.mem_cons_self
    have hps3 : ∀ q ∈ ps, 3 ≤ q := fun q hq => h3 q (List.mem_cons_of_mem p hq)
    have hS28_pos : (0 : ℝ) < (S28 : ℝ) := S28_real_pos
    have hfac_eq : 1 - (1 : ℝ) / ((p : ℝ) - 1) = ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      have hp2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by lia)]; norm_num
      have hpos : (p : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      rw [hp1, hp2]; field_simp [hpos]; ring
    have hstep : (((acc * (p - 2)) / (p - 1) : ℕ) : ℝ) / (S28 : ℝ) ≤
        ((acc : ℝ) / (S28 : ℝ)) * (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [hfac_eq]
      have hd := nat_div_real_le (acc * (p - 2)) (p - 1) (by lia)
      have hmul : (((acc * (p - 2) : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) / (S28 : ℝ) =
          ((acc : ℝ) / (S28 : ℝ)) * (((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
        push_cast; ring
      calc (((acc * (p - 2)) / (p - 1) : ℕ) : ℝ) / (S28 : ℝ)
          ≤ (((acc * (p - 2) : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) / (S28 : ℝ) :=
            div_le_div_of_nonneg_right hd hS28_pos.le
        _ = _ := hmul
    have hprod_nn : 0 ≤ ∏ q ∈ ps.toFinset, (1 - (1 : ℝ) / ((q : ℝ) - 1)) := by
      refine Finset.prod_nonneg fun q hq => ?_
      have hq3 : 3 ≤ q := hps3 q (List.mem_toFinset.mp hq)
      have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have : (1 : ℝ) / ((q : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hih := surv28Loop_sound ps ((acc * (p - 2)) / (p - 1)) hnd.2 hps3
    have hmem : p ∉ ps.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [List.toFinset_cons, Finset.prod_insert hmem]
    unfold surv28Loop
    calc (surv28Loop ps ((acc * (p - 2)) / (p - 1)) : ℝ) / (S28 : ℝ)
        ≤ ((((acc * (p - 2)) / (p - 1) : ℕ) : ℝ) / (S28 : ℝ)) *
            ∏ q ∈ ps.toFinset, (1 - (1 : ℝ) / ((q : ℝ) - 1)) := hih
      _ ≤ (((acc : ℝ) / (S28 : ℝ)) * (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
            ∏ q ∈ ps.toFinset, (1 - (1 : ℝ) / ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hstep hprod_nn
      _ = _ := by ring

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
