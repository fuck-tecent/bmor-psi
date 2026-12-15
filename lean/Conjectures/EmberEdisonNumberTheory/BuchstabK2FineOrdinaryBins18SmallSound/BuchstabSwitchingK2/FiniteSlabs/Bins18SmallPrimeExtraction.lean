import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCount

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

private lemma extractPrimesGo_spec {pm : ℕ}
    (hpm : ∀ k < SMALL_MASK_W, pm.testBit k = decide (2 * (1 + k) + 1).Prime) :
    ∀ (n i : ℕ), 1 ≤ i → i + n ≤ SMALL_MASK_W + 1 →
      (extractPrimesGo pm i n).Pairwise (· < ·) ∧
      (∀ p, p ∈ extractPrimesGo pm i n ↔
        ∃ t, i ≤ t ∧ t < i + n ∧ (2 * t + 1).Prime ∧ p = 2 * t + 1)
  | 0, i, _, _ => by
    refine ⟨List.Pairwise.nil, fun p => ?_⟩
    simp only [extractPrimesGo, List.not_mem_nil, false_iff]
    rintro ⟨t, ht1, ht2, _⟩
    lia
  | n + 1, i, hi1, hbd => by
    have ih := extractPrimesGo_spec hpm n (i + 1) (by lia) (by lia)
    have hbit : pm.testBit (i - 1) = decide (2 * i + 1).Prime := by
      have h1 := hpm (i - 1) (by lia)
      rwa [show 1 + (i - 1) = i by lia] at h1
    unfold extractPrimesGo
    rw [hbit]
    by_cases hpr : (2 * i + 1).Prime
    · simp only [decide_eq_true hpr, ↓reduceIte]
      constructor
      · refine List.Pairwise.cons (fun q hq => ?_) ih.1
        rcases (ih.2 q).mp hq with ⟨t, ht1, _, _, rfl⟩
        lia
      · intro p
        simp only [List.mem_cons, ih.2]
        constructor
        · rintro (rfl | ⟨t, ht1, ht2, hpt, rfl⟩)
          · exact ⟨i, le_rfl, by lia, hpr, rfl⟩
          · exact ⟨t, by lia, by lia, hpt, rfl⟩
        · rintro ⟨t, ht1, ht2, hpt, rfl⟩
          rcases eq_or_lt_of_le ht1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨t, by lia, by lia, hpt, rfl⟩
    · simp only [decide_eq_false hpr, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, fun p => ?_⟩
      rw [ih.2]
      constructor
      · rintro ⟨t, ht1, ht2, hpt, rfl⟩
        exact ⟨t, by lia, by lia, hpt, rfl⟩
      · rintro ⟨t, ht1, ht2, hpt, rfl⟩
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · exact False.elim (hpr hpt)
        · exact ⟨t, by lia, by lia, hpt, rfl⟩

lemma extractPrimes_spec {pm A B : ℕ}
    (hpm : ∀ k < SMALL_MASK_W, pm.testBit k = decide (2 * (1 + k) + 1).Prime)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hB : B ≤ 22026) :
    let ps := extractPrimes pm ((A + 1) / 2) ((B + 1) / 2)
    ps.Nodup ∧ ps.toFinset = oddPrimesIoc A B := by
  set L0 := (A + 1) / 2
  set L1 := (B + 1) / 2
  have hL0 : 1 ≤ L0 := by dsimp [L0]; lia
  have hL01 : L0 ≤ L1 := Nat.div_le_div_right (by lia)
  have hL1_bd : L1 ≤ SMALL_MASK_W + 1 := by dsimp [L1, SMALL_MASK_W]; lia
  have hgo := extractPrimesGo_spec hpm (L1 - L0) L0 hL0 (by lia)
  refine ⟨List.Pairwise.imp (fun h => ne_of_lt h) hgo.1, ?_⟩
  rw [oddPrimesIoc_eq_image_idx hA]
  ext p
  simp only [extractPrimes, List.mem_toFinset, hgo.2, Finset.mem_image, oddPrimesIdx,
    Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨t, ht1, ht2, hpr, rfl⟩
    exact ⟨t, ⟨⟨ht1, by lia⟩, hpr⟩, rfl⟩
  · rintro ⟨t, ⟨⟨ht1, ht2⟩, hpr⟩, rfl⟩
    exact ⟨t, ht1, by lia, hpr, rfl⟩

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
