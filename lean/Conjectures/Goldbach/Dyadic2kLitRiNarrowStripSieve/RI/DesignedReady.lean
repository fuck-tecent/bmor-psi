import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.AsymptoticReduction
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.DesignedBilinear
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.DesignedWeights

open Filter Finset

namespace Dyadic2k.RI
noncomputable section

open Goldbach.Dyadic2k.HighModulus (oddInterval)

private theorem designedBudgets {σ : ℝ} (hσ : σ + design < 14 / 25)
    (hσ' : σ + middle < 332 / 1000) (R : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 →
      let A := dyadicFloorPower x k
      let B := dyadicFloorPower (14 / 25 - x) k
      let U := dyadicFloorPower σ k
      1 ≤ B ∧ U ≤ A ∧ U * (2 ^ (R + 2) * dyadicFloorPower design k) ≤ A * B ∧
      ∀ j ∈ firstSwitchBins k, binEnd j * U ≤ A ∧
        (binEnd j * U) * (2 ^ (R + 2) * firstSwitchLevel k j) ≤ A * B := by
  filter_upwards [eventually_split_support_budget (2 ^ (R + 2)) (σ + design) hσ,
    eventually_left_support_budget 4 (σ + middle) hσ'] with k hab ha
  intro x hx hxb A B U
  let H : ℝ := (2 ^ k : ℕ)
  have hH : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
  have hH0 := zero_lt_one.trans_le hH
  have hu : (U : ℝ) ≤ H ^ σ := Nat.floor_le (by positivity)
  have hD : (dyadicFloorPower design k : ℝ) ≤ H ^ design := Nat.floor_le (by positivity)
  have hProd : U * (2 ^ (R + 2) * dyadicFloorPower design k) ≤ A * B := by
    apply hab x (by linarith) hxb
    push_cast
    calc
      (U : ℝ) * (2 ^ (R + 2) * dyadicFloorPower design k) =
          2 ^ (R + 2) * ((U : ℝ) * dyadicFloorPower design k) := by ring
      _ ≤ 2 ^ (R + 2) * (H ^ σ * H ^ design) := by gcongr
      _ = _ := by rw [← Real.rpow_add hH0]; simp [H]
  have hLeft (j : ℕ) (hj : j ∈ firstSwitchBins k) : binEnd j * U ≤ A := by
    apply ha x hx
    push_cast
    calc
      (binEnd j : ℝ) * U ≤ (4 * H ^ middle) * H ^ σ :=
        mul_le_mul (firstSwitchBinEnd_le hj) hu (by positivity) (by positivity)
      _ = 4 * (H ^ σ * H ^ middle) := by ring
      _ = _ := by rw [← Real.rpow_add hH0]; simp [H]
  refine ⟨Nat.le_floor (Real.one_le_rpow hH (sub_nonneg.mpr hxb)), ?_, hProd, ?_⟩
  · have hj : 0 ∈ firstSwitchBins k := mem_range.mpr (Nat.zero_lt_succ _)
    exact (Nat.le_mul_of_pos_left _ (by norm_num [binEnd])).trans (hLeft 0 hj)
  · intro j hj
    refine ⟨hLeft j hj, le_trans ?_ hProd⟩
    calc
      _ = U * (2 ^ (R + 2) * (binEnd j * firstSwitchLevel k j)) := by ring
      _ ≤ _ := by gcongr; exact firstSwitchLevel_product_le k j

private theorem designedCost (R : ℕ) : ∃ J : ℕ, 3 ≤ J ∧ R + 2 ≤ J ∧
    ∀ᶠ k : ℕ in atTop,
      3 * wholeRosserCost k R + |(-1 / 2 : ℝ)| *
        ((firstSwitchBins k).card * wholeRosserCost k R) ≤ (1 + (k : ℝ)) ^ J := by
  obtain ⟨C, hC, hCost⟩ := rosserWholeCost_dyadic R
  let j := (R + 1) ^ 2
  let J := max 3 (max (R + 2) (j + 2))
  refine ⟨J, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (⌈4 * C⌉₊ : ℕ)] with k hk
  have hk' : 4 * C ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hk1 : 1 ≤ (1 + (k : ℝ)) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hcard : ((firstSwitchBins k).card : ℝ) ≤ 1 + (k : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
      (show ((firstSwitchBins k).card : ℝ) ≤ ↑(k + 1) by exact_mod_cast firstSwitchBins_card_le k)
  have hcoeff : 0 ≤ 3 + (1 / 2 : ℝ) * (firstSwitchBins k).card := by positivity
  have hcoeff' : 3 + (1 / 2 : ℝ) * (firstSwitchBins k).card ≤ 4 * (1 + (k : ℝ)) := by linarith
  have hJ : j + 2 ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ = (3 + (1 / 2 : ℝ) * (firstSwitchBins k).card) * wholeRosserCost k R := by
      norm_num [abs_div]
      ring
    _ ≤ (3 + (1 / 2 : ℝ) * (firstSwitchBins k).card) * (C * (1 + (k : ℝ)) ^ j) :=
      mul_le_mul_of_nonneg_left (hCost k) hcoeff
    _ ≤ (4 * (1 + (k : ℝ))) * (C * (1 + (k : ℝ)) ^ j) := by gcongr
    _ = (4 * C) * (1 + (k : ℝ)) ^ (j + 1) := by rw [pow_succ]; ring
    _ ≤ (1 + (k : ℝ)) * (1 + (k : ℝ)) ^ (j + 1) :=
      mul_le_mul_of_nonneg_right (hk'.trans (by linarith)) (by positivity)
    _ = (1 + (k : ℝ)) ^ (j + 2) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ hk1 hJ

/-- The explicit presieved Rosser and Selberg coefficients satisfy every
    finite condition in the workbench's frozen sieve statement. -/
theorem designedWeights_eventuallyReady {σ η e : ℝ} (hη : 0 < η)
    (hσ : σ + design < 14 / 25) (hσ' : σ + middle < 332 / 1000)
    (sL sU : ℕ → ArithmeticFunction ℝ)
    (hAux : ∀ᶠ k in atTop, 2 ≤ dyadicFloorPower η k ∧ dyadicFloorPower η k < cutoffLo k ∧
      AuxiliarySieveSpec (dyadicFloorPower η k) (dyadicFloorPower σ k) e (sL k) (sU k)) :
    ∃ J : ℕ, SieveWeightsEventuallyReady (designedLower η sL sU)
      (designedFirstUpper η sU) designedSecondUpper J := by
  let R := ⌈1 / η⌉₊
  obtain ⟨J, hJ, hJR, hCost⟩ := designedCost R
  refine ⟨J, ?_⟩
  filter_upwards [hAux, hCost, designedBudgets hσ hσ' R, eventually_designedRosser_levels,
    narrowSelbergUpper_uniform (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop (64 : ℕ)]
    with k hk hcost hbudget hlevel hSelberg hk64
  obtain ⟨_, hz, hAux⟩ := hk
  obtain ⟨hMain, hSwitch, hSquare⟩ := hlevel
  obtain ⟨_, hz₀, hmid, _⟩ := dyadic_level_data hk64
  obtain ⟨hsupp, hpw, hb₁, hb₂⟩ := designedWeights_pointwise_support
    sL sU hσ.le hz₀ hz hAux hMain hSwitch (fun q hq => ⟨(hSelberg q hq).1, (hSelberg q hq).2.1⟩)
  let T := lowLevel k
  let D := sieveLevel k
  let c := coefficient (cutoffLo k) (cutoffMid k) (cutoffHi k)
    (designedLower η sL sU k) (designedFirstUpper η sU k) (designedSecondUpper k)
  have hcoeff (r : ℕ) (hr : r ≠ 0) : |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J :=
    richertCoeff_abs_le hJ _ _ _ hb₁ hb₂ (narrowSelbergUpper_abs_le T) hr
  refine ⟨hsupp, hpw, ⟨fun r hr _ _ => hcoeff r (by omega), ?_⟩, ?_⟩
  · intro x hx hxb
    let A := dyadicFloorPower x k
    let B := dyadicFloorPower (14 / 25 - x) k
    let U := dyadicFloorPower σ k
    let Q := largeRosserPrimes (dyadicFloorPower η k) (cutoffLo k)
    let S := highModuli T D
    obtain ⟨hB, hU, hBulk, hMarked⟩ := hbudget x hx hxb
    obtain ⟨hSS, hAu, _, _, _, _⟩ := hAux
    have hDN : dyadicFloorPower design k ≤ 2 ^ k := by
      apply Nat.floor_le_of_le
      have hH : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
      simpa using Real.rpow_le_rpow_of_exponent_le hH (show design ≤ 1 by norm_num [design])
    have hPr := designedRosser_primes (η := η) (k := k)
    have hhead (p : ℕ) (hp : p ∈ Q) : p ^ 2 ≤ dyadicFloorPower design k := by
      apply hSquare
      have hp' := mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
      omega
    have hsL (n : ℕ) (hn : U < n) := (hSS n (fun h => (not_le_of_gt hn) h.2)).1
    have hsU (n : ℕ) (hn : U < n) := (hSS n (fun h => (not_le_of_gt hn) h.2)).2
    have hL : RealBilinearExpansion S (designedLower η sL sU k) A B (R + 1)
        (3 * wholeRosserCost k R) :=
      presievedLower_real_expansion hη (by omega) hDN le_rfl Q hPr hhead hBulk
        (sL k) (sU k) S hU hB hsL hsU (fun n => (hAu n).1) (fun n => (hAu n).2)
    have hU₁ : RealBilinearExpansion S (switchCoeff (cutoffLo k) (cutoffMid k)
        (designedFirstUpper η sU k)) A B (R + 2) ((firstSwitchBins k).card * wholeRosserCost k R) :=
      presievedFirstSwitchCoeff_real_expansion hη le_rfl Q hPr
        (fun j hj => ⟨(by omega : 2 ≤ cutoffLo k).trans (hSwitch j hj),
          (firstSwitchLevel_le_design k j).trans hDN⟩) (fun j hj => (hMarked j hj).2)
        (sU k) S (fun j hj => (hMarked j hj).1) hB hsU (fun n => (hAu n).2)
    have hBoth := (hL.exponent_mono (by omega) (by omega : R + 1 ≤ J)).add
      ((hU₁.exponent_mono (by omega) hJR).scale (-1 / 2))
    have hBoth' := (hBoth.cost_mono hcost).congr (c' := c) (fun r hr => by
      have hTr := (mem_Ioc.mp (mem_filter.mp hr).1).1
      dsimp only [c, designedSecondUpper]
      rw [coefficient_eq_of_high _ _ hmid (narrowSelbergUpper_supported _) hTr]
      ring)
    obtain ⟨N, w, α, β, hb, hbounds, hsz, heq⟩ := hBoth'
    refine ⟨N, w, α, β, hb, hbounds, hsz, ?_⟩
    intro r hr hD hod
    exact heq r (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr, hD⟩, hod⟩)
  · intro r hr
    exact hcoeff r (Nat.ne_of_gt (mem_Ioc.mp (mem_filter.mp hr).1).1)

end
end Dyadic2k.RI
