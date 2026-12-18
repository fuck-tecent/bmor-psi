import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquarefreeMultiplierCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/MultiplierWeightedBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def positiveMultipliers (U : ℕ) : Finset ℕ := Finset.Icc 1 U

@[simp] theorem positiveMultipliers_card (U : ℕ) : (positiveMultipliers U).card = U := by
  simp [positiveMultipliers, Nat.card_Icc]

theorem positiveMultipliers_dvd_card (U d : ℕ) :
    ((positiveMultipliers U).filter (fun u => d ∣ u)).card = U / d := by
  have he : (positiveMultipliers U).filter (fun u => d ∣ u) =
      positiveMultiplesUpTo U d := by
    ext u
    simp only [positiveMultipliers, positiveMultiplesUpTo, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_range]
    omega
  rw [he]
  exact Nat.card_multiples' U d

noncomputable def multiplierPrimeWeight (P : Finset ℕ) (w : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ u then w p else 0

theorem multiplierPrimeWeight_nonneg (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (u : ℕ) : 0 ≤ multiplierPrimeWeight P w u := by
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · exact hw p hp
  · exact le_rfl

theorem multiplierPrimeWeight_total_le (U : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ u ∈ positiveMultipliers U, multiplierPrimeWeight P w u) ≤
      (U : ℝ) * ∑ p ∈ P, w p / p := by
  unfold multiplierPrimeWeight
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  calc
    (∑ u ∈ positiveMultipliers U, if p ∣ u then w p else 0) =
        ∑ _u ∈ (positiveMultipliers U).filter (fun u => p ∣ u), w p := by
      rw [Finset.sum_filter]
    _ = ((U / p : ℕ) : ℝ) * w p := by simp [positiveMultipliers_dvd_card]
    _ ≤ ((U : ℝ) / p) * w p := mul_le_mul_of_nonneg_right Nat.cast_div_le (hw p hp)
    _ = (U : ℝ) * (w p / p) := by ring

noncomputable def badDivisorMultipliers (U : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (positiveMultipliers U).filter (fun u => ∃ p ∈ P, p ∣ u)

theorem badDivisorMultipliers_card_le (U : ℕ) (P : Finset ℕ) :
    ((badDivisorMultipliers U P).card : ℝ) ≤ (U : ℝ) * ∑ p ∈ P, (p : ℝ)⁻¹ := by
  have hs : badDivisorMultipliers U P ⊆ P.biUnion
      (fun p => (positiveMultipliers U).filter (fun u => p ∣ u)) := by
    intro u hu
    obtain ⟨hu, p, hp, hpu⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hu, hpu⟩⟩
  have hc := (Finset.card_le_card hs).trans (Finset.card_biUnion_le)
  calc
    _ ≤ ((∑ p ∈ P, ((positiveMultipliers U).filter (fun u => p ∣ u)).card : ℕ) : ℝ) := by
      exact_mod_cast hc
    _ = ∑ p ∈ P, ((U / p : ℕ) : ℝ) := by simp [positiveMultipliers_dvd_card]
    _ ≤ ∑ p ∈ P, (U : ℝ) / p := Finset.sum_le_sum (fun _ _ => Nat.cast_div_le)
    _ = _ := by simp only [div_eq_mul_inv, Finset.mul_sum]

noncomputable def largeWeightMultipliers (U : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (B : ℝ) : Finset ℕ :=
  (positiveMultipliers U).filter (fun u => B < multiplierPrimeWeight P w u)

theorem largeWeightMultipliers_card_budget (U : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (B : ℝ) :
    B * (largeWeightMultipliers U P w B).card ≤ (U : ℝ) * ∑ p ∈ P, w p / p := by
  calc
    _ = ∑ _u ∈ largeWeightMultipliers U P w B, B := by simp [mul_comm]
    _ ≤ ∑ u ∈ largeWeightMultipliers U P w B, multiplierPrimeWeight P w u := by
      apply Finset.sum_le_sum
      intro u hu
      exact (Finset.mem_filter.mp hu).2.le
    _ ≤ ∑ u ∈ positiveMultipliers U, multiplierPrimeWeight P w u := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro u _ _
      exact multiplierPrimeWeight_nonneg P w hw u
    _ ≤ _ := multiplierPrimeWeight_total_le U P w hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/GoodSieveMultipliers.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def goodSieveMultipliers (U : ℕ) (T P : Finset ℕ) (w : ℕ → ℝ)
    (B : ℝ) : Finset ℕ :=
  (positiveMultipliers U).filter (fun u => Squarefree u ∧
    ¬ (∃ p ∈ T, p ∣ u) ∧ multiplierPrimeWeight P w u ≤ B)


theorem goodSieveMultipliers_card_lower (U : ℕ) (T P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (B : ℝ) (hB : 0 < B)
    (hT : (∑ p ∈ T, (p : ℝ)⁻¹) ≤ 1 / 16)
    (hP : (∑ p ∈ P, w p / p) ≤ B / 16) :
    (U : ℝ) / 8 ≤ (goodSieveMultipliers U T P w B).card := by
  have hsubset : positiveMultipliers U ⊆
      ((goodSieveMultipliers U T P w B ∪ nonSquarefreeMultipliers U) ∪
        badDivisorMultipliers U T) ∪ largeWeightMultipliers U P w B := by
    intro u hu
    by_cases hs : Squarefree u
    · by_cases hd : ∃ p ∈ T, p ∣ u
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hu, hd⟩))
      · by_cases hl : multiplierPrimeWeight P w u ≤ B
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hs, hd, hl⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, lt_of_not_ge hl⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      obtain ⟨hu0, huU⟩ := Finset.mem_Icc.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hs⟩
  have hc : U ≤ (goodSieveMultipliers U T P w B).card +
      (nonSquarefreeMultipliers U).card + (badDivisorMultipliers U T).card +
        (largeWeightMultipliers U P w B).card := by
    have hh := Finset.card_le_card hsubset
    rw [positiveMultipliers_card] at hh
    have h1 := Finset.card_union_le (goodSieveMultipliers U T P w B) (nonSquarefreeMultipliers U)
    have h2 := Finset.card_union_le
      (goodSieveMultipliers U T P w B ∪ nonSquarefreeMultipliers U) (badDivisorMultipliers U T)
    have h3 := Finset.card_union_le
      ((goodSieveMultipliers U T P w B ∪ nonSquarefreeMultipliers U) ∪ badDivisorMultipliers U T)
      (largeWeightMultipliers U P w B)
    omega
  have hcr : (U : ℝ) ≤ (goodSieveMultipliers U T P w B).card +
      (nonSquarefreeMultipliers U).card + (badDivisorMultipliers U T).card +
        (largeWeightMultipliers U P w B).card := by exact_mod_cast hc
  have hd : ((badDivisorMultipliers U T).card : ℝ) ≤ (U : ℝ) / 16 := by
    calc
      _ ≤ (U : ℝ) * ∑ p ∈ T, (p : ℝ)⁻¹ := badDivisorMultipliers_card_le U T
      _ ≤ (U : ℝ) * (1 / 16) := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg U)
      _ = _ := by ring
  have hl : ((largeWeightMultipliers U P w B).card : ℝ) ≤ (U : ℝ) / 16 := by
    apply (mul_le_mul_iff_right₀ hB).mp
    calc
      _ ≤ (U : ℝ) * ∑ p ∈ P, w p / p := largeWeightMultipliers_card_budget U P w hw B
      _ ≤ (U : ℝ) * (B / 16) := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg U)
      _ = _ := by ring
  linarith [nonSquarefreeMultipliers_real_card_le U]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/MultiplierRatioProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def multiplierRatioProduct (P : Finset ℕ) (κ : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∏ p ∈ P, if p ∣ u then κ p else 1

theorem multiplierRatioProduct_exp_sum (P : Finset ℕ) (κ : ℕ → ℝ)
    (hκ : ∀ p ∈ P, 0 < κ p) (u : ℕ) :
    multiplierRatioProduct P κ u =
      Real.exp (∑ p ∈ P, if p ∣ u then Real.log (κ p) else 0) := by
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h : p ∣ u
  · simp [h, Real.exp_log (hκ p hp)]
  · simp [h]

theorem multiplierRatioProduct_bounds (P : Finset ℕ) (κ : ℕ → ℝ)
    (hκ : ∀ p ∈ P, 0 < κ p) (u : ℕ) (B : ℝ)
    (hB : multiplierPrimeWeight P (fun p => |Real.log (κ p)|) u ≤ B) :
    Real.exp (-B) ≤ multiplierRatioProduct P κ u ∧
      multiplierRatioProduct P κ u ≤ Real.exp B := by
  have hsum : |∑ p ∈ P, if p ∣ u then Real.log (κ p) else 0| ≤ B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have he : (∑ p ∈ P, |if p ∣ u then Real.log (κ p) else 0|) =
        multiplierPrimeWeight P (fun p => |Real.log (κ p)|) u := by
      unfold multiplierPrimeWeight
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p ∣ u <;> simp [hp]
    exact he.trans_le hB
  rw [multiplierRatioProduct_exp_sum P κ hκ u]
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hsum).1,
    Real.exp_le_exp.mpr (abs_le.mp hsum).2⟩

theorem goodSieveMultipliers_ratio_products (U : ℕ) (T P : Finset ℕ) (κ : ℕ → ℝ)
    (hκ : ∀ p ∈ P, 0 < κ p) (B : ℝ) {u : ℕ}
    (hu : u ∈ goodSieveMultipliers U T P (fun p => |Real.log (κ p)|) B) :
    Real.exp (-B) ≤ multiplierRatioProduct P κ u ∧
      Real.exp (-B) ≤ multiplierRatioProduct P (fun p => (κ p)⁻¹) u := by
  have hB := (Finset.mem_filter.mp hu).2.2.2
  refine ⟨(multiplierRatioProduct_bounds P κ hκ u B hB).1, ?_⟩
  apply (multiplierRatioProduct_bounds P (fun p => (κ p)⁻¹)
    (fun p hp => inv_pos.mpr (hκ p hp)) u B ?_).1
  simpa only [Real.log_inv, abs_neg] using hB

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/WeightedMultiplierSupply.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem goodSieveMultipliers_coprime (U : ℕ) (T P : Finset ℕ) (w : ℕ → ℝ)
    (B : ℝ) (hT : ∀ p ∈ T, Nat.Prime p) {u : ℕ}
    (hu : u ∈ goodSieveMultipliers U T P w B) : u.Coprime (∏ p ∈ T, p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  apply Nat.Coprime.symm
  apply (hT p hp).coprime_iff_not_dvd.mpr
  intro hd
  exact (Finset.mem_filter.mp hu).2.2.1 ⟨p, hp, hd⟩

theorem weighted_multiplier_supply (U : ℕ) (T P : Finset ℕ) (κ : ℕ → ℝ)
    (hκ : ∀ p ∈ P, 0 < κ p) (hTprime : ∀ p ∈ T, Nat.Prime p)
    (B : ℝ) (hB : 0 < B)
    (hT : (∑ p ∈ T, (p : ℝ)⁻¹) ≤ 1 / 16)
    (hP : (∑ p ∈ P, |Real.log (κ p)| / p) ≤ B / 16) :
    (U : ℝ) / 8 * Real.exp (-B) ≤
      ∑ u ∈ (positiveMultipliers U).filter
        (fun u => Squarefree u ∧ u.Coprime (∏ p ∈ T, p)), multiplierRatioProduct P κ u := by
  let G := goodSieveMultipliers U T P (fun p => |Real.log (κ p)|) B
  have hcard := goodSieveMultipliers_card_lower U T P (fun p => |Real.log (κ p)|)
    (fun _ _ => abs_nonneg _) B hB hT hP
  have hsubset : G ⊆ (positiveMultipliers U).filter
      (fun u => Squarefree u ∧ u.Coprime (∏ p ∈ T, p)) := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
      (Finset.mem_filter.mp hu).2.1, goodSieveMultipliers_coprime U T P _ B hTprime hu⟩
  calc
    _ ≤ (G.card : ℝ) * Real.exp (-B) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = ∑ _u ∈ G, Real.exp (-B) := by simp
    _ ≤ ∑ u ∈ G, multiplierRatioProduct P κ u := by
      apply Finset.sum_le_sum
      intro u hu
      exact (goodSieveMultipliers_ratio_products U T P κ hκ B hu).1
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro u _ _
      unfold multiplierRatioProduct
      apply Finset.prod_nonneg
      intro p hp
      split_ifs
      · exact (hκ p hp).le
      · exact zero_le_one

theorem weighted_multiplier_supply_inv (U : ℕ) (T P : Finset ℕ) (κ : ℕ → ℝ)
    (hκ : ∀ p ∈ P, 0 < κ p) (hTprime : ∀ p ∈ T, Nat.Prime p)
    (B : ℝ) (hB : 0 < B)
    (hT : (∑ p ∈ T, (p : ℝ)⁻¹) ≤ 1 / 16)
    (hP : (∑ p ∈ P, |Real.log (κ p)| / p) ≤ B / 16) :
    (U : ℝ) / 8 * Real.exp (-B) ≤
      ∑ u ∈ (positiveMultipliers U).filter
        (fun u => Squarefree u ∧ u.Coprime (∏ p ∈ T, p)),
          multiplierRatioProduct P (fun p => (κ p)⁻¹) u := by
  apply weighted_multiplier_supply U T P (fun p => (κ p)⁻¹)
    (fun p hp => inv_pos.mpr (hκ p hp)) hTprime B hB hT
  simpa only [Real.log_inv, abs_neg] using hP

end Ostmann

end OAI

end
