import Mathlib

theorem Conjectures.Goldbach.ExploreHuxleySubdivisionLargeValuesTelescoping : (letI := Classical.propDecidable;
∀ (T T₀ R₀ : ℝ) (S : Finset ℝ),
  0 < T → 0 < T₀ → 0 ≤ R₀ →
  (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
  (∀ j ∈ Finset.Icc 0 (Nat.floor (T / T₀)),
    ((S.filter (fun t : ℝ => (j : ℝ) * T₀ ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * T₀)).card : ℝ) ≤ R₀) →
  (S.card : ℝ) ≤ (T / T₀ + 1) * R₀) := by
  let _inst := Classical.propDecidable
  intro T T₀ R₀ S hT hT₀ hR₀ hS hbound
  set M := Nat.floor (T / T₀)
  have hsub : S ⊆ (Finset.Icc 0 M).biUnion (fun j => S.filter (fun t : ℝ => (j : ℝ) * T₀ ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * T₀)) := by
    intro t ht
    obtain ⟨ht0, htT⟩ := hS t ht
    refine Finset.mem_biUnion.mpr ⟨Nat.floor (t / T₀), Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
    · exact Nat.floor_mono (div_le_div_of_nonneg_right htT hT₀.le)
    · rw [Finset.mem_filter]
      refine ⟨ht, ?_, ?_⟩
      · have hle : ((Nat.floor (t / T₀) : ℕ) : ℝ) ≤ t / T₀ := Nat.floor_le (div_nonneg ht0 hT₀.le)
        exact (le_div_iff₀ hT₀).mp hle
      · have hlt : t / T₀ < ((Nat.floor (t / T₀) + 1 : ℕ) : ℝ) := by
          simpa using Nat.lt_floor_add_one (t / T₀)
        exact ((div_lt_iff₀ hT₀).mp hlt).le
  have hcard : (S.card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * R₀ := by
    have h1 : S.card ≤ ∑ j ∈ Finset.Icc 0 M, (S.filter (fun t : ℝ => (j : ℝ) * T₀ ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * T₀)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : (S.card : ℝ) ≤ ∑ j ∈ Finset.Icc 0 M, ((S.filter (fun t : ℝ => (j : ℝ) * T₀ ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * T₀)).card : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ j ∈ Finset.Icc 0 M, ((S.filter (fun t : ℝ => (j : ℝ) * T₀ ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * T₀)).card : ℝ) ≤ ∑ _j ∈ Finset.Icc 0 M, R₀ :=
      Finset.sum_le_sum (fun j hj => hbound j hj)
    have h4 : ∑ _j ∈ Finset.Icc 0 M, R₀ = ((M + 1 : ℕ) : ℝ) * R₀ := by
      simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    linarith
  have hM : ((M + 1 : ℕ) : ℝ) ≤ T / T₀ + 1 := by
    push_cast
    linarith [Nat.floor_le (div_nonneg hT.le hT₀.le)]
  exact hcard.trans (mul_le_mul_of_nonneg_right hM hR₀)
