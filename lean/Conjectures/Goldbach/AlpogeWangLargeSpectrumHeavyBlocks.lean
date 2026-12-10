import Mathlib

/-- Large-spectrum heavy-block inequality: if a random vector supported on `K` blocks has norm
mean `m`, total mass `1` and expectation of size at least `σ`, then the heavy blocks
(weight at least `σ / (4K)`) carry second moment at least `σ^2 / 4`. -/
theorem Conjectures.Goldbach.AlpogeWangLargeSpectrumHeavyBlocks : (by
  classical
  exact
    ∀ (K : ℕ), 0 < K → ∀ (σ : ℝ), 0 < σ → σ ≤ 1 →
      ∀ (m : Fin K → ℝ) (z : Fin K → ℂ),
        (∀ i, 0 ≤ m i ∧ ‖z i‖ ≤ m i) → (∑ i, m i) = 1 →
        σ ≤ ‖∑ i, z i‖ →
        1 ≤ 4/σ^2 * (∑ i ∈ Finset.univ.filter (fun i => σ/(4*(K : ℝ)) ≤ m i),
          ‖z i‖^2/m i)) := by
  classical
  intro K hK σ hσ hσ1 m z hm hmsum hznorm
  set c : ℝ := σ/(4*(K : ℝ)) with hc
  have hcpos : 0 < c := by positivity
  set H : Finset (Fin K) := Finset.univ.filter (fun i => c ≤ m i) with hH
  set L : Finset (Fin K) := Finset.univ.filter (fun i => ¬ c ≤ m i) with hL
  have hLmass : ∑ i ∈ L, m i ≤ σ/4 := by
    have h1 : ∑ i ∈ L, m i ≤ ∑ i ∈ L, c := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' : ¬ c ≤ m i := (Finset.mem_filter.mp hi).2
      exact le_of_lt (not_le.mp hi')
    have h2 : ∑ i ∈ L, c = (L.card : ℝ) * c := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (L.card : ℝ) ≤ (K : ℝ) := by
      have hc' : L.card ≤ K := by
        calc L.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
          _ = K := by simp
      exact_mod_cast hc'
    calc ∑ i ∈ L, m i ≤ ∑ i ∈ L, c := h1
      _ = (L.card : ℝ) * c := h2
      _ ≤ (K : ℝ) * c := mul_le_mul_of_nonneg_right h3 hcpos.le
      _ = σ/4 := by
          have hK0 : (K : ℝ) ≠ 0 := by positivity
          rw [hc]
          field_simp
  have hsumsplit : ∑ i, z i = (∑ i ∈ H, z i) + ∑ i ∈ L, z i := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ) (fun i => c ≤ m i)]
  have hHeavy : 3*σ/4 ≤ ‖∑ i ∈ H, z i‖ := by
    have h1 : ‖∑ i, z i‖ ≤ ‖∑ i ∈ H, z i‖ + ‖∑ i ∈ L, z i‖ := by
      rw [hsumsplit]; exact norm_add_le _ _
    have h2 : ‖∑ i ∈ L, z i‖ ≤ ∑ i ∈ L, ‖z i‖ := norm_sum_le _ _
    have h3 : ∑ i ∈ L, ‖z i‖ ≤ ∑ i ∈ L, m i :=
      Finset.sum_le_sum (fun i hi => (hm i).2)
    linarith
  set s : Finset (Fin K) := H.filter (fun i => 0 < m i) with hs
  have hs_sub : s ⊆ H := Finset.filter_subset _ _
  have hgm : ∀ i ∈ s, 0 < m i := fun i hi => (Finset.mem_filter.mp hi).2
  have hms : ∀ i ∈ H, i ∉ s → m i = 0 := by
    intro i hiH his
    refine le_antisymm ?_ (hm i).1
    by_contra hle
    have hle' : 0 < m i := not_le.mp hle
    exact his (by simp only [s, Finset.mem_filter]; exact ⟨hiH, hle'⟩)
  have hsumHeavy : ∑ i ∈ s, ‖z i‖ = ∑ i ∈ H, ‖z i‖ := by
    refine Finset.sum_subset hs_sub (fun i hiH his => ?_)
    have hz0 : ‖z i‖ = 0 := le_antisymm (by simpa [hms i hiH his] using (hm i).2) (norm_nonneg _)
    simp [hz0]
  have hmassHeavy : ∑ i ∈ s, m i ≤ 1 := by
    calc ∑ i ∈ s, m i ≤ ∑ i ∈ H, m i :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun i hi his => (hm i).1)
      _ ≤ ∑ i, m i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i hi his => (hm i).1)
      _ = 1 := hmsum
  have hspos : 0 < ∑ i ∈ s, m i := by
    rcases Finset.eq_empty_or_nonempty s with h | hne
    · exfalso
      have hH0 : ∑ i ∈ H, ‖z i‖ = 0 := by rw [← hsumHeavy, h]; simp
      have hle : ‖∑ i ∈ H, z i‖ ≤ ∑ i ∈ H, ‖z i‖ := norm_sum_le _ _
      rw [hH0] at hle
      linarith
    · obtain ⟨i, hi⟩ := hne
      exact Finset.sum_pos (fun j hj => hgm j hj) ⟨i, hi⟩
  have hTitu := Finset.sq_sum_div_le_sum_sq_div (s := s) (f := fun i => ‖z i‖)
    (g := m) hgm
  have hBnonneg : 0 ≤ ∑ i ∈ s, ‖z i‖^2/m i :=
    Finset.sum_nonneg (fun i hi => div_nonneg (sq_nonneg _) (hm i).1)
  have hsq : (3*σ/4)^2 ≤ ∑ i ∈ s, ‖z i‖^2/m i := by
    have h1 : (3*σ/4)^2 ≤ (∑ i ∈ s, ‖z i‖)^2 := by
      have h0 : ‖∑ i ∈ H, z i‖ ≤ ∑ i ∈ H, ‖z i‖ := norm_sum_le _ _
      have h1' : (3*σ/4)^2 ≤ (∑ i ∈ H, ‖z i‖)^2 :=
        pow_le_pow_left₀ (by positivity) (le_trans hHeavy h0) 2
      rwa [← hsumHeavy] at h1'
    have h2 : (∑ i ∈ s, ‖z i‖)^2 ≤ (∑ i ∈ s, ‖z i‖^2/m i) * (∑ i ∈ s, m i) := by
      rw [div_le_iff₀ hspos] at hTitu
      linarith
    nlinarith [h1, h2, hmassHeavy, hBnonneg]
  have hsumEq : ∑ i ∈ s, ‖z i‖^2/m i = ∑ i ∈ H, ‖z i‖^2/m i := by
    refine Finset.sum_subset hs_sub (fun i hiH his => ?_)
    have hz0 : ‖z i‖ = 0 := le_antisymm (by simpa [hms i hiH his] using (hm i).2) (norm_nonneg _)
    simp [hms i hiH his, hz0]
  have hfin : 1 ≤ 4/σ^2 * (∑ i ∈ H, ‖z i‖^2/m i) := by
    rw [← hsumEq]
    have h9 : 9*σ^2/16 ≤ ∑ i ∈ s, ‖z i‖^2/m i := by nlinarith
    calc 1 ≤ 4/σ^2 * (9*σ^2/16) := by field_simp; nlinarith
      _ ≤ 4/σ^2 * (∑ i ∈ s, ‖z i‖^2/m i) :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
  simpa [H, hc] using hfin
