import Conjectures.Vizing.TenVertexStaticLimitAndDynamicLabels.Base

open Finset

namespace VizingTen

private def outsideRows (I : Finset (Fin 8)) : Finset V :=
  univ \ I.biUnion rows

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem four_rows_cover_outside :
    ∀ I : Finset (Fin 8), I.card = 4 → ∃ i ∈ I, covers (rows i) (outsideRows I) := by
  decide +kernel

theorem row_count : ∀ U ∈ tests, 5 ≤ (univ.filter fun i => recv (rows i) U).card := by
  intro U _
  let received : Finset (Fin 8) := univ.filter fun i => recv (rows i) U
  change 5 ≤ received.card
  by_contra! h
  have hmiss : 4 ≤ (univ \ received).card := by
    rw [card_sdiff_of_subset (subset_univ received), card_univ, Fintype.card_fin]
    omega
  obtain ⟨I, hI, hcard⟩ := exists_subset_card_eq hmiss
  have hn (i : Fin 8) (hi : i ∈ I) : ¬ recv (rows i) U := by
    intro hr
    exact (mem_sdiff.mp (hI hi)).2 (mem_filter.mpr ⟨mem_univ i, hr⟩)
  have hU : U ⊆ outsideRows I := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_univ v, ?_⟩
    intro h
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp h
    exact hn i hi (Or.inl ⟨v, hv, hvi⟩)
  obtain ⟨i, hi, hc⟩ := four_rows_cover_outside I hcard
  exact hn i hi (Or.inr fun v hv => hc v (hU hv))

private theorem rows_card_sum : (∑ i : Fin 8, (rows i).card) = 19 := by
  decide +kernel

theorem static_upper {w : Finset V → ℝ} (hw : feasible w) :
    (∑ U ∈ tests, w U) ≤ (19 / 5 : ℝ) := by
  have hbudget :
      (∑ i : Fin 8, ∑ U ∈ tests, if recv (rows i) U then w U else 0) ≤ 19 := by
    calc
      _ ≤ ∑ i : Fin 8, ((rows i).card : ℝ) := sum_le_sum fun i _ => hw.2 (rows i)
      _ = 19 := by exact_mod_cast rows_card_sum
  have hcharge (U : Finset V) (hU : U ∈ tests) :
      5 * w U ≤ ∑ i : Fin 8, if recv (rows i) U then w U else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast row_count U hU) (hw.1 U hU)
  have h : 5 * (∑ U ∈ tests, w U) ≤ 19 := by
    rw [mul_sum]
    exact (sum_le_sum hcharge).trans (by rw [sum_comm]; exact hbudget)
  linarith

end VizingTen
