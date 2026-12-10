import Conjectures.Goldbach.KcTargetThm12Existence.StoreMarkScales
import Conjectures.Goldbach.KcTargetThm12Existence.OverlapBudget

open scoped BigOperators
open Finset ChowlaRUON ChowlaRMC Classical

namespace KcThm26.CM.MomentParams

noncomputable section

variable (P : MomentParams)

private def divisorChoices (d : ℕ) (i : Fin P.k) : Finset ℕ :=
  insert 1 (members P.lam P.H d i)

/-- Nontrivial products choosing at most one prime divisor from each band. -/
def storeOverlapDivisors (d : ℕ) : Finset ℕ :=
  ((Fintype.piFinset (P.divisorChoices d)).image (fun f => ∏ i, f i)).erase 1

theorem StorePairLabels.Split.mem_storeOverlapDivisors {L : StorePairLabels}
    (h : Split P L) (hJ : P.Jp = range P.k) : L.e ∈ P.storeOverlapDivisors L.d := by
  let f (i : ℕ) := if i ∈ P.storeChangedIndices L.e then L.rightFactor P i else 1
  have hd : L.d ≠ 0 := by
    rw [h.d_eq]
    exact Nat.mul_ne_zero h.g_pos.ne' (zero_lt_one.trans h.e_one_lt).ne'
  have hmem (i : Fin P.k) : f i ∈ P.divisorChoices L.d i := by
    by_cases hi : (i : ℕ) ∈ P.storeChangedIndices L.e
    · simp only [f, ite_eq_left hi, divisorChoices, mem_insert]
      right
      have hdvd : L.rightFactor P i ∣ L.e := by rw [h.e_prod]; exact dvd_prod_of_mem _ hi
      have hmark := (factors_spec (mem_filter.mp h.a'_active).2).1 i (mem_filter.mp hi).1
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hmark.1, hdvd.trans (h.e_dvd_left P), hd⟩, hmark⟩
    · simp only [f, ite_eq_right hi, divisorChoices, mem_insert, true_or]
  refine mem_erase.mpr ⟨h.e_one_lt.ne', mem_image.mpr ⟨fun i => f i,
    Fintype.mem_piFinset.mpr hmem, ?_⟩⟩
  rw [Fin.prod_univ_eq_prod_range f, ← hJ]
  unfold f
  rw [← prod_filter]
  calc
    _ = ∏ i ∈ P.storeChangedIndices L.e, L.rightFactor P i := by
      congr 1
      ext i
      exact ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, hi⟩⟩
    _ = _ := h.e_prod.symm

/-- The cardinal of the change-divisor set in (C.17). -/
theorem storeOverlapDivisors_card (d : ℕ) (hH : 4 ≤ P.H) (hJ : P.Jp = range P.k)
    (hd : IsProdCard P.lam P.H P.Jp P.Jn d) :
    (P.storeOverlapDivisors d).card ≤ (P.Jn + 1) ^ P.k := by
  have hcard (i : Fin P.k) : (members P.lam P.H d i).card = P.Jn :=
    (mem_powersetCard.mp ((prodcard_members hH hd).2.1 i
      (hJ.symm ▸ mem_range.mpr i.2))).2
  calc
    _ ≤ ((Fintype.piFinset (P.divisorChoices d)).image (fun f => ∏ i, f i)).card := card_erase_le
    _ ≤ (Fintype.piFinset (P.divisorChoices d)).card := card_image_le
    _ = ∏ i : Fin P.k, (P.divisorChoices d i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin P.k, (P.Jn + 1) := prod_le_prod fun i _ => by
      unfold divisorChoices
      exact (card_insert_le _ _).trans (by rw [hcard])
    _ = _ := by simp

/-- The reciprocal-weight estimate (C.17) for the actual shared factor of a row. -/
theorem storeOverlapDivisors_reciprocal (d : ℕ) (hH : 4 ≤ P.H) (hJ : P.Jp = range P.k)
    (hd : IsProdCard P.lam P.H P.Jp P.Jn d)
    (hsmall : (P.Jn : ℝ) * Real.exp (-P.firstScale) ≤ 1) :
    (∑ e ∈ P.storeOverlapDivisors d, (1 : ℝ) / (e : ℝ)) ≤
      2 ^ P.k * (P.Jn : ℝ) * Real.exp (-P.firstScale) := by
  apply KCSevenOverlap.sum_reciprocals_le (fun i => members P.lam P.H d i)
    (Real.exp_pos _).le hsmall
  · intro i
    exact (mem_powersetCard.mp ((prodcard_members hH hd).2.1 i
      (hJ.symm ▸ mem_range.mpr i.2))).2.le
  · intro i p hp
    have hpMark := (mem_filter.mp hp).2
    refine ⟨hpMark.1.one_lt, ?_⟩
    have hScale : P.firstScale ≤ sc P.lam i := P.firstScale_le (hJ.symm ▸ mem_range.mpr i.2)
    have hExp := (Real.exp_le_exp.mpr hScale).trans hpMark.2.2.1.le
    rw [one_div, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hExp


end

end KcThm26.CM.MomentParams
