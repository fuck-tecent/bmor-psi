import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorContrP3

open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

def rawUnmatchedTargets (u : Vertex) (z : P.Memory) (I : Finset ℕ) (T : ℕ) : Finset Vertex :=
  (P.rawTargets u z I T).filter (fun v => ∃ i ∈ I, ¬ P.matchesLine u z v i)

/-- A wrong stored line contributes an extra reciprocal mark in the centered move. -/
theorem rawUnmatched_rowMass (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) {u : Vertex}
    (hu : u ∈ P.states) (hs : 0 < P.s) (z : P.Memory) {I : Finset ℕ} (hI : I ⊆ P.Jp)
    (T : ℕ) :
    ∑ v ∈ P.rawUnmatchedTargets u z I T, P.rowMass u z v ≤
      33 * P.candidateBound u z I * ((3 : ℝ) ^ P.k / (T : ℝ) * Real.exp (-P.firstScale)) := by
  let S := P.rawUnmatchedTargets u z I T
  have hS : S ⊆ P.rawTargets u z I T := Finset.filter_subset _ _
  have hcard := P.raw_cohort_card hu z I T hs S (hS.trans (Finset.filter_subset _ _))
    (fun v hv => (Finset.mem_filter.mp (hS hv)).2)
  have hcardr : (S.card : ℝ) ≤ 33 * P.candidateBound u z I := by
    unfold candidateBound
    exact_mod_cast (show S.card ≤ 33 * ((P.cofactors u.2).card * (P.support z).card ^ I.card) by
      simpa only [Nat.mul_assoc] using hcard)
  refine sum_const_card_bound _ _ (by positivity) hcardr (fun v hv => ?_)
  obtain ⟨i, hi, hmatch⟩ := (Finset.mem_filter.mp hv).2
  have hc := (Finset.mem_filter.mp (hS hv)).1
  have hb := P.cohort_off_weight z T hc hH hJ hu hi hmatch
  exact hb.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (P.firstScale_le (hI hi)))) (by positivity))

theorem rawUnmatched_active_sum (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) {u : Vertex}
    (hu : u ∈ P.states) (hs : 0 < P.s) (z : P.Memory) {I : Finset ℕ} (hI : I ⊆ P.Jp) :
    ∑ T ∈ P.productsOn (P.Jp \ I), ∑ v ∈ P.rawUnmatchedTargets u z I T, P.rowMass u z v ≤
      (33 * P.candidateBound u z I * (3 : ℝ) ^ P.k * Real.exp (-P.firstScale)) *
        VV P.lam P.H (P.Jp \ I) := by
  have hnonneg : 0 ≤ P.candidateBound u z I := by unfold candidateBound; positivity
  refine sum_scaled_le _ _ _ _ (by positivity) (P.product_mass _) (fun T _ => ?_)
  exact (P.rawUnmatched_rowMass hH hJ hu hs z hI T).trans_eq (by ring)

end

end KcThm26.CM.MomentParams
