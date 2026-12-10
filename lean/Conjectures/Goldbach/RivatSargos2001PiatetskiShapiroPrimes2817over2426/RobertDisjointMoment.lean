import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertLocalWindow

/-! Positivity counts each resonant pair of triples at most once across a
disjoint fixed level of dyadic blocks. -/
namespace RivatSargos2001
open Finset MeasureTheory
noncomputable section

theorem rs_unweighted_smooth_eq (S : Finset ℕ) (L : ℝ) :
    rsSmooth (rsProfile S (fun _ => 1)) L 0 = ∑ v ∈ rsCells S, ‖quarticKernel L (rsGap v)‖^2 := by
  have h := rs_smooth_expansion S (fun _ => 1) L 0
  simp only [rsWeight,tripleWeight,mul_one,map_one,mul_zero,typeIPhase,Complex.ofReal_zero,
    zero_mul,mul_zero,Complex.exp_zero,one_mul] at h
  exact_mod_cast h

private theorem rs_cells_mono {A S : Finset ℕ} (hs : A ⊆ S) : rsCells A ⊆ rsCells S := by
  intro v hv
  simp only [rsCells,mem_filter,mem_product,momentTriples] at hv ⊢
  exact ⟨⟨⟨hs hv.1.1.1,hs hv.1.1.2.1,hs hv.1.1.2.2⟩,
    hs hv.1.2.1,hs hv.1.2.2.1,hs hv.1.2.2.2⟩,hv.2⟩

private theorem rs_cells_disjoint {A B : Finset ℕ} (hd : Disjoint A B) :
    Disjoint (rsCells A) (rsCells B) := by
  apply disjoint_left.mpr
  intro v hA hB
  simp only [rsCells,mem_filter,mem_product,momentTriples] at hA hB
  exact (disjoint_left.mp hd hA.1.1.1) hB.1.1.1

theorem rs_disjoint_smoothed_sum {ι : Type*} (B : Finset ι) (block : ι → Finset ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ B, block i ⊆ S) (hd : (B:Set ι).PairwiseDisjoint block) (L : ℝ) :
    ∑ i ∈ B, rsSmooth (rsProfile (block i) (fun _ => 1)) L 0 ≤
      rsSmooth (rsProfile S (fun _ => 1)) L 0 := by
  classical
  simp_rw [rs_unweighted_smooth_eq]
  have hc : (B:Set ι).PairwiseDisjoint (fun i => rsCells (block i)) :=
    fun _ hi _ hj hn => rs_cells_disjoint (hd hi hj hn)
  rw [← Finset.sum_biUnion hc]
  apply sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    exact rs_cells_mono (hs i hi) hv
  · intro _ _ _
    positivity

/-- The entire level of disjoint blocks costs one centered sharp sixth moment,
independently of the number of blocks and of the translated starting point. -/
theorem rs_disjoint_translated_sixth {ι : Type*} (B : Finset ι) (block : ι → Finset ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ B, block i ⊆ S) (hd : (B:Set ι).PairwiseDisjoint block)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    (∫ y : ℝ in t..t+2*L, ∑ i ∈ B, rsProfile (block i) a y) ≤
      8*(∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y) := by
  let F := fun y => ∑ i ∈ B, rsProfile (block i) a y
  let U := rsProfile S (fun _ => 1)
  have hf : Continuous F := continuous_finsetSum B (fun i _ => rs_profile_continuous (block i) a)
  have h (v : ℝ) : (∫ y : ℝ in v..v+L/2, F y) ≤ 2*(∫ y : ℝ in -L..L, U y) := by
    have hhalf : (L/2)*(∫ y : ℝ in v..v+L/2, F y) ≤ rsSmooth U L 0 := by
      dsimp only [F]
      rw [intervalIntegral.integral_finsetSum (fun i _ => (rs_profile_continuous (block i) a).intervalIntegrable _ _),mul_sum]
      refine (sum_le_sum fun i hi => ?_).trans (rs_disjoint_smoothed_sum B block S hs hd L)
      exact (rs_sharp_le_smooth (rs_profile_continuous (block i) a) (rs_profile_nonneg _ _) hL v).trans
        (rs_smoothed_majorant (block i) a (fun n hn => ha n (hs i hi hn)) L v)
    have hu := rs_smooth_le_sharp (F := U) (rs_profile_continuous _ _) (rs_profile_nonneg _ _) hL
    have ht := hhalf.trans hu
    apply (mul_le_mul_iff_right₀ hL).mp
    linarith only [ht]
  have h1 := h t
  have h2 := h (t+L/2)
  have h3 := h (t+L)
  have h4 := h (t+3*L/2)
  rw [show t+L/2+L/2=t+L by ring] at h2
  rw [show t+L+L/2=t+3*L/2 by ring] at h3
  rw [show t+3*L/2+L/2=t+2*L by ring] at h4
  change (∫ y : ℝ in t..t+2*L, F y) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable t (t+L))
      (hf.intervalIntegrable (t+L) (t+2*L)),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable t (t+L/2))
      (hf.intervalIntegrable (t+L/2) (t+L)),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (t+L) (t+3*L/2))
      (hf.intervalIntegrable (t+3*L/2) (t+2*L))]
  linarith only [h1,h2,h3,h4]

end
end RivatSargos2001
