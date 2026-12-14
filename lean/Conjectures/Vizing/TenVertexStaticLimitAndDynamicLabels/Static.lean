import Conjectures.Vizing.TenVertexStaticLimitAndDynamicLabels.Mask

open Finset

namespace VizingTen

private def weightedTest : Fin 7 → Finset V :=
  ![{0}, {2,9}, {5,6,7}, {4,8}, {4,7}, {3,6}, {3,8}]

private def numerator : Fin 7 → ℕ := ![5, 4, 2, 2, 2, 2, 2]

private def weightNumerator (U : Finset V) : ℕ :=
  ∑ i : Fin 7, if weightedTest i = U then numerator i else 0

private noncomputable def staticWeight (U : Finset V) : ℝ := (weightNumerator U : ℝ) / 5

private theorem weightedTest_mem (i : Fin 7) : weightedTest i ∈ tests := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  fin_cases i <;> decide

private theorem sum_weightedTests (f : Finset V → ℕ) :
    (∑ U ∈ tests, weightNumerator U * f U) =
      ∑ i : Fin 7, numerator i * f (weightedTest i) := by
  unfold weightNumerator
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (weightedTest i)]
  · simp
  · intro U _ hU
    simp [hU.symm]
  · intro hi
    exact (hi (weightedTest_mem i)).elim

private theorem sum_staticWeight (P : Finset V → Prop) [DecidablePred P] :
    (∑ U ∈ tests, if P U then staticWeight U else 0) =
      ((∑ i : Fin 7, if P (weightedTest i) then numerator i else 0 : ℕ) : ℝ) / 5 := by
  have h := sum_weightedTests (fun U => if P U then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [← h, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : P U <;> simp [hu, staticWeight]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem scaled_row_bound : ∀ t : Fin 1024,
    (∑ i : Fin 7, if recv (finsetOf t) (weightedTest i) then numerator i else 0) ≤
      5 * (finsetOf t).card := by decide +kernel

theorem static_lower :
    ∃ w, feasible w ∧ (∑ U ∈ tests, w U) = (19 / 5 : ℝ) := by
  refine ⟨staticWeight, ⟨?_, ?_⟩, ?_⟩
  · intro U _
    unfold staticWeight
    positivity
  · intro X
    obtain ⟨t, rfl⟩ := finsetOf_surjective X
    rw [sum_staticWeight]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
    rw [mul_comm]
    exact_mod_cast scaled_row_bound t
  · have htotal : (∑ i : Fin 7, numerator i) = 19 := by decide
    simpa only [ite_true, htotal, Nat.cast_ofNat] using sum_staticWeight (fun _ => True)

theorem dom_four : IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ covers X univ} 4 := by
  refine ⟨⟨{0,2,3,4}, by decide, by decide⟩, ?_⟩
  rintro k ⟨X, hX, hcover⟩
  obtain ⟨w, hw, htotal⟩ := static_lower
  have hrecv (U : Finset V) : recv X U :=
    Or.inr fun v _ => hcover v (mem_univ v)
  have hle := hw.2 X
  simp only [ite_eq_left (hrecv _), htotal, hX] at hle
  by_contra hk
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
  linarith

end VizingTen
