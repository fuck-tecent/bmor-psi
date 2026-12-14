import Mathlib

namespace Conjectures.Goldbach.SynthB47PlunneckeRuzsaDoublingCoverageFloorAux

theorem diff_card_pos (A : Finset ℤ) (i : DecidableEq ℤ) (hA : A.Nonempty) :
    0 < (@Finset.biUnion ℤ ℤ i A (fun x => @Finset.image ℤ ℤ i (fun y => x - y) A)).card := by
  have hi : i = Int.instDecidableEq := Subsingleton.elim _ _
  subst hi
  obtain ⟨a, ha⟩ := hA
  exact Finset.card_pos.mpr
    ⟨a - a, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩⟩

end Conjectures.Goldbach.SynthB47PlunneckeRuzsaDoublingCoverageFloorAux

theorem Conjectures.Goldbach.SynthB47PlunneckeRuzsaDoublingCoverageFloor : (letI := Classical.propDecidable;
∀ (A : Finset ℤ) (N c K : ℝ),
  A.Nonempty → 0 < N → 0 < c → 1 ≤ K →
  let diffAA : Finset ℤ := A.biUnion (fun x => A.image (fun y => x - y));
  let sum2 : Finset ℤ := A.biUnion (fun x => A.image (fun y => x + y));
  let sum3 : Finset ℤ := sum2.biUnion (fun s => A.image (fun z => s + z));
  let alpha : ℝ := (A.card : ℝ) / N;
  ((diffAA.card : ℝ) ≤ K ^ 2 * (A.card : ℝ)) →
  ((sum3.card : ℝ) ≤ K ^ 3 * (A.card : ℝ)) →
  (c * N ≤ (sum3.card : ℝ)) →
  Real.log ((diffAA.card : ℝ) / Real.sqrt ((A.card : ℝ) * (A.card : ℝ))) ≤ 2 * Real.log K ∧
  (c / alpha) ^ ((1 : ℝ) / 3) ≤ K) := by
  intro A N c K hA hN hc hK diffAA sum2 sum3 alpha h1 h2 h3
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hK0 : 0 < K := by linarith
  have hsqrt : Real.sqrt ((A.card : ℝ) * (A.card : ℝ)) = A.card := Real.sqrt_mul_self hA0.le
  constructor
  · rw [hsqrt]
    have hD0 : (0 : ℝ) < diffAA.card := by exact_mod_cast Conjectures.Goldbach.SynthB47PlunneckeRuzsaDoublingCoverageFloorAux.diff_card_pos A _ hA
    have hle : (diffAA.card : ℝ) / A.card ≤ K ^ 2 := by
      rw [div_le_iff₀ hA0]
      exact h1
    calc Real.log ((diffAA.card : ℝ) / A.card) ≤ Real.log (K ^ 2) :=
          Real.log_le_log (by positivity) hle
      _ = 2 * Real.log K := by
          rw [Real.log_pow]
          norm_num
  · have e : c / alpha = c * N / A.card := by
      show c / ((A.card : ℝ) / N) = c * N / A.card
      rw [div_div_eq_mul_div]
    have hle : c / alpha ≤ K ^ 3 := by
      rw [e, div_le_iff₀ hA0]
      linarith
    have h0 : 0 ≤ c / alpha := by
      rw [e]
      positivity
    calc (c / alpha) ^ ((1 : ℝ) / 3) ≤ (K ^ 3) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow h0 hle (by norm_num)
      _ = K := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
          norm_num
