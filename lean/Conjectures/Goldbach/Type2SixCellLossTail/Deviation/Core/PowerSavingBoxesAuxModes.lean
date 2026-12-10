import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingDefs

/-
Candidate port from goldbach-frontier b9a1090c996159da138958e0939535a836e49d63.
Original authors and contributors; Apache-2.0. Exact inputs and source removals are bound in the adjacent manifest.
Isolated static candidate: no compilation or formal verification has been run.
-/

/-! Grouped lengths and the finite Fourier transform of the product cutoff. -/

namespace Goldbach.GlobalDeviation
open Goldbach
variable {σ : ℝ}
open Finset
open scoped Classical
noncomputable section

namespace Boxes

private lemma crossing {ι : Type*} [DecidableEq ι] (D : ι → ℝ) {R : ℝ} (hR : 1 < R)
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ R) (s : Finset ι) (hs : R ≤ ∏ i ∈ s, D i) :
    ∃ t ⊆ s, R ≤ ∏ i ∈ t, D i ∧ (∏ i ∈ t, D i) ≤ R * R := by
  induction s using Finset.induction_on with
  | empty => simp at hs; linarith
  | @insert a s ha ih =>
    by_cases h : R ≤ ∏ i ∈ s, D i
    · obtain ⟨t, ht, hlo, hhi⟩ := ih h
      exact ⟨t, ht.trans (subset_insert _ _), hlo, hhi⟩
    · refine ⟨_, Subset.rfl, hs, ?_⟩
      rw [prod_insert ha]
      exact mul_le_mul (hD a).2 (le_of_not_ge h) (prod_nonneg fun i _ => (hD i).1)
        (by linarith)

theorem group_lengths : ps_group_lengths := by
  intro p
  refine ⟨3, le_rfl, ?_⟩
  intro X hX l D _ _ hD hfull
  have hx : 1 < x X := by unfold x; exact_mod_cast (show 1 < X by omega)
  have hmargin := p.margin
  unfold rangeGap at hmargin
  have hbu : b p < u p := by unfold b u a c; linarith [p.s_pos]
  have hr : 0 < r p := by unfold r u a c; linarith [p.c_lt, p.s_pos]
  have hR := Real.one_lt_rpow hx hr
  have hru : r p ≤ u p := by unfold r at *; linarith
  have hprod : ∃ I : Finset (Fin l), x X ^ r p ≤ ∏ i ∈ I, (D i : ℝ) ∧
      (∏ i ∈ I, (D i : ℝ)) ≤ x X ^ u p := by
    by_cases hl : ∃ i, x X ^ r p ≤ (D i : ℝ)
    · obtain ⟨i, hi⟩ := hl
      refine ⟨{i}, by simpa using hi, ?_⟩
      simpa using (hD i).2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hbu.le)
    · push Not at hl
      obtain ⟨I, _, hlo, hhi⟩ := crossing (fun i => (D i : ℝ)) hR
        (fun i => ⟨Nat.cast_nonneg _, (hl i).le⟩) univ
        ((Real.rpow_le_rpow_of_exponent_le hx.le hru).trans hfull.le)
      refine ⟨I, hlo, hhi.trans_eq ?_⟩
      rw [← Real.rpow_add (by linarith : 0 < x X)]
      congr 1
      unfold r
      ring
  obtain ⟨I, hlo, hhi⟩ := hprod
  have hp : 1 < ∏ i ∈ Iᶜ, (D i : ℝ) := by
    rw [← prod_mul_prod_compl I] at hfull
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (prod_nonneg fun (i : Fin l) (_ : i ∈ I) => Nat.cast_nonneg (D i))
    linarith
  refine ⟨I, ?_, ?_, hlo, hhi, ?_⟩
  · by_contra! h
    simp [h] at hlo
    linarith
  · by_contra! h
    simp [h] at hp
  · exact_mod_cast hp

end Boxes
end
end Goldbach.GlobalDeviation
