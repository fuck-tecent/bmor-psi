import Mathlib
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SpectrumBudgetG
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.EndpointFinalG

set_option maxRecDepth 10000 in
theorem Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation : (by
  classical
  exact
    let simplex := fun k : ℕ =>
      {u : Fin k → ℝ | (∀ i, 0 < u i) ∧ (∑ i, u i) < 1}
    let coordinates := fun (k : ℕ) (u : Fin k → ℝ) => Fin.snoc u (1 - ∑ i, u i)
    let diff := fun (k : ℕ) (g : ℝ → ℝ) (x : Fin (k+1) → ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1 : ℝ)^J.card * g (∑ j ∈ J,x j)
    let density := fun (g : ℝ → ℝ) (k : ℕ) (u : Fin k → ℝ) =>
      |diff k g (coordinates k u)| /
        ((Nat.factorial (k+1) : ℝ) * (∏ i : Fin (k+1), coordinates k u i))
    let V := fun (g : ℝ → ℝ) (k : ℕ) => ∫ u in simplex k, density g k u
    let c : Fin 29 → ℝ := ![4318, 4218, 4562, 4133, 3209, 2167, 1250, 564, 117, -134, -248, -279, -265, -231, -189, -149, -113, -85, -67, -62, -76, -113, -177, -262, -355, -426, -439, -361, -507]
    let q := fun z : ℝ =>
      ∑ i : Fin 29, c i / 20000 *
        ((max 0 (1 + (i.val : ℝ)/2 - z))^2 -
         (max 0 (1/2 + (i.val : ℝ)/2 - z))^2)
    let g := fun t : ℝ =>
      if t ≤ 1/2 then -(q (5000*(1/2-t))) / 5000 else q (5000*(t-1/2)) / 5000
    (∀ k : ℕ, k < 91 →
      MeasureTheory.IntegrableOn (density g (k+4)) (simplex (k+4))) ∧
      2 * (∑ k ∈ Finset.range 91, V g (k+4)) < (997413938/1000000000 : ℝ)) := by
  change (∀ k : ℕ, k < 91 → MeasureTheory.IntegrableOn (AquilaSpline.density (k := k + 4) 1 AquilaSpline.FiniteWideG.gFrozen) (AquilaSpline.simplex (k + 4) 1)) ∧
    2 * (∑ k ∈ Finset.range 91, AquilaSpline.variation 1 AquilaSpline.FiniteWideG.gFrozen (k + 4)) < (997413938 / 1000000000 : ℝ)
  rw [← funext AquilaSpline.FiniteWideG.profileG_eq_gFrozen]
  constructor
  · intro k _
    exact AquilaSpline.density_integrable_of_contDiff (k + 4) zero_lt_one AquilaSpline.FiniteWideG.profileG_contDiff
  · let f := AquilaSpline.variation 1 AquilaSpline.FiniteWideG.profileG
    have hs : Summable f := AquilaSpline.summable_variation AquilaSpline.FiniteWideG.profileG_pair zero_lt_one
    have ht : Summable (fun k : ℕ ↦ f (k + 4)) := hs.comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)
    have hfin : (∑ k ∈ Finset.range 91, f (k + 4)) ≤ ∑' k, f (k + 4) := ht.sum_le_tsum (Finset.range 91) (fun k _ ↦ AquilaSpline.FiniteWideG.variation_nonneg_G (k + 4))
    have hhead : 0 ≤ ∑ i ∈ Finset.range 4, f i := Finset.sum_nonneg (fun i _ ↦ AquilaSpline.FiniteWideG.variation_nonneg_G i)
    have hsum := hs.sum_add_tsum_nat_add 4
    have hall : 2 * ∑' i, f i < (997413938 / 1000000000 : ℝ) := AquilaSpline.FiniteWideG.variation_receipt_G AquilaSpline.FiniteWideG.checkedEndpointsG
    change 2 * (∑ k ∈ Finset.range 91, f (k + 4)) < _
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hfin (by norm_num : (0 : ℝ) ≤ 2))
    apply lt_of_le_of_lt _ hall
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [← hsum]
    exact le_add_of_nonneg_left hhead
