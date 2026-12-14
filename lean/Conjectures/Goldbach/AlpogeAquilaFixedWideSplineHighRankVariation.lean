import Mathlib
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SpectrumBudget29
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.EndpointFinal29

theorem Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation : (by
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
    let W := fun k : ℕ => V g (k+4)
    (∀ k : ℕ, MeasureTheory.IntegrableOn (density g (k+4)) (simplex (k+4))) ∧
      Summable W ∧ 2 * (∑' k, W k) < (997414938/1000000000 : ℝ)) := by
  have hc : (![4318, 4218, 4562, 4133, 3209, 2167, 1250, 564, 117, -134, -248, -279, -265, -231, -189, -149, -113, -85, -67, -62, -76, -113, -177, -262, -355, -426, -439, -361, -507] : Fin 29 → ℝ) = WideSpline29.c29 := rfl
  have hg : ∀ t : ℝ,
      (@ite ℝ (t ≤ 1 / 2) (Classical.propDecidable _)
        (-(∑ i : Fin 29, WideSpline29.c29 i / 20000 *
            ((max 0 (1 + (i.val : ℝ) / 2 - 5000 * (1 / 2 - t))) ^ 2 -
             (max 0 (1 / 2 + (i.val : ℝ) / 2 - 5000 * (1 / 2 - t))) ^ 2)) / 5000)
        ((∑ i : Fin 29, WideSpline29.c29 i / 20000 *
            ((max 0 (1 + (i.val : ℝ) / 2 - 5000 * (t - 1 / 2))) ^ 2 -
             (max 0 (1 / 2 + (i.val : ℝ) / 2 - 5000 * (t - 1 / 2))) ^ 2)) / 5000)) =
      WideSpline29.g29 t := by
    intro t
    unfold WideSpline29.g29 WideSpline29.q29
    by_cases h : t ≤ 1 / 2
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  dsimp only
  simp_rw [hc, hg]
  have hsum : Summable (AquilaSpline.variation 1 WideSpline29.g29) :=
    AquilaSpline.summable_variation WideSpline29.g29_pair zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact AquilaSpline.density_integrable_of_contDiff (k + 4) zero_lt_one WideSpline29.g29_contDiff
  · exact (summable_nat_add_iff 4).mpr hsum
  · have hsplit := hsum.sum_add_tsum_nat_add 4
    have hnonneg : ∀ k : ℕ, 0 ≤ AquilaSpline.variation 1 WideSpline29.g29 k := by
      intro k
      have hm : MeasurableSet (AquilaSpline.simplex k 1) := by
        have h1 : MeasurableSet {u : Fin k → ℝ | ∀ i, 0 < u i} := by
          rw [show {u : Fin k → ℝ | ∀ i, 0 < u i} = ⋂ i : Fin k, {u : Fin k → ℝ | 0 < u i} by
            ext u; simp]
          exact MeasurableSet.iInter (fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i))
        have h2 : MeasurableSet {u : Fin k → ℝ | (∑ i, u i) < 1} :=
          measurableSet_lt (Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)) measurable_const
        exact h1.inter h2
      unfold AquilaSpline.variation AquilaSpline.density
      apply MeasureTheory.setIntegral_nonneg hm
      intro u hu
      apply div_nonneg (abs_nonneg _)
      apply mul_nonneg (Nat.cast_nonneg _)
      apply Finset.prod_nonneg
      intro i _
      unfold AquilaSpline.coord
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        linarith [hu.2]
      · intro j
        simp only [Fin.snoc_castSucc]
        exact (hu.1 j).le
    have hhead : 0 ≤ ∑ i ∈ Finset.range 4, AquilaSpline.variation 1 WideSpline29.g29 i :=
      Finset.sum_nonneg (fun i _ ↦ hnonneg i)
    have hrec := WideSpline29.variation_receipt29 WideSpline29.checkedEndpoints29
    have hle : (∑' k, AquilaSpline.variation 1 WideSpline29.g29 (k + 4)) ≤
        ∑' k, AquilaSpline.variation 1 WideSpline29.g29 k := by
      linarith
    have hlt : 2 * (∑' k, AquilaSpline.variation 1 WideSpline29.g29 (k + 4)) <
        (997414938 / 1000000000 : ℝ) := by
      linarith
    exact hlt
