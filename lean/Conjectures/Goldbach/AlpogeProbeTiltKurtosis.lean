import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeTiltKurtosis : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℕ → ℝ), (∀ x, 0 ≤ w x) →
    let S := Finset.range (N+1)
    let c : ℕ → ℝ := fun x => w x*w (N-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, c x*(2*(x:ℝ)-N)^j
    (∀ h : ℝ, 0 ≤ h → h^2*M 0 ≤ M 2 →
     (M 2-h^2*M 0)^2 ≤ M 4 * ∑ x ∈ S, if h < |2*(x:ℝ)-N| then c x else 0)) := by
  classical
  dsimp only
  intro N w hw h hh hM
  let S : Finset ℕ := Finset.range (N + 1)
  let c : ℕ → ℝ := fun x => w x * w (N - x)
  let T : Finset ℕ := S.filter (fun (x : ℕ) => h < |2 * (x : ℝ) - (N : ℝ)|)
  have hc_nonneg : ∀ x : ℕ, 0 ≤ c x := fun x => mul_nonneg (hw x) (hw (N - x))
  have h1 : (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2) -
      h ^ 2 * (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 0) ≤
      ∑ x ∈ T, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2 := by
    have hrew : (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2) -
        h ^ 2 * (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 0) =
        ∑ x ∈ S, c x * ((2 * (x : ℝ) - (N : ℝ)) ^ 2 - h ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hrew, ← Finset.sum_filter_add_sum_filter_not S (fun (x : ℕ) => h < |2 * (x : ℝ) - (N : ℝ)|)]
    have hpart1 : ∑ x ∈ T, c x * ((2 * (x : ℝ) - (N : ℝ)) ^ 2 - h ^ 2) ≤
        ∑ x ∈ T, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      have : 0 ≤ c x * h ^ 2 := mul_nonneg (hc_nonneg x) (sq_nonneg h)
      linarith
    have hpart2 : ∑ x ∈ S.filter (fun (x : ℕ) => ¬ h < |2 * (x : ℝ) - (N : ℝ)|),
        c x * ((2 * (x : ℝ) - (N : ℝ)) ^ 2 - h ^ 2) ≤ 0 := by
      refine Finset.sum_nonpos fun x hx => ?_
      have hle : |2 * (x : ℝ) - (N : ℝ)| ≤ h := le_of_not_gt (Finset.mem_filter.mp hx).2
      have hsq : (2 * (x : ℝ) - (N : ℝ)) ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg x) (sub_nonpos.mpr hsq)
    linarith
  have hnonneg : 0 ≤ (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2) -
      h ^ 2 * (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 0) := sub_nonneg.mpr hM
  have hsq1 : ((∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2) -
      h ^ 2 * (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 0)) ^ 2 ≤
      (∑ x ∈ T, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hnonneg h1 2
  have hcs : (∑ x ∈ T, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2) ^ 2 ≤
      (∑ x ∈ T, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 4) * (∑ x ∈ T, c x) := by
    have hrewL : ∑ x ∈ T, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2 =
        ∑ x ∈ T, (Real.sqrt (c x) * (2 * (x : ℝ) - (N : ℝ)) ^ 2) * Real.sqrt (c x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hs := Real.mul_self_sqrt (hc_nonneg x)
      linear_combination -((2 * (x : ℝ) - (N : ℝ)) ^ 2) * hs
    have hrew1 : ∑ x ∈ T, (Real.sqrt (c x) * (2 * (x : ℝ) - (N : ℝ)) ^ 2) ^ 2 =
        ∑ x ∈ T, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 4 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (hc_nonneg x)]
      ring
    have hrew2 : ∑ x ∈ T, (Real.sqrt (c x)) ^ 2 = ∑ x ∈ T, c x :=
      Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hc_nonneg x)
    rw [hrewL, ← hrew1, ← hrew2]
    exact Finset.sum_mul_sq_le_sq_mul_sq T _ _
  have hT_le_S : ∑ x ∈ T, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 4 ≤
      ∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 4 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun x _ _ => ?_
    exact mul_nonneg (hc_nonneg x) (by positivity)
  have hT_nonneg : 0 ≤ ∑ x ∈ T, c x := Finset.sum_nonneg fun x _ => hc_nonneg x
  have hT_eq : (∑ x ∈ T, c x) = ∑ x ∈ S, if h < |2 * (x : ℝ) - (N : ℝ)| then c x else 0 :=
    Finset.sum_filter _ _
  calc
    ((∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2) -
        h ^ 2 * (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 0)) ^ 2
        ≤ (∑ x ∈ T, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2) ^ 2 := hsq1
    _ ≤ (∑ x ∈ T, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 4) * (∑ x ∈ T, c x) := hcs
    _ ≤ (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 4) * (∑ x ∈ T, c x) :=
        mul_le_mul_of_nonneg_right hT_le_S hT_nonneg
    _ = (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 4) *
        (∑ x ∈ S, if h < |2 * (x : ℝ) - (N : ℝ)| then c x else 0) := by rw [hT_eq]
