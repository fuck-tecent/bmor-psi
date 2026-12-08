import Mathlib

/-!
Region S1 of the kernel plan: the Schur test (duality principle) for a finite family of finite
measures, with a nonnegative majorant weight.
-/

namespace KcKer

open MeasureTheory

section schur

variable {ι : Type*} {X : Type*} [MeasurableSpace X]

/-- the linear form attached to the coefficients -/
noncomputable def sF (I : Finset ℕ) (b : ℕ → ℂ) (e : ℕ → ι → X → ℂ) (i : ι) (x : X) : ℂ :=
  ∑ n ∈ I, b n * e n i x

/-- the kernel of the dual form -/
noncomputable def sG (J : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ι → X → ℂ) (i j : ι) (x y : X) : ℂ :=
  ∑ n ∈ J, (w n : ℂ) * e n i x * (starRingEnd ℂ) (e n j y)

theorem sF_measurable (I : Finset ℕ) (b : ℕ → ℂ) (e : ℕ → ι → X → ℂ)
    (hem : ∀ n i, Measurable (e n i)) (i : ι) : Measurable (sF I b e i) := by
  unfold sF
  exact Finset.measurable_sum I (fun n _ => (hem n i).const_mul (b n))

theorem sF_bound (I : Finset ℕ) (b : ℕ → ℂ) (e : ℕ → ι → X → ℂ)
    (he1 : ∀ n i x, ‖e n i x‖ ≤ 1) (i : ι) (x : X) : ‖sF I b e i x‖ ≤ ∑ n ∈ I, ‖b n‖ := by
  unfold sF
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (he1 n i x)

theorem sF_mul (I : Finset ℕ) (b : ℕ → ℂ) (e : ℕ → ι → X → ℂ) (i : ι) (x : X) (c : ℂ) :
    ∑ n ∈ I, b n * (c * e n i x) = c * sF I b e i x := by
  unfold sF
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun n _ => by ring)

theorem sG_measurable (J : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ι → X → ℂ)
    (hem : ∀ n i, Measurable (e n i)) (i j : ι) :
    Measurable (fun p : X × X => sG J w e i j p.1 p.2) := by
  unfold sG
  refine Finset.measurable_sum J (fun n _ => ?_)
  exact (((hem n i).comp measurable_fst).const_mul _).mul
    (Complex.continuous_conj.measurable.comp ((hem n j).comp measurable_snd))

theorem sG_bound (J : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ι → X → ℂ)
    (he1 : ∀ n i x, ‖e n i x‖ ≤ 1) (hw0 : ∀ n, 0 ≤ w n) (i j : ι) (x y : X) :
    ‖sG J w e i j x y‖ ≤ ∑ n ∈ J, w n := by
  unfold sG
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 n), Complex.norm_conj]
  have h1 := he1 n i x
  have h2 := he1 n j y
  have h3 : w n * ‖e n i x‖ ≤ w n * 1 := mul_le_mul_of_nonneg_left h1 (hw0 n)
  calc w n * ‖e n i x‖ * ‖e n j y‖ ≤ w n * 1 * 1 :=
        mul_le_mul h3 h2 (norm_nonneg _) (by linarith [hw0 n])
    _ = w n := by ring

theorem sG_symm (J : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ι → X → ℂ) (i j : ι) (x y : X) :
    ‖sG J w e i j x y‖ = ‖sG J w e j i y x‖ := by
  have h : sG J w e j i y x = (starRingEnd ℂ) (sG J w e i j x y) := by
    unfold sG
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  rw [h, Complex.norm_conj]

theorem bdd_int_complex {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (f : Y → ℂ) (hf : Measurable f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem bdd_int_real {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (f : Y → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Step 1 of the duality argument: the quadratic form as a linear combination. -/
theorem schur_step1 [Fintype ι] (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (I : Finset ℕ) (e : ℕ → ι → X → ℂ) (hem : ∀ n i, Measurable (e n i))
    (he1 : ∀ n i x, ‖e n i x‖ ≤ 1) (b : ℕ → ℂ) :
    (((∑ i, ∫ x, ‖sF I b e i x‖ ^ 2 ∂(μ i) : ℝ)) : ℂ) =
      ∑ n ∈ I, b n * ∑ i, ∫ x, (starRingEnd ℂ) (sF I b e i x) * e n i x ∂(μ i) := by
  have hFm : ∀ i, Measurable (sF I b e i) := sF_measurable I b e hem
  have hFb : ∀ i x, ‖sF I b e i x‖ ≤ ∑ n ∈ I, ‖b n‖ := sF_bound I b e he1
  have hCF : 0 ≤ ∑ n ∈ I, ‖b n‖ := Finset.sum_nonneg (fun n _ => norm_nonneg _)
  rw [Complex.ofReal_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← integral_complex_ofReal]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    show ((‖sF I b e i x‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ I, b n * ((starRingEnd ℂ) (sF I b e i x) * e n i x)
    rw [sF_mul, Complex.conj_mul']
    push_cast
    rfl
  · intro n _
    refine bdd_int_complex (μ i) _ ?_ (‖b n‖ * ((∑ n ∈ I, ‖b n‖) * 1)) ?_
    · exact ((Complex.continuous_conj.measurable.comp (hFm i)).mul (hem n i)).const_mul (b n)
    · intro x
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hFb i x) (he1 n i x) (norm_nonneg _) hCF) (norm_nonneg _)

theorem sA_measurable (I : Finset ℕ) (b : ℕ → ℂ) (e : ℕ → ι → X → ℂ)
    (hem : ∀ n i, Measurable (e n i)) (n : ℕ) (i : ι) :
    Measurable (fun x => (starRingEnd ℂ) (sF I b e i x) * e n i x) :=
  (Complex.continuous_conj.measurable.comp (sF_measurable I b e hem i)).mul (hem n i)

theorem sA_bound (I : Finset ℕ) (b : ℕ → ℂ) (e : ℕ → ι → X → ℂ)
    (he1 : ∀ n i x, ‖e n i x‖ ≤ 1) (n : ℕ) (i : ι) (x : X) :
    ‖(starRingEnd ℂ) (sF I b e i x) * e n i x‖ ≤ ∑ n ∈ I, ‖b n‖ := by
  rw [norm_mul, Complex.norm_conj]
  have h1 := sF_bound I b e he1 i x
  have h2 := he1 n i x
  have h0 : 0 ≤ ∑ n ∈ I, ‖b n‖ := Finset.sum_nonneg (fun n _ => norm_nonneg _)
  calc ‖sF I b e i x‖ * ‖e n i x‖ ≤ (∑ n ∈ I, ‖b n‖) * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) h0
    _ = ∑ n ∈ I, ‖b n‖ := mul_one _

/-- Step 2 of the duality argument: the weighted square sum of the dual coefficients as a sum of
double integrals against the kernel. -/
theorem schur_step2 [Fintype ι] (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (I J : Finset ℕ) (e : ℕ → ι → X → ℂ) (hem : ∀ n i, Measurable (e n i))
    (he1 : ∀ n i x, ‖e n i x‖ ≤ 1) (w : ℕ → ℝ) (b : ℕ → ℂ) :
    (((∑ n ∈ J, w n * ‖∑ i, ∫ x, (starRingEnd ℂ) (sF I b e i x) * e n i x ∂(μ i)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ i, ∑ j, ∫ p, (starRingEnd ℂ) (sF I b e i p.1) * sF I b e j p.2 * sG J w e i j p.1 p.2
        ∂((μ i).prod (μ j)) := by
  have hAi : ∀ n i, Integrable (fun x => (starRingEnd ℂ) (sF I b e i x) * e n i x) (μ i) :=
    fun n i => bdd_int_complex (μ i) _ (sA_measurable I b e hem n i) _ (sA_bound I b e he1 n i)
  have hAc : ∀ n i,
      Integrable (fun x => (starRingEnd ℂ) ((starRingEnd ℂ) (sF I b e i x) * e n i x)) (μ i) :=
    fun n i => bdd_int_complex (μ i) _
      (Complex.continuous_conj.measurable.comp (sA_measurable I b e hem n i)) _
      (fun x => by rw [Complex.norm_conj]; exact sA_bound I b e he1 n i x)
  have hkey : ∀ n : ℕ,
      (((‖∑ i, ∫ x, (starRingEnd ℂ) (sF I b e i x) * e n i x ∂(μ i)‖ ^ 2 : ℝ)) : ℂ) =
        ∑ i, ∑ j, ∫ p : X × X, ((starRingEnd ℂ) (sF I b e i p.1) * e n i p.1) *
          (starRingEnd ℂ) ((starRingEnd ℂ) (sF I b e j p.2) * e n j p.2) ∂((μ i).prod (μ j)) := by
    intro n
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
    simp_rw [← integral_conj]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [← integral_prod_mul]
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, hkey, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    simp only [map_mul, Complex.conj_conj]
    unfold sG
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  · intro n _
    exact (Integrable.mul_prod (hAi n i) (hAc n j)).const_mul _

/-- Step 3 of the duality argument: one block of the double integral. -/
theorem schur_step3 (μi μj : Measure X) [IsFiniteMeasure μi] [IsFiniteMeasure μj]
    (Fi Fj : X → ℂ) (hFi : Measurable Fi) (hFj : Measurable Fj) (CF : ℝ)
    (hbi : ∀ x, ‖Fi x‖ ≤ CF) (hbj : ∀ x, ‖Fj x‖ ≤ CF) (G : X → X → ℂ)
    (hGm : Measurable (fun p : X × X => G p.1 p.2)) (CG : ℝ) (hGb : ∀ x y, ‖G x y‖ ≤ CG) :
    Integrable (fun x => ‖Fi x‖ ^ 2 * ∫ y, ‖G x y‖ ∂μj) μi ∧
    Integrable (fun y => ‖Fj y‖ ^ 2 * ∫ x, ‖G x y‖ ∂μi) μj ∧
    ‖∫ p, (starRingEnd ℂ) (Fi p.1) * Fj p.2 * G p.1 p.2 ∂(μi.prod μj)‖ ≤
      (1 / 2) * (∫ x, ‖Fi x‖ ^ 2 * ∫ y, ‖G x y‖ ∂μj ∂μi) +
        (1 / 2) * (∫ y, ‖Fj y‖ ^ 2 * ∫ x, ‖G x y‖ ∂μi ∂μj) := by
  have hI1 : Integrable (fun p : X × X => ‖Fi p.1‖ ^ 2 * ‖G p.1 p.2‖) (μi.prod μj) := by
    refine bdd_int_real _ _ ?_ (CF ^ 2 * CG) ?_
    · exact ((hFi.comp measurable_fst).norm.pow_const 2).mul hGm.norm
    · intro p
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hbi p.1) 2) (hGb p.1 p.2)
        (norm_nonneg _) (sq_nonneg CF)
  have hI2 : Integrable (fun p : X × X => ‖Fj p.2‖ ^ 2 * ‖G p.1 p.2‖) (μi.prod μj) := by
    refine bdd_int_real _ _ ?_ (CF ^ 2 * CG) ?_
    · exact ((hFj.comp measurable_snd).norm.pow_const 2).mul hGm.norm
    · intro p
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hbj p.2) 2) (hGb p.1 p.2)
        (norm_nonneg _) (sq_nonneg CF)
  have hL1 := hI1.integral_prod_left
  have hR2 := hI2.integral_prod_right
  simp only [integral_const_mul] at hL1 hR2
  refine ⟨hL1, hR2, ?_⟩
  have hpt : ∀ p : X × X, ‖(starRingEnd ℂ) (Fi p.1) * Fj p.2 * G p.1 p.2‖ ≤
      (1 / 2) * (‖Fi p.1‖ ^ 2 * ‖G p.1 p.2‖) + (1 / 2) * (‖Fj p.2‖ ^ 2 * ‖G p.1 p.2‖) := by
    intro p
    rw [norm_mul, norm_mul, Complex.norm_conj]
    nlinarith [mul_nonneg (norm_nonneg (G p.1 p.2)) (sq_nonneg (‖Fi p.1‖ - ‖Fj p.2‖))]
  have h1 := norm_integral_le_of_norm_le ((hI1.const_mul (1 / 2)).add (hI2.const_mul (1 / 2)))
    (Filter.Eventually.of_forall hpt)
  rw [integral_add' (hI1.const_mul (1 / 2)) (hI2.const_mul (1 / 2)), integral_const_mul,
    integral_const_mul, integral_prod _ hI1, integral_prod_symm _ hI2] at h1
  simp only [integral_const_mul] at h1
  exact h1

/-- Step 4 of the duality argument: the row sums of the kernel. -/
theorem schur_step4 [Fintype ι] (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (I J : Finset ℕ) (e : ℕ → ι → X → ℂ) (hem : ∀ n i, Measurable (e n i))
    (he1 : ∀ n i x, ‖e n i x‖ ≤ 1) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (b : ℕ → ℂ) (K : ℝ)
    (hK : ∀ i, ∀ᵐ x ∂(μ i), ∑ j, ∫ y, ‖sG J w e i j x y‖ ∂(μ j) ≤ K) (i : ι) :
    ∑ j, ∫ x, ‖sF I b e i x‖ ^ 2 * ∫ y, ‖sG J w e i j x y‖ ∂(μ j) ∂(μ i) ≤
      K * ∫ x, ‖sF I b e i x‖ ^ 2 ∂(μ i) := by
  have hFm := sF_measurable I b e hem
  have hFb := sF_bound I b e he1
  have hGm := sG_measurable J w e hem
  have hGb := sG_bound J w e he1 hw0
  have hint : ∀ j, Integrable
      (fun x => ‖sF I b e i x‖ ^ 2 * ∫ y, ‖sG J w e i j x y‖ ∂(μ j)) (μ i) :=
    fun j => (schur_step3 (μ i) (μ j) (sF I b e i) (sF I b e j) (hFm i) (hFm j) _ (hFb i)
      (hFb j) (sG J w e i j) (hGm i j) _ (hGb i j)).1
  have hF2 : Integrable (fun x => ‖sF I b e i x‖ ^ 2) (μ i) :=
    bdd_int_real (μ i) _ ((hFm i).norm.pow_const 2) ((∑ n ∈ I, ‖b n‖) ^ 2) (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hFb i x) 2)
  rw [← integral_finsetSum _ (fun j _ => hint j), ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ (fun j _ => hint j)) (hF2.const_mul K) ?_
  filter_upwards [hK i] with x hx
  rw [← Finset.mul_sum]
  calc ‖sF I b e i x‖ ^ 2 * ∑ j, ∫ y, ‖sG J w e i j x y‖ ∂(μ j)
      ≤ ‖sF I b e i x‖ ^ 2 * K := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = K * ‖sF I b e i x‖ ^ 2 := mul_comm _ _

/-- Step 5 of the duality argument: the column sums of the kernel. -/
theorem schur_step5 [Fintype ι] (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (I J : Finset ℕ) (e : ℕ → ι → X → ℂ) (hem : ∀ n i, Measurable (e n i))
    (he1 : ∀ n i x, ‖e n i x‖ ≤ 1) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (b : ℕ → ℂ) (K : ℝ)
    (hK : ∀ i, ∀ᵐ x ∂(μ i), ∑ j, ∫ y, ‖sG J w e i j x y‖ ∂(μ j) ≤ K) (j : ι) :
    ∑ i, ∫ y, ‖sF I b e j y‖ ^ 2 * ∫ x, ‖sG J w e i j x y‖ ∂(μ i) ∂(μ j) ≤
      K * ∫ y, ‖sF I b e j y‖ ^ 2 ∂(μ j) := by
  have hFm := sF_measurable I b e hem
  have hFb := sF_bound I b e he1
  have hGm := sG_measurable J w e hem
  have hGb := sG_bound J w e he1 hw0
  have hint : ∀ i, Integrable
      (fun y => ‖sF I b e j y‖ ^ 2 * ∫ x, ‖sG J w e i j x y‖ ∂(μ i)) (μ j) :=
    fun i => (schur_step3 (μ i) (μ j) (sF I b e i) (sF I b e j) (hFm i) (hFm j) _ (hFb i)
      (hFb j) (sG J w e i j) (hGm i j) _ (hGb i j)).2.1
  have hF2 : Integrable (fun y => ‖sF I b e j y‖ ^ 2) (μ j) :=
    bdd_int_real (μ j) _ ((hFm j).norm.pow_const 2) ((∑ n ∈ I, ‖b n‖) ^ 2) (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hFb j x) 2)
  rw [← integral_finsetSum _ (fun i _ => hint i), ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hint i)) (hF2.const_mul K) ?_
  filter_upwards [hK j] with y hy
  rw [← Finset.mul_sum]
  have hsym : ∑ i, ∫ x, ‖sG J w e i j x y‖ ∂(μ i) = ∑ i, ∫ x, ‖sG J w e j i y x‖ ∂(μ i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact sG_symm J w e i j x y
  rw [hsym]
  calc ‖sF I b e j y‖ ^ 2 * ∑ i, ∫ x, ‖sG J w e j i y x‖ ∂(μ i)
      ≤ ‖sF I b e j y‖ ^ 2 * K := mul_le_mul_of_nonneg_left hy (sq_nonneg _)
    _ = K * ‖sF I b e j y‖ ^ 2 := mul_comm _ _

/-- Schur test with a majorant weight, for a finite family of finite measures. -/
theorem schur_family [Fintype ι] (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (I J : Finset ℕ) (hIJ : I ⊆ J) (e : ℕ → ι → X → ℂ) (hem : ∀ n i, Measurable (e n i))
    (he1 : ∀ n i x, ‖e n i x‖ ≤ 1) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n ∈ I, 1 ≤ w n)
    (b : ℕ → ℂ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i, ∀ᵐ x ∂(μ i), ∑ j, ∫ y, ‖sG J w e i j x y‖ ∂(μ j) ≤ K) :
    ∑ i, ∫ x, ‖sF I b e i x‖ ^ 2 ∂(μ i) ≤ K * ∑ n ∈ I, ‖b n‖ ^ 2 := by
  have hFm := sF_measurable I b e hem
  have hFb := sF_bound I b e he1
  have hGm := sG_measurable J w e hem
  have hGb := sG_bound J w e he1 hw0
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ i, ∫ x, ‖sF I b e i x‖ ^ 2 ∂(μ i) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℂ, Φ = fun n =>
      ∑ i, ∫ x, (starRingEnd ℂ) (sF I b e i x) * e n i x ∂(μ i) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact Finset.sum_nonneg (fun i _ => integral_nonneg (fun x => sq_nonneg _))
  have h1 : ((L : ℝ) : ℂ) = ∑ n ∈ I, b n * Φ n := by
    rw [hL, hΦ]
    exact schur_step1 μ I e hem he1 b
  have h2 : L ^ 2 ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * ∑ n ∈ I, ‖Φ n‖ ^ 2 := by
    have hn : L = ‖∑ n ∈ I, b n * Φ n‖ := by
      rw [← h1, Complex.norm_real, Real.norm_of_nonneg hL0]
    have hle : L ≤ ∑ n ∈ I, ‖b n‖ * ‖Φ n‖ := by
      rw [hn]
      exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun n _ => norm_mul _ _)))
    calc L ^ 2 ≤ (∑ n ∈ I, ‖b n‖ * ‖Φ n‖) ^ 2 := pow_le_pow_left₀ hL0 hle 2
      _ ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * ∑ n ∈ I, ‖Φ n‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq I _ _
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ n ∈ J, w n * ‖Φ n‖ ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg (fun n _ => mul_nonneg (hw0 n) (sq_nonneg _))
  have h3 : ∑ n ∈ I, ‖Φ n‖ ^ 2 ≤ S := by
    rw [hS]
    calc ∑ n ∈ I, ‖Φ n‖ ^ 2 ≤ ∑ n ∈ I, w n * ‖Φ n‖ ^ 2 :=
          Finset.sum_le_sum (fun n hn => le_mul_of_one_le_left (sq_nonneg _) (hw1 n hn))
      _ ≤ ∑ n ∈ J, w n * ‖Φ n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hIJ
            (fun n _ _ => mul_nonneg (hw0 n) (sq_nonneg _))
  have h4 : ((S : ℝ) : ℂ) = ∑ i, ∑ j, ∫ p, (starRingEnd ℂ) (sF I b e i p.1) * sF I b e j p.2 *
      sG J w e i j p.1 p.2 ∂((μ i).prod (μ j)) := by
    rw [hS, hΦ]
    exact schur_step2 μ I J e hem he1 w b
  have h5 : S ≤ K * L := by
    have hn : S = ‖((S : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    rw [hn, h4]
    have hb3 : ∀ i j, ‖∫ p, (starRingEnd ℂ) (sF I b e i p.1) * sF I b e j p.2 *
        sG J w e i j p.1 p.2 ∂((μ i).prod (μ j))‖ ≤
        (1 / 2) * (∫ x, ‖sF I b e i x‖ ^ 2 * ∫ y, ‖sG J w e i j x y‖ ∂(μ j) ∂(μ i)) +
          (1 / 2) * (∫ y, ‖sF I b e j y‖ ^ 2 * ∫ x, ‖sG J w e i j x y‖ ∂(μ i) ∂(μ j)) :=
      fun i j => (schur_step3 (μ i) (μ j) (sF I b e i) (sF I b e j) (hFm i) (hFm j) _ (hFb i)
        (hFb j) (sG J w e i j) (hGm i j) _ (hGb i j)).2.2
    have hU : ∑ i, ∑ j, ∫ x, ‖sF I b e i x‖ ^ 2 * ∫ y, ‖sG J w e i j x y‖ ∂(μ j) ∂(μ i) ≤
        K * L := by
      rw [hL, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => schur_step4 μ I J e hem he1 w hw0 b K hK i)
    have hV : ∑ i, ∑ j, ∫ y, ‖sF I b e j y‖ ^ 2 * ∫ x, ‖sG J w e i j x y‖ ∂(μ i) ∂(μ j) ≤
        K * L := by
      rw [Finset.sum_comm, hL, Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => schur_step5 μ I J e hem he1 w hw0 b K hK j)
    calc ‖∑ i, ∑ j, ∫ p, (starRingEnd ℂ) (sF I b e i p.1) * sF I b e j p.2 *
          sG J w e i j p.1 p.2 ∂((μ i).prod (μ j))‖
        ≤ ∑ i, ∑ j, ‖∫ p, (starRingEnd ℂ) (sF I b e i p.1) * sF I b e j p.2 *
          sG J w e i j p.1 p.2 ∂((μ i).prod (μ j))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
      _ ≤ ∑ i, ∑ j, ((1 / 2) *
            (∫ x, ‖sF I b e i x‖ ^ 2 * ∫ y, ‖sG J w e i j x y‖ ∂(μ j) ∂(μ i)) +
          (1 / 2) * (∫ y, ‖sF I b e j y‖ ^ 2 * ∫ x, ‖sG J w e i j x y‖ ∂(μ i) ∂(μ j))) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb3 i j))
      _ = (1 / 2) * (∑ i, ∑ j,
            ∫ x, ‖sF I b e i x‖ ^ 2 * ∫ y, ‖sG J w e i j x y‖ ∂(μ j) ∂(μ i)) +
          (1 / 2) * (∑ i, ∑ j,
            ∫ y, ‖sF I b e j y‖ ^ 2 * ∫ x, ‖sG J w e i j x y‖ ∂(μ i) ∂(μ j)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ K * L := by linarith
  rw [← hL]
  have h6 : L ^ 2 ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * (K * L) :=
    h2.trans (mul_le_mul_of_nonneg_left (h3.trans h5)
      (Finset.sum_nonneg (fun n _ => sq_nonneg _)))
  rcases eq_or_lt_of_le hL0 with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hK0 (Finset.sum_nonneg (fun n _ => sq_nonneg _))
  · have h7 : L * L ≤ (K * ∑ n ∈ I, ‖b n‖ ^ 2) * L := by
      calc L * L = L ^ 2 := (sq L).symm
        _ ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * (K * L) := h6
        _ = (K * ∑ n ∈ I, ‖b n‖ ^ 2) * L := by ring
    exact le_of_mul_le_mul_right h7 hpos

end schur

end KcKer
