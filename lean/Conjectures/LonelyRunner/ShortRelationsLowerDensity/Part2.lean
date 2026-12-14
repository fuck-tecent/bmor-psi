import Conjectures.LonelyRunner.ShortRelationsLowerDensity.Part1

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.LonelyRunner.ShortRelationsLowerDensityProof

/-! ### Section 3: Convolved Indicator, Time-Average = Subtorus-Average, and Boundary Cost -/

noncomputable def fejerKernelHat (M : ℕ) (m : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
    ∑ l ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      if k + l = m then ((fejerCoeff M k * fejerCoeff M l / fejerNorm M : ℝ) : ℂ) else 0

lemma fejerKernel_eq_trigPoly (M : ℕ) (_hM : 1 ≤ M) (z : T1) :
    (fejerKernel M z : ℂ) =
      ∑ m ∈ Finset.Icc (-(2 * ((M : ℤ) - 1))) (2 * ((M : ℤ) - 1)),
        fejerKernelHat M m * fourier m z := by
  have hsq : (fejerKernel M z : ℂ) =
      (fejerTrig M z * fejerTrig M z) / (fejerNorm M : ℂ) := by
    unfold fejerKernel
    push_cast
    rw [← Complex.mul_conj', fejerTrig_conj]
  rw [hsq]
  unfold fejerTrig fejerKernelHat
  rw [Finset.sum_mul]
  have h1 : (∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      (fejerCoeff M k : ℂ) * fourier k z *
        ∑ l ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (fejerCoeff M l : ℂ) * fourier l z) /
      (fejerNorm M : ℂ) =
      ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        ∑ l ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          ((fejerCoeff M k * fejerCoeff M l / fejerNorm M : ℝ) : ℂ) * fourier (k + l) z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro l _
    rw [fourier_add]; push_cast; ring
  rw [h1]
  have h2 : ∑ m ∈ Finset.Icc (-(2 * ((M : ℤ) - 1))) (2 * ((M : ℤ) - 1)),
      (∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        ∑ l ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          if k + l = m then ((fejerCoeff M k * fejerCoeff M l / fejerNorm M : ℝ) : ℂ) else 0) *
        fourier m z =
      ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        ∑ l ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          ∑ m ∈ Finset.Icc (-(2 * ((M : ℤ) - 1))) (2 * ((M : ℤ) - 1)),
            (if k + l = m then ((fejerCoeff M k * fejerCoeff M l / fejerNorm M : ℝ) : ℂ) else 0) *
              fourier m z := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
  rw [h2]
  apply Finset.sum_congr rfl; intro k hk
  apply Finset.sum_congr rfl; intro l hl
  simp only [Finset.mem_Icc] at hk hl
  have hmem : k + l ∈ Finset.Icc (-(2 * ((M : ℤ) - 1))) (2 * ((M : ℤ) - 1)) := by
    simp only [Finset.mem_Icc]; omega
  rw [Finset.sum_eq_single (k + l)]
  · simp
  · intro m _ hne; simp [Ne.symm hne]
  · intro h; exact absurd hmem h

noncomputable def psi (M : ℕ) (x : T1) : ℝ :=
  ∫ y : T1, goodSetT.indicator (fun _ => (1 : ℝ)) (x + y) * fejerKernel M y

noncomputable def psiHat (M : ℕ) (m : ℤ) : ℂ :=
  fejerKernelHat M (-m) *
    ∫ u : T1, ((goodSetT.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) * fourier (-m) u

lemma fourier_sub_eq (m : ℤ) (u x : T1) :
    fourier m (u - x) = fourier m u * fourier (-m) x := by
  induction u using QuotientAddGroup.induction_on with
  | H a =>
    induction x using QuotientAddGroup.induction_on with
    | H b =>
      change fourier m ((a - b : ℝ) : T1) = fourier m (a : T1) * fourier (-m) (b : T1)
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1; push_cast; ring

lemma psi_eq_trigPoly (M : ℕ) (hM : 1 ≤ M) (x : T1) :
    (psi M x : ℂ) =
      ∑ m ∈ Finset.Icc (-(2 * ((M : ℤ) - 1))) (2 * ((M : ℤ) - 1)),
        psiHat M m * fourier m x := by
  unfold psi
  have hshift : ∫ y : T1, goodSetT.indicator (fun _ => (1 : ℝ)) (x + y) * fejerKernel M y =
      ∫ u : T1, goodSetT.indicator (fun _ => (1 : ℝ)) u * fejerKernel M (u - x) := by
    have h := integral_add_left_eq_self (μ := (volume : Measure T1))
      (fun u : T1 => goodSetT.indicator (fun _ => (1 : ℝ)) u * fejerKernel M (u - x)) x
    rw [← h]
    congr 1; ext y; simp [add_sub_cancel_left]
  rw [hshift, complex_ofReal_integral]
  have hpt : ∀ u : T1,
      ((goodSetT.indicator (fun _ => (1 : ℝ)) u * fejerKernel M (u - x) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-(2 * ((M : ℤ) - 1))) (2 * ((M : ℤ) - 1)),
        (fejerKernelHat M m * fourier (-m) x) *
          (((goodSetT.indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) * fourier m u) := by
    intro u
    push_cast
    rw [fejerKernel_eq_trigPoly M hM (u - x), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [fourier_sub_eq]; ring
  simp_rw [hpt]
  rw [integral_sum_finset]
  · simp_rw [integral_const_mul]
    refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ _ m₂ _ h; omega
    · intro m hm; refine ⟨-m, ?_, by ring⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m _
      unfold psiHat; simp [neg_neg]; ring
  · intro m _
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun u => ?_)
    · exact ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.indicator measurableSet_goodSetT)).mul
        (fourier m).continuous.measurable).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |goodSetT.indicator (fun _ => (1 : ℝ)) u| ≤ 1 := by
        by_cases hu : u ∈ goodSetT <;> simp [hu]
      have h2 : ‖fourier m u‖ = 1 := by
        rw [fourier_apply]; exact Circle.norm_coe _
      rw [h2, mul_one]; exact h1

lemma psi_nonneg (M : ℕ) (hM : 1 ≤ M) (x : T1) : 0 ≤ psi M x :=
  integral_nonneg fun y =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (fejerKernel_nonneg M hM y)

lemma psi_le_one (M : ℕ) (hM : 1 ≤ M) (x : T1) : psi M x ≤ 1 := by
  calc psi M x
      ≤ ∫ y : T1, fejerKernel M y := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun y =>
            mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (fejerKernel_nonneg M hM y)
        · exact (continuous_fejerKernel M).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact Filter.Eventually.of_forall fun y => by
            have hle : goodSetT.indicator (fun _ => (1 : ℝ)) (x + y) ≤ 1 := by
              by_cases h : x + y ∈ goodSetT <;> simp [h]
            nlinarith [fejerKernel_nonneg M hM y]
    _ = 1 := integral_fejerKernel M hM

lemma continuous_psi (M : ℕ) (hM : 1 ≤ M) : Continuous (psi M) := by
  have hC : Continuous (fun x : T1 => (psi M x : ℂ)) := by
    have heq : (fun x : T1 => (psi M x : ℂ)) =
        fun x : T1 => ∑ m ∈ Finset.Icc (-(2 * ((M : ℤ) - 1))) (2 * ((M : ℤ) - 1)),
          psiHat M m * fourier m x := funext (psi_eq_trigPoly M hM)
    rw [heq]; fun_prop
  exact Complex.continuous_re.comp hC

noncomputable def gSmooth (M : ℕ) (x : Td 19) : ℝ :=
  ∏ i : Fin 19, psi M (x i)

noncomputable def boxH (H : ℕ) : Finset (Fin 19 → ℤ) :=
  Fintype.piFinset fun _ : Fin 19 => Finset.Icc (-(H : ℤ)) (H : ℤ)

lemma mem_boxH_iff (H : ℕ) (h : Fin 19 → ℤ) :
    h ∈ boxH H ↔ ∀ i : Fin 19, (h i).natAbs ≤ H := by
  simp only [boxH, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro hi i; have := hi i; omega
  · intro hi i; have := hi i; omega

lemma gSmooth_eq_trigPoly (M : ℕ) (hM : 1 ≤ M) (x : Td 19) :
    (gSmooth M x : ℂ) =
      ∑ h ∈ boxH (2 * (M - 1)), (∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (x i) := by
  unfold gSmooth
  push_cast
  have hH : (2 * ((M : ℤ) - 1)) = ((2 * (M - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hM]; push_cast; ring
  have hpsi : ∀ i : Fin 19, (psi M (x i) : ℂ) =
      ∑ m ∈ Finset.Icc (-((2 * (M - 1) : ℕ) : ℤ)) ((2 * (M - 1) : ℕ) : ℤ),
        psiHat M m * fourier m (x i) := fun i => by
    rw [← hH]; exact psi_eq_trigPoly M hM (x i)
  simp_rw [hpsi]
  rw [Finset.prod_univ_sum]
  change ∑ h ∈ boxH (2 * (M - 1)), ∏ i : Fin 19, (psiHat M (h i) * fourier (h i) (x i)) = _
  apply Finset.sum_congr rfl; intro h _
  rw [Finset.prod_mul_distrib]

lemma tendsto_exp_time_avg (ω : ℝ) :
    Filter.Tendsto
      (fun T : ℝ => ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (2 * ↑Real.pi * Complex.I * ↑ω * ↑t))
      Filter.atTop (nhds (if ω = 0 then (1 : ℂ) else 0)) := by
  by_cases hω : ω = 0
  · subst hω
    simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hT.ne']
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hω)]
    rw [Metric.tendsto_atTop]
    intro ε hε
    set c : ℂ := 2 * ↑Real.pi * Complex.I * ↑ω
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hω]
    have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine ⟨max 1 (3 / (‖c‖ * ε)), fun T hT => ?_⟩
    have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have hTpos : 0 < T := by linarith
    have hT2 : 3 / (‖c‖ * ε) ≤ T := le_trans (le_max_right _ _) hT
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t : ℝ => Complex.exp (c * ↑t) / c) (Complex.exp (c * ↑x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using h1.cexp.div_const c
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * ↑t)) volume 0 T :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 T
    rw [dist_zero_right]
    change ‖((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (c * ↑t)‖ < ε
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hTpos)]
    have hexp_norm : ‖Complex.exp (c * ↑T)‖ = 1 := by
      have : c * ↑T = ↑(2 * Real.pi * ω * T) * Complex.I := by simp [c]; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hsub_norm : ‖Complex.exp (c * ↑T) / c - Complex.exp (c * ↑(0 : ℝ)) / c‖ ≤ 2 / ‖c‖ := by
      rw [← sub_div, norm_div]
      refine div_le_div_of_nonneg_right ?_ hc_norm.le
      calc ‖Complex.exp (c * ↑T) - Complex.exp (c * ↑(0 : ℝ))‖
          ≤ ‖Complex.exp (c * ↑T)‖ + ‖Complex.exp (c * ↑(0 : ℝ))‖ := norm_sub_le _ _
        _ = 2 := by rw [hexp_norm]; simp; norm_num
    calc (1 / T) * ‖Complex.exp (c * ↑T) / c - Complex.exp (c * ↑(0 : ℝ)) / c‖
        ≤ (1 / T) * (2 / ‖c‖) := mul_le_mul_of_nonneg_left hsub_norm (one_div_pos.mpr hTpos).le
      _ = 2 / (T * ‖c‖) := by ring
      _ < ε := by
        rw [div_lt_iff₀ (mul_pos hTpos hc_norm)]
        have h3 : 3 ≤ T * (‖c‖ * ε) := (div_le_iff₀ (mul_pos hc_norm hε)).mp hT2
        linarith

lemma intervalIntegrable_sum_finset {β E : Type*} [NormedAddCommGroup E] [DecidableEq β]
    (s : Finset β) (f : β → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma intervalIntegral_sum_finset {β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq β] (s : Finset β) (f : β → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b :=
      intervalIntegrable_sum_finset s f a b fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add h1 h2,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma tendsto_sum_finset {α β E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    [DecidableEq β] {l : Filter α} (s : Finset β) (f : β → α → E) (c : β → E)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (c i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma prod_le_one_of_bounds {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hi0 : 0 ≤ f i := h0 i (Finset.mem_insert_self i s)
    have hi1 : f i ≤ 1 := h1 i (Finset.mem_insert_self i s)
    have hs0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have hs1 : ∏ j ∈ s, f j ≤ 1 :=
      ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj)) (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
    nlinarith

lemma tendsto_gSmooth_time_avg (M : ℕ) (hM : 1 ≤ M) (v a : Fin 19 → ℝ) :
    Filter.Tendsto
      (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, gSmooth M (fun i => ((t * v i + a i : ℝ) : T1)))
      Filter.atTop
      (nhds (∑ h ∈ boxH (2 * (M - 1)),
        (if (∑ i : Fin 19, (h i : ℝ) * v i) = 0 then
          ((∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (a i : T1)).re else 0))) := by
  have hC : Filter.Tendsto
      (fun T : ℝ => ((1 / T : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..T, (gSmooth M (fun i => ((t * v i + a i : ℝ) : T1)) : ℂ))
      Filter.atTop
      (nhds (∑ h ∈ boxH (2 * (M - 1)),
        ((∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (a i : T1)) *
          (if (∑ i : Fin 19, (h i : ℝ) * v i) = 0 then (1 : ℂ) else 0))) := by
    have hrew : ∀ T : ℝ, ((1 / T : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..T, (gSmooth M (fun i => ((t * v i + a i : ℝ) : T1)) : ℂ) =
        ∑ h ∈ boxH (2 * (M - 1)),
          ((∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (a i : T1)) *
            (((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T,
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑(∑ i : Fin 19, (h i : ℝ) * v i) * ↑t)) := by
      intro T
      have hpt : ∀ t : ℝ, (gSmooth M (fun i => ((t * v i + a i : ℝ) : T1)) : ℂ) =
          ∑ h ∈ boxH (2 * (M - 1)),
            ((∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (a i : T1)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑(∑ i : Fin 19, (h i : ℝ) * v i) * ↑t) := by
        intro t
        rw [gSmooth_eq_trigPoly M hM]
        apply Finset.sum_congr rfl; intro h _
        have hprod : ∏ i : Fin 19, fourier (h i) ((t * v i + a i : ℝ) : T1) =
            (∏ i : Fin 19, fourier (h i) (a i : T1)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑(∑ i : Fin 19, (h i : ℝ) * v i) * ↑t) := by
          have hf : ∀ i : Fin 19, fourier (h i) ((t * v i + a i : ℝ) : T1) =
              fourier (h i) (a i : T1) *
                Complex.exp (2 * ↑Real.pi * Complex.I * ↑((h i : ℝ) * v i) * ↑t) := by
            intro i; rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
            congr 1; push_cast; ring
          simp_rw [hf, Finset.prod_mul_distrib, ← Complex.exp_sum]
          congr 2; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
        rw [hprod]; ring
      simp_rw [hpt]
      rw [intervalIntegral_sum_finset]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h _
        rw [intervalIntegral.integral_const_mul]; ring
      · intro h _
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 T
    simp_rw [hrew]
    exact tendsto_sum_finset _ _ _ fun h _ =>
      (tendsto_exp_time_avg _).const_mul _
  have hre := (Complex.continuous_re.tendsto _).comp hC
  have hre' : Filter.Tendsto
      (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, gSmooth M (fun i => ((t * v i + a i : ℝ) : T1)))
      Filter.atTop
      (nhds (∑ h ∈ boxH (2 * (M - 1)),
        ((∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (a i : T1)) *
          (if (∑ i : Fin 19, (h i : ℝ) * v i) = 0 then (1 : ℂ) else 0)).re) := by
    refine hre.congr' (Filter.Eventually.of_forall fun T => ?_)
    dsimp only [Function.comp]
    have h1 : (∫ t in (0 : ℝ)..T, (gSmooth M (fun i => ((t * v i + a i : ℝ) : T1)) : ℂ)) =
        ((∫ t in (0 : ℝ)..T, gSmooth M (fun i => ((t * v i + a i : ℝ) : T1)) : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re]
  convert hre' using 2
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro h _
  split_ifs <;> simp

lemma integral_gSmooth_subtorus (M : ℕ) (hM : 1 ≤ M) {d : ℕ}
    (A : Fin 19 → Fin d → ℤ) (a : Fin 19 → ℝ) :
    ∫ u : Td d, gSmooth M (fun i => (∑ j : Fin d, A i j • u j) + (a i : T1)) =
      ∑ h ∈ boxH (2 * (M - 1)),
        (if (∀ j : Fin d, ∑ i : Fin 19, h i * A i j = 0) then
          ((∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (a i : T1)).re else 0) := by
  have hC : ((∫ u : Td d, gSmooth M (fun i => (∑ j : Fin d, A i j • u j) + (a i : T1)) : ℝ) : ℂ) =
      ∑ h ∈ boxH (2 * (M - 1)),
        ((∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (a i : T1)) *
          (if (∀ j : Fin d, ∑ i : Fin 19, h i * A i j = 0) then (1 : ℂ) else 0) := by
    rw [complex_ofReal_integral]
    have hpt : ∀ u : Td d,
        (gSmooth M (fun i => (∑ j : Fin d, A i j • u j) + (a i : T1)) : ℂ) =
        ∑ h ∈ boxH (2 * (M - 1)),
          ((∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (a i : T1)) *
            ∏ j : Fin d, fourier (∑ i : Fin 19, h i * A i j) (u j) := by
      intro u
      rw [gSmooth_eq_trigPoly M hM]
      apply Finset.sum_congr rfl; intro h _
      have hprod : ∏ i : Fin 19, fourier (h i) ((∑ j : Fin d, A i j • u j) + (a i : T1)) =
          (∏ i : Fin 19, fourier (h i) (a i : T1)) *
            ∏ j : Fin d, fourier (∑ i : Fin 19, h i * A i j) (u j) := by
        have hfac : ∀ i : Fin 19,
            fourier (h i) ((∑ j : Fin d, A i j • u j) + (a i : T1)) =
            fourier (h i) (a i : T1) * ∏ j : Fin d, fourier (h i * A i j) (u j) := by
          intro i
          have h1 : ∀ (x y : T1), fourier (h i) (x + y) = fourier (h i) x * fourier (h i) y := by
            intro x y
            induction x using QuotientAddGroup.induction_on with
            | H rx =>
              induction y using QuotientAddGroup.induction_on with
              | H ry =>
                change fourier (h i) ((rx + ry : ℝ) : T1) = fourier (h i) (rx : T1) * fourier (h i) (ry : T1)
                rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
                congr 1; push_cast; ring
          have h2 : ∀ (k : ℤ) (x : T1), fourier (h i) (k • x) = fourier (h i * k) x := by
            intro k x
            induction x using QuotientAddGroup.induction_on with
            | H rx =>
              rw [← QuotientAddGroup.mk_zsmul, fourier_coe_apply, fourier_coe_apply]
              congr 1; simp [zsmul_eq_mul]; ring
          have hsum : ∀ (s : Finset (Fin d)),
              fourier (h i) (∑ j ∈ s, A i j • u j) = ∏ j ∈ s, fourier (h i * A i j) (u j) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert j s hj ih =>
              rw [Finset.sum_insert hj, Finset.prod_insert hj, h1, h2, ih]
          rw [h1, hsum, mul_comm]
        simp_rw [hfac, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_comm]
        apply Finset.prod_congr rfl; intro j _
        have hsum_f : ∀ (s : Finset (Fin 19)),
            ∏ i ∈ s, fourier (h i * A i j) (u j) = fourier (∑ i ∈ s, h i * A i j) (u j) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, fourier_add, ih]
        exact hsum_f Finset.univ
      rw [hprod]; ring
    simp_rw [hpt]
    rw [integral_sum_finset]
    · apply Finset.sum_congr rfl; intro h _
      rw [integral_const_mul]
      congr 1
      change ∫ u : Td d, ∏ j : Fin d, fourier (∑ i : Fin 19, h i * A i j) (u j) ∂(Measure.pi fun _ => volume) = _
      rw [integral_fintype_prod_eq_prod]
      simp_rw [integral_fourier_T1]
      by_cases hall : ∀ j : Fin d, ∑ i : Fin 19, h i * A i j = 0
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn)]
        apply Finset.prod_eq_one; intro j _; rw [ite_eq_left_iff.mpr (fun hn => absurd (hall j) hn)]
      · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hall)]
        push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr (fun h' => absurd h' hj₀))
    · intro h _
      have hc : Continuous (fun u : Td d =>
          ((∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (a i : T1)) *
            ∏ j : Fin d, fourier (∑ i : Fin 19, h i * A i j) (u j)) := by fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.re_sum] at this
  rw [this]
  apply Finset.sum_congr rfl; intro h _
  split_ifs <;> simp

lemma tendsto_periodic_time_avg (f : T1 → ℝ) (hf_meas : Measurable f)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) (ω a : ℝ) (hω : ω ≠ 0) :
    Filter.Tendsto
      (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, f ((t * ω + a : ℝ) : T1))
      Filter.atTop (nhds (∫ z : T1, f z)) := by
  have hpos_case : ∀ (g : T1 → ℝ) (hg_meas : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
      (hg1 : ∀ z, g z ≤ 1) (w b : ℝ) (hw : 0 < w),
      Filter.Tendsto
        (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, g ((t * w + b : ℝ) : T1))
        Filter.atTop (nhds (∫ z : T1, g z)) := by
    intro g hg_meas hg0 hg1 w b hw
    have hg_int_Ioc : ∀ c d : ℝ, IntervalIntegrable (fun u : ℝ => g (u : T1)) volume c d := by
      intro c d
      rw [intervalIntegrable_iff]
      have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc c d)) :=
        ⟨by simp [Real.volume_uIoc]⟩
      exact Integrable.of_bound (hg_meas.comp QuotientAddGroup.continuous_mk.measurable).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)
    have hnat_int : ∀ N : ℕ, ∫ u in b..(b + (N : ℝ)), g (u : T1) = (N : ℝ) * ∫ z : T1, g z := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.cast_succ, show b + ((N : ℝ) + 1) = (b + (N : ℝ)) + 1 by ring]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int_Ioc b (b + N))
          (hg_int_Ioc (b + N) (b + N + 1)), ih]
        rw [intervalIntegral.integral_of_le (by linarith), AddCircle.integral_preimage (1 : ℝ) (b + N)]
        ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (3 / (w * ε)), fun T hT => ?_⟩
    have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have hTpos : 0 < T := by linarith
    have hT2 : 3 / (w * ε) ≤ T := le_trans (le_max_right _ _) hT
    have hsub : ∫ t in (0 : ℝ)..T, g ((t * w + b : ℝ) : T1) =
        w⁻¹ * ∫ u in b..(T * w + b), g (u : T1) := by
      have := intervalIntegral.integral_comp_mul_add (fun u : ℝ => g (u : T1)) (a := (0 : ℝ)) (b := T) hw.ne' b
      simpa [mul_comm] using this
    rw [hsub, Real.dist_eq]
    set N : ℕ := ⌊T * w⌋₊
    have hN_le : (N : ℝ) ≤ T * w := Nat.floor_le (mul_nonneg hTpos.le hw.le)
    have hN_lt : T * w < (N : ℝ) + 1 := Nat.lt_floor_add_one (T * w)
    have hsplit : ∫ u in b..(T * w + b), g (u : T1) =
        (∫ u in b..(b + (N : ℝ)), g (u : T1)) + ∫ u in (b + (N : ℝ))..(T * w + b), g (u : T1) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hg_int_Ioc b (b + N))
        (hg_int_Ioc (b + N) (T * w + b))]
    rw [hsplit, hnat_int N]
    set I : ℝ := ∫ z : T1, g z
    set R : ℝ := ∫ u in (b + (N : ℝ))..(T * w + b), g (u : T1)
    have hI0 : 0 ≤ I := integral_nonneg hg0
    have hI1 : I ≤ 1 := by
      calc I ≤ ∫ _ : T1, (1 : ℝ) := integral_mono_of_nonneg (Filter.Eventually.of_forall hg0)
            (integrable_const 1) (Filter.Eventually.of_forall hg1)
        _ = 1 := by simp
    have hR0 : 0 ≤ R := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro u _; exact hg0 _
    have hR1 : R ≤ 1 := by
      calc R ≤ ∫ _ in (b + (N : ℝ))..(T * w + b), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hg_int_Ioc _ _)
              intervalIntegrable_const (fun u _ => hg1 _)
        _ = T * w - (N : ℝ) := by simp; ring
        _ ≤ 1 := by linarith
    have hTw_pos : 0 < T * w := mul_pos hTpos hw
    have heq : 1 / T * (w⁻¹ * ((N : ℝ) * I + R)) - I =
        (((N : ℝ) - T * w) * I + R) / (T * w) := by
      field_simp [hTpos.ne', hw.ne']; ring
    rw [heq, abs_div, abs_of_pos hTw_pos, div_lt_iff₀ hTw_pos]
    have habs : |((N : ℝ) - T * w) * I + R| ≤ 2 := by
      calc |((N : ℝ) - T * w) * I + R|
          ≤ |((N : ℝ) - T * w) * I| + |R| := abs_add_le _ _
        _ = (T * w - (N : ℝ)) * I + R := by
            rw [abs_mul, abs_of_nonpos (by linarith), abs_of_nonneg hI0, abs_of_nonneg hR0]; ring
        _ ≤ 1 * 1 + 1 := by nlinarith
        _ = 2 := by norm_num
    have h3 : 3 ≤ T * (w * ε) := (div_le_iff₀ (mul_pos hw hε)).mp hT2
    linarith
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · let g : T1 → ℝ := fun z => f (-z)
    have hg_meas : Measurable g := hf_meas.comp continuous_neg.measurable
    have hg0 : ∀ z, 0 ≤ g z := fun z => hf0 (-z)
    have hg1 : ∀ z, g z ≤ 1 := fun z => hf1 (-z)
    have hint_eq : ∫ z : T1, g z = ∫ z : T1, f z := by
      have hmp := measurePreserving_zsmul (-1) (by norm_num)
      have hmap : ∫ z : T1, f ((-1 : ℤ) • z) = ∫ z : T1, f z := by
        rw [← integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable, hmp.map_eq]
      simpa [g, neg_one_zsmul] using hmap
    rw [← hint_eq]
    have hfun : (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, f ((t * ω + a : ℝ) : T1)) =
        (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, g ((t * (-ω) + (-a) : ℝ) : T1)) := by
      ext T; congr 2; ext t
      simp only [g]
      have : -((t * (-ω) + -a : ℝ) : T1) = ((t * ω + a : ℝ) : T1) := by
        rw [← QuotientAddGroup.mk_neg]; congr 1; ring
      rw [this]
    rw [hfun]
    exact hpos_case g hg_meas hg0 hg1 (-ω) (-a) (by linarith)
  · exact hpos_case f hf_meas hf0 hf1 ω a hpos

lemma gSmooth_sub_good_le (M : ℕ) (hM : 1 ≤ M) (x : Td 19) :
    gSmooth M x - (if ∀ i : Fin 19, x i ∈ goodSetT then (1 : ℝ) else 0) ≤
      ∑ i : Fin 19, badSetT.indicator (fun _ => psi M (x i)) (x i) := by
  by_cases hgood : ∀ i : Fin 19, x i ∈ goodSetT
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hgood hn)]
    have hg_le : gSmooth M x ≤ 1 := by
      unfold gSmooth
      exact prod_le_one_of_bounds Finset.univ (fun i => psi M (x i))
        (fun i _ => psi_nonneg M hM (x i)) (fun i _ => psi_le_one M hM (x i))
    have hrhs : 0 ≤ ∑ i : Fin 19, badSetT.indicator (fun _ => psi M (x i)) (x i) :=
      Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => psi_nonneg M hM _) _
    linarith
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hgood), sub_zero]
    push Not at hgood
    obtain ⟨i₀, hi₀⟩ := hgood
    have hbad : x i₀ ∈ badSetT := by
      change rhoC (x i₀) < 1 / 20
      exact not_le.mp hi₀
    have hg_le : gSmooth M x ≤ psi M (x i₀) := by
      unfold gSmooth
      rw [← Finset.mul_prod_erase Finset.univ (fun i => psi M (x i)) (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, psi M (x i) ≤ 1 :=
        prod_le_one_of_bounds (Finset.univ.erase i₀) (fun i => psi M (x i))
          (fun i _ => psi_nonneg M hM (x i)) (fun i _ => psi_le_one M hM (x i))
      nlinarith [psi_nonneg M hM (x i₀)]
    have hterm : psi M (x i₀) ≤ ∑ i : Fin 19, badSetT.indicator (fun _ => psi M (x i)) (x i) := by
      calc psi M (x i₀)
          = badSetT.indicator (fun _ => psi M (x i₀)) (x i₀) := (Set.indicator_of_mem hbad _).symm
        _ ≤ ∑ i : Fin 19, badSetT.indicator (fun _ => psi M (x i)) (x i) :=
            Finset.single_le_sum (f := fun i => badSetT.indicator (fun _ => psi M (x i)) (x i))
              (fun i _ => Set.indicator_nonneg (fun _ _ => psi_nonneg M hM _) _)
              (Finset.mem_univ i₀)
    linarith

lemma integral_bad_psi_le (M : ℕ) (hM : 1 ≤ M) :
    ∫ z : T1, badSetT.indicator (fun _ => psi M z) z ≤ 7 / (16 * (M : ℝ)) := by
  have heq : ∀ z : T1, badSetT.indicator (fun _ => psi M z) z =
      ∫ y : T1, (badSetT.indicator (fun _ => (1 : ℝ)) z *
        goodSetT.indicator (fun _ => (1 : ℝ)) (z + y)) * fejerKernel M y := by
    intro z
    by_cases hz : z ∈ badSetT
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; simp [psi]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; simp
  simp_rw [heq]
  have hint : Integrable (Function.uncurry fun z y : T1 =>
      (badSetT.indicator (fun _ => (1 : ℝ)) z *
        goodSetT.indicator (fun _ => (1 : ℝ)) (z + y)) * fejerKernel M y)
      ((volume : Measure T1).prod (volume : Measure T1)) := by
    have hKcont : Continuous (fun p : T1 × T1 => fejerKernel M p.2) :=
      (continuous_fejerKernel M).comp continuous_snd
    have hKint : Integrable (fun p : T1 × T1 => fejerKernel M p.2)
        ((volume : Measure T1).prod (volume : Measure T1)) :=
      hKcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmeas : Measurable (Function.uncurry fun z y : T1 =>
        (badSetT.indicator (fun _ => (1 : ℝ)) z *
          goodSetT.indicator (fun _ => (1 : ℝ)) (z + y)) * fejerKernel M y) := by
      refine (((measurable_const.indicator measurableSet_badSetT).comp measurable_fst).mul
        ((measurable_const.indicator measurableSet_goodSetT).comp
          (measurable_fst.add measurable_snd))).mul
        ((continuous_fejerKernel M).measurable.comp measurable_snd)
    refine Integrable.mono' hKint hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (fejerKernel_nonneg M hM _))]
    have h1 : badSetT.indicator (fun _ => (1 : ℝ)) p.1 ≤ 1 := by
      by_cases h : p.1 ∈ badSetT <;> simp [h]
    have h2 : goodSetT.indicator (fun _ => (1 : ℝ)) (p.1 + p.2) ≤ 1 := by
      by_cases h : p.1 + p.2 ∈ goodSetT <;> simp [h]
    have h1n : 0 ≤ badSetT.indicator (fun _ => (1 : ℝ)) p.1 :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h2n : 0 ≤ goodSetT.indicator (fun _ => (1 : ℝ)) (p.1 + p.2) :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hprod : badSetT.indicator (fun _ => (1 : ℝ)) p.1 *
        goodSetT.indicator (fun _ => (1 : ℝ)) (p.1 + p.2) ≤ 1 := by nlinarith
    nlinarith [fejerKernel_nonneg M hM p.2]
  rw [integral_integral_swap hint]
  simp_rw [integral_mul_const]
  calc ∫ y : T1, (∫ z : T1, badSetT.indicator (fun _ => (1 : ℝ)) z *
            goodSetT.indicator (fun _ => (1 : ℝ)) (z + y)) * fejerKernel M y
      ≤ ∫ y : T1, rhoC y * fejerKernel M y := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun y =>
            mul_nonneg (integral_nonneg fun z => mul_nonneg
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
              (fejerKernel_nonneg M hM y)
        · exact (continuous_rhoC.mul (continuous_fejerKernel M)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact Filter.Eventually.of_forall fun y =>
            mul_le_mul_of_nonneg_right (boundary_shift_bad_good y) (fejerKernel_nonneg M hM y)
    _ ≤ 7 / (16 * (M : ℝ)) := integral_rhoC_mul_fejerKernel_le M hM

def goodEvent {ι : Type*} {N : ℕ} (R : Finset ι)
    (r : ι → Fin N → ℤ) (b : ι → T1) : Set (Td N) :=
  {u : Td N | ∀ i ∈ R, (∑ j : Fin N, r i j • u j) + b i ∈ goodSetT}

noncomputable def goodProb {ι : Type*} {N : ℕ} (R : Finset ι)
    (r : ι → Fin N → ℤ) (b : ι → T1) : ℝ :=
  ∫ u : Td N, (goodEvent R r b).indicator (fun _ => (1 : ℝ)) u

lemma goodProb_nonneg {ι : Type*} {N : ℕ} (R : Finset ι)
    (r : ι → Fin N → ℤ) (b : ι → T1) : 0 ≤ goodProb R r b :=
  integral_nonneg fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) u

lemma goodProb_le_one {ι : Type*} {N : ℕ} (R : Finset ι)
    (r : ι → Fin N → ℤ) (b : ι → T1) : goodProb R r b ≤ 1 := by
  calc goodProb R r b ≤ ∫ _ : Td N, (1 : ℝ) := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) u)
        (integrable_const 1)
        (Filter.Eventually.of_forall fun u => by by_cases h : u ∈ goodEvent R r b <;> simp [h])
    _ = 1 := by simp

lemma goodProb_empty {ι : Type*} {N : ℕ} (r : ι → Fin N → ℤ) (b : ι → T1) :
    goodProb (∅ : Finset ι) r b = 1 := by
  have heq : goodEvent (∅ : Finset ι) r b = Set.univ := by ext u; simp [goodEvent]
  simp [goodProb, heq]

lemma measurableSet_goodEvent {ι : Type*} {N : ℕ} (R : Finset ι)
    (r : ι → Fin N → ℤ) (b : ι → T1) :
    MeasurableSet (goodEvent R r b) := by
  have heq : goodEvent R r b =
      ⋂ i ∈ (R : Set ι), {u : Td N | (∑ j : Fin N, r i j • u j) + b i ∈ goodSetT} := by
    ext u; simp [goodEvent]
  rw [heq]
  refine MeasurableSet.biInter R.countable_toSet fun i _ => ?_
  have hc : Continuous (fun u : Td N => (∑ j : Fin N, r i j • u j) + b i) := by fun_prop
  exact measurableSet_goodSetT.preimage hc.measurable

lemma integral_gSmooth_eq_avg_good (M : ℕ) (_hM : 1 ≤ M) {d : ℕ}
    (A : Fin 19 → Fin d → ℤ) (a : Fin 19 → ℝ) :
    ∫ u : Td d, gSmooth M (fun i => (∑ j : Fin d, A i j • u j) + (a i : T1)) =
      ∫ y : Td 19,
        goodProb Finset.univ A (fun i => (a i : T1) + y i) * ∏ i : Fin 19, fejerKernel M (y i) := by
  let Sprod : Set (Td d × Td 19) :=
    {p | ∀ i : Fin 19, (∑ j : Fin d, A i j • p.1 j) + ((a i : T1) + p.2 i) ∈ goodSetT}
  have hSmeas : MeasurableSet Sprod := by
    have heq : Sprod = ⋂ i : Fin 19,
        {p : Td d × Td 19 | (∑ j : Fin d, A i j • p.1 j) + ((a i : T1) + p.2 i) ∈ goodSetT} := by
      ext p; simp [Sprod]
    rw [heq]
    refine MeasurableSet.iInter fun i => ?_
    have hc : Continuous (fun p : Td d × Td 19 =>
        (∑ j : Fin d, A i j • p.1 j) + ((a i : T1) + p.2 i)) := by fun_prop
    exact measurableSet_goodSetT.preimage hc.measurable
  have hpt : ∀ u : Td d,
      gSmooth M (fun i => (∑ j : Fin d, A i j • u j) + (a i : T1)) =
      ∫ y : Td 19,
        Sprod.indicator (fun _ => (1 : ℝ)) (u, y) * ∏ i : Fin 19, fejerKernel M (y i) := by
    intro u
    unfold gSmooth psi
    let f : Fin 19 → T1 → ℝ := fun i y =>
      goodSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i j • u j) + (a i : T1) + y) *
        fejerKernel M y
    have hprod : (∏ i : Fin 19, ∫ y : T1, f i y) =
        ∫ y : Td 19, ∏ i : Fin 19, f i (y i) ∂(Measure.pi fun _ : Fin 19 => (volume : Measure T1)) :=
      (integral_fintype_prod_eq_prod f (μ := fun _ : Fin 19 => (volume : Measure T1))).symm
    refine hprod.trans ?_
    change ∫ y : Td 19, ∏ i : Fin 19, f i (y i) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [f]
    rw [Finset.prod_mul_distrib]
    apply congrArg (· * ∏ i : Fin 19, fejerKernel M (y i))
    by_cases h : (u, y) ∈ Sprod
    · rw [Set.indicator_of_mem h]
      apply Finset.prod_eq_one; intro i _
      have hi : (∑ j : Fin d, A i j • u j) + (a i : T1) + y i ∈ goodSetT := by
        simpa [add_assoc] using h i
      rw [Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem h]
      have h' : ¬ ∀ i : Fin 19, (∑ j : Fin d, A i j • u j) + ((a i : T1) + y i) ∈ goodSetT := h
      push Not at h'; obtain ⟨i₀, hi₀⟩ := h'
      have hi₀' : (∑ j : Fin d, A i₀ j • u j) + (a i₀ : T1) + y i₀ ∉ goodSetT := by
        simpa [add_assoc] using hi₀
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀' _)
  simp_rw [hpt]
  have hint : Integrable (Function.uncurry fun (u : Td d) (y : Td 19) =>
      Sprod.indicator (fun _ => (1 : ℝ)) (u, y) * ∏ i : Fin 19, fejerKernel M (y i))
      ((volume : Measure (Td d)).prod (volume : Measure (Td 19))) := by
    have hKcont : Continuous (fun p : Td d × Td 19 => ∏ i : Fin 19, fejerKernel M (p.2 i)) := by
      have : ∀ i : Fin 19, Continuous (fun p : Td d × Td 19 => fejerKernel M (p.2 i)) := fun i =>
        (continuous_fejerKernel M).comp ((continuous_apply i).comp continuous_snd)
      fun_prop
    have hKint : Integrable (fun p : Td d × Td 19 => ∏ i : Fin 19, fejerKernel M (p.2 i))
        ((volume : Measure (Td d)).prod (volume : Measure (Td 19))) :=
      hKcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have heq : (Function.uncurry fun (u : Td d) (y : Td 19) =>
        Sprod.indicator (fun _ => (1 : ℝ)) (u, y) * ∏ i : Fin 19, fejerKernel M (y i)) =
        Sprod.indicator (fun p : Td d × Td 19 => ∏ i : Fin 19, fejerKernel M (p.2 i)) := by
      ext ⟨u, y⟩; by_cases h : (u, y) ∈ Sprod <;> simp [h]
    rw [heq]
    exact hKint.indicator hSmeas
  rw [integral_integral_swap hint]
  simp_rw [integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  apply congrArg (· * ∏ i : Fin 19, fejerKernel M (y i))
  unfold goodProb
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  have hiff : (u, y) ∈ Sprod ↔ u ∈ goodEvent Finset.univ A (fun i => (a i : T1) + y i) := by
    simp [Sprod, goodEvent]
  by_cases h : (u, y) ∈ Sprod
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.mpr h'))]

lemma integral_good_sub_gSmooth_zero_le (M : ℕ) (hM : 1 ≤ M) {d : ℕ}
    (A : Fin 19 → Fin d → ℤ) (hrows : ∀ i : Fin 19, (fun j => A i j) ≠ 0) :
    goodProb Finset.univ A (fun _ => 0) -
      (∫ u : Td d, gSmooth M (fun i => (∑ j : Fin d, A i j • u j) + ((0 : ℝ) : T1))) ≤
      19 * (7 / (16 * (M : ℝ))) := by
  rw [integral_gSmooth_eq_avg_good M hM A (fun _ => 0)]
  have h1 : goodProb Finset.univ A (fun _ => 0) =
      ∫ y : Td 19, goodProb Finset.univ A (fun _ => 0) * ∏ i : Fin 19, fejerKernel M (y i) := by
    rw [integral_const_mul]
    change _ = _ * ∫ y : Td 19, ∏ i : Fin 19, fejerKernel M (y i) ∂(Measure.pi fun _ => volume)
    rw [integral_fintype_prod_eq_prod]
    simp [integral_fejerKernel M hM]
  rw [h1]
  have hint_prod : ∀ (f : Td 19 → ℝ), Measurable f → (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      Integrable (fun y : Td 19 => f y * ∏ i : Fin 19, fejerKernel M (y i)) volume := by
    intro f hf_m hf_b
    have hKcont : Continuous (fun y : Td 19 => ∏ i : Fin 19, fejerKernel M (y i)) := by
      have : ∀ i : Fin 19, Continuous (fun y : Td 19 => fejerKernel M (y i)) := fun i =>
        (continuous_fejerKernel M).comp (continuous_apply i)
      fun_prop
    refine Integrable.mono' (hKcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hf_m.mul hKcont.measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    have hKnn : 0 ≤ ∏ i : Fin 19, fejerKernel M (y i) :=
      Finset.prod_nonneg fun i _ => fejerKernel_nonneg M hM _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_b y).1 hKnn)]
    nlinarith [(hf_b y).2]
  have hFmeas : Measurable (fun y : Td 19 =>
      goodProb Finset.univ A (fun i => ((0 : ℝ) : T1) + y i)) := by
    let S2 : Set (Td 19 × Td d) :=
      {p | ∀ i : Fin 19, (∑ j : Fin d, A i j • p.2 j) + (((0 : ℝ) : T1) + p.1 i) ∈ goodSetT}
    have hSmeas : MeasurableSet S2 := by
      have : S2 = ⋂ i : Fin 19,
          {p : Td 19 × Td d | (∑ j : Fin d, A i j • p.2 j) + (((0 : ℝ) : T1) + p.1 i) ∈ goodSetT} := by
        ext p; simp [S2]
      rw [this]
      refine MeasurableSet.iInter fun i => ?_
      have hc : Continuous (fun p : Td 19 × Td d =>
          (∑ j : Fin d, A i j • p.2 j) + (((0 : ℝ) : T1) + p.1 i)) := by fun_prop
      exact measurableSet_goodSetT.preimage hc.measurable
    have heq : (fun y : Td 19 => goodProb Finset.univ A (fun i => ((0 : ℝ) : T1) + y i)) =
        fun y : Td 19 => ∫ u : Td d, S2.indicator (fun _ => (1 : ℝ)) (y, u) := by
      ext y; unfold goodProb
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have hiff : u ∈ goodEvent Finset.univ A (fun i => ((0 : ℝ) : T1) + y i) ↔ (y, u) ∈ S2 := by
        simp [goodEvent, S2]
      by_cases h : (y, u) ∈ S2
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mpr h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.mp h'))]
    rw [heq]
    exact (stronglyMeasurable_const.indicator hSmeas).integral_prod_right'.measurable
  have hiA := hint_prod (fun _ => goodProb Finset.univ A (fun _ => 0)) measurable_const
    (fun _ => ⟨goodProb_nonneg _ _ _, goodProb_le_one _ _ _⟩)
  have hiB := hint_prod _ hFmeas (fun y => ⟨goodProb_nonneg _ _ _, goodProb_le_one _ _ _⟩)
  rw [← integral_sub hiA hiB]
  have hpt_y : ∀ y : Td 19,
      goodProb Finset.univ A (fun _ => 0) * (∏ i : Fin 19, fejerKernel M (y i)) -
      goodProb Finset.univ A (fun i => ((0 : ℝ) : T1) + y i) * (∏ i : Fin 19, fejerKernel M (y i)) ≤
      (∑ i : Fin 19, rhoC (y i)) * ∏ i : Fin 19, fejerKernel M (y i) := by
    intro y
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => fejerKernel_nonneg M hM _)
    have hdiff_u : ∀ u : Td d,
        (goodEvent Finset.univ A (fun _ => 0)).indicator (fun _ => (1 : ℝ)) u -
        (goodEvent Finset.univ A (fun i => ((0 : ℝ) : T1) + y i)).indicator (fun _ => (1 : ℝ)) u ≤
        ∑ i : Fin 19, goodSetT.indicator (fun _ => (1 : ℝ)) (∑ j : Fin d, A i j • u j) *
          badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i j • u j) + y i) := by
      intro u
      have hsum_nn : 0 ≤ ∑ i : Fin 19,
          goodSetT.indicator (fun _ => (1 : ℝ)) (∑ j : Fin d, A i j • u j) *
            badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i j • u j) + y i) :=
        Finset.sum_nonneg fun i _ => mul_nonneg
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      by_cases h1 : u ∈ goodEvent Finset.univ A (fun _ => 0)
      · by_cases h2 : u ∈ goodEvent Finset.univ A (fun i => ((0 : ℝ) : T1) + y i)
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, sub_self]; exact hsum_nn
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero]
          have h2' : ¬ ∀ i : Fin 19, (∑ j : Fin d, A i j • u j) + (((0 : ℝ) : T1) + y i) ∈ goodSetT := by
            simpa [goodEvent] using h2
          push Not at h2'; obtain ⟨i₀, hi₀⟩ := h2'
          have hbad : (∑ j : Fin d, A i₀ j • u j) + y i₀ ∈ badSetT := by
            have h0 : ((0 : ℝ) : T1) = 0 := QuotientAddGroup.mk_zero _
            rw [h0, zero_add] at hi₀
            change rhoC _ < 1 / 20
            exact not_le.mp hi₀
          have hgood0 : (∑ j : Fin d, A i₀ j • u j) ∈ goodSetT := by
            simpa [goodEvent] using h1 i₀ (Finset.mem_univ i₀)
          calc (1 : ℝ) = goodSetT.indicator (fun _ => (1 : ℝ)) (∑ j : Fin d, A i₀ j • u j) *
                  badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i₀ j • u j) + y i₀) := by
                rw [Set.indicator_of_mem hgood0, Set.indicator_of_mem hbad, mul_one]
            _ ≤ ∑ i : Fin 19, goodSetT.indicator (fun _ => (1 : ℝ)) (∑ j : Fin d, A i j • u j) *
                  badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i j • u j) + y i) :=
                Finset.single_le_sum
                  (f := fun i => goodSetT.indicator (fun _ => (1 : ℝ)) (∑ j : Fin d, A i j • u j) *
                    badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i j • u j) + y i))
                  (fun i _ => mul_nonneg
                    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
                    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (Finset.mem_univ i₀)
      · rw [Set.indicator_of_notMem h1]
        have h2nn : 0 ≤ (goodEvent Finset.univ A (fun i => ((0 : ℝ) : T1) + y i)).indicator (fun _ => (1 : ℝ)) u :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) u
        linarith
    have hi1 : Integrable ((goodEvent Finset.univ A (fun _ => 0)).indicator (fun _ => (1 : ℝ))) volume :=
      integrable_indicator_one (measurableSet_goodEvent Finset.univ A (fun _ => 0))
    have hi2 : Integrable ((goodEvent Finset.univ A (fun i => ((0 : ℝ) : T1) + y i)).indicator (fun _ => (1 : ℝ))) volume :=
      integrable_indicator_one (measurableSet_goodEvent Finset.univ A (fun i => ((0 : ℝ) : T1) + y i))
    have hi_term : ∀ i : Fin 19, Integrable (fun u : Td d =>
        goodSetT.indicator (fun _ => (1 : ℝ)) (∑ j : Fin d, A i j • u j) *
          badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i j • u j) + y i)) volume := by
      intro i
      let fd : Td d → T1 := fun u => ∑ j : Fin d, A i j • u j
      have hdot : Measurable fd := by fun_prop
      have heq : (fun u : Td d =>
          goodSetT.indicator (fun _ => (1 : ℝ)) (∑ j : Fin d, A i j • u j) *
            badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i j • u j) + y i)) =
          ((fd ⁻¹' goodSetT) ∩ ((fun u => fd u + y i) ⁻¹' badSetT)).indicator (fun _ => (1 : ℝ)) := by
        ext u; rw [← indicator_mul_indicator_one]
        by_cases h1 : fd u ∈ goodSetT <;> by_cases h2 : fd u + y i ∈ badSetT <;> simp [h1, h2, fd]
      rw [heq]
      exact integrable_indicator_one
        ((measurableSet_goodSetT.preimage hdot).inter
          (measurableSet_badSetT.preimage (hdot.add measurable_const)))
    have hi12 : Integrable (fun u : Td d =>
        (goodEvent Finset.univ A (fun _ => 0)).indicator (fun _ => (1 : ℝ)) u -
        (goodEvent Finset.univ A (fun i => ((0 : ℝ) : T1) + y i)).indicator (fun _ => (1 : ℝ)) u) volume :=
      hi1.sub hi2
    unfold goodProb
    rw [← integral_sub hi1 hi2]
    calc ∫ u : Td d, ((goodEvent Finset.univ A (fun _ => 0)).indicator (fun _ => (1 : ℝ)) u -
            (goodEvent Finset.univ A (fun i => ((0 : ℝ) : T1) + y i)).indicator (fun _ => (1 : ℝ)) u)
        ≤ ∫ u : Td d, ∑ i : Fin 19,
            goodSetT.indicator (fun _ => (1 : ℝ)) (∑ j : Fin d, A i j • u j) *
              badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i j • u j) + y i) :=
          integral_mono hi12 (integrable_sum_finset _ _ fun i _ => hi_term i) hdiff_u
      _ = ∑ i : Fin 19, ∫ u : Td d,
            goodSetT.indicator (fun _ => (1 : ℝ)) (∑ j : Fin d, A i j • u j) *
              badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i j • u j) + y i) :=
          integral_sum_finset _ _ fun i _ => hi_term i
      _ ≤ ∑ i : Fin 19, rhoC (y i) := by
          apply Finset.sum_le_sum; intro i _
          have hmp := measurePreserving_dot (A i) (hrows i)
          have hfm : AEStronglyMeasurable (fun s : T1 =>
              goodSetT.indicator (fun _ => (1 : ℝ)) s *
                badSetT.indicator (fun _ => (1 : ℝ)) (s + y i)) volume :=
            ((measurable_const.indicator measurableSet_goodSetT).mul
              ((measurable_const.indicator measurableSet_badSetT).comp
                (measurable_id.add measurable_const))).aestronglyMeasurable
          have hcomp : ∫ u : Td d,
              goodSetT.indicator (fun _ => (1 : ℝ)) (∑ j : Fin d, A i j • u j) *
                badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin d, A i j • u j) + y i) =
              ∫ s : T1, goodSetT.indicator (fun _ => (1 : ℝ)) s *
                badSetT.indicator (fun _ => (1 : ℝ)) (s + y i) := by
            have hmap := integral_map (f := fun s : T1 =>
                goodSetT.indicator (fun _ => (1 : ℝ)) s *
                  badSetT.indicator (fun _ => (1 : ℝ)) (s + y i))
              hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hfm)
            rw [hmp.map_eq] at hmap
            exact hmap.symm
          rw [hcomp]
          exact boundary_shift_good_bad (y i)
  have hrhs_int : Integrable (fun y : Td 19 =>
      (∑ i : Fin 19, rhoC (y i)) * ∏ i : Fin 19, fejerKernel M (y i)) volume := by
    have h1 : ∀ i : Fin 19, Continuous (fun y : Td 19 => rhoC (y i)) := fun i =>
      continuous_rhoC.comp (continuous_apply i)
    have h2 : ∀ i : Fin 19, Continuous (fun y : Td 19 => fejerKernel M (y i)) := fun i =>
      (continuous_fejerKernel M).comp (continuous_apply i)
    have hc : Continuous (fun y : Td 19 =>
        (∑ i : Fin 19, rhoC (y i)) * ∏ i : Fin 19, fejerKernel M (y i)) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiAB : Integrable (fun y : Td 19 =>
      goodProb Finset.univ A (fun _ => 0) * (∏ i : Fin 19, fejerKernel M (y i)) -
      goodProb Finset.univ A (fun i => ((0 : ℝ) : T1) + y i) * (∏ i : Fin 19, fejerKernel M (y i))) volume :=
    hiA.sub hiB
  calc ∫ y : Td 19,
        (goodProb Finset.univ A (fun _ => 0) * (∏ i : Fin 19, fejerKernel M (y i)) -
        goodProb Finset.univ A (fun i => ((0 : ℝ) : T1) + y i) * (∏ i : Fin 19, fejerKernel M (y i)))
      ≤ ∫ y : Td 19, (∑ i : Fin 19, rhoC (y i)) * ∏ i : Fin 19, fejerKernel M (y i) :=
        integral_mono hiAB hrhs_int hpt_y
    _ = ∑ i : Fin 19, ∫ y : Td 19, rhoC (y i) * ∏ j : Fin 19, fejerKernel M (y j) := by
        simp_rw [Finset.sum_mul]
        exact integral_sum_finset _ _ fun i _ => by
          have h1 : Continuous (fun y : Td 19 => rhoC (y i)) := continuous_rhoC.comp (continuous_apply i)
          have h2 : ∀ j : Fin 19, Continuous (fun y : Td 19 => fejerKernel M (y j)) := fun j =>
            (continuous_fejerKernel M).comp (continuous_apply j)
          have hc : Continuous (fun y : Td 19 => rhoC (y i) * ∏ j : Fin 19, fejerKernel M (y j)) := by fun_prop
          exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    _ = ∑ i : Fin 19, ∫ z : T1, rhoC z * fejerKernel M z := by
        apply Finset.sum_congr rfl; intro i _
        let f : Fin 19 → T1 → ℝ := fun j z =>
          if j = i then rhoC z * fejerKernel M z else fejerKernel M z
        have hrew : ∀ y : Td 19, rhoC (y i) * ∏ j : Fin 19, fejerKernel M (y j) =
            ∏ j : Fin 19, f j (y j) := by
          intro y
          rw [← Finset.mul_prod_erase Finset.univ (fun j => fejerKernel M (y j)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => f j (y j)) (Finset.mem_univ i)]
          simp only [f, ↓reduceIte, mul_assoc]
          congr 2
          apply Finset.prod_congr rfl; intro j hj
          rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.ne_of_mem_erase hj))]
        simp_rw [hrew]
        change ∫ y : Td 19, ∏ j : Fin 19, f j (y j) ∂(Measure.pi fun _ => volume) = _
        rw [integral_fintype_prod_eq_prod f]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => ∫ z : T1, f j z) (Finset.mem_univ i)]
        simp only [f, ↓reduceIte]
        have hrest : ∏ j ∈ Finset.univ.erase i,
            ∫ z : T1, (if j = i then rhoC z * fejerKernel M z else fejerKernel M z) = 1 := by
          apply Finset.prod_eq_one; intro j hj
          simp_rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.ne_of_mem_erase hj))]
          exact integral_fejerKernel M hM
        rw [hrest, mul_one]
    _ ≤ 19 * (7 / (16 * (M : ℝ))) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (integral_rhoC_mul_fejerKernel_le M hM) (by norm_num)


end Conjectures.LonelyRunner.ShortRelationsLowerDensityProof
