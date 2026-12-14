import Mathlib

theorem Conjectures.Goldbach.FiniteComplementEvenStepEnergy : (by
  classical
  exact
    let H : ℕ := 10^18
    let L : ℕ := 13*2^58
    let C : ℕ := 4*10^18
    let I := Finset.Ioc (H/2) H
    let J := Finset.Icc (L-H) (C-H/2-1)
    let e := fun (u : ℝ) => Complex.exp (((2*Real.pi*u : ℝ) : ℂ)*Complex.I)
    let arcs := fun (B : ℕ) => {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ d ∈ Finset.Icc 1 B, ∃ a ∈ Finset.Icc 0 d, a.Coprime d ∧
        |t - (a : ℝ)/(d : ℝ)| ≤ (B : ℝ)/((d : ℝ)*(H : ℝ))}
    let V := fun (W : Finset ℕ) (t : ℝ) =>
      ∑ m ∈ W, (ArithmeticFunction.vonMangoldt m : ℂ)*e ((m : ℝ)*t)
    let U := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ t ∉ arcs 105}

    let b := fun n : ℕ => ∫ t in U, V I t * V J t * e (-(n:ℝ)*t)
    ∀ r : ℕ, ∀ a h k : Fin r → ℕ,
      (∀ i, L ≤ a i ∧ Even (a i) ∧ 0 < h i ∧ k i ≤ h i ∧ a i + 2*h i ≤ C) →
      (∀ i j, i ≠ j → a i + 2*h i ≤ a j ∨ a j + 2*h j ≤ a i) →
      (∑ i, ‖b (a i+2*k i)-b (a i)‖^2 / (h i : ℝ)) ≤
        ∫ t in U, 4*Real.sin (2*Real.pi*t)^2 * ‖V I t * V J t‖^2) := by
  intro H L C I J e arcs V U b r a h k hcond hsep
  have he : Continuous e := by
    simp only [e]
    fun_prop
  have hV : ∀ W : Finset ℕ, Continuous (V W) := by
    intro W
    exact continuous_finsetSum _ fun m _ => continuous_const.mul (he.comp (continuous_const.mul continuous_id))
  have hgc : Continuous (fun t => V I t * V J t) := (hV I).mul (hV J)
  have hUsub : U ⊆ Set.Icc 0 1 := fun t ht => ht.1
  have hU : MeasurableSet U := by
    have hA : MeasurableSet (arcs 105) := by
      simp only [arcs]
      refine measurableSet_setOfPred.2 (Measurable.and (measurable_mem.2 measurableSet_Icc) ?_)
      refine Measurable.exists fun d => Measurable.and measurable_const ?_
      refine Measurable.exists fun q => Measurable.and measurable_const (Measurable.and measurable_const ?_)
      exact measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) measurable_const)
    exact measurableSet_setOfPred.2 ((measurable_mem.2 measurableSet_Icc).and (measurable_mem.2 hA).not)
  have hab : (0:ℝ) < 1 := one_pos
  set F : ℝ → ℂ := fun t => V I t * V J t * (e (-2*t) - 1) with hF
  have hFc : Continuous F := hgc.mul ((he.comp (continuous_const.mul continuous_id)).sub continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hFc.continuousOn
  have hG2 : MeasureTheory.MemLp (U.indicator F) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    refine MeasureTheory.MemLp.of_bound (hFc.aestronglyMeasurable.indicator hU) (max M 0) (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact (hM x (hUsub hx)).trans (le_max_left _ _)
    · simp [Set.indicator, hx]
  have hae : (U ∩ Set.Ioc (0:ℝ) 1 : Set ℝ) =ᵐ[MeasureTheory.volume] U := by
    have h1 : (U ∩ Set.Ioc (0:ℝ) 1 : Set ℝ) =ᵐ[MeasureTheory.volume] (U ∩ Set.Icc 0 1 : Set ℝ) :=
      (Filter.EventuallyEqSet.refl _ U).inter MeasureTheory.Ioc_ae_eq_Icc
    rwa [Set.inter_eq_left.2 hUsub] at h1
  have hInd : ∀ f : ℝ → ℂ, ∫ x in Set.Ioc (0:ℝ) 1, U.indicator f x = ∫ x in U, f x := by
    intro f
    rw [MeasureTheory.integral_indicator hU, MeasureTheory.Measure.restrict_restrict hU]
    exact MeasureTheory.setIntegral_congr_set hae
  have hIndR : ∀ f : ℝ → ℝ, ∫ x in Set.Ioc (0:ℝ) 1, U.indicator f x = ∫ x in U, f x := by
    intro f
    rw [MeasureTheory.integral_indicator hU, MeasureTheory.Measure.restrict_restrict hU]
    exact MeasureTheory.setIntegral_congr_set hae
  have hint : ∀ n : ℕ, MeasureTheory.IntegrableOn (fun t => V I t * V J t * e (-(n:ℝ)*t)) U := by
    intro n
    exact (Continuous.integrableOn_Icc (hgc.mul (he.comp (continuous_const.mul continuous_id)))).mono_set hUsub
  have hcoef : ∀ m : ℕ, b (m+2) - b m = fourierCoeffOn hab (U.indicator F) m := by
    intro m
    calc b (m+2) - b m = ∫ t in U, F t * e (-(m:ℝ)*t) := by
          simp only [b]
          rw [← MeasureTheory.integral_sub (hint _) (hint _)]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          have h2 : e (-((m+2:ℕ):ℝ)*t) = e (-2*t) * e (-(m:ℝ)*t) := by
            simp only [e]
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [h2]
          simp only [F]
          ring
      _ = ∫ x in Set.Ioc (0:ℝ) 1, U.indicator (fun t => F t * e (-(m:ℝ)*t)) x := (hInd _).symm
      _ = fourierCoeffOn hab (U.indicator F) m := by
          rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le zero_le_one]
          rw [show (1:ℝ)/(1-0) = 1 by norm_num, one_smul]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [fourier_coe_apply, smul_eq_mul]
          by_cases hx : x ∈ U
          · simp only [Set.indicator_of_mem hx]
            rw [mul_comm]
            congr 1
            simp only [e]
            congr 1
            push_cast
            ring
          · simp [Set.indicator, hx]
  have hE3 : ∀ x : ℝ, ‖e (-2*x) - 1‖^2 = 4 * Real.sin (2*Real.pi*x)^2 := by
    intro x
    simp only [e]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    rw [show 2*Real.pi*(-2*x) = -(2*(2*Real.pi*x)) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (4 * Real.cos (2*Real.pi*x)^2 - 4) * Real.sin_sq_add_cos_sq (2*Real.pi*x)
  have hpar := hasSum_sq_fourierCoeffOn hab hG2
  have hRHS : ((1:ℝ)-0)⁻¹ • ∫ x in (0:ℝ)..1, ‖U.indicator F x‖^2 =
      ∫ t in U, 4*Real.sin (2*Real.pi*t)^2 * ‖V I t * V J t‖^2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, sub_zero, inv_one, one_smul]
    have hpt : ∀ x, ‖U.indicator F x‖^2 = U.indicator (fun t => 4*Real.sin (2*Real.pi*t)^2 * ‖V I t * V J t‖^2) x := by
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        simp only [F]
        rw [norm_mul, mul_pow, hE3]
        ring
      · simp [Set.indicator, hx]
    simp_rw [hpt]
    exact hIndR _
  have hbes : ∀ S : Finset ℕ, ∑ m ∈ S, ‖b (m+2) - b m‖^2 ≤
      ∫ t in U, 4*Real.sin (2*Real.pi*t)^2 * ‖V I t * V J t‖^2 := by
    intro S
    rw [← hRHS]
    calc ∑ m ∈ S, ‖b (m+2) - b m‖^2 = ∑ m ∈ S, ‖fourierCoeffOn hab (U.indicator F) (m:ℤ)‖^2 :=
          Finset.sum_congr rfl fun m _ => by rw [hcoef]
      _ = ∑ i ∈ S.map (Nat.castEmbedding (R := ℤ)), ‖fourierCoeffOn hab (U.indicator F) i‖^2 := by
          rw [Finset.sum_map]
          rfl
      _ ≤ _ := sum_le_hasSum _ (fun _ _ => by positivity) hpar
  have hstep : ∀ i, ‖b (a i + 2*k i) - b (a i)‖^2 / (h i : ℝ) ≤
      ∑ m ∈ (Finset.range (k i)).image (fun j => a i + 2*j), ‖b (m+2) - b m‖^2 := by
    intro i
    obtain ⟨-, -, hpos, hkh, -⟩ := hcond i
    rw [Finset.sum_image (by intro x _ y _ hxy; simp only at hxy; omega)]
    have tele : b (a i + 2*k i) - b (a i) = ∑ j ∈ Finset.range (k i), (b (a i + 2*j + 2) - b (a i + 2*j)) := by
      have := Finset.sum_range_sub (fun j => b (a i + 2*j)) (k i)
      simp only [mul_zero, add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show a i + 2*(j+1) = a i + 2*j + 2 by ring]
    rw [tele, div_le_iff₀ (by exact_mod_cast hpos)]
    have hnn : 0 ≤ ∑ j ∈ Finset.range (k i), ‖b (a i + 2*j + 2) - b (a i + 2*j)‖^2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ‖∑ j ∈ Finset.range (k i), (b (a i + 2*j + 2) - b (a i + 2*j))‖^2
        ≤ (∑ j ∈ Finset.range (k i), ‖b (a i + 2*j + 2) - b (a i + 2*j)‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (k i : ℝ) * ∑ j ∈ Finset.range (k i), ‖b (a i + 2*j + 2) - b (a i + 2*j)‖^2 := by
          have := sq_sum_le_card_mul_sum_sq (s := Finset.range (k i))
            (f := fun j => ‖b (a i + 2*j + 2) - b (a i + 2*j)‖)
          simpa using this
      _ ≤ (∑ j ∈ Finset.range (k i), ‖b (a i + 2*j + 2) - b (a i + 2*j)‖^2) * (h i : ℝ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkh) hnn
  have hdisj : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i => (Finset.range (k i)).image (fun j => a i + 2*j)) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_image, Finset.mem_range] at hm1 hm2
    obtain ⟨x, hx, rfl⟩ := hm1
    obtain ⟨y, hy, hxy⟩ := hm2
    obtain ⟨-, -, -, hki, -⟩ := hcond i
    obtain ⟨-, -, -, hkj, -⟩ := hcond j
    rcases hsep i j hij with h1 | h1 <;> omega
  calc ∑ i, ‖b (a i + 2*k i) - b (a i)‖^2 / (h i : ℝ)
      ≤ ∑ i, ∑ m ∈ (Finset.range (k i)).image (fun j => a i + 2*j), ‖b (m+2) - b m‖^2 :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = ∑ m ∈ Finset.univ.biUnion (fun i => (Finset.range (k i)).image (fun j => a i + 2*j)),
          ‖b (m+2) - b m‖^2 := (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := hbes _
