import Mathlib

private lemma mem_classical_filter {α : Type*} {s : Finset α} {p : α → Prop}
    {d : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p d s a

private lemma ortho_int (m : ℤ) :
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) =
    if m = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, one_smul]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hm, or_self, not_false_eq_true]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun α : ℝ => Complex.exp (c * (α : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun α : ℝ => c * (α : ℂ)) (c * 1) x :=
        (Complex.ofRealCLM.hasDerivAt).const_mul c
      have h2 : HasDerivAt (fun α : ℝ => Complex.exp (c * (α : ℂ)))
          (Complex.exp (c * (x : ℂ)) * (c * 1)) x :=
        (Complex.hasDerivAt_exp _).comp x h1
      have h3 : HasDerivAt (fun α : ℝ => Complex.exp (c * (α : ℂ)) / c)
          ((Complex.exp (c * (x : ℂ)) * (c * 1)) / c) x :=
        h2.div_const c
      simpa [mul_one, mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (fun α : ℝ => Complex.exp (c * (α : ℂ)))
        MeasureTheory.volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hfun : (fun α : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) =
        (fun α : ℝ => Complex.exp (c * (α : ℂ))) := rfl
    rw [hfun, hftc]
    have hexp1 : Complex.exp c = 1 := by
      have hc1 : c = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp [c]; ring
      rw [hc1]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hexp1]

private lemma cont_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun α => ∑ i ∈ s, f i α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun α => ∑ i ∈ s, f i α) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
      ext α; exact Finset.sum_insert ha
    rw [hfun]
    exact hfa.add hfs

private lemma intOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (A : Set ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) A MeasureTheory.volume) :
    MeasureTheory.IntegrableOn (fun α => ∑ i ∈ s, f i α) A MeasureTheory.volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : MeasureTheory.IntegrableOn (f a) A MeasureTheory.volume :=
      hf a (Finset.mem_insert_self a s)
    have hfs : MeasureTheory.IntegrableOn (fun α => ∑ i ∈ s, f i α) A MeasureTheory.volume :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
      ext α; exact Finset.sum_insert ha
    rw [hfun]
    exact hfa.add hfs

private lemma integral_sum_on {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (A : Set ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) A MeasureTheory.volume) :
    MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume A)
        (fun α => ∑ i ∈ s, f i α) =
      ∑ i ∈ s, MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume A) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : MeasureTheory.IntegrableOn (f a) A MeasureTheory.volume :=
      hf a (Finset.mem_insert_self a s)
    have hfs : MeasureTheory.IntegrableOn (fun α => ∑ i ∈ s, f i α) A MeasureTheory.volume :=
      intOn_sum s f A (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
      ext α; exact Finset.sum_insert ha
    rw [hfun, MeasureTheory.integral_add hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma norm_sub_sq_expand (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (u * starRingEnd ℂ v).re + ‖v‖ ^ 2 := by
  have h1 : ‖u - v‖ ^ 2 = Complex.normSq (u - v) := (Complex.normSq_eq_norm_sq (u - v)).symm
  have h2 : ‖u‖ ^ 2 = Complex.normSq u := (Complex.normSq_eq_norm_sq u).symm
  have h3 : ‖v‖ ^ 2 = Complex.normSq v := (Complex.normSq_eq_norm_sq v).symm
  rw [h1, h2, h3, Complex.normSq_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma bessel_ineq (X : ℕ) (m_arcs : Set ℝ) (E : Finset ℕ)
    (hm_meas : MeasurableSet m_arcs) (hm_sub : m_arcs ⊆ Set.Icc (0 : ℝ) 1) :
    let S : ℝ → ℂ := fun α =>
      ∑ n ∈ Finset.Icc 1 X,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
    let c : ℕ → ℂ := fun k =>
      MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
        (fun α : ℝ => ((S α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)));
    ∑ k ∈ E, ‖c k‖ ^ 2 ≤
      MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
        (fun α : ℝ => ‖S α‖ ^ 4) := by
  intro S c
  let g : ℝ → ℂ := Set.indicator m_arcs (fun α => (S α) ^ 2)
  let F : ℝ → ℂ := fun α =>
    ∑ k ∈ E, c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
  have hS_cont : Continuous S := by
    refine cont_sum _ _ (fun n _ => ?_)
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hI1_int : MeasureTheory.IntegrableOn (fun α => ‖g α‖ ^ 2)
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    have hS4_cont : Continuous (fun α => ‖S α‖ ^ 4) := (hS_cont.norm).pow 4
    have hS4_int : MeasureTheory.IntegrableOn (fun α => ‖S α‖ ^ 4)
        (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      hS4_cont.continuousOn.integrableOn_Icc
    have h_eq : (fun α => ‖g α‖ ^ 2) = Set.indicator m_arcs (fun α => ‖S α‖ ^ 4) := by
      ext α
      by_cases hα : α ∈ m_arcs
      · simp [g, hα, norm_pow]; ring
      · simp [g, hα]
    rw [h_eq]
    exact hS4_int.indicator hm_meas
  have hI1_val : MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α => ‖g α‖ ^ 2) =
      MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
        (fun α => ‖S α‖ ^ 4) := by
    have h_eq : (fun α => ‖g α‖ ^ 2) = Set.indicator m_arcs (fun α => ‖S α‖ ^ 4) := by
      ext α
      by_cases hα : α ∈ m_arcs
      · simp [g, hα, norm_pow]; ring
      · simp [g, hα]
    rw [h_eq, MeasureTheory.setIntegral_indicator hm_meas, Set.inter_eq_right.mpr hm_sub]
  have hI2_term_int : ∀ k ∈ E, MeasureTheory.IntegrableOn
      (fun α => starRingEnd ℂ (c k) * (g α *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))))
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    intro k _
    have hcont : Continuous (fun α => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) :=
      (hS_cont.pow 2).mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    have hint : MeasureTheory.IntegrableOn (fun α => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))
        (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      hcont.continuousOn.integrableOn_Icc
    have hind : MeasureTheory.IntegrableOn (Set.indicator m_arcs (fun α => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))))
        (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      hint.indicator hm_meas
    have h_eq : (fun α => starRingEnd ℂ (c k) * (g α *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))) =
        fun α => starRingEnd ℂ (c k) * Set.indicator m_arcs (fun α => ((S α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) α := by
      ext α
      by_cases hα : α ∈ m_arcs <;> simp [g, hα]
    rw [h_eq]
    exact hind.const_mul _
  have hI2_cplx_eq : (fun α => g α * starRingEnd ℂ (F α)) =
      fun α => ∑ k ∈ E, starRingEnd ℂ (c k) * (g α *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) := by
    ext α
    have hconj : starRingEnd ℂ (F α) = ∑ k ∈ E, starRingEnd ℂ (c k) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) := by
      simp only [F, map_sum, map_mul, ← Complex.exp_conj]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 2
      simp only [Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
      ring
    rw [hconj, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have hI2_cplx_int : MeasureTheory.IntegrableOn (fun α => g α * starRingEnd ℂ (F α))
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    rw [hI2_cplx_eq]
    exact intOn_sum _ _ _ hI2_term_int
  have hI2_int : MeasureTheory.IntegrableOn (fun α => 2 * (g α * starRingEnd ℂ (F α)).re)
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    hI2_cplx_int.re.const_mul 2
  have hI2_val : MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α => 2 * (g α * starRingEnd ℂ (F α)).re) =
      2 * ∑ k ∈ E, ‖c k‖ ^ 2 := by
    have hre : MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
        (fun α => (g α * starRingEnd ℂ (F α)).re) =
        (MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
          (fun α => g α * starRingEnd ℂ (F α))).re := by
      simpa only [RCLike.re_to_complex] using integral_re hI2_cplx_int
    rw [MeasureTheory.integral_const_mul, hre]
    congr 1
    have hsum : MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
        (fun α => g α * starRingEnd ℂ (F α)) =
        ∑ k ∈ E, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hI2_cplx_eq]
      rw [integral_sum_on _ _ _ (fun k hk => hI2_term_int k hk)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have h_eq : (fun α => starRingEnd ℂ (c k) * (g α *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))) =
          fun α => starRingEnd ℂ (c k) * Set.indicator m_arcs (fun α => ((S α) ^ 2) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) α := by
        ext α
        by_cases hα : α ∈ m_arcs <;> simp [g, hα]
      rw [h_eq, MeasureTheory.integral_const_mul,
          MeasureTheory.setIntegral_indicator hm_meas, Set.inter_eq_right.mpr hm_sub]
      change starRingEnd ℂ (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ)
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsum]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have hF_cont : Continuous F := by
    refine cont_sum _ _ (fun k _ => ?_)
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hI3_int : MeasureTheory.IntegrableOn (fun α => ‖F α‖ ^ 2)
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    ((hF_cont.norm).pow 2).continuousOn.integrableOn_Icc
  have hI3_val : MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α => ‖F α‖ ^ 2) = ∑ k ∈ E, ‖c k‖ ^ 2 := by
    let G : ℝ → ℂ := fun α => F α * starRingEnd ℂ (F α)
    have hG_eq : ∀ α : ℝ, ((‖F α‖ ^ 2 : ℝ) : ℂ) = G α := by
      intro α
      simp only [G, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hG_re : (fun α => ‖F α‖ ^ 2) = fun α => (G α).re := by
      ext α
      rw [← Complex.ofReal_re (‖F α‖ ^ 2), hG_eq α]
    have hG_cont : Continuous G := hF_cont.mul (Complex.continuous_conj.comp hF_cont)
    have hG_int : MeasureTheory.IntegrableOn G (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      hG_cont.continuousOn.integrableOn_Icc
    have hre : MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
        (fun α => (G α).re) =
        (MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)) G).re := by
      simpa only [RCLike.re_to_complex] using integral_re hG_int
    rw [hG_re, hre]
    have hG_expand : G = fun α : ℝ => ∑ j ∈ E, ∑ k ∈ E, (c j * starRingEnd ℂ (c k)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
      ext α
      have hconj : starRingEnd ℂ (F α) = ∑ k ∈ E, starRingEnd ℂ (c k) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) := by
        simp only [F, map_sum, map_mul, ← Complex.exp_conj]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        congr 2
        simp only [Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
        ring
      simp only [G, F, hconj, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (α : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        c j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (α : ℂ)) *
            (starRingEnd ℂ (c k) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))
            = (c j * starRingEnd ℂ (c k)) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (α : ℂ)) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) := by ring
        _ = _ := by rw [hexp]
    have hterm_int : ∀ j k : ℕ, MeasureTheory.IntegrableOn
        (fun α : ℝ => (c j * starRingEnd ℂ (c k)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)))
        (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
      intro j k
      exact (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn.integrableOn_Icc
    have hsum_int : ∀ j ∈ E, MeasureTheory.IntegrableOn
        (fun α : ℝ => ∑ k ∈ E, (c j * starRingEnd ℂ (c k)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)))
        (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
      intro j _
      exact intOn_sum _ _ _ (fun k _ => hterm_int j k)
    have hG_eval : MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)) G =
        ∑ k ∈ E, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
      rw [hG_expand, integral_sum_on _ _ _ hsum_int]
      have hinner : ∀ j ∈ E, MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
          (fun α : ℝ => ∑ k ∈ E, (c j * starRingEnd ℂ (c k)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ))) =
          ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        intro j hj
        rw [integral_sum_on _ _ _ (fun k _ => hterm_int j k)]
        have hdiag : ∀ k ∈ E, MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
            (fun α : ℝ => (c j * starRingEnd ℂ (c k)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ))) =
            if k = j then ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro k _
          rw [MeasureTheory.integral_const_mul, ortho_int ((j : ℤ) - (k : ℤ))]
          by_cases hkj : k = j
          · subst hkj
            simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
            simp [hkj, hne]
        rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
        simp [hj]
      rw [Finset.sum_congr rfl hinner]
    rw [hG_eval]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have hnonneg : 0 ≤ MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α => ‖g α - F α‖ ^ 2) :=
    MeasureTheory.integral_nonneg (fun α => sq_nonneg _)
  have hexp_eq : (fun α => ‖g α - F α‖ ^ 2) =
      fun α => ‖g α‖ ^ 2 - 2 * (g α * starRingEnd ℂ (F α)).re + ‖F α‖ ^ 2 := by
    ext α
    exact norm_sub_sq_expand (g α) (F α)
  have hsplit : MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α => ‖g α‖ ^ 2 - 2 * (g α * starRingEnd ℂ (F α)).re + ‖F α‖ ^ 2) =
      MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
        (fun α => ‖g α‖ ^ 2) -
      MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
        (fun α => 2 * (g α * starRingEnd ℂ (F α)).re) +
      MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
        (fun α => ‖F α‖ ^ 2) := by
    have hsub := MeasureTheory.integral_sub hI1_int hI2_int
    have hadd := MeasureTheory.integral_add (hI1_int.sub hI2_int) hI3_int
    simpa only [Pi.sub_apply, Pi.add_apply] using hadd.trans (congrArg (· + _) hsub)
  rw [hexp_eq, hsplit, hI1_val, hI2_val, hI3_val] at hnonneg
  linarith

private lemma ortho_int_sq (X k : ℕ) (hkX : k ≤ X) :
    let S : ℝ → ℂ := fun α =>
      ∑ n ∈ Finset.Icc 1 X,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α : ℝ => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) =
    ((∑ m ∈ Finset.Icc 1 (k - 1),
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m) : ℝ) : ℂ) := by
  intro S
  have hexpand :
      (fun α : ℝ => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) =
      fun α : ℝ => ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
        (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
          ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
    ext α
    dsimp [S]
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n₁ _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n₂ _ => ?_)
    have hmul :
        (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₁ : ℂ) * (α : ℂ))) *
          (((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (α : ℂ))) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) =
        (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
          ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₁ : ℂ) * (α : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (α : ℂ)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) := by
      ring
    rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hterm_int : ∀ n₁ n₂ : ℕ, MeasureTheory.IntegrableOn
      (fun α : ℝ =>
        (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
          ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)))
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    intro n₁ n₂
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).continuousOn.integrableOn_Icc
  have hsum_int : ∀ n₁ ∈ Finset.Icc 1 X, MeasureTheory.IntegrableOn
      (fun α : ℝ => ∑ n₂ ∈ Finset.Icc 1 X,
        (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
          ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)))
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    intro n₁ _
    exact intOn_sum _ _ _ (fun n₂ _ => hterm_int n₁ n₂)
  rw [hexpand, integral_sum_on _ _ _ hsum_int]
  have hinner : ∀ n₁ ∈ Finset.Icc 1 X,
      MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
        (fun α : ℝ => ∑ n₂ ∈ Finset.Icc 1 X,
          (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ))) =
      if n₁ < k then
        ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt (k - n₁) : ℝ) : ℂ)
      else 0 := by
    intro n₁ hn₁
    rw [Finset.mem_Icc] at hn₁
    rw [integral_sum_on _ _ _ (fun n₂ _ => hterm_int n₁ n₂)]
    have hdiag : ∀ n₂ ∈ Finset.Icc 1 X,
        MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
          (fun α : ℝ =>
            (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
              ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ))) =
        if (n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) = 0 then
          ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)
        else 0 := by
      intro n₂ _
      rw [MeasureTheory.integral_const_mul, ortho_int ((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ))]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hdiag]
    split_ifs with hlt
    · have hk_sub_mem : k - n₁ ∈ Finset.Icc 1 X := by
        rw [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single (k - n₁)]
      · have hzero : (n₁ : ℤ) + ((k - n₁ : ℕ) : ℤ) - (k : ℤ) = 0 := by omega
        simp [hzero]
      · intro n₂ _ hne
        have hnz : (n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp [hnz]
      · intro hnot
        exact False.elim (hnot hk_sub_mem)
    · apply Finset.sum_eq_zero
      intro n₂ hn₂
      rw [Finset.mem_Icc] at hn₂
      have hnz : (n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) ≠ 0 := by omega
      simp [hnz]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 X).filter (fun n₁ => n₁ < k) = Finset.Icc 1 (k - 1) := by
    ext n₁
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt]
  push_cast
  rfl

theorem Conjectures.Goldbach.SynthQuasiRh3over4FullBinaryExceptionalSqrt : (letI := Classical.propDecidable;
∀ (X : ℕ) (c₀ C_m C_pp B : ℝ) (m_arcs : Set ℝ) (E_maj : Finset ℕ),
  16 ≤ X → 0 < c₀ → 0 ≤ C_m → 0 ≤ C_pp → 0 ≤ B →
  MeasurableSet m_arcs → m_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  let maj_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ m_arcs;
  let evens : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun k : ℕ => 2 ∣ k);
  let S : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  let R_pp : ℕ → ℝ := fun k =>
    ∑ m ∈ Finset.Icc 1 k,
      if ¬ (Nat.Prime m ∧ Nat.Prime (k - m)) then
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m)
      else 0;
  (∀ k ∈ evens, k ∉ E_maj →
    ((3 : ℝ) / 4) * c₀ * (X : ℝ) ≤
      ‖MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume maj_arcs)
        (fun α : ℝ => ((S α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖) →
  MeasureTheory.integral
    (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
    (fun α : ℝ => ‖S α‖ ^ 4) ≤
      C_m * ((X : ℝ) ^ ((5 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B) →
  (∑ k ∈ evens, R_pp k) ≤ C_pp * ((X : ℝ) ^ ((3 : ℝ) / 2)) →
  ((evens.filter (fun k : ℕ =>
    ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)).card : ℝ) ≤
    (E_maj.card : ℝ) +
      (4 * C_pp / c₀) * ((X : ℝ) ^ ((1 : ℝ) / 2)) +
      (4 * C_m / (c₀ ^ 2)) * ((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B)) := by
  dsimp only
  classical
  intro X c₀ C_m C_pp B m_arcs E_maj hX hc₀ _hCm _hCpp _hB hm_meas hm_sub
    h_maj h_minor h_pp
  let maj_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ m_arcs
  let evens : Finset ℕ := @Finset.filter ℕ (fun k : ℕ => 2 ∣ k)
    (fun _ => Classical.propDecidable _) (Finset.Ioc (X / 2) X)
  let S : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))
  let R_pp : ℕ → ℝ := fun k =>
    ∑ m ∈ Finset.Icc 1 k,
      @ite ℝ (¬ (Nat.Prime m ∧ Nat.Prime (k - m))) (Classical.propDecidable _)
        (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m)) 0
  have h_maj' : ∀ k ∈ evens, k ∉ E_maj →
      ((3 : ℝ) / 4) * c₀ * (X : ℝ) ≤
        ‖MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume maj_arcs)
          (fun α : ℝ => ((S α) ^ 2) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ := h_maj
  have h_minor' : MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
      (fun α : ℝ => ‖S α‖ ^ 4) ≤
        C_m * ((X : ℝ) ^ ((5 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B) := h_minor
  have h_pp' : (∑ k ∈ evens, R_pp k) ≤ C_pp * ((X : ℝ) ^ ((3 : ℝ) / 2)) := h_pp
  let c : ℕ → ℂ := fun k =>
    MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
      (fun α : ℝ => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))
  let M : ℕ → ℂ := fun k =>
    MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume maj_arcs)
      (fun α : ℝ => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))
  have hS_cont : Continuous S := by
    refine cont_sum _ _ (fun n _ => ?_)
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hm_maj_disj : Disjoint m_arcs maj_arcs := disjoint_sdiff_self_right
  have hm_maj_union : m_arcs ∪ maj_arcs = Set.Icc (0 : ℝ) 1 :=
    Set.union_sdiff_cancel hm_sub
  have hmaj_meas : MeasurableSet maj_arcs :=
    measurableSet_Icc.diff hm_meas
  have hR_nonneg : ∀ k : ℕ, 0 ≤ R_pp k := by
    intro k
    refine Finset.sum_nonneg (fun m _ => ?_)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hR_eq : ∀ k ∈ evens,
      (¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k) →
      R_pp k = ∑ m ∈ Finset.Icc 1 (k - 1),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m) := by
    intro k hk_evens hno
    have hk_ioc := (mem_classical_filter.mp hk_evens).1
    rw [Finset.mem_Ioc] at hk_ioc
    have hk1 : 1 ≤ k := by omega
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    dsimp only [R_pp]
    rw [hIcc, Finset.sum_insert hk_not_mem]
    simp only [Nat.sub_self, ArithmeticFunction.map_zero, mul_zero, ite_self, zero_add]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mem_Icc] at hm
    have hnot : ¬ (Nat.Prime m ∧ Nat.Prime (k - m)) := by
      rintro ⟨hp1, hp2⟩
      exact hno ⟨m, k - m, hp1, hp2, by omega⟩
    split_ifs
    rfl
  have hM_le : ∀ k ∈ evens,
      (¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k) →
      ‖M k‖ ≤ R_pp k + ‖c k‖ := by
    intro k hk_evens hno
    have hk_ioc := (mem_classical_filter.mp hk_evens).1
    have hkX : k ≤ X := (Finset.mem_Ioc.mp hk_ioc).2
    let fk : ℝ → ℂ := fun α =>
      ((S α) ^ 2) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
    have hfk_cont : Continuous fk :=
      (hS_cont.pow 2).mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    have hfk_int_Icc : MeasureTheory.IntegrableOn fk (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      hfk_cont.continuousOn.integrableOn_Icc
    have hfk_int_m : MeasureTheory.IntegrableOn fk m_arcs MeasureTheory.volume :=
      hfk_int_Icc.mono_set hm_sub
    have hfk_int_maj : MeasureTheory.IntegrableOn fk maj_arcs MeasureTheory.volume :=
      hfk_int_Icc.mono_set Set.sdiff_subset
    have hunion := MeasureTheory.setIntegral_union hm_maj_disj hmaj_meas hfk_int_m hfk_int_maj
    rw [hm_maj_union] at hunion
    have hortho := ortho_int_sq X k hkX
    have hR := hR_eq k hk_evens hno
    have hsum_eq : c k + M k = ((R_pp k : ℝ) : ℂ) := by
      calc c k + M k = MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)) fk := hunion.symm
        _ = ((∑ m ∈ Finset.Icc 1 (k - 1),
              ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m) : ℝ) : ℂ) := hortho
        _ = ((R_pp k : ℝ) : ℂ) := by rw [hR]
    have hM_eq : M k = ((R_pp k : ℝ) : ℂ) - c k := eq_sub_of_add_eq' hsum_eq
    rw [hM_eq]
    have htri := norm_sub_le ((R_pp k : ℝ) : ℂ) (c k)
    have hnormR : ‖((R_pp k : ℝ) : ℂ)‖ = R_pp k := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hR_nonneg k)]
    linarith
  let E_no : Finset ℕ := @Finset.filter ℕ (fun k : ℕ =>
    ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)
    (fun _ => Classical.propDecidable _) evens
  let E_bad : Finset ℕ := E_no.filter (fun k : ℕ => k ∉ E_maj)
  let E_pp : Finset ℕ := E_bad.filter (fun k : ℕ => ((1 : ℝ) / 4) * c₀ * (X : ℝ) ≤ R_pp k)
  let E_min : Finset ℕ := E_bad.filter (fun k : ℕ => ((1 : ℝ) / 2) * c₀ * (X : ℝ) ≤ ‖c k‖)
  have h_no_sub : E_no ⊆ E_maj ∪ E_bad := by
    intro k hk
    by_cases hkm : k ∈ E_maj
    · exact Finset.mem_union_left _ hkm
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hkm⟩)
  have h_bad_sub : E_bad ⊆ E_pp ∪ E_min := by
    intro k hk
    have hk_no : k ∈ E_no := (Finset.mem_filter.mp hk).1
    have hkM : k ∉ E_maj := (Finset.mem_filter.mp hk).2
    have hk_evens : k ∈ evens := (mem_classical_filter.mp hk_no).1
    have hno : ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k :=
      (mem_classical_filter.mp hk_no).2
    have hlb : ((3 : ℝ) / 4) * c₀ * (X : ℝ) ≤ ‖M k‖ := h_maj k hk_evens hkM
    have hub : ‖M k‖ ≤ R_pp k + ‖c k‖ := hM_le k hk_evens hno
    by_cases h1 : ((1 : ℝ) / 4) * c₀ * (X : ℝ) ≤ R_pp k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h1⟩)
    · have h2 : ((1 : ℝ) / 2) * c₀ * (X : ℝ) ≤ ‖c k‖ := by linarith
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, h2⟩)
  have h_card_chain : (E_no.card : ℝ) ≤ (E_maj.card : ℝ) + (E_pp.card : ℝ) + (E_min.card : ℝ) := by
    have h1 : E_no.card ≤ E_maj.card + E_bad.card :=
      (Finset.card_le_card h_no_sub).trans (Finset.card_union_le _ _)
    have h2 : E_bad.card ≤ E_pp.card + E_min.card :=
      (Finset.card_le_card h_bad_sub).trans (Finset.card_union_le _ _)
    have h3 : E_no.card ≤ E_maj.card + E_pp.card + E_min.card := by omega
    exact_mod_cast h3
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos
  have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀
  have hEpp_sub_evens : E_pp ⊆ evens := by
    intro k hk
    have hk_bad : k ∈ E_bad := (Finset.mem_filter.mp hk).1
    have hk_no : k ∈ E_no := (Finset.mem_filter.mp hk_bad).1
    exact (mem_classical_filter.mp hk_no).1
  have hpp_sum : (E_pp.card : ℝ) * (((1 : ℝ) / 4) * c₀ * (X : ℝ)) ≤
      C_pp * ((X : ℝ) ^ ((3 : ℝ) / 2)) := by
    have h1 : (E_pp.card : ℝ) * (((1 : ℝ) / 4) * c₀ * (X : ℝ)) ≤ ∑ k ∈ E_pp, R_pp k := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun k hk => (Finset.mem_filter.mp hk).2)
    have h2 : ∑ k ∈ E_pp, R_pp k ≤ ∑ k ∈ evens, R_pp k :=
      Finset.sum_le_sum_of_subset_of_nonneg hEpp_sub_evens (fun k _ _ => hR_nonneg k)
    exact h1.trans (h2.trans h_pp)
  have hpp_coeff_pos : 0 < ((1 : ℝ) / 4) * c₀ * (X : ℝ) := by positivity
  have hpp_card : (E_pp.card : ℝ) ≤ (4 * C_pp / c₀) * ((X : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hdiv : (E_pp.card : ℝ) ≤
        (C_pp * ((X : ℝ) ^ ((3 : ℝ) / 2))) / (((1 : ℝ) / 4) * c₀ * (X : ℝ)) :=
      (le_div_iff₀ hpp_coeff_pos).mpr hpp_sum
    have hrpow : (X : ℝ) ^ ((3 : ℝ) / 2) / (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_sub hX_pos]
      norm_num
    calc (E_pp.card : ℝ)
        ≤ (C_pp * ((X : ℝ) ^ ((3 : ℝ) / 2))) / (((1 : ℝ) / 4) * c₀ * (X : ℝ)) := hdiv
      _ = (4 * C_pp / c₀) * ((X : ℝ) ^ ((3 : ℝ) / 2) / (X : ℝ)) := by
          field_simp [hc₀_ne, hX_ne]
      _ = (4 * C_pp / c₀) * ((X : ℝ) ^ ((1 : ℝ) / 2)) := by rw [hrpow]
  have hbessel := bessel_ineq X m_arcs E_min hm_meas hm_sub
  have hmin_sum : (E_min.card : ℝ) * ((((1 : ℝ) / 2) * c₀ * (X : ℝ)) ^ 2) ≤
      C_m * ((X : ℝ) ^ ((5 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B) := by
    have h1 : (E_min.card : ℝ) * ((((1 : ℝ) / 2) * c₀ * (X : ℝ)) ^ 2) ≤
        ∑ k ∈ E_min, ‖c k‖ ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hlb : ((1 : ℝ) / 2) * c₀ * (X : ℝ) ≤ ‖c k‖ := (Finset.mem_filter.mp hk).2
      have h0 : 0 ≤ ((1 : ℝ) / 2) * c₀ * (X : ℝ) := by positivity
      exact pow_le_pow_left₀ h0 hlb 2
    exact h1.trans (hbessel.trans h_minor)
  have hmin_coeff_pos : 0 < (((1 : ℝ) / 2) * c₀ * (X : ℝ)) ^ 2 := by positivity
  have hmin_card : (E_min.card : ℝ) ≤
      (4 * C_m / (c₀ ^ 2)) * ((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B) := by
    have hdiv : (E_min.card : ℝ) ≤
        (C_m * ((X : ℝ) ^ ((5 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B)) /
          ((((1 : ℝ) / 2) * c₀ * (X : ℝ)) ^ 2) :=
      (le_div_iff₀ hmin_coeff_pos).mpr hmin_sum
    have hrpow : (X : ℝ) ^ ((5 : ℝ) / 2) / (X : ℝ) ^ 2 = (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_two (X : ℝ), ← Real.rpow_sub hX_pos]
      norm_num
    calc (E_min.card : ℝ)
        ≤ (C_m * ((X : ℝ) ^ ((5 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B)) /
            ((((1 : ℝ) / 2) * c₀ * (X : ℝ)) ^ 2) := hdiv
      _ = (4 * C_m / (c₀ ^ 2)) * ((X : ℝ) ^ ((5 : ℝ) / 2) / (X : ℝ) ^ 2) *
            ((Real.log (X : ℝ)) ^ B) := by
          field_simp [hc₀_ne, hX_ne]
          ring
      _ = (4 * C_m / (c₀ ^ 2)) * ((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B) := by
          rw [hrpow]
  change (E_no.card : ℝ) ≤
    (E_maj.card : ℝ) +
      (4 * C_pp / c₀) * ((X : ℝ) ^ ((1 : ℝ) / 2)) +
      (4 * C_m / (c₀ ^ 2)) * ((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B)
  linarith
