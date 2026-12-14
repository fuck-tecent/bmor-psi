import Mathlib

theorem Conjectures.Goldbach.SynthShortIntervalPerelliPintzMinorArcExceptionalReduction : (letI := Classical.propDecidable;
∀ (X H : ℕ) (c₀ C_m A : ℝ) (minor_arcs : Set ℝ) (E_maj : Finset ℕ),
  16 ≤ X → 1 ≤ H → 0 < c₀ → 0 ≤ C_m → 0 < A →
  MeasurableSet minor_arcs → minor_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  let major_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ minor_arcs;
  let S : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 (X + H),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  let evens : Finset ℕ := (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k);
  (∑ k ∈ evens,
    ‖MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
      (fun α : ℝ => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2) ≤
    C_m * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) →
  (∀ k ∈ evens, k ∉ E_maj →
    c₀ * (X : ℝ) ≤
      (MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs)
        (fun α : ℝ => ((S α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))).re) →
  ((evens.filter (fun k : ℕ =>
    (∑ n ∈ Finset.Icc 1 (k - 1),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n)) = 0)).card : ℝ) ≤
    (E_maj.card : ℝ) + (C_m / (c₀ ^ 2)) * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := by
  have integral_Icc_exp_int : ∀ m : ℤ,
      ∫ α in Set.Icc (0 : ℝ) 1,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ)) =
      if m = 0 then (1 : ℂ) else 0 := by
    intro m
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    split_ifs with hm
    · subst hm
      simp
    · set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
      have hc : c ≠ 0 := by
        simp [c, hm, Real.pi_ne_zero]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun α : ℝ => Complex.exp (c * (α : ℂ)) / c)
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))) x := by
        intro x _
        have h0 : HasDerivAt (fun α : ℝ => (α : ℂ)) (1 : ℂ) x := by
          simpa using (hasDerivAt_id x).ofReal_comp
        have h1 : HasDerivAt (fun α : ℝ => c * (α : ℂ)) c x := by
          simpa using h0.const_mul c
        have h2 := h1.cexp.div_const c
        have hmul : Complex.exp (c * (x : ℂ)) * c / c =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) := by
          rw [mul_div_cancel_right₀ _ hc]
        exact hmul ▸ h2
      have hcont : Continuous (fun α : ℝ =>
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      have h1 : c * ((1 : ℝ) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp [c]; ring
      have h0 : c * ((0 : ℝ) : ℂ) = 0 := by simp
      rw [h1, h0, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_zero, sub_self]
  have integrableOn_sum_Icc : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℂ),
      (∀ i ∈ s, MeasureTheory.IntegrableOn (g i) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume) →
      MeasureTheory.IntegrableOn (fun α => ∑ i ∈ s, g i α)
        (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))
  have integral_sum_Icc : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℂ),
      (∀ i ∈ s, MeasureTheory.IntegrableOn (g i) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume) →
      ∫ α in Set.Icc (0 : ℝ) 1, (∑ i ∈ s, g i α) =
        ∑ i ∈ s, ∫ α in Set.Icc (0 : ℝ) 1, g i α := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hg a (Finset.mem_insert_self a s))
        (integrableOn_sum_Icc s g (fun i hi => hg i (Finset.mem_insert_of_mem hi))),
        ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
  intro X H c₀ C_m A minor_arcs E_maj hX hH hc₀ hCm hA h_meas h_sub
    major_arcs S evens h_minor h_major
  have h_circle : ∀ k ∈ evens,
      ∫ α in Set.Icc (0 : ℝ) 1, ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) =
      ((∑ n ∈ Finset.Icc 1 (k - 1),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) : ℝ) : ℂ) := by
    intro k hk
    have hk_mem : k ∈ Finset.Ioc X (X + H) := by
      simp only [evens, Finset.mem_filter] at hk
      exact hk.1
    have hk_gt : X < k := (Finset.mem_Ioc.mp hk_mem).1
    have hk_le : k ≤ X + H := (Finset.mem_Ioc.mp hk_mem).2
    have h_expand : ∀ α : ℝ,
        ((S α) ^ 2) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) =
        ∑ n₁ ∈ Finset.Icc 1 (X + H), ∑ n₂ ∈ Finset.Icc 1 (X + H),
          ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
      intro α
      dsimp only [S]
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₁ : ℂ) * (α : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (α : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        ((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₁ : ℂ) * (α : ℂ)) *
          (((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (α : ℂ))) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
        _ = ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₁ : ℂ) * (α : ℂ)) *
               Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (α : ℂ)) *
               Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) := by
            push_cast; ring
        _ = ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
            rw [hexp]
    simp_rw [h_expand]
    rw [integral_sum_Icc]
    · have h_inner : ∀ n₁ ∈ Finset.Icc 1 (X + H),
          ∫ α in Set.Icc (0 : ℝ) 1,
            (∑ n₂ ∈ Finset.Icc 1 (X + H),
              ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  (((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ))) =
          if n₁ ∈ Finset.Icc 1 (k - 1) then
            ((ArithmeticFunction.vonMangoldt n₁ *
              ArithmeticFunction.vonMangoldt (k - n₁) : ℝ) : ℂ)
          else 0 := by
        intro n₁ hn₁
        rw [integral_sum_Icc]
        · have h_term : ∀ n₂ ∈ Finset.Icc 1 (X + H),
              ∫ α in Set.Icc (0 : ℝ) 1,
                ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                    (((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ)) =
              if n₁ + n₂ = k then
                ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)
              else 0 := by
            intro n₂ _
            rw [MeasureTheory.integral_const_mul, integral_Icc_exp_int]
            by_cases h12 : n₁ + n₂ = k
            · have hz : (n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) = 0 := by omega
              simp [h12, hz]
            · have hz : (n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) ≠ 0 := by omega
              simp [h12, hz]
          rw [Finset.sum_congr rfl h_term]
          have hn₁_ge : 1 ≤ n₁ := (Finset.mem_Icc.mp hn₁).1
          split_ifs with hmem
          · have hn₁_le : n₁ ≤ k - 1 := (Finset.mem_Icc.mp hmem).2
            have hkn_mem : k - n₁ ∈ Finset.Icc 1 (X + H) := by
              rw [Finset.mem_Icc]
              omega
            rw [Finset.sum_eq_single (k - n₁)]
            · simp [show n₁ + (k - n₁) = k by omega]
            · intro n₂ _ hn₂_ne
              simp [show n₁ + n₂ ≠ k by omega]
            · intro hnot
              exact absurd hkn_mem hnot
          · rw [Finset.mem_Icc] at hmem
            refine Finset.sum_eq_zero fun n₂ hn₂ => ?_
            have hn₂_ge : 1 ≤ n₂ := (Finset.mem_Icc.mp hn₂).1
            simp [show n₁ + n₂ ≠ k by omega]
        · intro n₂ _
          exact (by fun_prop : Continuous _).integrableOn_Icc
      rw [Finset.sum_congr rfl h_inner]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
      · push_cast
        rfl
      · intro n hn
        rw [Finset.mem_Icc] at hn ⊢
        omega
    · intro n₁ _
      exact (by fun_prop : Continuous _).integrableOn_Icc
  set R : ℕ → ℝ := fun k =>
    ∑ n ∈ Finset.Icc 1 (k - 1),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n)
  set E_zero : Finset ℕ := evens.filter (fun k => R k = 0)
  set E_bad : Finset ℕ := E_zero.filter (fun k => k ∉ E_maj)
  have h_bad_bound : ∀ k ∈ E_bad, (c₀ * (X : ℝ)) ^ 2 ≤
      ‖MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
        (fun α : ℝ => ((S α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2 := by
    intro k hk
    have hk_zero : k ∈ E_zero := (Finset.mem_filter.mp hk).1
    have hk_not_maj : k ∉ E_maj := (Finset.mem_filter.mp hk).2
    have hk_evens : k ∈ evens := (Finset.mem_filter.mp hk_zero).1
    have hk_R : R k = 0 := (Finset.mem_filter.mp hk_zero).2
    let f_k : ℝ → ℂ := fun α =>
      ((S α) ^ 2) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
    have hf_cont : Continuous f_k := by fun_prop
    have hf_int : MeasureTheory.IntegrableOn f_k (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      hf_cont.integrableOn_Icc
    have h_union : major_arcs ∪ minor_arcs = Set.Icc (0 : ℝ) 1 :=
      Set.sdiff_union_of_subset h_sub
    have h_disj : Disjoint major_arcs minor_arcs := disjoint_sdiff_self_left
    have h_split :
        ∫ α in Set.Icc (0 : ℝ) 1, f_k α =
          (∫ α in major_arcs, f_k α) + (∫ α in minor_arcs, f_k α) := by
      rw [← h_union]
      exact MeasureTheory.setIntegral_union h_disj h_meas
        (hf_int.mono_set Set.sdiff_subset) (hf_int.mono_set h_sub)
    have h_full : ∫ α in Set.Icc (0 : ℝ) 1, f_k α = 0 := by
      rw [h_circle k hk_evens]
      change ((R k : ℝ) : ℂ) = 0
      rw [hk_R]
      simp
    have h_sum_re :
        (∫ α in major_arcs, f_k α).re + (∫ α in minor_arcs, f_k α).re = 0 := by
      have h0 : ((∫ α in major_arcs, f_k α) + (∫ α in minor_arcs, f_k α)).re = 0 := by
        rw [← h_split, h_full]
        simp
      simpa [Complex.add_re] using h0
    have h_maj_k := h_major k hk_evens hk_not_maj
    have h_min_re : c₀ * (X : ℝ) ≤ -(∫ α in minor_arcs, f_k α).re := by
      linarith
    have h_abs : c₀ * (X : ℝ) ≤ |(∫ α in minor_arcs, f_k α).re| :=
      h_min_re.trans (neg_le_abs _)
    have h_norm : c₀ * (X : ℝ) ≤ ‖∫ α in minor_arcs, f_k α‖ :=
      h_abs.trans (Complex.abs_re_le_norm _)
    have h_nonneg : 0 ≤ c₀ * (X : ℝ) := by positivity
    nlinarith
  have h_sum_bad : (E_bad.card : ℝ) * (c₀ * (X : ℝ)) ^ 2 ≤
      C_m * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := by
    have h1 : (E_bad.card : ℝ) * (c₀ * (X : ℝ)) ^ 2 =
        ∑ _k ∈ E_bad, (c₀ * (X : ℝ)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ _k ∈ E_bad, (c₀ * (X : ℝ)) ^ 2 ≤
        ∑ k ∈ E_bad,
          ‖MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
            (fun α : ℝ => ((S α) ^ 2) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2 :=
      Finset.sum_le_sum h_bad_bound
    have h_sub_evens : E_bad ⊆ evens := by
      intro k hk
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    have h3 : ∑ k ∈ E_bad,
          ‖MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
            (fun α : ℝ => ((S α) ^ 2) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2 ≤
        ∑ k ∈ evens,
          ‖MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
            (fun α : ℝ => ((S α) ^ 2) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg h_sub_evens (fun _ _ _ => sq_nonneg _)
    exact h1.symm ▸ h2.trans (h3.trans h_minor)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast (by omega : 0 < X)
  have h_denom_pos : 0 < (c₀ * (X : ℝ)) ^ 2 := by positivity
  have h_bad_card : (E_bad.card : ℝ) ≤
      (C_m / (c₀ ^ 2)) * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := by
    have h_div := (le_div_iff₀ h_denom_pos).mpr h_sum_bad
    have h_eq : C_m * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) /
        (c₀ * (X : ℝ)) ^ 2 =
        (C_m / (c₀ ^ 2)) * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := by
      have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀
      have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos
      field_simp
    rwa [h_eq] at h_div
  have h_zero_sub : E_zero ⊆ E_maj ∪ E_bad := by
    intro k hk
    rw [Finset.mem_union]
    by_cases hmem : k ∈ E_maj
    · exact Or.inl hmem
    · exact Or.inr (Finset.mem_filter.mpr ⟨hk, hmem⟩)
  have h_card_nat : E_zero.card ≤ E_maj.card + E_bad.card :=
    (Finset.card_le_card h_zero_sub).trans (Finset.card_union_le E_maj E_bad)
  have h_card_real : (E_zero.card : ℝ) ≤ (E_maj.card : ℝ) + (E_bad.card : ℝ) := by
    exact_mod_cast h_card_nat
  exact h_card_real.trans (add_le_add le_rfl h_bad_card)
