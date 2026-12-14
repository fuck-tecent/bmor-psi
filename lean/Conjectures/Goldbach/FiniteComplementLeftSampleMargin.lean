import Mathlib

theorem Conjectures.Goldbach.FiniteComplementLeftSampleMargin : (by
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

    let A := fun W : Finset ℕ => ∑ m ∈ W, ArithmeticFunction.vonMangoldt m
    ∀ n ∈ Finset.Icc L C, Even n →
      let f := fun t : ℝ => V I t * V J t * e (-(n:ℝ)*t)
      ∀ M : ℕ, 0 < M →
      let sample := (∑ j ∈ Finset.range M,
        if (j:ℝ)/M ∈ U then f ((j:ℝ)/M) else 0) / (M:ℂ)
      let E := ((2*(1+106^2):ℝ)+2*Real.pi*(5*(H:ℝ))) * A I * A J / M
      ‖sample - ∫ t in U, f t‖ ≤ E ∧
      (-(29/100:ℝ)*H + E < sample.re → -(29/100:ℝ)*H < (∫ t in U, f t).re)) := by
  classical
  intro H L C I J e arcs V U A n hn hev f M hM sample E
  have hHdef : H = 10^18 := rfl
  have hLdef : L = 13*2^58 := rfl
  have hCdef : C = 4*10^18 := rfl
  clear_value H L C
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hMne : (M:ℝ) ≠ 0 := hMpos.ne'
  have hHr : (H:ℝ) = 10^18 := by rw [hHdef]; push_cast; ring
  have hH0 : (0:ℝ) ≤ H := by rw [hHr]; positivity
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := by
    intro x; simp only [e]; exact Complex.norm_exp_ofReal_mul_I _
  have he_mul : ∀ x y : ℝ, e x * e y = e (x + y) := by
    intro x y; simp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he_diff : ∀ x y : ℝ, ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
    intro x y
    have h1 : e x - e y = e y * (e (x - y) - 1) := by
      rw [mul_sub, he_mul, mul_one, show y + (x - y) = x by ring]
    rw [h1, norm_mul, he_norm, one_mul]
    have h2 : e (x - y) = Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
      simp only [e]; rw [mul_comm]
    rw [h2]
    calc _ ≤ ‖(2 * Real.pi * (x - y) : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = 2 * Real.pi * |x - y| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have hf_eq : ∀ t : ℝ, f t = ∑ m1 ∈ I, ∑ m2 ∈ J,
      ((ArithmeticFunction.vonMangoldt m1 : ℂ) * (ArithmeticFunction.vonMangoldt m2 : ℂ))
        * e (((m1:ℝ) + m2 - n) * t) := by
    intro t
    simp only [f, V]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m2 _ => ?_
    rw [show ((m1:ℝ) + m2 - n) * t = (m1 * t + m2 * t) + (-(n:ℝ) * t) by ring, ← he_mul, ← he_mul]
    ring
  have hΛ : ∀ m, 0 ≤ ArithmeticFunction.vonMangoldt m := fun m => ArithmeticFunction.vonMangoldt_nonneg
  have hnormΛ : ∀ m1 m2 : ℕ, ‖(ArithmeticFunction.vonMangoldt m1 : ℂ) * (ArithmeticFunction.vonMangoldt m2 : ℂ)‖
      = ArithmeticFunction.vonMangoldt m1 * ArithmeticFunction.vonMangoldt m2 := by
    intro m1 m2
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hΛ _), Real.norm_of_nonneg (hΛ _)]
  have hAA : A I * A J = ∑ m1 ∈ I, ∑ m2 ∈ J,
      ArithmeticFunction.vonMangoldt m1 * ArithmeticFunction.vonMangoldt m2 := by
    simp only [A]; rw [Finset.sum_mul_sum]
  have hAI : 0 ≤ A I := by simp only [A]; exact Finset.sum_nonneg fun m _ => hΛ m
  have hAJ : 0 ≤ A J := by simp only [A]; exact Finset.sum_nonneg fun m _ => hΛ m
  have hAA0 : 0 ≤ A I * A J := mul_nonneg hAI hAJ
  have hfreq : ∀ m1 ∈ I, ∀ m2 ∈ J, |((m1:ℝ) + m2 - n)| ≤ (H:ℝ) := by
    intro m1 hm1 m2 hm2
    have hn' := hn
    simp only [I, J, Finset.mem_Ioc, Finset.mem_Icc] at hm1 hm2 hn'
    simp only [hHdef, hLdef, hCdef] at hm1 hm2 hn'
    norm_num at hm1 hm2 hn'
    have h1 : m1 + m2 ≤ n + 1000000000000000000 := by omega
    have h2 : n ≤ m1 + m2 + 1000000000000000000 := by omega
    rw [abs_le, hHr]
    constructor
    · have := (Nat.cast_le (α := ℝ)).2 h2; push_cast at this; linarith
    · have := (Nat.cast_le (α := ℝ)).2 h1; push_cast at this; linarith
  have hB : ∀ t, ‖f t‖ ≤ A I * A J := by
    intro t; rw [hf_eq, hAA]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m1 _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m2 _ => ?_)
    rw [norm_mul, hnormΛ, he_norm, mul_one]
  have hLip : ∀ s t, ‖f s - f t‖ ≤ 2 * Real.pi * H * (A I * A J) * |s - t| := by
    intro s t
    have key : ‖f s - f t‖ ≤ ∑ m1 ∈ I, ∑ m2 ∈ J, ArithmeticFunction.vonMangoldt m1
        * ArithmeticFunction.vonMangoldt m2 * (2 * Real.pi * H * |s - t|) := by
      rw [hf_eq, hf_eq, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m1 hm1 => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m2 hm2 => ?_)
      rw [← mul_sub, norm_mul, hnormΛ]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hΛ _) (hΛ _))
      refine (he_diff _ _).trans ?_
      rw [← mul_sub, abs_mul, mul_assoc (2 * Real.pi) (H:ℝ)]
      have hp : (0:ℝ) ≤ 2 * Real.pi := by positivity
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hfreq m1 hm1 m2 hm2) (abs_nonneg _)) hp
    refine key.trans (le_of_eq ?_)
    rw [hAA]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- bad cells
  let r : ℕ → ℝ := fun d => ((105:ℕ):ℝ) / ((d:ℝ) * (H:ℝ))
  let g : (ℕ × ℕ) × ℕ → ℕ := fun x => if x.2 = 0 then
      (⌈(M:ℝ) * ((x.1.2:ℝ) / (x.1.1:ℝ) - r x.1.1)⌉ - 1).toNat
    else (⌊(M:ℝ) * ((x.1.2:ℝ) / (x.1.1:ℝ) + r x.1.1)⌋).toNat
  obtain ⟨Bad, hBdef⟩ : ∃ B : Finset ℕ,
      B = ((Finset.Icc 1 105 ×ˢ Finset.Icc 0 105) ×ˢ Finset.range 2).image g := ⟨_, rfl⟩
  have hBad : Bad.card ≤ 22260 := by
    rw [hBdef]
    refine Finset.card_image_le.trans ?_
    simp
  have hUc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t ∈ U ↔ ∀ d a : ℕ, 1 ≤ d → d ≤ 105 → a ≤ d →
      a.Coprime d → r d < |t - a/d|) := by
    intro t h0 h1
    simp only [U, arcs, Set.mem_setOf_eq, Set.mem_Icc, Finset.mem_Icc, r]
    constructor
    · rintro ⟨_, hn⟩ d a hd1 hd2 had hcop
      by_contra hcon
      push_neg at hcon
      exact hn ⟨⟨h0, h1⟩, d, ⟨hd1, hd2⟩, a, ⟨Nat.zero_le _, had⟩, hcop, hcon⟩
    · intro hall
      refine ⟨⟨h0, h1⟩, ?_⟩
      rintro ⟨_, d, ⟨hd1, hd2⟩, a, ⟨_, had⟩, hcop, hle⟩
      exact absurd hle (not_le.2 (hall d a hd1 hd2 had hcop))
  have hkey : ∀ j : ℕ, j < M → j ∉ Bad → ∀ t : ℝ, (j:ℝ)/M < t → t ≤ ((j:ℝ)+1)/M →
      ((j:ℝ)/M ∈ U ↔ t ∈ U) := by
    intro j hj hjB t ht1 ht2
    have hs0 : (0:ℝ) ≤ (j:ℝ)/M := by positivity
    have hs1 : (j:ℝ)/M ≤ 1 := by
      rw [div_le_one hMpos]; exact_mod_cast hj.le
    have ht0 : 0 ≤ t := by linarith
    have ht1' : t ≤ 1 := by
      have : ((j:ℝ)+1)/M ≤ 1 := by
        rw [div_le_one hMpos]; exact_mod_cast hj
      linarith
    have hMt : (M:ℝ) * t ≤ j + 1 := by
      have := (le_div_iff₀ hMpos).1 ht2; linarith
    have hMs : (M:ℝ) * ((j:ℝ)/M) = j := mul_div_cancel₀ _ hMne
    rw [hUc _ hs0 hs1, hUc _ ht0 ht1']
    constructor
    · intro hs d a hd1 hd2 had hcop
      by_contra hcon
      push_neg at hcon
      have hsd := hs d a hd1 hd2 had hcop
      rw [abs_le] at hcon
      have hlt : (j:ℝ)/M < a/d - r d := by
        by_contra h
        push_neg at h
        have : |(j:ℝ)/M - a/d| ≤ r d := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      apply hjB
      rw [hBdef, Finset.mem_image]
      refine ⟨((d, a), 0), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]; omega
      · have hc : ⌈(M:ℝ) * ((a:ℝ)/(d:ℝ) - r d)⌉ = (j:ℤ) + 1 := by
          rw [Int.ceil_eq_iff]
          push_cast
          have h3 : (M:ℝ) * ((j:ℝ)/M) < M * ((a:ℝ)/d - r d) :=
            mul_lt_mul_of_pos_left hlt hMpos
          have h4 : (M:ℝ) * ((a:ℝ)/d - r d) ≤ M * t :=
            mul_le_mul_of_nonneg_left (by linarith [hcon.1]) hMpos.le
          constructor
          · linarith
          · linarith
        simp only [g]
        rw [hc]
        simp
    · intro ht d a hd1 hd2 had hcop
      by_contra hcon
      push_neg at hcon
      have htd := ht d a hd1 hd2 had hcop
      rw [abs_le] at hcon
      have hgt : (a:ℝ)/d + r d < t := by
        by_contra h
        push_neg at h
        have : |t - a/d| ≤ r d := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      apply hjB
      rw [hBdef, Finset.mem_image]
      refine ⟨((d, a), 1), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]; omega
      · have hc : ⌊(M:ℝ) * ((a:ℝ)/(d:ℝ) + r d)⌋ = (j:ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          have h3 : (M:ℝ) * ((j:ℝ)/M) ≤ M * ((a:ℝ)/d + r d) :=
            mul_le_mul_of_nonneg_left (by linarith [hcon.2]) hMpos.le
          have h4 : (M:ℝ) * ((a:ℝ)/d + r d) < M * t :=
            mul_lt_mul_of_pos_left hgt hMpos
          constructor
          · linarith
          · linarith
        simp only [g]
        rw [hc]
        simp
  have hpt : ∀ j : ℕ, j < M → ∀ t ∈ Set.uIoc ((j:ℝ)/M) (((j+1:ℕ):ℝ)/M),
      ‖(if (j:ℝ)/M ∈ U then f ((j:ℝ)/M) else 0) - U.indicator f t‖
        ≤ 2 * Real.pi * H * (A I * A J) / M + (if j ∈ Bad then A I * A J else 0) := by
    intro j hj t ht
    have hle : (j:ℝ)/M ≤ ((j+1:ℕ):ℝ)/M := by
      apply div_le_div_of_nonneg_right _ hMpos.le
      push_cast; linarith
    rw [Set.uIoc_of_le hle] at ht
    obtain ⟨ht1, ht2⟩ := ht
    push_cast at ht2
    have hst : |(j:ℝ)/M - t| ≤ 1/M := by
      rw [abs_le]
      have : ((j:ℝ)+1)/M = (j:ℝ)/M + 1/M := by ring
      constructor
      · linarith
      · have : (0:ℝ) ≤ 1/M := by positivity
        linarith
    have hLipT : 0 ≤ 2 * Real.pi * H * (A I * A J) := by positivity
    have hite : (0:ℝ) ≤ (if j ∈ Bad then A I * A J else 0) := by
      split_ifs
      · exact hAA0
      · exact le_refl _
    have hP : 0 ≤ 2 * Real.pi * H * (A I * A J) / M := by positivity
    rw [Set.indicator_apply]
    by_cases hs : (j:ℝ)/M ∈ U <;> by_cases htU : t ∈ U
    · rw [if_pos hs, if_pos htU]
      calc ‖f ((j:ℝ)/M) - f t‖ ≤ 2 * Real.pi * H * (A I * A J) * |(j:ℝ)/M - t| := hLip _ _
        _ ≤ 2 * Real.pi * H * (A I * A J) * (1/M) := mul_le_mul_of_nonneg_left hst hLipT
        _ = 2 * Real.pi * H * (A I * A J) / M := by ring
        _ ≤ _ := le_add_of_nonneg_right hite
    · have hjB : j ∈ Bad := by
        by_contra hjB
        exact htU ((hkey j hj hjB t ht1 ht2).1 hs)
      rw [if_pos hs, if_neg htU, if_pos hjB, sub_zero]
      have := hB ((j:ℝ)/M)
      linarith
    · have hjB : j ∈ Bad := by
        by_contra hjB
        exact hs ((hkey j hj hjB t ht1 ht2).2 htU)
      rw [if_neg hs, if_pos htU, if_pos hjB, zero_sub, norm_neg]
      have := hB t
      linarith
    · rw [if_neg hs, if_neg htU, sub_zero, norm_zero]
      linarith
  -- measurability and integrability
  have hmeasP : ∀ d a : ℕ, MeasurableSet {t : ℝ | a.Coprime d ∧
      |t - (a:ℝ)/(d:ℝ)| ≤ ((105:ℕ):ℝ)/((d:ℝ)*(H:ℝ))} := by
    intro d a
    have hsplit : {t : ℝ | a.Coprime d ∧ |t - (a:ℝ)/(d:ℝ)| ≤ ((105:ℕ):ℝ)/((d:ℝ)*(H:ℝ))}
        = {t : ℝ | a.Coprime d} ∩ {t : ℝ | |t - (a:ℝ)/(d:ℝ)| ≤ ((105:ℕ):ℝ)/((d:ℝ)*(H:ℝ))} := rfl
    rw [hsplit]
    exact (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) measurable_const)
  have hArc : MeasurableSet (arcs 105) := by
    have : arcs 105 = Set.Icc (0:ℝ) 1 ∩ ⋃ d ∈ Finset.Icc (1:ℕ) 105, ⋃ a ∈ Finset.Icc (0:ℕ) d,
        {t : ℝ | a.Coprime d ∧ |t - (a:ℝ)/(d:ℝ)| ≤ ((105:ℕ):ℝ)/((d:ℝ)*(H:ℝ))} := by
      ext t
      simp only [arcs, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    rw [this]
    exact measurableSet_Icc.inter (Finset.measurableSet_biUnion _ fun d _ =>
      Finset.measurableSet_biUnion _ fun a _ => hmeasP d a)
  have hUmeas : MeasurableSet U := measurableSet_Icc.inter hArc.compl
  have hUsub : ∀ t, t ∈ U → t ∈ Set.Icc (0:ℝ) 1 := by
    intro t ht
    simp only [U, Set.mem_setOf_eq] at ht
    exact ht.1
  have hfc : Continuous f := by
    simp only [f, V, e]
    fun_prop
  have hint : MeasureTheory.Integrable (U.indicator f) := by
    exact (MeasureTheory.integrable_indicator_iff hUmeas).2
      ((hfc.integrableOn_Icc (a := 0) (b := 1)).mono_set hUsub)
  have hInt : (∫ t in U, f t) = ∑ j ∈ Finset.range M,
      ∫ t in ((j:ℕ):ℝ)/M..((j+1:ℕ):ℝ)/M, U.indicator f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)/M)
      (fun k _ => hint.intervalIntegrable)]
    simp only [Nat.cast_zero, zero_div, div_self hMne]
    have h1 : ∫ t in Set.Icc (0:ℝ) 1, U.indicator f t = ∫ t, U.indicator f t :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht => Set.indicator_of_notMem (fun htU => ht (hUsub t htU)) _)
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      h1, MeasureTheory.integral_indicator hUmeas]
  have hSample : sample = ∑ j ∈ Finset.range M, ∫ t in ((j:ℕ):ℝ)/M..((j+1:ℕ):ℝ)/M,
      (if (j:ℝ)/M ∈ U then f ((j:ℝ)/M) else 0) := by
    simp only [sample, intervalIntegral.integral_const, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : (((j+1:ℕ):ℝ)/M - (j:ℝ)/M) = 1/M := by
      push_cast; field_simp; ring
    rw [hw, Complex.real_smul]
    push_cast
    ring
  have hdiff : sample - ∫ t in U, f t = ∑ j ∈ Finset.range M,
      ∫ t in ((j:ℕ):ℝ)/M..((j+1:ℕ):ℝ)/M,
        ((if (j:ℝ)/M ∈ U then f ((j:ℝ)/M) else 0) - U.indicator f t) := by
    rw [hSample, hInt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint.intervalIntegrable]
  have hmain : ‖sample - ∫ t in U, f t‖ ≤
      (2 * Real.pi * H * (A I * A J) + 22260 * (A I * A J)) / M := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range M, ‖∫ t in ((j:ℕ):ℝ)/M..((j+1:ℕ):ℝ)/M,
          ((if (j:ℝ)/M ∈ U then f ((j:ℝ)/M) else 0) - U.indicator f t)‖
        ≤ ∑ j ∈ Finset.range M, (2 * Real.pi * H * (A I * A J) / M
            + (if j ∈ Bad then A I * A J else 0)) * (1/M) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := intervalIntegral.norm_integral_le_of_norm_le_const
            (hpt j (Finset.mem_range.1 hj))
          have hw : |((j+1:ℕ):ℝ)/M - (j:ℝ)/M| = 1/M := by
            have : ((j+1:ℕ):ℝ)/M - (j:ℝ)/M = 1/M := by
              push_cast; field_simp; ring
            rw [this, abs_of_pos (by positivity)]
          rwa [hw] at this
      _ ≤ (2 * Real.pi * H * (A I * A J) + 22260 * (A I * A J)) / M := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul]
          have hc : (((Finset.range M).filter (fun j => j ∈ Bad)).card : ℝ) ≤ 22260 := by
            have : ((Finset.range M).filter (fun j => j ∈ Bad)).card ≤ 22260 :=
              (Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)).trans hBad
            exact_mod_cast this
          have hMM : (M:ℝ) * (2 * Real.pi * H * (A I * A J) / M) = 2 * Real.pi * H * (A I * A J) := by
            exact mul_div_cancel₀ _ hMne
          rw [hMM, ← div_eq_mul_one_div]
          exact (div_le_div_iff_of_pos_right hMpos).2 (by nlinarith)
  have hE : (2 * Real.pi * H * (A I * A J) + 22260 * (A I * A J)) / M ≤ E := by
    simp only [E]
    have := Real.pi_pos
    have h5 : 0 ≤ Real.pi * H * (A I * A J) := by positivity
    exact (div_le_div_iff_of_pos_right hMpos).2 (by nlinarith)
  have hfirst := hmain.trans hE
  refine ⟨hfirst, fun hlt => ?_⟩
  have h1 : |sample.re - (∫ t in U, f t).re| ≤ E := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hfirst
  rw [abs_le] at h1
  linarith [h1.2]
