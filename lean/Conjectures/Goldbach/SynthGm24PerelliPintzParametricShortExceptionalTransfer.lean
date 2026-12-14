import Mathlib

private lemma mem_classical_filter {α : Type*} {s : Finset α} {p : α → Prop}
    {d : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p d s a

private lemma continuous_sum_finset {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

private lemma prod_le_one_of_bounds {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_cons_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_cons_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_cons_of_mem hi))
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => hf0 i (Finset.mem_cons_of_mem hi))
         (fun i hi => hf1 i (Finset.mem_cons_of_mem hi))
    nlinarith

private lemma one_le_prod_of_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    nlinarith

private lemma prod_telescope (M : ℕ) (hM : 1 ≤ M) :
    ∏ m ∈ Finset.Icc 2 M, (1 - 1 / ((m : ℝ) ^ 2)) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hM with h1 | hk
    · have hk0 : k = 0 := by omega
      subst hk0
      norm_num
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert (by simp), ih hk1]
      have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hk1pos : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

private lemma sing_ge_one (X H k : ℕ) (hk : X < k) :
    let P : ℕ := max 3 (Nat.floor (Real.log ((X + H : ℕ) : ℝ)));
    let sing : ℕ → ℝ := fun k =>
      2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)));
    (X : ℝ) ≤ sing k * (k : ℝ) := by
  intro P sing
  have hP3 : 3 ≤ P := le_max_left 3 _
  have hP1 : 1 ≤ P := by omega
  let f : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) ^ 2)
  have hf_bounds : ∀ m ∈ Finset.Icc 2 P, 0 ≤ f m ∧ f m ≤ 1 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hinv0 : 0 ≤ 1 / ((m : ℝ) ^ 2) := by positivity
    have hinv1 : 1 / ((m : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ hm_sq (by positivity)
    dsimp [f]
    constructor <;> linarith
  let S : Finset ℕ := ((Finset.Icc 3 P).filter Nat.Prime).image (fun p => p - 1)
  have hS_sub : S ⊆ Finset.Icc 2 P := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    omega
  have hprod_eq :
      ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)) =
        ∏ m ∈ S, f m := by
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp1 : 1 ≤ p := by omega
      dsimp [f]
      rw [Nat.cast_sub hp1]
      simp
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp hq
      dsimp at hpq
      omega
  have hprod_le : ∏ m ∈ Finset.Icc 2 P, f m ≤ ∏ m ∈ S, f m := by
    have hsplit := Finset.prod_sdiff hS_sub (f := f)
    have hrem_le : ∏ m ∈ Finset.Icc 2 P \ S, f m ≤ 1 :=
      prod_le_one_of_bounds (Finset.Icc 2 P \ S) f
        (fun m hm => (hf_bounds m (Finset.sdiff_subset hm)).1)
        (fun m hm => (hf_bounds m (Finset.sdiff_subset hm)).2)
    have hS_nonneg : 0 ≤ ∏ m ∈ S, f m :=
      Finset.prod_nonneg (fun m hm => (hf_bounds m (hS_sub hm)).1)
    rw [← hsplit]
    exact mul_le_of_le_one_left hS_nonneg hrem_le
  have htelescope : ∏ m ∈ Finset.Icc 2 P, f m = ((P : ℝ) + 1) / (2 * (P : ℝ)) :=
    prod_telescope P hP1
  have hhalf : (1 / 2 : ℝ) ≤
      ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
    rw [hprod_eq]
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hP_half : (1 / 2 : ℝ) ≤ ((P : ℝ) + 1) / (2 * (P : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hsecond : (1 : ℝ) ≤
      ∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    apply one_le_prod_of_ge_one
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsing1 : (1 : ℝ) ≤ sing k := by
    dsimp [sing]
    have h1 : (1 : ℝ) ≤ 2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) := by
      linarith
    have h2 : 0 ≤ ∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by linarith
    nlinarith
  have hXk : (X : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_lt hk)
  have hkpos : (0 : ℝ) ≤ (k : ℝ) := by positivity
  nlinarith

private lemma integral_cexp_mul (c : ℂ) (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..1, Complex.exp (c * (x : ℂ)) = (Complex.exp c - 1) / c := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x :=
      (hasDerivAt_id x).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      simpa using h1.const_mul c
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (x : ℂ)) * c) x :=
      h2.cexp
    rw [← mul_div_cancel_right₀ (Complex.exp (c * (x : ℂ))) hc]
    exact h3.div_const c
  have hcont : Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp [sub_div]

private lemma cexp_int_ortho (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) =
      if m = 0 then (1 : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hc : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hm]
    have h_eq :
        (fun x : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))) =
          (fun x : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (x : ℂ))) :=
      rfl
    rw [h_eq, integral_cexp_mul _ hc]
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) = 1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I m
    simp [hexp]

private lemma ortho_int (X H k : ℕ) (hk_gt : X < k) (hk_le : k ≤ X + H) :
    let S : ℝ → ℂ := fun α =>
      ∑ n ∈ Finset.Icc 1 (X + H),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α : ℝ => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) =
      ((∑ n ∈ Finset.Icc 1 (k - 1),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) : ℝ) : ℂ) := by
  intro S
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hexpand : ∀ α : ℝ,
      ((S α) ^ 2) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) =
        ∑ n₁ ∈ Finset.Icc 1 (X + H), ∑ n₂ ∈ Finset.Icc 1 (X + H),
          (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ)) * (α : ℂ)) := by
    intro α
    dsimp [S]
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n₁ _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n₂ _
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
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · have hsum2 : ∀ n₁ ∈ Finset.Icc 1 (X + H),
        (∫ α in (0 : ℝ)..1, ∑ n₂ ∈ Finset.Icc 1 (X + H),
          (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ)) * (α : ℂ))) =
        ∑ n₂ ∈ Finset.Icc 1 (X + H),
          (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
            (if (n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) = 0 then (1 : ℂ) else 0) := by
      intro n₁ _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro n₂ _
        rw [intervalIntegral.integral_const_mul, cexp_int_ortho]
      · intro n₂ _
        have hc : Continuous (fun α : ℝ =>
            (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
              ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ)) * (α : ℂ))) :=
          continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        exact hc.intervalIntegrable 0 1
    rw [Finset.sum_congr rfl hsum2]
    have hinner : ∀ n₁ ∈ Finset.Icc 1 (X + H),
        (∑ n₂ ∈ Finset.Icc 1 (X + H),
          (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
            (if (n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) = 0 then (1 : ℂ) else 0)) =
        if n₁ < k then
          ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt (k - n₁) : ℝ) : ℂ)
        else 0 := by
      intro n₁ hn₁
      rw [Finset.mem_Icc] at hn₁
      split_ifs with hlt
      · have hk_sub_mem : k - n₁ ∈ Finset.Icc 1 (X + H) := by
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
    have hfilt : (Finset.Icc 1 (X + H)).filter (fun n₁ => n₁ < k) = Finset.Icc 1 (k - 1) := by
      ext n₁
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt]
    push_cast
    rfl
  · intro n₁ _
    have hc : Continuous (fun α : ℝ =>
        ∑ n₂ ∈ Finset.Icc 1 (X + H),
          (((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((((n₁ : ℤ) + (n₂ : ℤ) - (k : ℤ) : ℤ) : ℂ)) * (α : ℂ))) := by
      apply continuous_sum_finset
      intro n₂ _
      exact continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact hc.intervalIntegrable 0 1

private lemma prime_power_bound (X k : ℕ) (hX : 16 ≤ X) (hk_gt : X < k) (hk_le : k ≤ 2 * X)
    (hno : ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k) :
    ∑ n ∈ Finset.Icc 1 (k - 1),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) ≤
      2 * Real.sqrt (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ)) / Real.log 2) *
        (Real.log (2 * (X : ℝ))) ^ 2 := by
  let B : Finset ℕ := (Finset.Icc 1 k).filter (fun u => IsPrimePow u ∧ ¬ Nat.Prime u)
  let F₁ : Finset ℕ := (Finset.Icc 1 (k - 1)).filter (fun n => n ∈ B)
  let F₂ : Finset ℕ := (Finset.Icc 1 (k - 1)).filter (fun n => k - n ∈ B)
  have hsum_sub :
      ∑ n ∈ Finset.Icc 1 (k - 1),
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) =
        ∑ n ∈ F₁ ∪ F₂,
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) := by
    symm
    apply Finset.sum_subset
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · intro n hn hn_not
      by_contra hne
      have hne1 : ArithmeticFunction.vonMangoldt n ≠ 0 := left_ne_zero_of_mul hne
      have hne2 : ArithmeticFunction.vonMangoldt (k - n) ≠ 0 := right_ne_zero_of_mul hne
      have hpp1 : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne1
      have hpp2 : IsPrimePow (k - n) := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne2
      rw [Finset.mem_Icc] at hn
      have hnot_both : ¬ (Nat.Prime n ∧ Nat.Prime (k - n)) := by
        rintro ⟨hp1, hp2⟩
        exact hno ⟨n, k - n, hp1, hp2, by omega⟩
      apply hn_not
      rw [Finset.mem_union]
      by_cases hp1 : Nat.Prime n
      · right
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_Icc.mpr hn, ?_⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hpp2, fun hp2 => hnot_both ⟨hp1, hp2⟩⟩
      · left
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_Icc.mpr hn, ?_⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hpp1, hp1⟩
  have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by
    have : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hterm_le : ∀ n ∈ F₁ ∪ F₂,
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) ≤
        (Real.log (2 * (X : ℝ))) ^ 2 := by
    intro n hn
    have hn_icc : n ∈ Finset.Icc 1 (k - 1) :=
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hn
    rw [Finset.mem_Icc] at hn_icc
    have hn_le_2X : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * X)
    have hkn_le_2X : ((k - n : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
      exact_mod_cast (by omega : k - n ≤ 2 * X)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hkn_pos : (0 : ℝ) < ((k - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - n)
    have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (2 * (X : ℝ)) :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hn_pos hn_le_2X)
    have h2 : ArithmeticFunction.vonMangoldt (k - n) ≤ Real.log (2 * (X : ℝ)) :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hkn_pos hkn_le_2X)
    have h1_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h2_nn : 0 ≤ ArithmeticFunction.vonMangoldt (k - n) := ArithmeticFunction.vonMangoldt_nonneg
    rw [sq]
    exact mul_le_mul h1 h2 h2_nn (le_trans h1_nn h1)
  have hsum_le_card :
      ∑ n ∈ F₁ ∪ F₂,
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) ≤
        ((F₁ ∪ F₂).card : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    calc ∑ n ∈ F₁ ∪ F₂,
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n)
        ≤ ∑ _n ∈ F₁ ∪ F₂, (Real.log (2 * (X : ℝ))) ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = ((F₁ ∪ F₂).card : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hF1_le : F₁.card ≤ B.card :=
    Finset.card_le_card (fun _ hn => (Finset.mem_filter.mp hn).2)
  have hF2_le : F₂.card ≤ B.card := by
    have hinj : Set.InjOn (fun n => k - n) F₂ := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      dsimp at hab
      omega
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨n, hn, rfl⟩
    rw [Finset.mem_filter] at hn
    exact hn.2
  have hunion_le : (F₁ ∪ F₂).card ≤ 2 * B.card := by
    have h1 := Finset.card_union_le F₁ F₂
    omega
  have hB_sub : B ⊆
      (Finset.Icc 2 (Nat.sqrt k)).biUnion
        (fun p => (Finset.Icc 2 (Nat.log 2 k)).image (fun m => p ^ m)) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    rcases hu with ⟨⟨hu1, huk⟩, hpp, hnp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, m, hp, hm0, rfl⟩
    have hm2 : 2 ≤ m := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm0) with h1 | h1
      · exfalso
        apply hnp
        simpa [← h1] using hp
      · omega
    have hp_sqrt : p ≤ Nat.sqrt k := by
      rw [Nat.le_sqrt]
      have hpow2 : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm2
      nlinarith
    have hm_log : m ≤ Nat.log 2 k := by
      apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
      exact le_trans (Nat.pow_le_pow_left hp.two_le m) huk
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, hp_sqrt⟩, ?_⟩
    rw [Finset.mem_image]
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm2, hm_log⟩, rfl⟩
  have hB_card_nat : B.card ≤ Nat.sqrt k * Nat.log 2 k := by
    calc B.card
        ≤ ((Finset.Icc 2 (Nat.sqrt k)).biUnion
            (fun p => (Finset.Icc 2 (Nat.log 2 k)).image (fun m => p ^ m))).card :=
          Finset.card_le_card hB_sub
      _ ≤ ∑ p ∈ Finset.Icc 2 (Nat.sqrt k),
            ((Finset.Icc 2 (Nat.log 2 k)).image (fun m => p ^ m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Finset.Icc 2 (Nat.sqrt k), Nat.log 2 k := by
          apply Finset.sum_le_sum
          intro p _
          calc ((Finset.Icc 2 (Nat.log 2 k)).image (fun m => p ^ m)).card
              ≤ (Finset.Icc 2 (Nat.log 2 k)).card := Finset.card_image_le
            _ ≤ Nat.log 2 k := by
                rw [Nat.card_Icc]
                omega
      _ = (Finset.Icc 2 (Nat.sqrt k)).card * Nat.log 2 k := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Nat.sqrt k * Nat.log 2 k := by
          apply Nat.mul_le_mul_right
          rw [Nat.card_Icc]
          omega
  have hsqrt_le : (Nat.sqrt k : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
    have hk_le_r : (k : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hk_le
    have h1 : ((Nat.sqrt k : ℝ) ^ 2) ≤ (k : ℝ) := by
      exact_mod_cast Nat.sqrt_le' k
    exact le_trans (Real.le_sqrt_of_sq_le h1) (Real.sqrt_le_sqrt hk_le_r)
  have hlog2_pos : 0 < Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_le : (Nat.log 2 k : ℝ) ≤ Real.log (2 * (X : ℝ)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 k) := by positivity
    have hk_le_r : (k : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hk_le
    have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 k)) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log hpow_pos (le_trans hpow_le hk_le_r)
    simpa [Real.log_pow] using h1
  have hB_card_real :
      (B.card : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ)) / Real.log 2) := by
    have h1 : (B.card : ℝ) ≤ (Nat.sqrt k : ℝ) * (Nat.log 2 k : ℝ) := by
      exact_mod_cast hB_card_nat
    have h2 : (Nat.sqrt k : ℝ) * (Nat.log 2 k : ℝ) ≤
        Real.sqrt (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ)) / Real.log 2) :=
      mul_le_mul hsqrt_le hlog_le (by positivity) (Real.sqrt_nonneg _)
    exact le_trans h1 h2
  have hunion_real :
      ((F₁ ∪ F₂).card : ℝ) ≤
        2 * Real.sqrt (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ)) / Real.log 2) := by
    have h1 : ((F₁ ∪ F₂).card : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hunion_le
    linarith
  rw [hsum_sub]
  refine le_trans hsum_le_card ?_
  exact mul_le_mul_of_nonneg_right hunion_real (sq_nonneg _)

private lemma asymptotic_rpow_bound (X : ℕ) (hX : 16384 ^ 8 ≤ X) :
    2 * Real.sqrt (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ)) / Real.log 2) *
        (Real.log (2 * (X : ℝ))) ^ 2 ≤ (X : ℝ) / 4 := by
  have hX_big : (16384 : ℝ) ^ 8 ≤ (X : ℝ) := by exact_mod_cast hX
  let y : ℝ := 2 * (X : ℝ)
  have hy_pos : 0 < y := by
    dsimp [y]
    have : (1 : ℝ) ≤ (16384 : ℝ) ^ 8 := by norm_num
    linarith
  have hy_ge1 : 1 ≤ y := by
    dsimp [y]
    have : (1 : ℝ) ≤ (16384 : ℝ) ^ 8 := by norm_num
    linarith
  let u : ℝ := y ^ (1 / 8 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hy_pos _
  have hu8 : u ^ 8 = y := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hy_pos)]
    norm_num
  have hu4 : u ^ 4 = Real.sqrt y := by
    dsimp [u]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hy_pos)]
    norm_num
  have hlog_u : Real.log u ≤ u := by
    have h := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hlog_y_eq : Real.log y = 8 * Real.log u := by
    dsimp [u]
    rw [Real.log_rpow hy_pos]
    ring
  have hlog_y_nn : 0 ≤ Real.log y := Real.log_nonneg hy_ge1
  have hlog_y_le : Real.log y ≤ 8 * u := by
    rw [hlog_y_eq]
    linarith
  have hlog_y_cube : (Real.log y) ^ 3 ≤ 512 * u ^ 3 := by
    have hpow : (Real.log y) ^ 3 ≤ (8 * u) ^ 3 :=
      pow_le_pow_left₀ hlog_y_nn hlog_y_le 3
    linarith [show (8 * u) ^ 3 = 512 * u ^ 3 by ring]
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hdiv_log2 : 2 / Real.log 2 ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hu_ge : (16384 : ℝ) ≤ u := by
    have hpow8 : (16384 : ℝ) ^ 8 ≤ u ^ 8 := by
      rw [hu8]
      dsimp [y]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (le_of_lt hu_pos) hpow8
  have hmain1 :
      2 * Real.sqrt y * (Real.log y / Real.log 2) * (Real.log y) ^ 2 =
        (2 / Real.log 2) * (u ^ 4 * (Real.log y) ^ 3) := by
    rw [← hu4]
    ring
  have hmain2 :
      (2 / Real.log 2) * (u ^ 4 * (Real.log y) ^ 3) ≤ 4 * (u ^ 4 * (512 * u ^ 3)) := by
    have h_inner : u ^ 4 * (Real.log y) ^ 3 ≤ u ^ 4 * (512 * u ^ 3) :=
      mul_le_mul_of_nonneg_left hlog_y_cube (pow_nonneg (le_of_lt hu_pos) 4)
    have h_inner_nn : 0 ≤ u ^ 4 * (Real.log y) ^ 3 := by positivity
    exact mul_le_mul hdiv_log2 h_inner h_inner_nn (by norm_num)
  have hmain3 : 4 * (u ^ 4 * (512 * u ^ 3)) = 2048 * u ^ 7 := by ring
  have hmain4 : 2048 * u ^ 7 ≤ (u / 8) * u ^ 7 := by
    have h2048 : (2048 : ℝ) ≤ u / 8 := by linarith
    exact mul_le_mul_of_nonneg_right h2048 (pow_nonneg (le_of_lt hu_pos) 7)
  have hmain5 : (u / 8) * u ^ 7 = (X : ℝ) / 4 := by
    have h1 : (u / 8) * u ^ 7 = u ^ 8 / 8 := by ring
    rw [h1, hu8]
    dsimp [y]
    ring
  calc 2 * Real.sqrt (2 * (X : ℝ)) * (Real.log (2 * (X : ℝ)) / Real.log 2) *
          (Real.log (2 * (X : ℝ))) ^ 2
      = 2 * Real.sqrt y * (Real.log y / Real.log 2) * (Real.log y) ^ 2 := rfl
    _ = (2 / Real.log 2) * (u ^ 4 * (Real.log y) ^ 3) := hmain1
    _ ≤ 4 * (u ^ 4 * (512 * u ^ 3)) := hmain2
    _ = 2048 * u ^ 7 := hmain3
    _ ≤ (u / 8) * u ^ 7 := hmain4
    _ = (X : ℝ) / 4 := hmain5

theorem Conjectures.Goldbach.SynthGm24PerelliPintzParametricShortExceptionalTransfer : (letI := Classical.propDecidable;
∀ (θ₀ : ℝ), 0 < θ₀ → θ₀ < 1 →
  (∀ (A ε : ℝ), 0 < A → 0 < ε →
    ∃ (C_arc : ℝ), 0 < C_arc ∧
      ∀ (X H : ℕ), 16 ≤ X → ((X : ℝ) ^ (θ₀ + ε)) ≤ (H : ℝ) → H ≤ X →
        ∃ (minor_arcs : Set ℝ),
          MeasurableSet minor_arcs ∧ minor_arcs ⊆ Set.Icc (0 : ℝ) 1 ∧
          let major_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ minor_arcs;
          let S : ℝ → ℂ := fun α =>
            ∑ n ∈ Finset.Icc 1 (X + H),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
          let P : ℕ := max 3 (Nat.floor (Real.log ((X + H : ℕ) : ℝ)));
          let sing : ℕ → ℝ := fun k =>
            2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
                (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
                  (((p : ℝ) - 1) / ((p : ℝ) - 2)));
          let evens : Finset ℕ := (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k);
          (∑ k ∈ evens,
            ‖MeasureTheory.integral
              (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
              (fun α : ℝ => ((S α) ^ 2) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2) ≤
            C_arc * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) ∧
          (∑ k ∈ evens,
            ‖MeasureTheory.integral
              (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs)
              (fun α : ℝ => ((S α) ^ 2) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
              ((sing k * (k : ℝ) : ℝ) : ℂ)‖ ^ 2) ≤
            C_arc * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) →
  ∀ (A ε : ℝ), 0 < A → 0 < ε →
    ∃ (C : ℝ), 0 < C ∧
      ∀ (X H : ℕ), 16 ≤ X → ((X : ℝ) ^ (θ₀ + ε)) ≤ (H : ℝ) → H ≤ X →
        (((Finset.Ioc X (X + H)).filter (fun k : ℕ =>
            2 ∣ k ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)).card : ℝ) ≤
          C * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := by
  dsimp only
  intro θ₀ _ _ harc A ε hA hε
  rcases harc A ε hA hε with ⟨C_arc, hC_arc_pos, hC_arc⟩
  rcases (⟨16384 ^ 8, le_rfl⟩ : ∃ X₀ : ℕ, 16384 ^ 8 ≤ X₀) with ⟨X₀, hX0⟩
  let C : ℝ := max (8 * C_arc) ((Real.log (X₀ : ℝ)) ^ A)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro X H hX hH_lb hH_ub
  let bad_evens : Finset ℕ := @Finset.filter ℕ (fun k : ℕ =>
    2 ∣ k ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)
    (fun _ => Classical.propDecidable _) (Finset.Ioc X (X + H))
  change (bad_evens.card : ℝ) ≤ C * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A))
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  by_cases hX_large : X₀ ≤ X
  · rcases hC_arc X H hX hH_lb hH_ub with
      ⟨minor_arcs, hmin_meas, hmin_sub, hmin_bd, hmaj_bd⟩
    let major_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ minor_arcs
    let S : ℝ → ℂ := fun α =>
      ∑ n ∈ Finset.Icc 1 (X + H),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))
    let P : ℕ := max 3 (Nat.floor (Real.log ((X + H : ℕ) : ℝ)))
    let sing : ℕ → ℝ := fun k =>
      2 * (∏ p ∈ @Finset.filter ℕ Nat.Prime (fun _ => Classical.propDecidable _) (Finset.Icc 3 P),
            (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ p ∣ k)
              (fun _ => Classical.propDecidable _) (Finset.Icc 3 P),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)))
    let evens : Finset ℕ := @Finset.filter ℕ (fun k : ℕ => 2 ∣ k)
      (fun _ => Classical.propDecidable _) (Finset.Ioc X (X + H))
    have hmaj_meas : MeasurableSet major_arcs := measurableSet_Icc.diff hmin_meas
    have hdisj : Disjoint minor_arcs major_arcs := disjoint_sdiff_self_right
    have hunion : minor_arcs ∪ major_arcs = Set.Icc (0 : ℝ) 1 :=
      Set.union_sdiff_cancel hmin_sub
    have hbad_sub_evens : bad_evens ⊆ evens := by
      intro k hk
      rw [mem_classical_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    have hk_point : ∀ k ∈ bad_evens,
        (9 / 16 : ℝ) * ((X : ℝ) ^ 2) ≤
          2 * (‖MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs)
                (fun α : ℝ => ((S α) ^ 2) *
                  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
                ((sing k * (k : ℝ) : ℝ) : ℂ)‖ ^ 2 +
              ‖MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
                (fun α : ℝ => ((S α) ^ 2) *
                  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2) := by
      intro k hk
      rw [mem_classical_filter, Finset.mem_Ioc] at hk
      rcases hk with ⟨⟨hk_gt, hk_le⟩, _, hk_no⟩
      let integrand : ℝ → ℂ := fun α =>
        ((S α) ^ 2) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
      have hS_cont : Continuous S := by
        dsimp [S]
        apply continuous_sum_finset
        intro n _
        exact continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      have hint_cont : Continuous integrand :=
        (hS_cont.pow 2).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      have hint_Icc : MeasureTheory.IntegrableOn integrand (Set.Icc (0 : ℝ) 1) :=
        hint_cont.continuousOn.integrableOn_Icc
      have hint_min : MeasureTheory.IntegrableOn integrand minor_arcs :=
        hint_Icc.mono_set hmin_sub
      have hint_maj : MeasureTheory.IntegrableOn integrand major_arcs :=
        hint_Icc.mono_set Set.sdiff_subset
      have hsplit_int :
          MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs) integrand +
          MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs) integrand =
          MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)) integrand := by
        rw [← MeasureTheory.setIntegral_union hdisj hmaj_meas hint_min hint_maj, hunion]
      have hortho := ortho_int X H k hk_gt hk_le
      have hsum_int :
          (MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs) integrand +
          MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs) integrand).re =
          ∑ n ∈ Finset.Icc 1 (k - 1),
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n) := by
        rw [hsplit_int]
        change (MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
          (fun α : ℝ => ((S α) ^ 2) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))).re = _
        rw [hortho]
        simp
      have hRL_bd :
          (MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs) integrand +
          MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs) integrand).re ≤
          (X : ℝ) / 4 := by
        rw [hsum_int]
        exact le_trans (prime_power_bound X k hX hk_gt (by omega) hk_no)
          (asymptotic_rpow_bound X (le_trans hX0 hX_large))
      have hsing_bd : (X : ℝ) ≤ sing k * (k : ℝ) := by
        dsimp only [sing, P]
        convert sing_ge_one X H k hk_gt
      let Imin := MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs) integrand
      let Imaj := MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs) integrand
      let M : ℂ := ((sing k * (k : ℝ) : ℝ) : ℂ)
      have hM_re : M.re = sing k * (k : ℝ) := by simp [M]
      have hre1 : (M - Imaj).re ≤ ‖Imaj - M‖ := by
        simpa [norm_sub_rev] using Complex.re_le_norm (M - Imaj)
      have hre2 : (-Imin).re ≤ ‖Imin‖ := by
        simpa using Complex.re_le_norm (-Imin)
      have hre_id : M.re = (M - Imaj).re + (Imin + Imaj).re + (-Imin).re := by
        simp [Complex.sub_re, Complex.add_re, Complex.neg_re]
      have hlin : (3 / 4 : ℝ) * (X : ℝ) ≤ ‖Imaj - M‖ + ‖Imin‖ := by
        have hRL_bd' : (Imin + Imaj).re ≤ (X : ℝ) / 4 := hRL_bd
        linarith
      have hsq : ((3 / 4 : ℝ) * (X : ℝ)) ^ 2 ≤ (‖Imaj - M‖ + ‖Imin‖) ^ 2 := by
        have h34 : 0 ≤ (3 / 4 : ℝ) * (X : ℝ) := by positivity
        exact pow_le_pow_left₀ h34 hlin 2
      have h2ab : (‖Imaj - M‖ + ‖Imin‖) ^ 2 ≤ 2 * (‖Imaj - M‖ ^ 2 + ‖Imin‖ ^ 2) := by
        nlinarith [sq_nonneg (‖Imaj - M‖ - ‖Imin‖)]
      have h916 : ((3 / 4 : ℝ) * (X : ℝ)) ^ 2 = (9 / 16 : ℝ) * ((X : ℝ) ^ 2) := by ring
      linarith
    have hmaj_bd' :
        (∑ k ∈ evens,
          ‖MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs)
            (fun α : ℝ => ((S α) ^ 2) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
            ((sing k * (k : ℝ) : ℝ) : ℂ)‖ ^ 2) ≤
          C_arc * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := hmaj_bd
    have hmin_bd' :
        (∑ k ∈ evens,
          ‖MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
            (fun α : ℝ => ((S α) ^ 2) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2) ≤
          C_arc * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := hmin_bd
    have hsum_bd :
        (bad_evens.card : ℝ) * ((9 / 16 : ℝ) * ((X : ℝ) ^ 2)) ≤
          4 * C_arc * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := by
      calc (bad_evens.card : ℝ) * ((9 / 16 : ℝ) * ((X : ℝ) ^ 2))
          = ∑ _k ∈ bad_evens, (9 / 16 : ℝ) * ((X : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ bad_evens,
              2 * (‖MeasureTheory.integral
                    (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs)
                    (fun α : ℝ => ((S α) ^ 2) *
                      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
                    ((sing k * (k : ℝ) : ℝ) : ℂ)‖ ^ 2 +
                  ‖MeasureTheory.integral
                    (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
                    (fun α : ℝ => ((S α) ^ 2) *
                      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2) :=
              Finset.sum_le_sum hk_point
        _ = 2 * ((∑ k ∈ bad_evens,
                  ‖MeasureTheory.integral
                    (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs)
                    (fun α : ℝ => ((S α) ^ 2) *
                      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
                    ((sing k * (k : ℝ) : ℝ) : ℂ)‖ ^ 2) +
                (∑ k ∈ bad_evens,
                  ‖MeasureTheory.integral
                    (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
                    (fun α : ℝ => ((S α) ^ 2) *
                      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ 2 * ((∑ k ∈ evens,
                  ‖MeasureTheory.integral
                    (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs)
                    (fun α : ℝ => ((S α) ^ 2) *
                      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
                    ((sing k * (k : ℝ) : ℝ) : ℂ)‖ ^ 2) +
                (∑ k ∈ evens,
                  ‖MeasureTheory.integral
                    (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
                    (fun α : ℝ => ((S α) ^ 2) *
                      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply add_le_add
              · exact Finset.sum_le_sum_of_subset_of_nonneg hbad_sub_evens
                  (fun _ _ _ => sq_nonneg _)
              · exact Finset.sum_le_sum_of_subset_of_nonneg hbad_sub_evens
                  (fun _ _ _ => sq_nonneg _)
        _ ≤ 2 * (C_arc * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) +
                C_arc * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) := by
              exact mul_le_mul_of_nonneg_left (add_le_add hmaj_bd' hmin_bd') (by norm_num)
        _ = 4 * C_arc * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := by ring
    have hX2_pos : 0 < (9 / 16 : ℝ) * ((X : ℝ) ^ 2) := by positivity
    have hcard_bd : (bad_evens.card : ℝ) ≤
        (64 / 9 : ℝ) * C_arc * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := by
      rw [← le_div_iff₀ hX2_pos] at hsum_bd
      have hXne : (X : ℝ) ^ 2 ≠ 0 := by positivity
      have hrw : (4 * C_arc * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) /
            ((9 / 16 : ℝ) * ((X : ℝ) ^ 2)) =
          (64 / 9 : ℝ) * C_arc * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := by
        field_simp [hXne]
        ring
      exact hsum_bd.trans_eq hrw
    have hC_ge : (64 / 9 : ℝ) * C_arc ≤ C := by
      have h1 : (64 / 9 : ℝ) * C_arc ≤ 8 * C_arc := by linarith
      exact le_trans h1 (le_max_left _ _)
    have hcoeff_nn : 0 ≤ (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := by
      exact mul_nonneg (Nat.cast_nonneg H) (Real.rpow_nonneg (le_of_lt hlogX_pos) _)
    calc (bad_evens.card : ℝ)
        ≤ (64 / 9 : ℝ) * C_arc * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := hcard_bd
      _ = ((64 / 9 : ℝ) * C_arc) * ((H : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := by ring
      _ ≤ C * ((H : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := mul_le_mul_of_nonneg_right hC_ge hcoeff_nn
      _ = C * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := by ring
  · have hX_lt : X < X₀ := lt_of_not_ge hX_large
    have hcard_le_H : (bad_evens.card : ℝ) ≤ (H : ℝ) := by
      have hsub : bad_evens ⊆ Finset.Ioc X (X + H) :=
        @Finset.filter_subset _ _ (fun _ => Classical.propDecidable _) _
      have hc : bad_evens.card ≤ (Finset.Ioc X (X + H)).card := Finset.card_le_card hsub
      have hioc : (Finset.Ioc X (X + H)).card = H := by simp [Nat.card_Ioc]
      rw [hioc] at hc
      exact_mod_cast hc
    have hX_lt_X0 : (X : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast le_of_lt hX_lt
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) :=
      Real.log_le_log (by linarith) hX_lt_X0
    have hpow_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X₀ : ℝ)) ^ A :=
      Real.rpow_le_rpow (le_of_lt hlogX_pos) hlog_le (le_of_lt hA)
    have hinv_pos : 0 < (Real.log (X : ℝ)) ^ (-A) := Real.rpow_pos_of_pos hlogX_pos _
    have h1_eq : (1 : ℝ) = (Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ (-A) := by
      rw [← Real.rpow_add hlogX_pos]
      simp
    have h1_le : (1 : ℝ) ≤ (Real.log (X₀ : ℝ)) ^ A * (Real.log (X : ℝ)) ^ (-A) := by
      rw [h1_eq]
      exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt hinv_pos)
    have hC_ge : (Real.log (X₀ : ℝ)) ^ A ≤ C := le_max_right _ _
    have h1_le_C : (1 : ℝ) ≤ C * (Real.log (X : ℝ)) ^ (-A) :=
      le_trans h1_le (mul_le_mul_of_nonneg_right hC_ge (le_of_lt hinv_pos))
    calc (bad_evens.card : ℝ)
        ≤ (H : ℝ) * 1 := by linarith
      _ ≤ (H : ℝ) * (C * (Real.log (X : ℝ)) ^ (-A)) :=
          mul_le_mul_of_nonneg_left h1_le_C (Nat.cast_nonneg H)
      _ = C * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := by ring
