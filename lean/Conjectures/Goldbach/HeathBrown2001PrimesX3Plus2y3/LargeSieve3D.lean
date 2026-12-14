import Mathlib

/-!
# 1D and 3D Sobolev-Gallagher Large Sieve (Heath-Brown 2001, Section 13, Lemma 13.1)

This module proves from scratch in pure Mathlib:
1. **1D Sobolev-Gallagher Inequality (`sobolev_1d`)**:
   For any `C^1` function `f : R -> C`, `a : R`, and `delta > 0`,
   `||f a|| <= delta⁻¹ * ∫ u in (a - delta/2)..(a + delta/2), ||f u|| + ∫ u in (a - delta/2)..(a + delta/2), ||f' u||`.
2. **3D Parseval Identity (`parseval_3d`)** for finite trigonometric polynomials on `[0, 1]^3`.
3. **3D Periodic Disjoint-Box Integral Bound (`sum_box_integral_le_unit_3d`)**.
4. **3D Large Sieve Inequality (`large_sieve_3d`)**:
   For `delta_1, delta_2, delta_3 in (0, 1]` and `delta`-well-spaced points in `R^3 / Z^3`,
   `∑_{alpha in A} ||S(alpha)||^2 <= (delta_1⁻¹ + 4 * pi * N_1) * (delta_2⁻¹ + 4 * pi * N_2) * (delta_3⁻¹ + 4 * pi * N_3) * ∑ ||c_n||^2`.
5. **Heath-Brown (2001) Lemma 13.1 (`large_sieve_3d_rational`)**:
   Specializes `large_sieve_3d` to primitive rational triples `(a1/q, a2/q, a3/q)`
   with `1 <= q <= Q` and `gcd(a1, a2, a3, q) = 1`, giving `(Q^2 + 4 * pi * N)^3 * ∑ ||c_n||^2`.
-/

namespace HeathBrown2001

noncomputable section

/-- Additive character `e(x) = exp(2 * pi * I * x)`. -/
def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  push_cast
  rw [mul_add, Complex.exp_add]

lemma eChar_neg (x : ℝ) : eChar (-x) = starRingEnd ℂ (eChar x) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eChar_periodic (x : ℝ) (k : ℤ) : eChar (x + (k : ℝ)) = eChar x := by
  rw [eChar_add, eChar_int, mul_one]

lemma hasDerivAt_eChar_mul (n : ℤ) (x : ℝ) :
    HasDerivAt (fun u : ℝ => eChar (u * (n : ℝ)))
      ((2 * Real.pi * Complex.I * (n : ℂ)) * eChar (x * (n : ℝ))) x := by
  unfold eChar
  have h0 : HasDerivAt (fun u : ℝ => u * (n : ℝ)) (n : ℝ) x := by
    simpa only [one_mul] using (hasDerivAt_id' x).mul_const (n : ℝ)
  have h1 : HasDerivAt (fun u : ℝ => ((u * (n : ℝ) : ℝ) : ℂ)) ((n : ℝ) : ℂ) x :=
    h0.ofReal_comp
  have h2 : HasDerivAt (fun u : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((u * (n : ℝ) : ℝ) : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) x := by
    simpa only [Complex.ofReal_intCast] using h1.const_mul (2 * (Real.pi : ℂ) * Complex.I)
  have hexp := h2.cexp
  convert hexp using 1
  ring

lemma continuous_eChar_mul (n : ℤ) : Continuous (fun u : ℝ => eChar (u * (n : ℝ))) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_eChar_mul n x).continuousAt

/-- Orthogonality of `e(k * u)` on `[0, 1]`. -/
lemma integral_eChar_int (k : ℤ) :
    ∫ u in (0 : ℝ)..1, eChar (u * (k : ℝ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [eChar]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpiC) Complex.I_ne_zero) hkC
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => c⁻¹ * eChar (t * (k : ℝ))) (eChar (u * (k : ℝ))) u := by
      intro u _
      have h := (hasDerivAt_eChar_mul k u).const_mul c⁻¹
      have hsimp : c⁻¹ * (c * eChar (u * (k : ℝ))) = eChar (u * (k : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = c from rfl, hsimp] at h
      exact h
    have hint : IntervalIntegrable (fun u : ℝ => eChar (u * (k : ℝ))) MeasureTheory.volume 0 1 :=
      (continuous_eChar_mul k).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : eChar (1 * (k : ℝ)) = 1 := by rw [one_mul]; exact eChar_int k
    have h0 : eChar (0 * (k : ℝ)) = 1 := by simp [eChar]
    rw [h1, h0, sub_self]

/-! ### 1D Sobolev-Gallagher Inequality -/

/-- **1D Sobolev-Gallagher Inequality**:
    For any `C^1` function `f : R -> C`, `a : R`, and `delta > 0`,
    `||f a|| <= delta⁻¹ * ∫ u in (a - delta/2)..(a + delta/2), ||f u||
                + ∫ u in (a - delta/2)..(a + delta/2), ||f' u||`. -/
theorem sobolev_1d {f f' : ℝ → ℂ} {a δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ u ∈ Set.Icc (a - δ / 2) (a + δ / 2), HasDerivAt f (f' u) u)
    (hcont : ContinuousOn f' (Set.Icc (a - δ / 2) (a + δ / 2))) :
    ‖f a‖ ≤ δ⁻¹ * (∫ u in (a - δ / 2)..(a + δ / 2), ‖f u‖) +
      (∫ u in (a - δ / 2)..(a + δ / 2), ‖f' u‖) := by
  have hab : a - δ / 2 ≤ a + δ / 2 := by linarith
  have hcont_f : ContinuousOn f (Set.Icc (a - δ / 2) (a + δ / 2)) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hint_f : IntervalIntegrable (fun u => ‖f u‖) MeasureTheory.volume (a - δ / 2) (a + δ / 2) :=
    (continuous_norm.comp_continuousOn hcont_f).intervalIntegrable_of_Icc hab
  have hint_f' : IntervalIntegrable (fun u => ‖f' u‖) MeasureTheory.volume (a - δ / 2) (a + δ / 2) :=
    (continuous_norm.comp_continuousOn hcont).intervalIntegrable_of_Icc hab
  have hpt : ∀ u ∈ Set.Icc (a - δ / 2) (a + δ / 2),
      ‖f a‖ ≤ ‖f u‖ + ∫ t in (a - δ / 2)..(a + δ / 2), ‖f' t‖ := by
    intro u hu
    have hsub : Set.uIcc u a ⊆ Set.Icc (a - δ / 2) (a + δ / 2) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hu.1, hu.2]
    have hftc : ∫ t in u..a, f' t = f a - f u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv t (hsub ht))
        ((hcont.mono hsub).intervalIntegrable)
    have hnorm_sub : ‖f a - f u‖ ≤ ∫ t in (a - δ / 2)..(a + δ / 2), ‖f' t‖ := by
      rw [← hftc]
      by_cases hua : u ≤ a
      · have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) hua (f := f')
        have h2 : ∫ t in u..a, ‖f' t‖ ≤ ∫ t in (a - δ / 2)..(a + δ / 2), ‖f' t‖ := by
          have ha1 : a - δ / 2 ≤ u := hu.1
          have ha2 : a ≤ a + δ / 2 := by linarith
          have hI1 : IntervalIntegrable (fun t => ‖f' t‖) MeasureTheory.volume (a - δ / 2) u :=
            (continuous_norm.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc le_rfl hu.2))).intervalIntegrable_of_Icc ha1
          have hI2 : IntervalIntegrable (fun t => ‖f' t‖) MeasureTheory.volume u a :=
            (continuous_norm.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc hu.1 ha2))).intervalIntegrable_of_Icc hua
          have hI3 : IntervalIntegrable (fun t => ‖f' t‖) MeasureTheory.volume a (a + δ / 2) :=
            (continuous_norm.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))).intervalIntegrable_of_Icc ha2
          have hnn1 : 0 ≤ ∫ t in (a - δ / 2)..u, ‖f' t‖ :=
            intervalIntegral.integral_nonneg ha1 (fun _ _ => norm_nonneg _)
          have hnn3 : 0 ≤ ∫ t in a..(a + δ / 2), ‖f' t‖ :=
            intervalIntegral.integral_nonneg ha2 (fun _ _ => norm_nonneg _)
          have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
          have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3
          linarith
        exact h1.trans h2
      · push Not at hua
        rw [intervalIntegral.integral_symm, norm_neg]
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) hua.le (f := f')
        have h2 : ∫ t in a..u, ‖f' t‖ ≤ ∫ t in (a - δ / 2)..(a + δ / 2), ‖f' t‖ := by
          have ha1 : a - δ / 2 ≤ a := by linarith
          have ha2 : u ≤ a + δ / 2 := hu.2
          have hI1 : IntervalIntegrable (fun t => ‖f' t‖) MeasureTheory.volume (a - δ / 2) a :=
            (continuous_norm.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))).intervalIntegrable_of_Icc ha1
          have hI2 : IntervalIntegrable (fun t => ‖f' t‖) MeasureTheory.volume a u :=
            (continuous_norm.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc ha1 ha2))).intervalIntegrable_of_Icc hua.le
          have hI3 : IntervalIntegrable (fun t => ‖f' t‖) MeasureTheory.volume u (a + δ / 2) :=
            (continuous_norm.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc hu.1 le_rfl))).intervalIntegrable_of_Icc ha2
          have hnn1 : 0 ≤ ∫ t in (a - δ / 2)..a, ‖f' t‖ :=
            intervalIntegral.integral_nonneg ha1 (fun _ _ => norm_nonneg _)
          have hnn3 : 0 ≤ ∫ t in u..(a + δ / 2), ‖f' t‖ :=
            intervalIntegral.integral_nonneg ha2 (fun _ _ => norm_nonneg _)
          have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
          have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3
          linarith
        exact h1.trans h2
    calc ‖f a‖ = ‖(f a - f u) + f u‖ := by ring_nf
      _ ≤ ‖f a - f u‖ + ‖f u‖ := norm_add_le _ _
      _ ≤ ‖f u‖ + ∫ t in (a - δ / 2)..(a + δ / 2), ‖f' t‖ := by linarith
  have hint_lhs : IntervalIntegrable (fun _ : ℝ => ‖f a‖) MeasureTheory.volume (a - δ / 2) (a + δ / 2) :=
    intervalIntegrable_const
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ => ‖f u‖ + ∫ t in (a - δ / 2)..(a + δ / 2), ‖f' t‖)
      MeasureTheory.volume (a - δ / 2) (a + δ / 2) :=
    hint_f.add intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hab hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hint_f intervalIntegrable_const,
    intervalIntegral.integral_const] at hmono
  simp only [smul_eq_mul] at hmono
  have hlen : (a + δ / 2) - (a - δ / 2) = δ := by ring
  rw [hlen] at hmono
  have hmul : δ * ‖f a‖ ≤ (∫ u in (a - δ / 2)..(a + δ / 2), ‖f u‖) +
      δ * (∫ t in (a - δ / 2)..(a + δ / 2), ‖f' t‖) := hmono
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hδ).le
  rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hδ.ne', one_mul] at hdiv
  exact hdiv

/-! ### 3D Trigonometric Polynomials and Parseval Identity -/

/-- A 3D trigonometric polynomial `S(u1, u2, u3) = sum_{n in I} c n * e(u1 n1 + u2 n2 + u3 n3)`. -/
def trigPoly3 (I : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℂ) (u : ℝ × ℝ × ℝ) : ℂ :=
  ∑ n ∈ I, c n * eChar (u.1 * (n.1 : ℝ) + u.2.1 * (n.2.1 : ℝ) + u.2.2 * (n.2.2 : ℝ))

/-- Coefficient multiplier for coordinate derivative `d_1^{b1} d_2^{b2} d_3^{b3}` of `trigPoly3`. -/
def derivCoeff3 (b1 b2 b3 : Bool) (c : ℤ × ℤ × ℤ → ℂ) (n : ℤ × ℤ × ℤ) : ℂ :=
  (if b1 then 2 * Real.pi * Complex.I * (n.1 : ℂ) else 1) *
  (if b2 then 2 * Real.pi * Complex.I * (n.2.1 : ℂ) else 1) *
  (if b3 then 2 * Real.pi * Complex.I * (n.2.2 : ℂ) else 1) * c n

private lemma continuous_finset_sum_aux {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    have hs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      have h := IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      convert h using 1
      ext x
      exact (Finset.sum_apply x s f).symm
    rw [h1, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs,
      Finset.sum_insert hi, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma cont_param_int {α : Type*} [TopologicalSpace α] {F : α → ℝ → ℝ}
    (hF : Continuous (fun p : α × ℝ => F p.1 p.2)) (a b : ℝ) :
    Continuous (fun x => ∫ t in a..b, F x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) (f := F) hF a b

lemma continuous_trigPoly3 (I : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℂ) :
    Continuous (trigPoly3 I c) := by
  unfold trigPoly3
  apply continuous_finset_sum_aux
  intro n _
  apply continuous_const.mul
  have h : (fun u : ℝ × ℝ × ℝ => eChar (u.1 * (n.1 : ℝ) + u.2.1 * (n.2.1 : ℝ) + u.2.2 * (n.2.2 : ℝ))) =
      fun u => eChar (u.1 * (n.1 : ℝ)) * eChar (u.2.1 * (n.2.1 : ℝ)) * eChar (u.2.2 * (n.2.2 : ℝ)) := by
    ext u; rw [eChar_add, eChar_add]
  rw [h]
  exact (((continuous_eChar_mul n.1).comp continuous_fst).mul
    ((continuous_eChar_mul n.2.1).comp (continuous_fst.comp continuous_snd))).mul
    ((continuous_eChar_mul n.2.2).comp (continuous_snd.comp continuous_snd))

lemma hasDerivAt_trigPoly3_1 (I : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℂ) (u1 u2 u3 : ℝ) :
    HasDerivAt (fun t => trigPoly3 I c (t, u2, u3))
      (trigPoly3 I (derivCoeff3 true false false c) (u1, u2, u3)) u1 := by
  unfold trigPoly3 derivCoeff3
  have h := HasDerivAt.fun_sum (u := I)
    (A := fun n t => c n * eChar (t * (n.1 : ℝ) + u2 * (n.2.1 : ℝ) + u3 * (n.2.2 : ℝ)))
    (fun n _ => by
      have h1 := (hasDerivAt_eChar_mul n.1 u1).mul_const (eChar (u2 * (n.2.1 : ℝ) + u3 * (n.2.2 : ℝ)))
      have h2 := h1.const_mul (c n)
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [← eChar_add]; congr 2; ring)
  convert h using 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [↓reduceIte, Bool.false_eq_true, mul_one]
  rw [show u1 * (n.1 : ℝ) + u2 * (n.2.1 : ℝ) + u3 * (n.2.2 : ℝ) =
      u1 * (n.1 : ℝ) + (u2 * (n.2.1 : ℝ) + u3 * (n.2.2 : ℝ)) by ring, eChar_add]
  ring

lemma hasDerivAt_trigPoly3_2 (I : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℂ) (u1 u2 u3 : ℝ) :
    HasDerivAt (fun t => trigPoly3 I c (u1, t, u3))
      (trigPoly3 I (derivCoeff3 false true false c) (u1, u2, u3)) u2 := by
  unfold trigPoly3 derivCoeff3
  have h := HasDerivAt.fun_sum (u := I)
    (A := fun n t => c n * eChar (u1 * (n.1 : ℝ) + t * (n.2.1 : ℝ) + u3 * (n.2.2 : ℝ)))
    (fun n _ => by
      have h1 := (hasDerivAt_eChar_mul n.2.1 u2).mul_const (eChar (u1 * (n.1 : ℝ) + u3 * (n.2.2 : ℝ)))
      have h2 := h1.const_mul (c n)
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [← eChar_add]; congr 2; ring)
  convert h using 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
  rw [show u1 * (n.1 : ℝ) + u2 * (n.2.1 : ℝ) + u3 * (n.2.2 : ℝ) =
      u2 * (n.2.1 : ℝ) + (u1 * (n.1 : ℝ) + u3 * (n.2.2 : ℝ)) by ring, eChar_add]
  ring

lemma hasDerivAt_trigPoly3_3 (I : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℂ) (u1 u2 u3 : ℝ) :
    HasDerivAt (fun t => trigPoly3 I c (u1, u2, t))
      (trigPoly3 I (derivCoeff3 false false true c) (u1, u2, u3)) u3 := by
  unfold trigPoly3 derivCoeff3
  have h := HasDerivAt.fun_sum (u := I)
    (A := fun n t => c n * eChar (u1 * (n.1 : ℝ) + u2 * (n.2.1 : ℝ) + t * (n.2.2 : ℝ)))
    (fun n _ => by
      have h1 := (hasDerivAt_eChar_mul n.2.2 u3).mul_const (eChar (u1 * (n.1 : ℝ) + u2 * (n.2.1 : ℝ)))
      have h2 := h1.const_mul (c n)
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [← eChar_add]; congr 2; ring)
  convert h using 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [↓reduceIte, Bool.false_eq_true, one_mul]
  rw [show u1 * (n.1 : ℝ) + u2 * (n.2.1 : ℝ) + u3 * (n.2.2 : ℝ) =
      u3 * (n.2.2 : ℝ) + (u1 * (n.1 : ℝ) + u2 * (n.2.1 : ℝ)) by ring, eChar_add]
  ring

lemma trigPoly3_periodic (I : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℂ)
    (u : ℝ × ℝ × ℝ) (k : ℤ × ℤ × ℤ) :
    trigPoly3 I c (u.1 + (k.1 : ℝ), u.2.1 + (k.2.1 : ℝ), u.2.2 + (k.2.2 : ℝ)) =
      trigPoly3 I c u := by
  unfold trigPoly3
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  have harg : (u.1 + (k.1 : ℝ)) * (n.1 : ℝ) + (u.2.1 + (k.2.1 : ℝ)) * (n.2.1 : ℝ) +
      (u.2.2 + (k.2.2 : ℝ)) * (n.2.2 : ℝ) =
      (u.1 * (n.1 : ℝ) + u.2.1 * (n.2.1 : ℝ) + u.2.2 * (n.2.2 : ℝ)) +
      (((k.1 * n.1 + k.2.1 * n.2.1 + k.2.2 * n.2.2 : ℤ) : ℝ)) := by
    push_cast; ring
  rw [harg, eChar_periodic]

/-- **3D Parseval Identity** on `[0, 1]^3` for `trigPoly3 I c`. -/
theorem parseval_3d (I : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℂ) :
    ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
      ‖trigPoly3 I c (u1, u2, u3)‖ ^ 2 =
      ∑ n ∈ I, ‖c n‖ ^ 2 := by
  have hexpand : ∀ u : ℝ × ℝ × ℝ,
      (‖trigPoly3 I c u‖ ^ 2 : ℂ) =
        ∑ n ∈ I, ∑ m ∈ I,
          c n * starRingEnd ℂ (c m) *
            (eChar (u.1 * ((n.1 - m.1 : ℤ) : ℝ)) *
             eChar (u.2.1 * ((n.2.1 - m.2.1 : ℤ) : ℝ)) *
             eChar (u.2.2 * ((n.2.2 - m.2.2 : ℤ) : ℝ))) := by
    intro u
    rw [← Complex.mul_conj', trigPoly3, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul, ← eChar_neg]
    have hmul : eChar (u.1 * (n.1 : ℝ) + u.2.1 * (n.2.1 : ℝ) + u.2.2 * (n.2.2 : ℝ)) *
        eChar (-(u.1 * (m.1 : ℝ) + u.2.1 * (m.2.1 : ℝ) + u.2.2 * (m.2.2 : ℝ))) =
        eChar (u.1 * ((n.1 - m.1 : ℤ) : ℝ)) *
        eChar (u.2.1 * ((n.2.1 - m.2.1 : ℤ) : ℝ)) *
        eChar (u.2.2 * ((n.2.2 - m.2.2 : ℤ) : ℝ)) := by
      rw [← eChar_add, ← eChar_add, ← eChar_add]
      congr 1; push_cast; ring
    linear_combination (c n * starRingEnd ℂ (c m)) * hmul
  have hC : ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
      (‖trigPoly3 I c (u1, u2, u3)‖ ^ 2 : ℂ) =
      ∑ n ∈ I, (‖c n‖ ^ 2 : ℂ) := by
    have h3 : ∀ u1 u2 : ℝ,
        ∫ u3 in (0 : ℝ)..1, (‖trigPoly3 I c (u1, u2, u3)‖ ^ 2 : ℂ) =
          ∑ n ∈ I, ∑ m ∈ I,
            c n * starRingEnd ℂ (c m) *
              eChar (u1 * ((n.1 - m.1 : ℤ) : ℝ)) *
              eChar (u2 * ((n.2.1 - m.2.1 : ℤ) : ℝ)) *
              (if n.2.2 - m.2.2 = 0 then (1 : ℂ) else 0) := by
      intro u1 u2
      simp_rw [hexpand]
      rw [integral_finset_sum_aux]
      · apply Finset.sum_congr rfl
        intro n _
        rw [integral_finset_sum_aux]
        · apply Finset.sum_congr rfl
          intro m _
          have hpull : (fun u3 : ℝ => c n * starRingEnd ℂ (c m) *
              (eChar (u1 * ((n.1 - m.1 : ℤ) : ℝ)) *
               eChar (u2 * ((n.2.1 - m.2.1 : ℤ) : ℝ)) *
               eChar (u3 * ((n.2.2 - m.2.2 : ℤ) : ℝ)))) =
              fun u3 : ℝ => (c n * starRingEnd ℂ (c m) *
                eChar (u1 * ((n.1 - m.1 : ℤ) : ℝ)) *
                eChar (u2 * ((n.2.1 - m.2.1 : ℤ) : ℝ))) *
                eChar (u3 * ((n.2.2 - m.2.2 : ℤ) : ℝ)) := by ext u3; ring
          rw [hpull, intervalIntegral.integral_const_mul, integral_eChar_int]
        · intro m _
          exact (continuous_const.mul (continuous_const.mul (continuous_eChar_mul _))).intervalIntegrable 0 1
      · intro n _
        apply Continuous.intervalIntegrable
        apply continuous_finset_sum_aux
        intro m _
        exact continuous_const.mul (continuous_const.mul (continuous_eChar_mul _))
    simp_rw [h3]
    have h2 : ∀ u1 : ℝ,
        ∫ u2 in (0 : ℝ)..1,
          (∑ n ∈ I, ∑ m ∈ I,
            c n * starRingEnd ℂ (c m) *
              eChar (u1 * ((n.1 - m.1 : ℤ) : ℝ)) *
              eChar (u2 * ((n.2.1 - m.2.1 : ℤ) : ℝ)) *
              (if n.2.2 - m.2.2 = 0 then (1 : ℂ) else 0)) =
          ∑ n ∈ I, ∑ m ∈ I,
            c n * starRingEnd ℂ (c m) *
              eChar (u1 * ((n.1 - m.1 : ℤ) : ℝ)) *
              (if n.2.1 - m.2.1 = 0 then (1 : ℂ) else 0) *
              (if n.2.2 - m.2.2 = 0 then (1 : ℂ) else 0) := by
      intro u1
      rw [integral_finset_sum_aux]
      · apply Finset.sum_congr rfl
        intro n _
        rw [integral_finset_sum_aux]
        · apply Finset.sum_congr rfl
          intro m _
          have hpull : (fun u2 : ℝ => c n * starRingEnd ℂ (c m) *
              eChar (u1 * ((n.1 - m.1 : ℤ) : ℝ)) *
              eChar (u2 * ((n.2.1 - m.2.1 : ℤ) : ℝ)) *
              (if n.2.2 - m.2.2 = 0 then (1 : ℂ) else 0)) =
              fun u2 : ℝ => (c n * starRingEnd ℂ (c m) *
                eChar (u1 * ((n.1 - m.1 : ℤ) : ℝ)) *
                (if n.2.2 - m.2.2 = 0 then (1 : ℂ) else 0)) *
                eChar (u2 * ((n.2.1 - m.2.1 : ℤ) : ℝ)) := by ext u2; ring
          rw [hpull, intervalIntegral.integral_const_mul, integral_eChar_int]
          ring
        · intro m _
          exact ((continuous_const.mul (continuous_eChar_mul _)).mul continuous_const).intervalIntegrable 0 1
      · intro n _
        apply Continuous.intervalIntegrable
        apply continuous_finset_sum_aux
        intro m _
        exact (continuous_const.mul (continuous_eChar_mul _)).mul continuous_const
    simp_rw [h2]
    rw [integral_finset_sum_aux]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [integral_finset_sum_aux]
      · have hinner : ∀ m ∈ I,
            ∫ u1 in (0 : ℝ)..1,
              (c n * starRingEnd ℂ (c m) *
                eChar (u1 * ((n.1 - m.1 : ℤ) : ℝ)) *
                (if n.2.1 - m.2.1 = 0 then (1 : ℂ) else 0) *
                (if n.2.2 - m.2.2 = 0 then (1 : ℂ) else 0)) =
              if m = n then (‖c n‖ ^ 2 : ℂ) else 0 := by
          intro m _
          have hpull : (fun u1 : ℝ => c n * starRingEnd ℂ (c m) *
              eChar (u1 * ((n.1 - m.1 : ℤ) : ℝ)) *
              (if n.2.1 - m.2.1 = 0 then (1 : ℂ) else 0) *
              (if n.2.2 - m.2.2 = 0 then (1 : ℂ) else 0)) =
              fun u1 : ℝ => (c n * starRingEnd ℂ (c m) *
                (if n.2.1 - m.2.1 = 0 then (1 : ℂ) else 0) *
                (if n.2.2 - m.2.2 = 0 then (1 : ℂ) else 0)) *
                eChar (u1 * ((n.1 - m.1 : ℤ) : ℝ)) := by ext u1; ring
          rw [hpull, intervalIntegral.integral_const_mul, integral_eChar_int]
          by_cases hmn : m = n
          · subst hmn
            simp only [sub_self, ↓reduceIte, mul_one, Complex.mul_conj']
          · simp only [hmn, ↓reduceIte]
            by_cases h1 : n.1 - m.1 = 0
            · by_cases h2 : n.2.1 - m.2.1 = 0
              · by_cases h3 : n.2.2 - m.2.2 = 0
                · exfalso; apply hmn
                  rcases n with ⟨n1, n2, n3⟩; rcases m with ⟨m1, m2, m3⟩
                  simp only at h1 h2 h3
                  have : m1 = n1 := by omega
                  have : m2 = n2 := by omega
                  have : m3 = n3 := by omega
                  subst_vars; rfl
                · simp [h3]
              · simp [h2]
            · simp [h1]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' I n]
        simp only [hn, ↓reduceIte]
      · intro m _
        exact (((continuous_const.mul (continuous_eChar_mul _)).mul continuous_const).mul continuous_const).intervalIntegrable 0 1
    · intro n _
      apply Continuous.intervalIntegrable
      apply continuous_finset_sum_aux
      intro m _
      exact ((continuous_const.mul (continuous_eChar_mul _)).mul continuous_const).mul continuous_const
  have hreal : (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
      ((‖trigPoly3 I c (u1, u2, u3)‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
        ‖trigPoly3 I c (u1, u2, u3)‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [intervalIntegral.integral_ofReal]
  have hC' : (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
      ((‖trigPoly3 I c (u1, u2, u3)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ I, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using hC
  rw [hreal] at hC'
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hC')

/-! ### 3D Periodic Disjoint-Box Integral Bound -/

/-- A finite set `A` of points in `R^3` is `(delta1, delta2, delta3)`-well-spaced mod `Z^3`
    if for all distinct `a, b in A` and all `k : Z^3`, at least one coordinate satisfies
    `|a_j - b_j - k_j| >= delta_j`. -/
def wellSpaced3 (δ1 δ2 δ3 : ℝ) (A : Finset (ℝ × ℝ × ℝ)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    ∀ k : ℤ × ℤ × ℤ,
      δ1 ≤ |a.1 - b.1 - (k.1 : ℝ)| ∨
      δ2 ≤ |a.2.1 - b.2.1 - (k.2.1 : ℝ)| ∨
      δ3 ≤ |a.2.2 - b.2.2 - (k.2.2 : ℝ)|

/-- For a nonnegative continuous `Z^3`-periodic function `g : R^3 -> R` and a
    `(delta1, delta2, delta3)`-well-spaced set `A` with `0 < delta_j <= 1`,
    the sum of integrals of `g` over the boxes `B(a) = prod_j [a_j - delta_j/2, a_j + delta_j/2]`
    is at most `∫_{[0,1]^3} g`. -/
theorem sum_box_integral_le_unit_3d {g : ℝ × ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ u, 0 ≤ g u)
    (hg_per : ∀ u : ℝ × ℝ × ℝ, ∀ k : ℤ × ℤ × ℤ,
      g (u.1 + (k.1 : ℝ), u.2.1 + (k.2.1 : ℝ), u.2.2 + (k.2.2 : ℝ)) = g u)
    {δ1 δ2 δ3 : ℝ} (hδ1 : 0 < δ1) (hδ2 : 0 < δ2) (hδ3 : 0 < δ3)
    (hδ1_le : δ1 ≤ 1) (hδ2_le : δ2 ≤ 1) (hδ3_le : δ3 ≤ 1)
    {A : Finset (ℝ × ℝ × ℝ)} (hws : wellSpaced3 δ1 δ2 δ3 A) :
    ∑ a ∈ A,
      (∫ u1 in (a.1 - δ1 / 2)..(a.1 + δ1 / 2),
        ∫ u2 in (a.2.1 - δ2 / 2)..(a.2.1 + δ2 / 2),
          ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) ≤
      ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, g (u1, u2, u3) := by
  classical
  let chi1 : ℝ → ℝ → ℝ → ℝ := fun c δ u =>
    if ∃ k : ℤ, c - δ / 2 < u + (k : ℝ) ∧ u + (k : ℝ) < c + δ / 2 then 1 else 0
  have h1d_int : ∀ (h : ℝ → ℝ), Continuous h → (∀ x, h (x + 1) = h x) →
      ∀ (c δ : ℝ), 0 < δ → δ ≤ 1 →
        ∫ u in (0 : ℝ)..1, h u * chi1 c δ u = ∫ u in (c - δ / 2)..(c + δ / 2), h u := by
    intro h hh hper c δ hδ hδ1
    have hchi_per : ∀ x, chi1 c δ (x + 1) = chi1 c δ x := by
      intro x
      dsimp only [chi1]
      have hiff : (∃ k : ℤ, c - δ / 2 < x + 1 + (k : ℝ) ∧ x + 1 + (k : ℝ) < c + δ / 2) ↔
          (∃ k : ℤ, c - δ / 2 < x + (k : ℝ) ∧ x + (k : ℝ) < c + δ / 2) := by
        constructor
        · rintro ⟨k, hk1, hk2⟩
          exact ⟨k + 1, by push_cast; linarith, by push_cast; linarith⟩
        · rintro ⟨k, hk1, hk2⟩
          exact ⟨k - 1, by push_cast; linarith, by push_cast; linarith⟩
      by_cases hex : ∃ k : ℤ, c - δ / 2 < x + (k : ℝ) ∧ x + (k : ℝ) < c + δ / 2
      · simp only [hex, hiff.mpr hex, ↓reduceIte]
      · simp only [hex, mt hiff.mp hex, ↓reduceIte]
    have hprod_per : Function.Periodic (fun x => h x * chi1 c δ x) 1 := fun x => by
      dsimp only; rw [hper, hchi_per]
    have hshift := Function.Periodic.intervalIntegral_add_eq hprod_per (c - δ / 2) 0
    simp only [zero_add] at hshift
    rw [← hshift]
    have hle1 : c - δ / 2 ≤ c + δ / 2 := by linarith
    have hle2 : c + δ / 2 ≤ c - δ / 2 + 1 := by linarith
    have hon : ∀ u ∈ Set.Ioo (c - δ / 2) (c + δ / 2), h u * chi1 c δ u = h u := by
      intro u hu
      have : chi1 c δ u = 1 := by
        dsimp only [chi1]
        have hex : ∃ k : ℤ, c - δ / 2 < u + (k : ℝ) ∧ u + (k : ℝ) < c + δ / 2 :=
          ⟨0, by simp [hu.1], by simp [hu.2]⟩
        simp only [hex, ↓reduceIte]
      rw [this, mul_one]
    have hoff : ∀ u ∈ Set.Ioo (c + δ / 2) (c - δ / 2 + 1), h u * chi1 c δ u = 0 := by
      intro u hu
      have : chi1 c δ u = 0 := by
        dsimp only [chi1]
        have hno : ¬ ∃ k : ℤ, c - δ / 2 < u + (k : ℝ) ∧ u + (k : ℝ) < c + δ / 2 := by
          rintro ⟨k, hk1, hk2⟩
          have hlt1 : (k : ℝ) < 0 := by linarith [hu.1]
          have hgt1 : (-1 : ℝ) < (k : ℝ) := by linarith [hu.2]
          have hk_lt : k < 0 := by exact_mod_cast hlt1
          have hk_gt : -1 < k := by exact_mod_cast hgt1
          omega
        simp only [hno, ↓reduceIte]
      rw [this, mul_zero]
    have hI1 : IntervalIntegrable (fun u => h u * chi1 c δ u) MeasureTheory.volume (c - δ / 2) (c + δ / 2) := by
      refine (hh.intervalIntegrable _ _).congr_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (c + δ / 2)))] with u hu hne
      rw [Set.uIoc_of_le hle1] at hu
      exact (hon u ⟨hu.1, lt_of_le_of_ne hu.2 (Set.mem_compl_singleton_iff.mp hne)⟩).symm
    have hI2 : IntervalIntegrable (fun u => h u * chi1 c δ u) MeasureTheory.volume (c + δ / 2) (c - δ / 2 + 1) := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (c - δ / 2 + 1)))] with u hu hne
      rw [Set.uIoc_of_le hle2] at hu
      exact (hoff u ⟨hu.1, lt_of_le_of_ne hu.2 (Set.mem_compl_singleton_iff.mp hne)⟩).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
    have hint1 : ∫ u in (c - δ / 2)..(c + δ / 2), h u * chi1 c δ u =
        ∫ u in (c - δ / 2)..(c + δ / 2), h u := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (c + δ / 2))] with u hne hu
      rw [Set.uIoc_of_le hle1] at hu
      exact hon u ⟨hu.1, lt_of_le_of_ne hu.2 (Set.mem_compl_singleton_iff.mp hne)⟩
    have hint2 : ∫ u in (c + δ / 2)..(c - δ / 2 + 1), h u * chi1 c δ u = 0 := by
      rw [← intervalIntegral.integral_zero (a := c + δ / 2) (b := c - δ / 2 + 1)]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (c - δ / 2 + 1))] with u hne hu
      rw [Set.uIoc_of_le hle2] at hu
      exact hoff u ⟨hu.1, lt_of_le_of_ne hu.2 (Set.mem_compl_singleton_iff.mp hne)⟩
    rw [hint1, hint2, add_zero]
  have hbox_eq : ∀ a ∈ A,
      (∫ u1 in (a.1 - δ1 / 2)..(a.1 + δ1 / 2),
        ∫ u2 in (a.2.1 - δ2 / 2)..(a.2.1 + δ2 / 2),
          ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) =
      ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
        g (u1, u2, u3) * (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2 * chi1 a.2.2 δ3 u3) := by
    intro a _
    have hstep3 : ∀ u1 u2 : ℝ,
        ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3) =
          ∫ u3 in (0 : ℝ)..1, g (u1, u2, u3) * chi1 a.2.2 δ3 u3 := fun u1 u2 =>
      (h1d_int (fun u3 => g (u1, u2, u3))
        (hg_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
        (fun x => by simpa using hg_per (u1, u2, x) (0, 0, 1))
        a.2.2 δ3 hδ3 hδ3_le).symm
    have hcont2 : ∀ u1 : ℝ, Continuous (fun u2 : ℝ =>
        ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) := fun u1 =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u2 u3 => g (u1, u2, u3))
        (hg_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) _ _
    have hper2 : ∀ u1 x : ℝ,
        (∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, x + 1, u3)) =
        (∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, x, u3)) := by
      intro u1 x; congr 1; ext u3; simpa using hg_per (u1, x, u3) (0, 1, 0)
    have hstep2 : ∀ u1 : ℝ,
        (∫ u2 in (a.2.1 - δ2 / 2)..(a.2.1 + δ2 / 2),
          ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) =
        ∫ u2 in (0 : ℝ)..1,
          (∫ u3 in (0 : ℝ)..1, g (u1, u2, u3) * chi1 a.2.2 δ3 u3) * chi1 a.2.1 δ2 u2 := by
      intro u1
      rw [← h1d_int _ (hcont2 u1) (hper2 u1) a.2.1 δ2 hδ2 hδ2_le]
      congr 1; ext u2; rw [hstep3 u1 u2]
    have hcont1 : Continuous (fun u1 : ℝ =>
        ∫ u2 in (a.2.1 - δ2 / 2)..(a.2.1 + δ2 / 2),
          ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) := by
      have hcont12 : Continuous (fun p : ℝ × ℝ =>
          ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (p.1, p.2, u3)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℝ × ℝ) u3 => g (p.1, p.2, u3))
          (hg_cont.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) _ _
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u1 u2 => ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) hcont12 _ _
    have hper1 : ∀ x : ℝ,
        (∫ u2 in (a.2.1 - δ2 / 2)..(a.2.1 + δ2 / 2),
          ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (x + 1, u2, u3)) =
        (∫ u2 in (a.2.1 - δ2 / 2)..(a.2.1 + δ2 / 2),
          ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (x, u2, u3)) := by
      intro x; congr 1; ext u2; congr 1; ext u3; simpa using hg_per (x, u2, u3) (1, 0, 0)
    rw [← h1d_int _ hcont1 hper1 a.1 δ1 hδ1 hδ1_le]
    congr 1; ext u1
    rw [hstep2 u1, ← intervalIntegral.integral_mul_const]
    congr 1; ext u2
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
    congr 1; ext u3; ring
  have hdisj : ∀ u : ℝ × ℝ × ℝ,
      ∑ a ∈ A, (chi1 a.1 δ1 u.1 * chi1 a.2.1 δ2 u.2.1 * chi1 a.2.2 δ3 u.2.2) ≤ 1 := by
    intro u
    have hterm : ∀ a ∈ A,
        chi1 a.1 δ1 u.1 * chi1 a.2.1 δ2 u.2.1 * chi1 a.2.2 δ3 u.2.2 = 0 ∨
        chi1 a.1 δ1 u.1 * chi1 a.2.1 δ2 u.2.1 * chi1 a.2.2 δ3 u.2.2 = 1 := by
      intro a _; dsimp only [chi1]; split_ifs <;> simp
    by_cases hex : ∃ a ∈ A, chi1 a.1 δ1 u.1 * chi1 a.2.1 δ2 u.2.1 * chi1 a.2.2 δ3 u.2.2 = 1
    · obtain ⟨a0, ha0, ha0_eq⟩ := hex
      have hother : ∀ a ∈ A, a ≠ a0 →
          chi1 a.1 δ1 u.1 * chi1 a.2.1 δ2 u.2.1 * chi1 a.2.2 δ3 u.2.2 = 0 := by
        intro a ha hne
        rcases hterm a ha with h0 | h1
        · exact h0
        · exfalso
          have hget : ∀ c δ x, chi1 c δ x = 1 →
              ∃ k : ℤ, c - δ / 2 < x + (k : ℝ) ∧ x + (k : ℝ) < c + δ / 2 := by
            intro c δ x hx; dsimp only [chi1] at hx
            by_contra hno; simp only [hno, ↓reduceIte] at hx; norm_num at hx
          have hchi01 : chi1 a0.1 δ1 u.1 = 1 ∧ chi1 a0.2.1 δ2 u.2.1 = 1 ∧ chi1 a0.2.2 δ3 u.2.2 = 1 := by
            dsimp only [chi1] at ha0_eq ⊢
            split_ifs at ha0_eq ⊢ <;> first | exact ⟨rfl, rfl, rfl⟩ | norm_num at ha0_eq
          have hchia : chi1 a.1 δ1 u.1 = 1 ∧ chi1 a.2.1 δ2 u.2.1 = 1 ∧ chi1 a.2.2 δ3 u.2.2 = 1 := by
            dsimp only [chi1] at h1 ⊢
            split_ifs at h1 ⊢ <;> first | exact ⟨rfl, rfl, rfl⟩ | norm_num at h1
          obtain ⟨k1, hk1⟩ := hget _ _ _ hchia.1
          obtain ⟨k2, hk2⟩ := hget _ _ _ hchia.2.1
          obtain ⟨k3, hk3⟩ := hget _ _ _ hchia.2.2
          obtain ⟨m1, hm1⟩ := hget _ _ _ hchi01.1
          obtain ⟨m2, hm2⟩ := hget _ _ _ hchi01.2.1
          obtain ⟨m3, hm3⟩ := hget _ _ _ hchi01.2.2
          have hgap := hws a ha a0 ha0 hne (k1 - m1, k2 - m2, k3 - m3)
          rcases hgap with h | h | h
          · push_cast at h
            have hlt : |a.1 - a0.1 - ((k1 : ℝ) - (m1 : ℝ))| < δ1 := by
              rw [abs_lt]; constructor <;> linarith
            linarith
          · push_cast at h
            have hlt : |a.2.1 - a0.2.1 - ((k2 : ℝ) - (m2 : ℝ))| < δ2 := by
              rw [abs_lt]; constructor <;> linarith
            linarith
          · push_cast at h
            have hlt : |a.2.2 - a0.2.2 - ((k3 : ℝ) - (m3 : ℝ))| < δ3 := by
              rw [abs_lt]; constructor <;> linarith
            linarith
      rw [Finset.sum_eq_single a0 hother (fun h => absurd ha0 h), ha0_eq]
    · push Not at hex
      have hall0 : ∀ a ∈ A, chi1 a.1 δ1 u.1 * chi1 a.2.1 δ2 u.2.1 * chi1 a.2.2 δ3 u.2.2 = 0 := by
        intro a ha; rcases hterm a ha with h0 | h1
        · exact h0
        · exact absurd h1 (hex a ha)
      rw [Finset.sum_eq_zero hall0]; norm_num
  have hchi_meas_aux : ∀ c δ : ℝ, Measurable (fun x : ℝ => chi1 c δ x) := by
    intro c δ; dsimp only [chi1]
    apply Measurable.ite _ measurable_const measurable_const
    have hset : {x : ℝ | ∃ k : ℤ, c - δ / 2 < x + (k : ℝ) ∧ x + (k : ℝ) < c + δ / 2} =
        ⋃ k : ℤ, Set.Ioo (c - δ / 2 - (k : ℝ)) (c + δ / 2 - (k : ℝ)) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioo]
      exact exists_congr fun k => by constructor <;> (intro ⟨h1, h2⟩; constructor <;> linarith)
    rw [hset]; exact MeasurableSet.iUnion (fun _ => measurableSet_Ioo)
  have hint3_a : ∀ a ∈ A, ∀ u1 u2 : ℝ,
      IntervalIntegrable (fun u3 => g (u1, u2, u3) * (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2 * chi1 a.2.2 δ3 u3))
        MeasureTheory.volume 0 1 := by
    intro a _ u1 u2
    have hcont_g : Continuous (fun u3 => g (u1, u2, u3)) :=
      hg_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    refine (hcont_g.intervalIntegrable 0 1).mono_fun'
      (hcont_g.measurable.mul ((measurable_const.mul measurable_const).mul (hchi_meas_aux _ _))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u3 => ?_)
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (hg_nn (u1, u2, u3))]
    have h1 : ‖chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2 * chi1 a.2.2 δ3 u3‖ ≤ 1 := by
      dsimp only [chi1]; split_ifs <;> norm_num
    nlinarith [hg_nn (u1, u2, u3)]
  have hint2_a : ∀ a ∈ A, ∀ u1 : ℝ,
      IntervalIntegrable (fun u2 => ∫ u3 in (0 : ℝ)..1,
          g (u1, u2, u3) * (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2 * chi1 a.2.2 δ3 u3))
        MeasureTheory.volume 0 1 := by
    intro a _ u1
    have heq : (fun u2 => ∫ u3 in (0 : ℝ)..1,
          g (u1, u2, u3) * (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2 * chi1 a.2.2 δ3 u3)) =
        fun u2 => (chi1 a.1 δ1 u1 *
          (∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3))) * chi1 a.2.1 δ2 u2 := by
      ext u2
      have h3 := h1d_int (fun u3 => g (u1, u2, u3))
        (hg_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
        (fun x => by simpa using hg_per (u1, u2, x) (0, 0, 1)) a.2.2 δ3 hδ3 hδ3_le
      have hpull : (fun u3 => g (u1, u2, u3) * (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2 * chi1 a.2.2 δ3 u3)) =
          fun u3 => (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2) * (g (u1, u2, u3) * chi1 a.2.2 δ3 u3) := by
        ext u3; ring
      rw [hpull, intervalIntegral.integral_const_mul, h3]; ring
    rw [heq]
    have hcont_inner : Continuous (fun u2 =>
        chi1 a.1 δ1 u1 * ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u2 u3 => g (u1, u2, u3))
        (hg_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) _ _)
    refine (hcont_inner.intervalIntegrable 0 1).mono_fun'
      (hcont_inner.measurable.mul (hchi_meas_aux _ _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u2 => ?_)
    dsimp only
    rw [norm_mul]
    have h1 : ‖chi1 a.2.1 δ2 u2‖ ≤ 1 := by dsimp only [chi1]; split_ifs <;> norm_num
    have hnn_inner : 0 ≤ chi1 a.1 δ1 u1 * ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3) := by
      apply mul_nonneg
      · dsimp only [chi1]; split_ifs <;> norm_num
      · exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => hg_nn _)
    rw [Real.norm_of_nonneg hnn_inner]
    nlinarith
  have hint1_a : ∀ a ∈ A,
      IntervalIntegrable (fun u1 => ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
          g (u1, u2, u3) * (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2 * chi1 a.2.2 δ3 u3))
        MeasureTheory.volume 0 1 := by
    intro a _
    have heq : (fun u1 => ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
          g (u1, u2, u3) * (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2 * chi1 a.2.2 δ3 u3)) =
        fun u1 => (∫ u2 in (a.2.1 - δ2 / 2)..(a.2.1 + δ2 / 2),
            ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) * chi1 a.1 δ1 u1 := by
      ext u1
      have h3 : ∀ u2, (∫ u3 in (0 : ℝ)..1, g (u1, u2, u3) * chi1 a.2.2 δ3 u3) =
          ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3) := fun u2 =>
        h1d_int (fun u3 => g (u1, u2, u3))
          (hg_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          (fun x => by simpa using hg_per (u1, u2, x) (0, 0, 1)) a.2.2 δ3 hδ3 hδ3_le
      have h2 := h1d_int
        (fun u2 => ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3))
        (cont_param_int (F := fun u2 u3 => g (u1, u2, u3))
          (hg_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
          (a.2.2 - δ3 / 2) (a.2.2 + δ3 / 2))
        (fun x => by congr 1; ext u3; simpa using hg_per (u1, x, u3) (0, 1, 0))
        a.2.1 δ2 hδ2 hδ2_le
      have hpull : (fun u2 => ∫ u3 in (0 : ℝ)..1,
            g (u1, u2, u3) * (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2 * chi1 a.2.2 δ3 u3)) =
          fun u2 => chi1 a.1 δ1 u1 *
            ((∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) * chi1 a.2.1 δ2 u2) := by
        ext u2
        have hp3 : (fun u3 => g (u1, u2, u3) * (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2 * chi1 a.2.2 δ3 u3)) =
            fun u3 => (chi1 a.1 δ1 u1 * chi1 a.2.1 δ2 u2) * (g (u1, u2, u3) * chi1 a.2.2 δ3 u3) := by
          ext u3; ring
        rw [hp3, intervalIntegral.integral_const_mul, h3 u2]; ring
      rw [hpull, intervalIntegral.integral_const_mul, h2]; ring
    rw [heq]
    have hcont_inner : Continuous (fun u1 =>
        ∫ u2 in (a.2.1 - δ2 / 2)..(a.2.1 + δ2 / 2),
          ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) := by
      have h12 : Continuous (fun p : ℝ × ℝ =>
          ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (p.1, p.2, u3)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℝ × ℝ) u3 => g (p.1, p.2, u3))
          (hg_cont.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) _ _
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u1 u2 => ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3)) h12 _ _
    refine (hcont_inner.intervalIntegrable 0 1).mono_fun'
      (hcont_inner.measurable.mul (hchi_meas_aux _ _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u1 => ?_)
    dsimp only
    rw [norm_mul]
    have h1 : ‖chi1 a.1 δ1 u1‖ ≤ 1 := by dsimp only [chi1]; split_ifs <;> norm_num
    have hnn_inner : 0 ≤ ∫ u2 in (a.2.1 - δ2 / 2)..(a.2.1 + δ2 / 2),
        ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), g (u1, u2, u3) := by
      apply intervalIntegral.integral_nonneg (by linarith); intro u2 _
      exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => hg_nn _)
    rw [Real.norm_of_nonneg hnn_inner]
    nlinarith
  rw [Finset.sum_congr rfl hbox_eq, ← integral_finset_sum_aux A hint1_a]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (by
      have h := IntervalIntegrable.sum A hint1_a
      convert h using 1; ext x; simp [Finset.sum_apply])
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u1 u2 => ∫ u3 in (0 : ℝ)..1, g (u1, u2, u3))
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) u3 => g (p.1, p.2, u3))
        (hg_cont.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) _ _) _ _).intervalIntegrable 0 1)
  intro u1 _
  rw [← integral_finset_sum_aux A (fun a ha => hint2_a a ha u1)]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (by
      have h := IntervalIntegrable.sum A (fun a ha => hint2_a a ha u1)
      convert h using 1; ext x; simp [Finset.sum_apply])
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u2 u3 => g (u1, u2, u3))
      (hg_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) _ _).intervalIntegrable 0 1)
  intro u2 _
  rw [← integral_finset_sum_aux A (fun a ha => hint3_a a ha u1 u2)]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (by
      have h := IntervalIntegrable.sum A (fun a ha => hint3_a a ha u1 u2)
      convert h using 1; ext x; simp [Finset.sum_apply])
    ((hg_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)
  intro u3 _
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (hg_nn (u1, u2, u3)) (hdisj (u1, u2, u3))

/-- Cauchy-Schwarz on `[0, 1]^3` for continuous functions `f, g : R^3 -> R`. -/
lemma cauchy_schwarz_unit_3d {f g : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, |f (u1, u2, u3)| * |g (u1, u2, u3)|) ≤
      Real.sqrt (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, (f (u1, u2, u3)) ^ 2) *
      Real.sqrt (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, (g (u1, u2, u3)) ^ 2) := by
  set Iff : ℝ := ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, (f (u1, u2, u3)) ^ 2
  set Igg : ℝ := ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, (g (u1, u2, u3)) ^ 2
  set Ifg : ℝ := ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, |f (u1, u2, u3)| * |g (u1, u2, u3)|
  have hIff_nn : 0 ≤ Iff := by
    apply intervalIntegral.integral_nonneg (by norm_num); intro u1 _
    apply intervalIntegral.integral_nonneg (by norm_num); intro u2 _
    apply intervalIntegral.integral_nonneg (by norm_num); intro u3 _
    exact sq_nonneg _
  have hIgg_nn : 0 ≤ Igg := by
    apply intervalIntegral.integral_nonneg (by norm_num); intro u1 _
    apply intervalIntegral.integral_nonneg (by norm_num); intro u2 _
    apply intervalIntegral.integral_nonneg (by norm_num); intro u3 _
    exact sq_nonneg _
  have hIfg_nn : 0 ≤ Ifg := by
    apply intervalIntegral.integral_nonneg (by norm_num); intro u1 _
    apply intervalIntegral.integral_nonneg (by norm_num); intro u2 _
    apply intervalIntegral.integral_nonneg (by norm_num); intro u3 _
    positivity
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Iff - 2 * t * Ifg + Igg := by
    intro t
    have hnn : 0 ≤ ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
        (t * |f (u1, u2, u3)| - |g (u1, u2, u3)|) ^ 2 := by
      apply intervalIntegral.integral_nonneg (by norm_num); intro u1 _
      apply intervalIntegral.integral_nonneg (by norm_num); intro u2 _
      apply intervalIntegral.integral_nonneg (by norm_num); intro u3 _
      exact sq_nonneg _
    have hexp : ∀ u : ℝ × ℝ × ℝ,
        (t * |f u| - |g u|) ^ 2 = t ^ 2 * (f u) ^ 2 - 2 * t * (|f u| * |g u|) + (g u) ^ 2 := by
      intro u; ring_nf; rw [sq_abs, sq_abs]
    have hcf2 : Continuous (fun u => (f u) ^ 2) := hf.pow 2
    have hcg2 : Continuous (fun u => (g u) ^ 2) := hg.pow 2
    have hcfg : Continuous (fun u => |f u| * |g u|) := (continuous_abs.comp hf).mul (continuous_abs.comp hg)
    have hsplit : (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
        (t * |f (u1, u2, u3)| - |g (u1, u2, u3)|) ^ 2) =
        t ^ 2 * Iff - 2 * t * Ifg + Igg := by
      simp_rw [hexp]
      have h3 : ∀ u1 u2 : ℝ,
          (∫ u3 in (0 : ℝ)..1,
            (t ^ 2 * (f (u1, u2, u3)) ^ 2 - 2 * t * (|f (u1, u2, u3)| * |g (u1, u2, u3)|) + (g (u1, u2, u3)) ^ 2)) =
          t ^ 2 * (∫ u3 in (0 : ℝ)..1, (f (u1, u2, u3)) ^ 2) -
          2 * t * (∫ u3 in (0 : ℝ)..1, |f (u1, u2, u3)| * |g (u1, u2, u3)|) +
          (∫ u3 in (0 : ℝ)..1, (g (u1, u2, u3)) ^ 2) := by
        intro u1 u2
        have i1 : IntervalIntegrable (fun u3 => t ^ 2 * (f (u1, u2, u3)) ^ 2) MeasureTheory.volume 0 1 :=
          (continuous_const.mul (hcf2.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 1
        have i2 : IntervalIntegrable (fun u3 => 2 * t * (|f (u1, u2, u3)| * |g (u1, u2, u3)|)) MeasureTheory.volume 0 1 :=
          (continuous_const.mul (hcfg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 1
        have i3 : IntervalIntegrable (fun u3 => (g (u1, u2, u3)) ^ 2) MeasureTheory.volume 0 1 :=
          (hcg2.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp_rw [h3]
      have h2 : ∀ u1 : ℝ,
          (∫ u2 in (0 : ℝ)..1,
            (t ^ 2 * (∫ u3 in (0 : ℝ)..1, (f (u1, u2, u3)) ^ 2) -
             2 * t * (∫ u3 in (0 : ℝ)..1, |f (u1, u2, u3)| * |g (u1, u2, u3)|) +
             (∫ u3 in (0 : ℝ)..1, (g (u1, u2, u3)) ^ 2))) =
          t ^ 2 * (∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, (f (u1, u2, u3)) ^ 2) -
          2 * t * (∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, |f (u1, u2, u3)| * |g (u1, u2, u3)|) +
          (∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, (g (u1, u2, u3)) ^ 2) := by
        intro u1
        have c1 := cont_param_int (F := fun u2 u3 => (f (u1, u2, u3)) ^ 2)
          (hcf2.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) (0 : ℝ) 1
        have c2 := cont_param_int (F := fun u2 u3 => |f (u1, u2, u3)| * |g (u1, u2, u3)|)
          (hcfg.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) (0 : ℝ) 1
        have c3 := cont_param_int (F := fun u2 u3 => (g (u1, u2, u3)) ^ 2)
          (hcg2.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) (0 : ℝ) 1
        have i1 : IntervalIntegrable (fun u2 => t ^ 2 * ∫ u3 in (0 : ℝ)..1, (f (u1, u2, u3)) ^ 2) MeasureTheory.volume 0 1 :=
          (continuous_const.mul c1).intervalIntegrable 0 1
        have i2 : IntervalIntegrable (fun u2 => 2 * t * ∫ u3 in (0 : ℝ)..1, |f (u1, u2, u3)| * |g (u1, u2, u3)|) MeasureTheory.volume 0 1 :=
          (continuous_const.mul c2).intervalIntegrable 0 1
        have i3 : IntervalIntegrable (fun u2 => ∫ u3 in (0 : ℝ)..1, (g (u1, u2, u3)) ^ 2) MeasureTheory.volume 0 1 :=
          c3.intervalIntegrable 0 1
        rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp_rw [h2]
      have c1 := cont_param_int (F := fun u1 u2 => ∫ u3 in (0 : ℝ)..1, (f (u1, u2, u3)) ^ 2)
        (cont_param_int (F := fun (p : ℝ × ℝ) u3 => (f (p.1, p.2, u3)) ^ 2)
          (hcf2.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) (0 : ℝ) 1) (0 : ℝ) 1
      have c2 := cont_param_int (F := fun u1 u2 => ∫ u3 in (0 : ℝ)..1, |f (u1, u2, u3)| * |g (u1, u2, u3)|)
        (cont_param_int (F := fun (p : ℝ × ℝ) u3 => |f (p.1, p.2, u3)| * |g (p.1, p.2, u3)|)
          (hcfg.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) (0 : ℝ) 1) (0 : ℝ) 1
      have c3 := cont_param_int (F := fun u1 u2 => ∫ u3 in (0 : ℝ)..1, (g (u1, u2, u3)) ^ 2)
        (cont_param_int (F := fun (p : ℝ × ℝ) u3 => (g (p.1, p.2, u3)) ^ 2)
          (hcg2.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) (0 : ℝ) 1) (0 : ℝ) 1
      have i1 : IntervalIntegrable (fun u1 => t ^ 2 * ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, (f (u1, u2, u3)) ^ 2) MeasureTheory.volume 0 1 :=
        (continuous_const.mul c1).intervalIntegrable 0 1
      have i2 : IntervalIntegrable (fun u1 => 2 * t * ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, |f (u1, u2, u3)| * |g (u1, u2, u3)|) MeasureTheory.volume 0 1 :=
        (continuous_const.mul c2).intervalIntegrable 0 1
      have i3 : IntervalIntegrable (fun u1 => ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, (g (u1, u2, u3)) ^ 2) MeasureTheory.volume 0 1 :=
        c3.intervalIntegrable 0 1
      rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hsq : Ifg ^ 2 ≤ Iff * Igg := by
    by_cases h0 : Iff = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * Ifg + Igg := fun t => by simpa [h0] using hquad t
      have hIfg0 : Ifg = 0 := by
        by_contra hne
        have hpos : 0 < Ifg := lt_of_le_of_ne hIfg_nn (Ne.symm hne)
        have := hlin ((Igg + 1) / (2 * Ifg))
        have hcalc : -2 * ((Igg + 1) / (2 * Ifg)) * Ifg + Igg = -1 := by
          field_simp [hpos.ne']; ring
        linarith
      rw [hIfg0, h0]; norm_num
    · have hpos : 0 < Iff := lt_of_le_of_ne hIff_nn (Ne.symm h0)
      have := hquad (Ifg / Iff)
      have hcalc : ((Ifg / Iff) ^ 2 * Iff - 2 * (Ifg / Iff) * Ifg + Igg) * Iff =
          Iff * Igg - Ifg ^ 2 := by
        field_simp [hpos.ne']; ring
      have hmul := mul_nonneg this hpos.le
      linarith
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hIfg_nn, Real.sqrt_mul hIff_nn] at hrt

/-! ### 3D Large Sieve Inequality -/

/-- **3D Large Sieve Inequality (Gallagher-Sobolev)**:
    For any finite set `I` of integer triples with `|n_j| <= N_j`, any `delta_j in (0, 1]`,
    and any `(delta1, delta2, delta3)`-well-spaced set `A` in `R^3 / Z^3`:
      `∑_{a in A} ||S(a)||^2 <= (delta1⁻¹ + 4*pi*N1) * (delta2⁻¹ + 4*pi*N2) * (delta3⁻¹ + 4*pi*N3) * ∑_{n in I} ||c n||^2`. -/
theorem large_sieve_3d (I : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℂ)
    {N1 N2 N3 : ℝ} (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) (hN3 : 0 ≤ N3)
    (hI : ∀ n ∈ I, |(n.1 : ℝ)| ≤ N1 ∧ |(n.2.1 : ℝ)| ≤ N2 ∧ |(n.2.2 : ℝ)| ≤ N3)
    {δ1 δ2 δ3 : ℝ} (hδ1 : 0 < δ1) (hδ2 : 0 < δ2) (hδ3 : 0 < δ3)
    (hδ1_le : δ1 ≤ 1) (hδ2_le : δ2 ≤ 1) (hδ3_le : δ3 ≤ 1)
    {A : Finset (ℝ × ℝ × ℝ)} (hws : wellSpaced3 δ1 δ2 δ3 A) :
    ∑ a ∈ A, ‖trigPoly3 I c a‖ ^ 2 ≤
      (δ1⁻¹ + 4 * Real.pi * N1) * (δ2⁻¹ + 4 * Real.pi * N2) * (δ3⁻¹ + 4 * Real.pi * N3) *
        ∑ n ∈ I, ‖c n‖ ^ 2 := by
  let S : Bool → Bool → Bool → ℝ × ℝ × ℝ → ℂ :=
    fun b1 b2 b3 u => trigPoly3 I (derivCoeff3 b1 b2 b3 c) u
  have hS0 : ∀ u, S false false false u = trigPoly3 I c u := by
    intro u; unfold S trigPoly3 derivCoeff3
    apply Finset.sum_congr rfl; intro n _; simp
  have hd1 : ∀ b2 b3 u1 u2 u3,
      HasDerivAt (fun t => S false b2 b3 (t, u2, u3)) (S true b2 b3 (u1, u2, u3)) u1 := by
    intro b2 b3 u1 u2 u3
    have h := hasDerivAt_trigPoly3_1 I (derivCoeff3 false b2 b3 c) u1 u2 u3
    convert h using 1
    unfold S trigPoly3 derivCoeff3
    apply Finset.sum_congr rfl; intro n _
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, mul_one]; ring
  have hd2 : ∀ b1 b3 u1 u2 u3,
      HasDerivAt (fun t => S b1 false b3 (u1, t, u3)) (S b1 true b3 (u1, u2, u3)) u2 := by
    intro b1 b3 u1 u2 u3
    have h := hasDerivAt_trigPoly3_2 I (derivCoeff3 b1 false b3 c) u1 u2 u3
    convert h using 1
    unfold S trigPoly3 derivCoeff3
    apply Finset.sum_congr rfl; intro n _
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, mul_one]; ring
  have hd3 : ∀ b1 b2 u1 u2 u3,
      HasDerivAt (fun t => S b1 b2 false (u1, u2, t)) (S b1 b2 true (u1, u2, u3)) u3 := by
    intro b1 b2 u1 u2 u3
    have h := hasDerivAt_trigPoly3_3 I (derivCoeff3 b1 b2 false c) u1 u2 u3
    convert h using 1
    unfold S trigPoly3 derivCoeff3
    apply Finset.sum_congr rfl; intro n _
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, mul_one]; ring
  let P : Bool → Bool → Bool → Bool → Bool → Bool → ℝ × ℝ × ℝ → ℂ :=
    fun a1 a2 a3 b1 b2 b3 u => S a1 a2 a3 u * starRingEnd ℂ (S b1 b2 b3 u)
  have hP_cont : ∀ a1 a2 a3 b1 b2 b3, Continuous (P a1 a2 a3 b1 b2 b3) := fun _ _ _ _ _ _ =>
    (continuous_trigPoly3 I _).mul (Complex.continuous_conj.comp (continuous_trigPoly3 I _))
  have hsob3 : ∀ a1 a2 b1 b2 (u1 u2 c3 : ℝ),
      ‖P a1 a2 false b1 b2 false (u1, u2, c3)‖ ≤
        δ3⁻¹ * (∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2), ‖P a1 a2 false b1 b2 false (u1, u2, u3)‖) +
        (∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
          ‖P a1 a2 true b1 b2 false (u1, u2, u3)‖ + ‖P a1 a2 false b1 b2 true (u1, u2, u3)‖) := by
    intro a1 a2 b1 b2 u1 u2 c3
    have hderiv3 : ∀ u3, HasDerivAt (fun t => P a1 a2 false b1 b2 false (u1, u2, t))
        (P a1 a2 true b1 b2 false (u1, u2, u3) + P a1 a2 false b1 b2 true (u1, u2, u3)) u3 := by
      intro u3
      have h1 := hd3 a1 a2 u1 u2 u3
      have h2 : HasDerivAt (fun t => starRingEnd ℂ (S b1 b2 false (u1, u2, t)))
          (starRingEnd ℂ (S b1 b2 true (u1, u2, u3))) u3 :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt u3 (hd3 b1 b2 u1 u2 u3)
      exact h1.mul h2
    have hcont3 : Continuous (fun u3 =>
        P a1 a2 true b1 b2 false (u1, u2, u3) + P a1 a2 false b1 b2 true (u1, u2, u3)) :=
      ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).add
        ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    have hs := sobolev_1d (a := c3) hδ3 (fun u3 _ => hderiv3 u3) hcont3.continuousOn
    refine hs.trans (add_le_add le_rfl ?_)
    apply intervalIntegral.integral_mono_on (by linarith)
      ((continuous_norm.comp hcont3).intervalIntegrable _ _)
      (((continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).add
       (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _)
    intro u3 _; exact norm_add_le _ _
  have hsob2 : ∀ a1 b1 (u1 c2 c3 : ℝ),
      ‖P a1 false false b1 false false (u1, c2, c3)‖ ≤
        δ2⁻¹ * (∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2), ‖P a1 false false b1 false false (u1, u2, c3)‖) +
        (∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
          ‖P a1 true false b1 false false (u1, u2, c3)‖ + ‖P a1 false false b1 true false (u1, u2, c3)‖) := by
    intro a1 b1 u1 c2 c3
    have hderiv2 : ∀ u2, HasDerivAt (fun t => P a1 false false b1 false false (u1, t, c3))
        (P a1 true false b1 false false (u1, u2, c3) + P a1 false false b1 true false (u1, u2, c3)) u2 := by
      intro u2
      have h1 := hd2 a1 false u1 u2 c3
      have h2 : HasDerivAt (fun t => starRingEnd ℂ (S b1 false false (u1, t, c3)))
          (starRingEnd ℂ (S b1 true false (u1, u2, c3))) u2 :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt u2 (hd2 b1 false u1 u2 c3)
      exact h1.mul h2
    have hcont2 : Continuous (fun u2 =>
        P a1 true false b1 false false (u1, u2, c3) + P a1 false false b1 true false (u1, u2, c3)) :=
      ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).add
        ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    have hs := sobolev_1d (a := c2) hδ2 (fun u2 _ => hderiv2 u2) hcont2.continuousOn
    refine hs.trans (add_le_add le_rfl ?_)
    apply intervalIntegral.integral_mono_on (by linarith)
      ((continuous_norm.comp hcont2).intervalIntegrable _ _)
      (((continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).add
       (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))))).intervalIntegrable _ _)
    intro u2 _; exact norm_add_le _ _
  have hsob1 : ∀ (c1 c2 c3 : ℝ),
      ‖P false false false false false false (c1, c2, c3)‖ ≤
        δ1⁻¹ * (∫ u1 in (c1 - δ1 / 2)..(c1 + δ1 / 2), ‖P false false false false false false (u1, c2, c3)‖) +
        (∫ u1 in (c1 - δ1 / 2)..(c1 + δ1 / 2),
          ‖P true false false false false false (u1, c2, c3)‖ + ‖P false false false true false false (u1, c2, c3)‖) := by
    intro c1 c2 c3
    have hderiv1 : ∀ u1, HasDerivAt (fun t => P false false false false false false (t, c2, c3))
        (P true false false false false false (u1, c2, c3) + P false false false true false false (u1, c2, c3)) u1 := by
      intro u1
      have h1 := hd1 false false u1 c2 c3
      have h2 : HasDerivAt (fun t => starRingEnd ℂ (S false false false (t, c2, c3)))
          (starRingEnd ℂ (S true false false (u1, c2, c3))) u1 :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt u1 (hd1 false false u1 c2 c3)
      exact h1.mul h2
    have hcont1 : Continuous (fun u1 =>
        P true false false false false false (u1, c2, c3) + P false false false true false false (u1, c2, c3)) :=
      ((hP_cont _ _ _ _ _ _).comp (continuous_id.prodMk continuous_const)).add
        ((hP_cont _ _ _ _ _ _).comp (continuous_id.prodMk continuous_const))
    have hs := sobolev_1d (a := c1) hδ1 (fun u1 _ => hderiv1 u1) hcont1.continuousOn
    refine hs.trans (add_le_add le_rfl ?_)
    apply intervalIntegral.integral_mono_on (by linarith)
      ((continuous_norm.comp hcont1).intervalIntegrable _ _)
      (((continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp (continuous_id.prodMk continuous_const))).add
       (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _)
    intro u1 _; exact norm_add_le _ _
  let pairs : Finset (Bool × Bool) := {(false, false), (true, false), (false, true)}
  let pairWgt : ℝ → (Bool × Bool) → ℝ := fun δ p => if p = (false, false) then δ⁻¹ else 1
  let G : ℝ × ℝ × ℝ → ℝ := fun u =>
    ∑ p1 ∈ pairs, ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
      (pairWgt δ1 p1 * pairWgt δ2 p2 * pairWgt δ3 p3) *
        ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 u‖
  have hG_cont : Continuous G := by
    unfold G
    apply continuous_finset_sum_aux; intro p1 _
    apply continuous_finset_sum_aux; intro p2 _
    apply continuous_finset_sum_aux; intro p3 _
    exact continuous_const.mul (continuous_norm.comp (hP_cont _ _ _ _ _ _))
  have hG_nn : ∀ u, 0 ≤ G u := by
    intro u; unfold G
    apply Finset.sum_nonneg; intro p1 _
    apply Finset.sum_nonneg; intro p2 _
    apply Finset.sum_nonneg; intro p3 _
    have hw1 : 0 ≤ pairWgt δ1 p1 := by dsimp only [pairWgt]; split_ifs <;> positivity
    have hw2 : 0 ≤ pairWgt δ2 p2 := by dsimp only [pairWgt]; split_ifs <;> positivity
    have hw3 : 0 ≤ pairWgt δ3 p3 := by dsimp only [pairWgt]; split_ifs <;> positivity
    positivity
  have hG_per : ∀ u : ℝ × ℝ × ℝ, ∀ k : ℤ × ℤ × ℤ,
      G (u.1 + (k.1 : ℝ), u.2.1 + (k.2.1 : ℝ), u.2.2 + (k.2.2 : ℝ)) = G u := by
    intro u k; unfold G
    apply Finset.sum_congr rfl; intro p1 _
    apply Finset.sum_congr rfl; intro p2 _
    apply Finset.sum_congr rfl; intro p3 _
    dsimp only [P, S]
    rw [trigPoly3_periodic, trigPoly3_periodic]
  have hpoint : ∀ a : ℝ × ℝ × ℝ,
      ‖trigPoly3 I c a‖ ^ 2 ≤
        ∫ u1 in (a.1 - δ1 / 2)..(a.1 + δ1 / 2),
          ∫ u2 in (a.2.1 - δ2 / 2)..(a.2.1 + δ2 / 2),
            ∫ u3 in (a.2.2 - δ3 / 2)..(a.2.2 + δ3 / 2), G (u1, u2, u3) := by
    intro ⟨c1, c2, c3⟩
    have hlhs : ‖trigPoly3 I c (c1, c2, c3)‖ ^ 2 =
        ‖P false false false false false false (c1, c2, c3)‖ := by
      unfold P; rw [hS0, norm_mul, Complex.norm_conj, sq]
    rw [hlhs]
    have hpairs_sum : ∀ (δ : ℝ) (f : Bool × Bool → ℝ),
        ∑ p ∈ pairs, pairWgt δ p * f p =
          δ⁻¹ * f (false, false) + (f (true, false) + f (false, true)) := by
      intro δ f
      dsimp only [pairs, pairWgt]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [↓reduceIte, Prod.mk.injEq, Bool.true_eq_false, and_true, true_and, one_mul]
    have h23 : ∀ a1 b1 (u1 : ℝ),
        ‖P a1 false false b1 false false (u1, c2, c3)‖ ≤
          ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P a1 p2.1 p3.1 b1 p2.2 p3.2 (u1, u2, u3)‖ := by
      intro a1 b1 u1
      have hstep2 := hsob2 a1 b1 u1 c2 c3
      have hb_ff : ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2), ‖P a1 false false b1 false false (u1, u2, c3)‖ ≤
          ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 false p3.2 (u1, u2, u3)‖ := by
        apply intervalIntegral.integral_mono_on (by linarith)
          ((continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _)
          ((cont_param_int
            (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
              ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))) _ _).intervalIntegrable _ _)
        intro u2 _
        have h3 := hsob3 a1 false b1 false u1 u2 c3
        have hrhs : (∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 false p3.2 (u1, u2, u3)‖) =
            δ3⁻¹ * (∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2), ‖P a1 false false b1 false false (u1, u2, u3)‖) +
            (∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ‖P a1 false true b1 false false (u1, u2, u3)‖ + ‖P a1 false false b1 false true (u1, u2, u3)‖) := by
          simp_rw [hpairs_sum]
          have hi1 : IntervalIntegrable (fun u3 => δ3⁻¹ * ‖P a1 false false b1 false false (u1, u2, u3)‖)
              MeasureTheory.volume (c3 - δ3 / 2) (c3 + δ3 / 2) :=
            (continuous_const.mul (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun u3 => ‖P a1 false true b1 false false (u1, u2, u3)‖ +
                ‖P a1 false false b1 false true (u1, u2, u3)‖)
              MeasureTheory.volume (c3 - δ3 / 2) (c3 + δ3 / 2) :=
            ((continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).add
             (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
        dsimp only [Function.comp_apply, id_eq]
        linarith
      have hb_tf_ft : ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            (‖P a1 true false b1 false false (u1, u2, c3)‖ + ‖P a1 false false b1 true false (u1, u2, c3)‖) ≤
          ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ((∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 true p3.1 b1 false p3.2 (u1, u2, u3)‖) +
               (∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 true p3.2 (u1, u2, u3)‖)) := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (((continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).add
           (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))))).intervalIntegrable _ _)
          ((cont_param_int
            ((continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
              ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))).add
             (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
              ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))))) _ _).intervalIntegrable _ _)
        intro u2 _
        have h3a := hsob3 a1 true b1 false u1 u2 c3
        have h3b := hsob3 a1 false b1 true u1 u2 c3
        have heq_a : ∀ x2 y2,
            (∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 x2 p3.1 b1 y2 p3.2 (u1, u2, u3)‖) =
            δ3⁻¹ * (∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2), ‖P a1 x2 false b1 y2 false (u1, u2, u3)‖) +
            (∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ‖P a1 x2 true b1 y2 false (u1, u2, u3)‖ + ‖P a1 x2 false b1 y2 true (u1, u2, u3)‖) := by
          intro x2 y2
          simp_rw [hpairs_sum]
          have hi1 : IntervalIntegrable (fun u3 => δ3⁻¹ * ‖P a1 x2 false b1 y2 false (u1, u2, u3)‖)
              MeasureTheory.volume (c3 - δ3 / 2) (c3 + δ3 / 2) :=
            (continuous_const.mul (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun u3 => ‖P a1 x2 true b1 y2 false (u1, u2, u3)‖ +
                ‖P a1 x2 false b1 y2 true (u1, u2, u3)‖)
              MeasureTheory.volume (c3 - δ3 / 2) (c3 + δ3 / 2) :=
            ((continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).add
             (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
        have hi_tf : IntervalIntegrable (fun u3 => ∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 true p3.1 b1 false p3.2 (u1, u2, u3)‖)
            MeasureTheory.volume (c3 - δ3 / 2) (c3 + δ3 / 2) :=
          (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
            ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _
        have hi_ft : IntervalIntegrable (fun u3 => ∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 true p3.2 (u1, u2, u3)‖)
            MeasureTheory.volume (c3 - δ3 / 2) (c3 + δ3 / 2) :=
          (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
            ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hi_tf hi_ft, heq_a true false, heq_a false true]
        dsimp only [Pi.add_apply, Function.comp_apply, id_eq]
        linarith
      have hcomb : δ2⁻¹ * (∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 false p3.2 (u1, u2, u3)‖) +
          (∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ((∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 true p3.1 b1 false p3.2 (u1, u2, u3)‖) +
               (∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 true p3.2 (u1, u2, u3)‖))) =
          ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P a1 p2.1 p3.1 b1 p2.2 p3.2 (u1, u2, u3)‖ := by
        have hI2a : IntervalIntegrable (fun u2 => δ2⁻¹ * ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 false p3.2 (u1, u2, u3)‖)
            MeasureTheory.volume (c2 - δ2 / 2) (c2 + δ2 / 2) :=
          (continuous_const.mul (cont_param_int
            (F := fun u2 u3 => ∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 false p3.2 (u1, u2, u3)‖)
            (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
              ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))))
            (c3 - δ3 / 2) (c3 + δ3 / 2))).intervalIntegrable _ _
        have hI2b : IntervalIntegrable (fun u2 => ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ((∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 true p3.1 b1 false p3.2 (u1, u2, u3)‖) +
               (∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 true p3.2 (u1, u2, u3)‖)))
            MeasureTheory.volume (c2 - δ2 / 2) (c2 + δ2 / 2) :=
          (cont_param_int
            (F := fun u2 u3 =>
              (∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 true p3.1 b1 false p3.2 (u1, u2, u3)‖) +
              (∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 true p3.2 (u1, u2, u3)‖))
            ((continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
              ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))).add
             (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
              ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))))
            (c3 - δ3 / 2) (c3 + δ3 / 2)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI2a hI2b]
        congr 1; ext u2
        have hI3a : IntervalIntegrable (fun u3 => δ2⁻¹ * ∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 false p3.2 (u1, u2, u3)‖)
            MeasureTheory.volume (c3 - δ3 / 2) (c3 + δ3 / 2) :=
          (continuous_const.mul (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
            ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))).intervalIntegrable _ _
        have hI3b : IntervalIntegrable (fun u3 => (∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 true p3.1 b1 false p3.2 (u1, u2, u3)‖) +
              (∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 false p3.1 b1 true p3.2 (u1, u2, u3)‖))
            MeasureTheory.volume (c3 - δ3 / 2) (c3 + δ3 / 2) :=
          ((continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
            ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).add
           (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
            ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))).intervalIntegrable _ _
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI3a hI3b]
        congr 1; ext u3
        have hdist : ∀ p2, pairWgt δ2 p2 * (∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 p2.1 p3.1 b1 p2.2 p3.2 (u1, u2, u3)‖) =
            ∑ p3 ∈ pairs, (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P a1 p2.1 p3.1 b1 p2.2 p3.2 (u1, u2, u3)‖ := by
          intro p2; rw [Finset.mul_sum]; congr 1; ext p3; ring
        simp_rw [← hdist]
        exact (hpairs_sum δ2 (fun p2 =>
          ∑ p3 ∈ pairs, pairWgt δ3 p3 * ‖P a1 p2.1 p3.1 b1 p2.2 p3.2 (u1, u2, u3)‖)).symm
      have hmul := mul_le_mul_of_nonneg_left hb_ff (inv_pos.mpr hδ2).le
      linarith
    have hstep1 := hsob1 c1 c2 c3
    have hcont_inner : ∀ a1 b1, Continuous (fun u1 =>
        ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
          ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
            ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
              (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P a1 p2.1 p3.1 b1 p2.2 p3.2 (u1, u2, u3)‖) := fun a1 b1 =>
      cont_param_int
        (cont_param_int
          (continuous_finset_sum_aux _ fun p2 _ => continuous_finset_sum_aux _ fun p3 _ =>
            continuous_const.mul (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
              ((continuous_fst.comp continuous_fst).prodMk
                ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))) _ _) _ _
    have h1_ff : ∫ u1 in (c1 - δ1 / 2)..(c1 + δ1 / 2), ‖P false false false false false false (u1, c2, c3)‖ ≤
        ∫ u1 in (c1 - δ1 / 2)..(c1 + δ1 / 2),
          ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P false p2.1 p3.1 false p2.2 p3.2 (u1, u2, u3)‖ :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
        ((hcont_inner false false).intervalIntegrable _ _)
        (fun u1 _ => h23 false false u1)
    have h1_tf : ∫ u1 in (c1 - δ1 / 2)..(c1 + δ1 / 2),
          (‖P true false false false false false (u1, c2, c3)‖ + ‖P false false false true false false (u1, c2, c3)‖) ≤
        ∫ u1 in (c1 - δ1 / 2)..(c1 + δ1 / 2),
          ((∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P true p2.1 p3.1 false p2.2 p3.2 (u1, u2, u3)‖) +
           (∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P false p2.1 p3.1 true p2.2 p3.2 (u1, u2, u3)‖)) :=
      intervalIntegral.integral_mono_on (by linarith)
        (((continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp (continuous_id.prodMk continuous_const))).add
         (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _)
        (((hcont_inner true false).add (hcont_inner false true)).intervalIntegrable _ _)
        (fun u1 _ => add_le_add (h23 true false u1) (h23 false true u1))
    have hcomb1 : δ1⁻¹ * (∫ u1 in (c1 - δ1 / 2)..(c1 + δ1 / 2),
          ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P false p2.1 p3.1 false p2.2 p3.2 (u1, u2, u3)‖) +
        (∫ u1 in (c1 - δ1 / 2)..(c1 + δ1 / 2),
          ((∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P true p2.1 p3.1 false p2.2 p3.2 (u1, u2, u3)‖) +
           (∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P false p2.1 p3.1 true p2.2 p3.2 (u1, u2, u3)‖))) =
        ∫ u1 in (c1 - δ1 / 2)..(c1 + δ1 / 2),
          ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2), G (u1, u2, u3) := by
      have hI1a : IntervalIntegrable (fun u1 => δ1⁻¹ * ∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
            ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P false p2.1 p3.1 false p2.2 p3.2 (u1, u2, u3)‖)
          MeasureTheory.volume (c1 - δ1 / 2) (c1 + δ1 / 2) :=
        (continuous_const.mul (hcont_inner false false)).intervalIntegrable _ _
      have hI1b : IntervalIntegrable (fun u1 =>
            (∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
              ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
                ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                  (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P true p2.1 p3.1 false p2.2 p3.2 (u1, u2, u3)‖) +
            (∫ u2 in (c2 - δ2 / 2)..(c2 + δ2 / 2),
              ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
                ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                  (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P false p2.1 p3.1 true p2.2 p3.2 (u1, u2, u3)‖))
          MeasureTheory.volume (c1 - δ1 / 2) (c1 + δ1 / 2) :=
        ((hcont_inner true false).add (hcont_inner false true)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI1a hI1b]
      congr 1; ext u1
      have hc2 : ∀ a1 b1, Continuous (fun u2 =>
          ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
            ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
              (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P a1 p2.1 p3.1 b1 p2.2 p3.2 (u1, u2, u3)‖) := fun a1 b1 =>
        cont_param_int
          (continuous_finset_sum_aux _ fun p2 _ => continuous_finset_sum_aux _ fun p3 _ =>
            continuous_const.mul (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
              (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))) _ _
      have hI2a : IntervalIntegrable (fun u2 => δ1⁻¹ * ∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
            ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
              (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P false p2.1 p3.1 false p2.2 p3.2 (u1, u2, u3)‖)
          MeasureTheory.volume (c2 - δ2 / 2) (c2 + δ2 / 2) :=
        (continuous_const.mul (hc2 false false)).intervalIntegrable _ _
      have hI2b : IntervalIntegrable (fun u2 =>
            (∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P true p2.1 p3.1 false p2.2 p3.2 (u1, u2, u3)‖) +
            (∫ u3 in (c3 - δ3 / 2)..(c3 + δ3 / 2),
              ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
                (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P false p2.1 p3.1 true p2.2 p3.2 (u1, u2, u3)‖))
          MeasureTheory.volume (c2 - δ2 / 2) (c2 + δ2 / 2) :=
        ((hc2 true false).add (hc2 false true)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hc2 true false).intervalIntegrable _ _) ((hc2 false true).intervalIntegrable _ _),
        ← intervalIntegral.integral_add hI2a hI2b]
      congr 1; ext u2
      have hc3 : ∀ a1 b1, Continuous (fun u3 =>
          ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
            (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P a1 p2.1 p3.1 b1 p2.2 p3.2 (u1, u2, u3)‖) := fun a1 b1 =>
        continuous_finset_sum_aux _ fun p2 _ => continuous_finset_sum_aux _ fun p3 _ =>
          continuous_const.mul (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
      have hI3a : IntervalIntegrable (fun u3 => δ1⁻¹ * ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
            (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P false p2.1 p3.1 false p2.2 p3.2 (u1, u2, u3)‖)
          MeasureTheory.volume (c3 - δ3 / 2) (c3 + δ3 / 2) :=
        (continuous_const.mul (hc3 false false)).intervalIntegrable _ _
      have hI3b : IntervalIntegrable (fun u3 =>
            (∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
              (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P true p2.1 p3.1 false p2.2 p3.2 (u1, u2, u3)‖) +
            (∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
              (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P false p2.1 p3.1 true p2.2 p3.2 (u1, u2, u3)‖))
          MeasureTheory.volume (c3 - δ3 / 2) (c3 + δ3 / 2) :=
        ((hc3 true false).add (hc3 false true)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hc3 true false).intervalIntegrable _ _) ((hc3 false true).intervalIntegrable _ _),
        ← intervalIntegral.integral_add hI3a hI3b]
      congr 1; ext u3
      unfold G
      have hdist : ∀ p1,
          pairWgt δ1 p1 * (∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
            (pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖) =
          ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
            (pairWgt δ1 p1 * pairWgt δ2 p2 * pairWgt δ3 p3) * ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖ := by
        intro p1; rw [Finset.mul_sum]; congr 1; ext p2; rw [Finset.mul_sum]; congr 1; ext p3; ring
      simp_rw [← hdist]
      rw [hpairs_sum]
    have hmul1 := mul_le_mul_of_nonneg_left h1_ff (inv_pos.mpr hδ1).le
    linarith
  have hsum_le_G : ∑ a ∈ A, ‖trigPoly3 I c a‖ ^ 2 ≤
      ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, G (u1, u2, u3) :=
    (Finset.sum_le_sum fun a _ => hpoint a).trans
      (sum_box_integral_le_unit_3d hG_cont hG_nn hG_per hδ1 hδ2 hδ3 hδ1_le hδ2_le hδ3_le hws)
  have hparseval_bound : ∀ b1 b2 b3 : Bool,
      ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, ‖S b1 b2 b3 (u1, u2, u3)‖ ^ 2 ≤
        ((if b1 then 2 * Real.pi * N1 else 1) ^ 2 *
         (if b2 then 2 * Real.pi * N2 else 1) ^ 2 *
         (if b3 then 2 * Real.pi * N3 else 1) ^ 2) * ∑ n ∈ I, ‖c n‖ ^ 2 := by
    intro b1 b2 b3
    unfold S
    rw [parseval_3d, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn1, hn2, hn3⟩ := hI n hn
    unfold derivCoeff3
    rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
    have hb1 : ‖(if b1 then 2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) else 1)‖ ^ 2 ≤
        (if b1 then 2 * Real.pi * N1 else 1) ^ 2 := by
      cases b1
      · simp
      · simp only [↓reduceIte, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_intCast]
        have hpi : 0 ≤ 2 * Real.pi := by positivity
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hb2 : ‖(if b2 then 2 * (Real.pi : ℂ) * Complex.I * (n.2.1 : ℂ) else 1)‖ ^ 2 ≤
        (if b2 then 2 * Real.pi * N2 else 1) ^ 2 := by
      cases b2
      · simp
      · simp only [↓reduceIte, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_intCast]
        have hpi : 0 ≤ 2 * Real.pi := by positivity
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hb3 : ‖(if b3 then 2 * (Real.pi : ℂ) * Complex.I * (n.2.2 : ℂ) else 1)‖ ^ 2 ≤
        (if b3 then 2 * Real.pi * N3 else 1) ^ 2 := by
      cases b3
      · simp
      · simp only [↓reduceIte, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_intCast]
        have hpi : 0 ≤ 2 * Real.pi := by positivity
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have h12 := mul_le_mul hb1 hb2 (sq_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 hb3 (sq_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right h123 (sq_nonneg _)
  have hterm_bound : ∀ p1 p2 p3 : Bool × Bool,
      ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
        ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖ ≤
      ((if p1.1 then 2 * Real.pi * N1 else 1) * (if p1.2 then 2 * Real.pi * N1 else 1)) *
      ((if p2.1 then 2 * Real.pi * N2 else 1) * (if p2.2 then 2 * Real.pi * N2 else 1)) *
      ((if p3.1 then 2 * Real.pi * N3 else 1) * (if p3.2 then 2 * Real.pi * N3 else 1)) *
        ∑ n ∈ I, ‖c n‖ ^ 2 := by
    intro p1 p2 p3
    have heq : ∀ u : ℝ × ℝ × ℝ,
        ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 u‖ =
          |‖S p1.1 p2.1 p3.1 u‖| * |‖S p1.2 p2.2 p3.2 u‖| := by
      intro u; unfold P
      rw [norm_mul, Complex.norm_conj, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    simp_rw [heq]
    have hcs := cauchy_schwarz_unit_3d
      (continuous_norm.comp (continuous_trigPoly3 I (derivCoeff3 p1.1 p2.1 p3.1 c)))
      (continuous_norm.comp (continuous_trigPoly3 I (derivCoeff3 p1.2 p2.2 p3.2 c)))
    have hL2_1 := hparseval_bound p1.1 p2.1 p3.1
    have hL2_2 := hparseval_bound p1.2 p2.2 p3.2
    have hsum_nn : 0 ≤ ∑ n ∈ I, ‖c n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfa : ∀ (b : Bool) (N : ℝ), 0 ≤ N → 0 ≤ (if b then 2 * Real.pi * N else 1) := by
      intro b N hN; cases b <;> positivity
    have hrt1 : Real.sqrt (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
          ‖S p1.1 p2.1 p3.1 (u1, u2, u3)‖ ^ 2) ≤
        ((if p1.1 then 2 * Real.pi * N1 else 1) *
         (if p2.1 then 2 * Real.pi * N2 else 1) *
         (if p3.1 then 2 * Real.pi * N3 else 1)) * Real.sqrt (∑ n ∈ I, ‖c n‖ ^ 2) := by
      calc Real.sqrt (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
              ‖S p1.1 p2.1 p3.1 (u1, u2, u3)‖ ^ 2)
          ≤ Real.sqrt (((if p1.1 then 2 * Real.pi * N1 else 1) ^ 2 *
             (if p2.1 then 2 * Real.pi * N2 else 1) ^ 2 *
             (if p3.1 then 2 * Real.pi * N3 else 1) ^ 2) * ∑ n ∈ I, ‖c n‖ ^ 2) :=
            Real.sqrt_le_sqrt hL2_1
        _ = ((if p1.1 then 2 * Real.pi * N1 else 1) *
             (if p2.1 then 2 * Real.pi * N2 else 1) *
             (if p3.1 then 2 * Real.pi * N3 else 1)) * Real.sqrt (∑ n ∈ I, ‖c n‖ ^ 2) := by
            rw [Real.sqrt_mul (by positivity), ← mul_pow, ← mul_pow,
              Real.sqrt_sq (mul_nonneg (mul_nonneg (hfa p1.1 N1 hN1) (hfa p2.1 N2 hN2)) (hfa p3.1 N3 hN3))]
    have hrt2 : Real.sqrt (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
          ‖S p1.2 p2.2 p3.2 (u1, u2, u3)‖ ^ 2) ≤
        ((if p1.2 then 2 * Real.pi * N1 else 1) *
         (if p2.2 then 2 * Real.pi * N2 else 1) *
         (if p3.2 then 2 * Real.pi * N3 else 1)) * Real.sqrt (∑ n ∈ I, ‖c n‖ ^ 2) := by
      calc Real.sqrt (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
              ‖S p1.2 p2.2 p3.2 (u1, u2, u3)‖ ^ 2)
          ≤ Real.sqrt (((if p1.2 then 2 * Real.pi * N1 else 1) ^ 2 *
             (if p2.2 then 2 * Real.pi * N2 else 1) ^ 2 *
             (if p3.2 then 2 * Real.pi * N3 else 1) ^ 2) * ∑ n ∈ I, ‖c n‖ ^ 2) :=
            Real.sqrt_le_sqrt hL2_2
        _ = ((if p1.2 then 2 * Real.pi * N1 else 1) *
             (if p2.2 then 2 * Real.pi * N2 else 1) *
             (if p3.2 then 2 * Real.pi * N3 else 1)) * Real.sqrt (∑ n ∈ I, ‖c n‖ ^ 2) := by
            rw [Real.sqrt_mul (by positivity), ← mul_pow, ← mul_pow,
              Real.sqrt_sq (mul_nonneg (mul_nonneg (hfa p1.2 N1 hN1) (hfa p2.2 N2 hN2)) (hfa p3.2 N3 hN3))]
    have hprod := mul_le_mul hrt1 hrt2 (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (hfa p1.1 N1 hN1) (hfa p2.1 N2 hN2)) (hfa p3.1 N3 hN3)) (Real.sqrt_nonneg _))
    calc (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
            |‖S p1.1 p2.1 p3.1 (u1, u2, u3)‖| * |‖S p1.2 p2.2 p3.2 (u1, u2, u3)‖|)
        ≤ _ := hcs.trans hprod
      _ = _ := by
          have hsq : Real.sqrt (∑ n ∈ I, ‖c n‖ ^ 2) * Real.sqrt (∑ n ∈ I, ‖c n‖ ^ 2) =
              ∑ n ∈ I, ‖c n‖ ^ 2 := Real.mul_self_sqrt hsum_nn
          linear_combination ((if p1.1 then 2 * Real.pi * N1 else 1) *
            (if p1.2 then 2 * Real.pi * N1 else 1) *
            (if p2.1 then 2 * Real.pi * N2 else 1) *
            (if p2.2 then 2 * Real.pi * N2 else 1) *
            (if p3.1 then 2 * Real.pi * N3 else 1) *
            (if p3.2 then 2 * Real.pi * N3 else 1)) * hsq
  have hG_int_eq : (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, G (u1, u2, u3)) =
      ∑ p1 ∈ pairs, ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
        (pairWgt δ1 p1 * pairWgt δ2 p2 * pairWgt δ3 p3) *
          (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
            ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖) := by
    unfold G
    have h3 : ∀ u1 u2 : ℝ,
        (∫ u3 in (0 : ℝ)..1, ∑ p1 ∈ pairs, ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
          (pairWgt δ1 p1 * pairWgt δ2 p2 * pairWgt δ3 p3) *
            ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖) =
        ∑ p1 ∈ pairs, ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
          (pairWgt δ1 p1 * pairWgt δ2 p2 * pairWgt δ3 p3) *
            (∫ u3 in (0 : ℝ)..1, ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖) := by
      intro u1 u2
      rw [integral_finset_sum_aux]
      · apply Finset.sum_congr rfl; intro p1 _
        rw [integral_finset_sum_aux]
        · apply Finset.sum_congr rfl; intro p2 _
          rw [integral_finset_sum_aux]
          · apply Finset.sum_congr rfl; intro p3 _
            rw [intervalIntegral.integral_const_mul]
          · intro p3 _
            exact (continuous_const.mul (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable 0 1
        · intro p2 _
          exact (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (continuous_norm.comp
            ((hP_cont _ _ _ _ _ _).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable 0 1
      · intro p1 _
        exact (continuous_finset_sum_aux _ fun p2 _ => continuous_finset_sum_aux _ fun p3 _ =>
          continuous_const.mul (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable 0 1
    simp_rw [h3]
    have h2 : ∀ u1 : ℝ,
        (∫ u2 in (0 : ℝ)..1, ∑ p1 ∈ pairs, ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
          (pairWgt δ1 p1 * pairWgt δ2 p2 * pairWgt δ3 p3) *
            (∫ u3 in (0 : ℝ)..1, ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖)) =
        ∑ p1 ∈ pairs, ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
          (pairWgt δ1 p1 * pairWgt δ2 p2 * pairWgt δ3 p3) *
            (∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖) := by
      intro u1
      have hc2 : ∀ p1 p2 p3 : Bool × Bool, Continuous (fun u2 =>
          ∫ u3 in (0 : ℝ)..1, ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖) := fun p1 p2 p3 =>
        cont_param_int
          (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
            (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))) _ _
      rw [integral_finset_sum_aux]
      · apply Finset.sum_congr rfl; intro p1 _
        rw [integral_finset_sum_aux]
        · apply Finset.sum_congr rfl; intro p2 _
          rw [integral_finset_sum_aux]
          · apply Finset.sum_congr rfl; intro p3 _
            rw [intervalIntegral.integral_const_mul]
          · intro p3 _; exact (continuous_const.mul (hc2 p1 p2 p3)).intervalIntegrable 0 1
        · intro p2 _; exact (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (hc2 p1 p2 p3)).intervalIntegrable 0 1
      · intro p1 _; exact (continuous_finset_sum_aux _ fun p2 _ => continuous_finset_sum_aux _ fun p3 _ =>
          continuous_const.mul (hc2 p1 p2 p3)).intervalIntegrable 0 1
    simp_rw [h2]
    have hc1 : ∀ p1 p2 p3 : Bool × Bool, Continuous (fun u1 =>
        ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖) := fun p1 p2 p3 =>
      cont_param_int
        (cont_param_int
          (continuous_norm.comp ((hP_cont _ _ _ _ _ _).comp
            ((continuous_fst.comp continuous_fst).prodMk
              ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))) _ _) _ _
    rw [integral_finset_sum_aux]
    · apply Finset.sum_congr rfl; intro p1 _
      rw [integral_finset_sum_aux]
      · apply Finset.sum_congr rfl; intro p2 _
        rw [integral_finset_sum_aux]
        · apply Finset.sum_congr rfl; intro p3 _
          rw [intervalIntegral.integral_const_mul]
        · intro p3 _; exact (continuous_const.mul (hc1 p1 p2 p3)).intervalIntegrable 0 1
      · intro p2 _; exact (continuous_finset_sum_aux _ fun p3 _ => continuous_const.mul (hc1 p1 p2 p3)).intervalIntegrable 0 1
    · intro p1 _; exact (continuous_finset_sum_aux _ fun p2 _ => continuous_finset_sum_aux _ fun p3 _ =>
        continuous_const.mul (hc1 p1 p2 p3)).intervalIntegrable 0 1
  have hfactor : ∀ (δ N : ℝ),
      ∑ p ∈ pairs, pairWgt δ p *
        ((if p.1 then 2 * Real.pi * N else 1) * (if p.2 then 2 * Real.pi * N else 1)) =
      δ⁻¹ + 4 * Real.pi * N := by
    intro δ N
    dsimp only [pairs, pairWgt]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, Bool.true_eq_false,
      and_true, true_and, mul_one, one_mul]
    ring
  calc ∑ a ∈ A, ‖trigPoly3 I c a‖ ^ 2
      ≤ ∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1, G (u1, u2, u3) := hsum_le_G
    _ = ∑ p1 ∈ pairs, ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
          (pairWgt δ1 p1 * pairWgt δ2 p2 * pairWgt δ3 p3) *
            (∫ u1 in (0 : ℝ)..1, ∫ u2 in (0 : ℝ)..1, ∫ u3 in (0 : ℝ)..1,
              ‖P p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 (u1, u2, u3)‖) := hG_int_eq
    _ ≤ ∑ p1 ∈ pairs, ∑ p2 ∈ pairs, ∑ p3 ∈ pairs,
          (pairWgt δ1 p1 * pairWgt δ2 p2 * pairWgt δ3 p3) *
            (((if p1.1 then 2 * Real.pi * N1 else 1) * (if p1.2 then 2 * Real.pi * N1 else 1)) *
             ((if p2.1 then 2 * Real.pi * N2 else 1) * (if p2.2 then 2 * Real.pi * N2 else 1)) *
             ((if p3.1 then 2 * Real.pi * N3 else 1) * (if p3.2 then 2 * Real.pi * N3 else 1)) *
               ∑ n ∈ I, ‖c n‖ ^ 2) := by
        apply Finset.sum_le_sum; intro p1 _
        apply Finset.sum_le_sum; intro p2 _
        apply Finset.sum_le_sum; intro p3 _
        have hw1 : 0 ≤ pairWgt δ1 p1 := by dsimp only [pairWgt]; split_ifs <;> positivity
        have hw2 : 0 ≤ pairWgt δ2 p2 := by dsimp only [pairWgt]; split_ifs <;> positivity
        have hw3 : 0 ≤ pairWgt δ3 p3 := by dsimp only [pairWgt]; split_ifs <;> positivity
        exact mul_le_mul_of_nonneg_left (hterm_bound p1 p2 p3) (by positivity)
    _ = (∑ p1 ∈ pairs, pairWgt δ1 p1 * ((if p1.1 then 2 * Real.pi * N1 else 1) * (if p1.2 then 2 * Real.pi * N1 else 1))) *
        (∑ p2 ∈ pairs, pairWgt δ2 p2 * ((if p2.1 then 2 * Real.pi * N2 else 1) * (if p2.2 then 2 * Real.pi * N2 else 1))) *
        (∑ p3 ∈ pairs, pairWgt δ3 p3 * ((if p3.1 then 2 * Real.pi * N3 else 1) * (if p3.2 then 2 * Real.pi * N3 else 1))) *
        ∑ n ∈ I, ‖c n‖ ^ 2 := by
        have htriple : ∀ (a b c : Bool × Bool → ℝ) (s : ℝ),
            (∑ p1 ∈ pairs, a p1) * (∑ p2 ∈ pairs, b p2) * (∑ p3 ∈ pairs, c p3) * s =
            ∑ p1 ∈ pairs, ∑ p2 ∈ pairs, ∑ p3 ∈ pairs, a p1 * b p2 * c p3 * s := by
          intro a b c s
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p1 _
          rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p2 _
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p3 _
          ring
        rw [htriple]
        apply Finset.sum_congr rfl; intro p1 _
        apply Finset.sum_congr rfl; intro p2 _
        apply Finset.sum_congr rfl; intro p3 _
        ring
    _ = (δ1⁻¹ + 4 * Real.pi * N1) * (δ2⁻¹ + 4 * Real.pi * N2) * (δ3⁻¹ + 4 * Real.pi * N3) *
        ∑ n ∈ I, ‖c n‖ ^ 2 := by
        rw [hfactor δ1 N1, hfactor δ2 N2, hfactor δ3 N3]

/-! ### Heath-Brown (2001) Lemma 13.1: 3D Large Sieve over Rational Triples -/

/-- Set of primitive rational triples `(q, a1, a2, a3)` with `1 <= q <= Q`, `0 <= a_i < q`,
    and `gcd(a1, gcd(a2, gcd(a3, q))) = 1`. -/
def primRationalTriples (Q : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 Q).biUnion fun q =>
    ((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q).image
      fun t => (q, t.1.1, t.1.2, t.2)).filter
    fun r => Nat.gcd r.2.1 (Nat.gcd r.2.2.1 (Nat.gcd r.2.2.2 r.1)) = 1

/-- **Heath-Brown (2001) Lemma 13.1 (3D Rational Large Sieve)**:
    For any `Q >= 1` and any 3D trigonometric polynomial `S` supported on `|n_j| <= N`:
      `∑_{q <= Q} ∑'_{a1,a2,a3 mod q} ||S(a1/q, a2/q, a3/q)||^2 <= (Q^2 + 4 * pi * N)^3 * ∑ ||c n||^2`. -/
theorem large_sieve_3d_rational (I : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℂ)
    {N : ℝ} (hN : 0 ≤ N)
    (hI : ∀ n ∈ I, |(n.1 : ℝ)| ≤ N ∧ |(n.2.1 : ℝ)| ≤ N ∧ |(n.2.2 : ℝ)| ≤ N)
    (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ r ∈ primRationalTriples Q,
      ‖trigPoly3 I c ((r.2.1 : ℝ) / (r.1 : ℝ), (r.2.2.1 : ℝ) / (r.1 : ℝ), (r.2.2.2 : ℝ) / (r.1 : ℝ))‖ ^ 2 ≤
      ((Q : ℝ) ^ 2 + 4 * Real.pi * N) ^ 3 * ∑ n ∈ I, ‖c n‖ ^ 2 := by
  let pt : ℕ × ℕ × ℕ × ℕ → ℝ × ℝ × ℝ :=
    fun r => ((r.2.1 : ℝ) / (r.1 : ℝ), (r.2.2.1 : ℝ) / (r.1 : ℝ), (r.2.2.2 : ℝ) / (r.1 : ℝ))
  have hmem_spec : ∀ r ∈ primRationalTriples Q,
      1 ≤ r.1 ∧ r.1 ≤ Q ∧ r.2.1 < r.1 ∧ r.2.2.1 < r.1 ∧ r.2.2.2 < r.1 ∧
      Nat.gcd r.2.1 (Nat.gcd r.2.2.1 (Nat.gcd r.2.2.2 r.1)) = 1 := by
    intro r hr
    unfold primRationalTriples at hr
    rw [Finset.mem_filter] at hr
    rcases hr with ⟨hmem, hgcd⟩
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨q, hq, himg⟩
    rw [Finset.mem_Icc] at hq
    rw [Finset.mem_image] at himg
    rcases himg with ⟨⟨⟨a1, a2⟩, a3⟩, hprod, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hprod
    exact ⟨hq.1, hq.2, hprod.1.1, hprod.1.2, hprod.2, hgcd⟩
  have hgap : ∀ r1 ∈ primRationalTriples Q, ∀ r2 ∈ primRationalTriples Q, r1 ≠ r2 →
      ∀ k : ℤ × ℤ × ℤ,
        1 / (Q : ℝ) ^ 2 ≤ |(pt r1).1 - (pt r2).1 - (k.1 : ℝ)| ∨
        1 / (Q : ℝ) ^ 2 ≤ |(pt r1).2.1 - (pt r2).2.1 - (k.2.1 : ℝ)| ∨
        1 / (Q : ℝ) ^ 2 ≤ |(pt r1).2.2 - (pt r2).2.2 - (k.2.2 : ℝ)| := by
    intro r1 hr1 r2 hr2 hne k
    obtain ⟨hq1_lo, hq1_hi, ha11, ha12, ha13, hgcd1⟩ := hmem_spec r1 hr1
    obtain ⟨hq2_lo, hq2_hi, ha21, ha22, ha23, hgcd2⟩ := hmem_spec r2 hr2
    have hcoord : ∀ (a b q r : ℕ) (m : ℤ), 1 ≤ q → q ≤ Q → 1 ≤ r → r ≤ Q →
        (a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ) - (m : ℝ) ≠ 0 →
        1 / (Q : ℝ) ^ 2 ≤ |(a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ) - (m : ℝ)| := by
      intro a b q r m hq1 hqQ hr1 hrQ hnz
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      set num : ℤ := (a : ℤ) * (r : ℤ) - (b : ℤ) * (q : ℤ) - m * (q : ℤ) * (r : ℤ)
      have heq : (a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ) - (m : ℝ) = (num : ℝ) / ((q : ℝ) * (r : ℝ)) := by
        dsimp only [num]; push_cast; field_simp [hqpos.ne', hrpos.ne']
      rw [heq] at hnz ⊢
      have hnum_ne : num ≠ 0 := by intro h0; apply hnz; simp [h0]
      have hnum_ge1 : (1 : ℝ) ≤ |(num : ℝ)| := by
        have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
        exact_mod_cast this
      rw [abs_div, abs_of_pos (mul_pos hqpos hrpos)]
      have hqr_le : (q : ℝ) * (r : ℝ) ≤ (Q : ℝ) ^ 2 := by
        have hqR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
        have hrR : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
        nlinarith [hqpos, hrpos]
      calc 1 / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * (r : ℝ)) :=
            one_div_le_one_div_of_le (mul_pos hqpos hrpos) hqr_le
        _ ≤ |(num : ℝ)| / ((q : ℝ) * (r : ℝ)) :=
            div_le_div_of_nonneg_right hnum_ge1 (mul_pos hqpos hrpos).le
    by_cases h1 : (pt r1).1 - (pt r2).1 - (k.1 : ℝ) ≠ 0
    · exact Or.inl (hcoord r1.2.1 r2.2.1 r1.1 r2.1 k.1 hq1_lo hq1_hi hq2_lo hq2_hi h1)
    · by_cases h2 : (pt r1).2.1 - (pt r2).2.1 - (k.2.1 : ℝ) ≠ 0
      · exact Or.inr (Or.inl (hcoord r1.2.2.1 r2.2.2.1 r1.1 r2.1 k.2.1 hq1_lo hq1_hi hq2_lo hq2_hi h2))
      · by_cases h3 : (pt r1).2.2 - (pt r2).2.2 - (k.2.2 : ℝ) ≠ 0
        · exact Or.inr (Or.inr (hcoord r1.2.2.2 r2.2.2.2 r1.1 r2.1 k.2.2 hq1_lo hq1_hi hq2_lo hq2_hi h3))
        · push Not at h1 h2 h3
          exfalso; apply hne
          have hzero_k : ∀ (a b q r : ℕ) (m : ℤ), 1 ≤ q → 1 ≤ r → a < q → b < r →
              (a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ) - (m : ℝ) = 0 →
              a * r = b * q := by
            intro a b q r m hq1 hr1 ha hb h0
            have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
            have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
            have ha1 : (a : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).mpr (by exact_mod_cast ha)
            have hb1 : (b : ℝ) / (r : ℝ) < 1 := (div_lt_one hrpos).mpr (by exact_mod_cast hb)
            have ha0 : 0 ≤ (a : ℝ) / (q : ℝ) := by positivity
            have hb0 : 0 ≤ (b : ℝ) / (r : ℝ) := by positivity
            have hm0 : m = 0 := by
              have hlt : (m : ℝ) < 1 := by linarith
              have hgt : (-1 : ℝ) < (m : ℝ) := by linarith
              have h1' : m < 1 := by exact_mod_cast hlt
              have h2' : -1 < m := by exact_mod_cast hgt
              omega
            rw [hm0, Int.cast_zero, sub_zero, sub_eq_zero] at h0
            have hmul : (a : ℝ) * (r : ℝ) = (b : ℝ) * (q : ℝ) := by
              field_simp [hqpos.ne', hrpos.ne'] at h0; linarith
            exact_mod_cast hmul
          have he1 := hzero_k r1.2.1 r2.2.1 r1.1 r2.1 k.1 hq1_lo hq2_lo ha11 ha21 h1
          have he2 := hzero_k r1.2.2.1 r2.2.2.1 r1.1 r2.1 k.2.1 hq1_lo hq2_lo ha12 ha22 h2
          have he3 := hzero_k r1.2.2.2 r2.2.2.2 r1.1 r2.1 k.2.2 hq1_lo hq2_lo ha13 ha23 h3
          have hdvd12 : r1.1 ∣ r2.1 := by
            have h1' : r1.1 ∣ r1.2.1 * r2.1 := ⟨r2.2.1, by linarith⟩
            have h2' : r1.1 ∣ r1.2.2.1 * r2.1 := ⟨r2.2.2.1, by linarith⟩
            have h3' : r1.1 ∣ r1.2.2.2 * r2.1 := ⟨r2.2.2.2, by linarith⟩
            have h4' : r1.1 ∣ r1.1 * r2.1 := dvd_mul_right r1.1 r2.1
            have hg3 := Nat.dvd_gcd h3' h4'
            have hg2 := Nat.dvd_gcd h2' hg3
            have hg1 := Nat.dvd_gcd h1' hg2
            simp only [Nat.gcd_mul_right, hgcd1, one_mul] at hg1
            exact hg1
          have hdvd21 : r2.1 ∣ r1.1 := by
            have h1' : r2.1 ∣ r2.2.1 * r1.1 := ⟨r1.2.1, by linarith⟩
            have h2' : r2.1 ∣ r2.2.2.1 * r1.1 := ⟨r1.2.2.1, by linarith⟩
            have h3' : r2.1 ∣ r2.2.2.2 * r1.1 := ⟨r1.2.2.2, by linarith⟩
            have h4' : r2.1 ∣ r2.1 * r1.1 := dvd_mul_right r2.1 r1.1
            have hg3 := Nat.dvd_gcd h3' h4'
            have hg2 := Nat.dvd_gcd h2' hg3
            have hg1 := Nat.dvd_gcd h1' hg2
            simp only [Nat.gcd_mul_right, hgcd2, one_mul] at hg1
            exact hg1
          have hqeq : r1.1 = r2.1 := Nat.dvd_antisymm hdvd12 hdvd21
          rcases r1 with ⟨q1, a1, a2, a3⟩
          rcases r2 with ⟨q2, b1, b2, b3⟩
          simp only at hqeq he1 he2 he3 hq1_lo
          subst hqeq
          have h1e : a1 = b1 := Nat.eq_of_mul_eq_mul_right hq1_lo he1
          have h2e : a2 = b2 := Nat.eq_of_mul_eq_mul_right hq1_lo he2
          have h3e : a3 = b3 := Nat.eq_of_mul_eq_mul_right hq1_lo he3
          subst h1e; subst h2e; subst h3e; rfl
  have hinj : Set.InjOn pt (primRationalTriples Q : Set (ℕ × ℕ × ℕ × ℕ)) := by
    intro r1 hr1 r2 hr2 heq
    by_contra hne
    have h := hgap r1 hr1 r2 hr2 hne (0, 0, 0)
    rw [heq] at h
    have hQpos : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
    rcases h with h | h | h <;> simp at h <;> linarith
  let A : Finset (ℝ × ℝ × ℝ) := (primRationalTriples Q).image pt
  have hws : wellSpaced3 (1 / (Q : ℝ) ^ 2) (1 / (Q : ℝ) ^ 2) (1 / (Q : ℝ) ^ 2) A := by
    intro x hx y hy hxy k
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp hy
    have hne : r1 ≠ r2 := fun h => hxy (congrArg pt h)
    exact hgap r1 hr1 r2 hr2 hne k
  have hQpos : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  have hQle1 : 1 / (Q : ℝ) ^ 2 ≤ 1 := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQ1
    exact div_le_one_of_le₀ hQ2 (by positivity)
  have hls := large_sieve_3d I c hN hN hN hI hQpos hQpos hQpos hQle1 hQle1 hQle1 hws
  have hsum_eq : ∑ r ∈ primRationalTriples Q, ‖trigPoly3 I c (pt r)‖ ^ 2 =
      ∑ a ∈ A, ‖trigPoly3 I c a‖ ^ 2 :=
    (Finset.sum_image (f := fun a => ‖trigPoly3 I c a‖ ^ 2) hinj).symm
  rw [hsum_eq]
  have hinv : (1 / (Q : ℝ) ^ 2)⁻¹ = (Q : ℝ) ^ 2 := by rw [one_div, inv_inv]
  rw [hinv] at hls
  calc ∑ a ∈ A, ‖trigPoly3 I c a‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 4 * Real.pi * N) * ((Q : ℝ) ^ 2 + 4 * Real.pi * N) *
          ((Q : ℝ) ^ 2 + 4 * Real.pi * N) * ∑ n ∈ I, ‖c n‖ ^ 2 := hls
    _ = ((Q : ℝ) ^ 2 + 4 * Real.pi * N) ^ 3 * ∑ n ∈ I, ‖c n‖ ^ 2 := by ring

end

end HeathBrown2001
