import Mathlib

private lemma sum_inv_sq_le_two (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / ((j : ℝ) ^ 2)) ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have htel : (∑ j ∈ Finset.Icc 2 (n + 1), ((1 : ℝ) / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ))) =
          1 - 1 / ((n + 1 : ℕ) : ℝ) := by
        clear ih
        induction n with
        | zero => omega
        | succ m ihm =>
          by_cases hm : m = 0
          · subst hm; norm_num
          · have hsplit : Finset.Icc 2 (m + 1 + 1) =
                insert (m + 2) (Finset.Icc 2 (m + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp), ihm hm]
            have hcast : ((m + 2 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by norm_cast
            rw [hcast]
            ring
      have hsplit1 : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp)]
      have hle : ∑ j ∈ Finset.Icc 2 (n + 1), (1 : ℝ) / (j : ℝ) ^ 2 ≤
          ∑ j ∈ Finset.Icc 2 (n + 1), ((1 : ℝ) / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
        have hjcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        rw [hjcast, div_sub_div _ _ (by linarith) (ne_of_gt hjpos),
          div_le_div_iff₀ (pow_pos hjpos 2) (mul_pos (by linarith) hjpos)]
        nlinarith
      have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma intervalIntegral_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hs_int : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) MeasureTheory.volume a b := by
      have h := IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
      convert h using 1
      ext t
      simp [Finset.sum_apply]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self _ _)) hs_int]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hbound : ∀ (t : ℝ), t ∈ (Set.univ : Set ℝ) →
      ‖Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ (1 : ℝ) := by
    intro t _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
    (f' := fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ)))
    (s := (Set.univ : Set ℝ)) (C := 1) (fun t _ => (hd t).hasDerivWithinAt) hbound convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

private lemma abs_log_sub_log_ge {x y Y : ℝ} (hY : 0 < Y) (hx1 : Y ≤ x) (hx2 : x ≤ 2 * Y)
    (hy1 : Y ≤ y) (hy2 : y ≤ 2 * Y) :
    |x - y| / (2 * Y) ≤ |Real.log x - Real.log y| := by
  wlog hle : y ≤ x generalizing x y
  · have h := this hy1 hy2 hx1 hx2 (le_of_not_ge hle)
    rwa [abs_sub_comm x y, abs_sub_comm (Real.log x) (Real.log y)]
  have hsub : 0 ≤ x - y := sub_nonneg.mpr hle
  have hypos : 0 < y := by linarith
  have hxpos : 0 < x := by linarith
  have hlog : Real.log y ≤ Real.log x := Real.log_le_log hypos hle
  rw [abs_of_nonneg hsub, abs_of_nonneg (sub_nonneg.mpr hlog)]
  have haux : (x - y) / x ≤ Real.log x - Real.log y := by
    rw [← Real.log_div (ne_of_gt hxpos) (ne_of_gt hypos)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
    have h2 : Real.log (y / x) = -Real.log (x / y) := by
      rw [Real.log_div (ne_of_gt hypos) (ne_of_gt hxpos),
        Real.log_div (ne_of_gt hxpos) (ne_of_gt hypos)]
      ring
    rw [h2] at h1
    have h3 : 1 - y / x = (x - y) / x := by field_simp
    linarith
  have hdiv : (x - y) / (2 * Y) ≤ (x - y) / x :=
    div_le_div_of_nonneg_left hsub hxpos hx2
  linarith

private lemma re_neg_one_add_I_mul_ofReal (t r : ℝ) :
    (-(1 + Complex.I * (t : ℂ)) * (r : ℂ)).re = -r := by
  simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re, Complex.I_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.add_im, Complex.one_im,
    Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  ring

private lemma fejer_integral_cos (L u : ℝ) (hL : 0 < L) (hu : u ≠ 0) :
    ∫ t in (0 : ℝ)..L, (1 - t / L) * Real.cos (u * t) = (1 - Real.cos (u * L)) / (L * u ^ 2) := by
  let G : ℝ → ℝ := fun t => (1 - t / L) * Real.sin (u * t) / u - Real.cos (u * t) / (L * u ^ 2)
  have hG : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt G ((1 - t / L) * Real.cos (u * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x / L) (-(1 / L)) t := by
      simpa using ((hasDerivAt_id t).div_const L).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (u * x)) (Real.cos (u * t) * u) t := by
      simpa using ((hasDerivAt_id t).const_mul u).sin
    have h3 : HasDerivAt (fun x : ℝ => Real.cos (u * x)) (-Real.sin (u * t) * u) t := by
      simpa using ((hasDerivAt_id t).const_mul u).cos
    have h4 := ((h1.mul h2).div_const u).sub (h3.div_const (L * u ^ 2))
    convert h4 using 1
    field_simp [ne_of_gt hL, hu]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t / L) * Real.cos (u * t))
      MeasureTheory.volume 0 L :=
    (by fun_prop : Continuous _).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  simp only [G, mul_zero, Real.sin_zero, Real.cos_zero]
  field_simp [ne_of_gt hL, hu]
  ring

private lemma fejer_integral_exp (L u : ℝ) (hL : 0 < L) :
    ∫ t in (-L)..L, (((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) =
      if u = 0 then (L : ℂ) else (((2 * (1 - Real.cos (u * L)) / (L * u ^ 2)) : ℝ) : ℂ) := by
  have hc1 : Continuous (fun t : ℝ =>
      (((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) := by fun_prop
  have hc2 : Continuous (fun t : ℝ =>
      (((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) := by fun_prop
  have hsplit :
      ∫ t in (-L)..L, (((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) =
        (∫ t in (-L)..0, (((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) +
        (∫ t in (0 : ℝ)..L, (((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable _ _) (hc1.intervalIntegrable _ _)).symm
  have hneg :
      ∫ t in (-L)..0, (((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) =
      ∫ t in (0 : ℝ)..L, (((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => (((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)))
      (a := 0) (b := L)
    simpa [abs_neg, neg_zero] using hcomp.symm
  rw [hsplit, hneg, ← intervalIntegral.integral_add
    (hc2.intervalIntegrable _ _) (hc1.intervalIntegrable _ _)]
  have hcomb :
      ∫ t in (0 : ℝ)..L,
        ((((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) +
         (((1 - |t| / L) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) =
      ∫ t in (0 : ℝ)..L, ((((2 * ((1 - t / L) * Real.cos (u * t))) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le (le_of_lt hL)] at ht
    rw [abs_of_nonneg ht.1]
    have hcos : Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) +
        Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) = ((2 * Real.cos (u * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.I * (t : ℂ) * (u : ℂ) = (u : ℂ) * (t : ℂ) * Complex.I := by ring
      have h2 : -Complex.I * (t : ℂ) * (u : ℂ) = -((u : ℂ) * (t : ℂ) * Complex.I) := by ring
      push_cast
      rw [h1, h2]
      ring
    calc
      (((1 - t / L) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) +
          (((1 - t / L) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))
        = (((1 - t / L) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) +
             Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) := by ring
      _ = (((1 - t / L) : ℝ) : ℂ) * ((2 * Real.cos (u * t) : ℝ) : ℂ) := by rw [hcos]
      _ = (((2 * ((1 - t / L) * Real.cos (u * t))) : ℝ) : ℂ) := by push_cast; ring
  rw [hcomb, intervalIntegral.integral_ofReal]
  split_ifs with hu
  · subst hu
    have h0 : ∫ t in (0 : ℝ)..L, 2 * ((1 - t / L) * Real.cos (0 * t)) = L := by
      simp only [zero_mul, Real.cos_zero, mul_one]
      let H : ℝ → ℝ := fun t => 2 * t - t ^ 2 / L
      have hH : ∀ t ∈ Set.uIcc (0 : ℝ) L, HasDerivAt H (2 * (1 - t / L)) t := by
        intro t _
        have d1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        have d2 : HasDerivAt (fun x : ℝ => x ^ 2 / L) (2 * t / L) t := by
          simpa using ((hasDerivAt_pow 2 t).div_const L)
        convert d1.sub d2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      simp only [H]
      field_simp [ne_of_gt hL]
      ring
    rw [h0]
  · rw [intervalIntegral.integral_const_mul, fejer_integral_cos L u hL hu]
    congr 1
    ring

private lemma fejer_l2_bound (Y_nat : ℕ) (hYnat : 2 ≤ Y_nat) (T : ℝ) (hT : 0 < T)
    (β : ℕ → ℂ) (hβ : ∀ m, ‖β m‖ ≤ 1) :
    let F : ℝ → ℂ := fun t => ∑ m ∈ Finset.Icc (Y_nat + 1) (2 * Y_nat),
      β m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))
    MeasureTheory.integral (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
      (fun t => ‖F t‖ ^ 2) ≤ 8 * T / (Y_nat : ℝ) + 32 * (Y_nat : ℝ) / T := by
  intro F
  have hYpos : (0 : ℝ) < (Y_nat : ℝ) := by exact_mod_cast (by omega : 0 < Y_nat)
  let S := Finset.Icc (Y_nat + 1) (2 * Y_nat)
  let c : ℕ → ℂ := fun m => β m * (((m : ℝ)⁻¹ : ℝ) : ℂ)
  have hF_eq : ∀ t : ℝ, F t = ∑ m ∈ S, c m * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
    intro t
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      have := (Finset.mem_Icc.mp hm).1
      exact_mod_cast (by omega : 0 < m)
    have hexp : Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ)) =
        (((m : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
      have hsum : -(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ) =
          ((-Real.log (m : ℝ) : ℝ) : ℂ) + (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hsum, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hmpos]
    rw [hexp]
    simp only [c]
    ring
  have hFcont : Continuous (fun t : ℝ => ‖F t‖ ^ 2) := by
    have hFc : Continuous F := by fun_prop
    fun_prop
  let L : ℝ := 4 * T
  have hLpos : 0 < L := by positivity
  have hsub : {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T} ⊆ Set.Icc (-2 * T) (2 * T) := by
    intro t ht
    rw [Set.mem_Icc]
    have habs : |t| ≤ 2 * T := ht.2
    rw [abs_le] at habs
    exact ⟨by linarith, habs.2⟩
  have hstep1 :
      MeasureTheory.integral (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
        (fun t => ‖F t‖ ^ 2) ≤
      ∫ t in (-2 * T)..(2 * T), ‖F t‖ ^ 2 := by
    have h1 : MeasureTheory.integral
        (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}) (fun t => ‖F t‖ ^ 2) ≤
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (-2 * T) (2 * T)))
          (fun t => ‖F t‖ ^ 2) :=
      MeasureTheory.setIntegral_mono_set hFcont.integrableOn_Icc
        (Filter.Eventually.of_forall (fun t => sq_nonneg _))
        (Filter.Eventually.of_forall hsub)
    have h2 : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (-2 * T) (2 * T)))
        (fun t => ‖F t‖ ^ 2) = ∫ t in (-2 * T)..(2 * T), ‖F t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
    linarith
  have hstep2 :
      ∫ t in (-2 * T)..(2 * T), ‖F t‖ ^ 2 ≤
      2 * ∫ t in (-L)..L, (1 - |t| / L) * ‖F t‖ ^ 2 := by
    have hcontw : Continuous (fun t : ℝ => (1 - |t| / L) * ‖F t‖ ^ 2) := by fun_prop
    have h_inner : ∫ t in (-2 * T)..(2 * T), ‖F t‖ ^ 2 ≤
        ∫ t in (-2 * T)..(2 * T), 2 * ((1 - |t| / L) * ‖F t‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hFcont.intervalIntegrable _ _)
        ((continuous_const.mul hcontw).intervalIntegrable _ _) ?_
      intro t ht
      have habs : |t| ≤ 2 * T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hw : (1 : ℝ) / 2 ≤ 1 - |t| / L := by
        have : |t| / L ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
      nlinarith [sq_nonneg (‖F t‖)]
    rw [intervalIntegral.integral_const_mul] at h_inner
    have h_ext : ∫ t in (-2 * T)..(2 * T), (1 - |t| / L) * ‖F t‖ ^ 2 ≤
        ∫ t in (-L)..L, (1 - |t| / L) * ‖F t‖ ^ 2 := by
      have h_eq1 : ∫ t in (-L)..L, (1 - |t| / L) * ‖F t‖ ^ 2 =
          (∫ t in (-L)..(-2 * T), (1 - |t| / L) * ‖F t‖ ^ 2) +
          (∫ t in (-2 * T)..(2 * T), (1 - |t| / L) * ‖F t‖ ^ 2) +
          (∫ t in (2 * T)..L, (1 - |t| / L) * ‖F t‖ ^ 2) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hcontw.intervalIntegrable _ _) (hcontw.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
          (hcontw.intervalIntegrable _ _) (hcontw.intervalIntegrable _ _)]
      have hnn1 : 0 ≤ ∫ t in (-L)..(-2 * T), (1 - |t| / L) * ‖F t‖ ^ 2 := by
        refine intervalIntegral.integral_nonneg (by linarith) ?_
        intro t ht
        have habs : |t| ≤ L := abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩
        have hw : 0 ≤ 1 - |t| / L := by
          have : |t| / L ≤ 1 := (div_le_one hLpos).mpr habs
          linarith
        exact mul_nonneg hw (sq_nonneg _)
      have hnn2 : 0 ≤ ∫ t in (2 * T)..L, (1 - |t| / L) * ‖F t‖ ^ 2 := by
        refine intervalIntegral.integral_nonneg (by linarith) ?_
        intro t ht
        have habs : |t| ≤ L := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        have hw : 0 ≤ 1 - |t| / L := by
          have : |t| / L ≤ 1 := (div_le_one hLpos).mpr habs
          linarith
        exact mul_nonneg hw (sq_nonneg _)
      linarith
    linarith
  have hexpand :
      (∫ t in (-L)..L, (1 - |t| / L) * ‖F t‖ ^ 2) =
      (∑ m ∈ S, ∑ n ∈ S,
        (c m * star (c n) *
          (∫ t in (-L)..L, (((1 - |t| / L) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)))).re) := by
    have hpt : ∀ t : ℝ,
        (1 - |t| / L) * ‖F t‖ ^ 2 =
        ∑ m ∈ S, ∑ n ∈ S,
          (c m * star (c n) *
            ((((1 - |t| / L) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)))).re := by
      intro t
      have hnorm : (‖F t‖ ^ 2 : ℝ) = (F t * star (F t)).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hnorm, hF_eq t, star_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [← Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      have hstar : star (c n * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) =
          star (c n) * Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
        rw [star_mul', Complex.star_def, ← Complex.exp_conj]
        congr 2
        simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hstar]
      have hexpmul :
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        (((1 - |t| / L) : ℝ) : ℂ) *
            (c m * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) *
              (star (c n) * Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))))
          = c m * star (c n) * ((((1 - |t| / L) : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) *
               Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))) := by ring
        _ = c m * star (c n) * ((((1 - |t| / L) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))) := by
            rw [hexpmul]
    simp_rw [hpt]
    rw [intervalIntegral_finset_sum']
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral_finset_sum']
      · refine Finset.sum_congr rfl fun n _ => ?_
        have hint : IntervalIntegrable
            (fun t : ℝ => c m * star (c n) * ((((1 - |t| / L) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))))
            MeasureTheory.volume (-L) L :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have hre := Complex.reCLM.intervalIntegral_comp_comm hint
        have hcm := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume)
          (c m * star (c n))
          (fun t : ℝ => (((1 - |t| / L) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)))
          (a := -L) (b := L)
        simpa [hcm] using hre
      · intro n _
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    · intro m _
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcm_bound : ∀ m ∈ S, ‖c m‖ ≤ 1 / (Y_nat : ℝ) := by
    intro m hm
    have hm1 : Y_nat + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmpos : (Y_nat : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : Y_nat ≤ m)
    simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hYpos hmpos))]
    calc
      ‖β m‖ * (m : ℝ)⁻¹ ≤ 1 * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (hβ m) (by positivity)
      _ = 1 / (m : ℝ) := by ring
      _ ≤ 1 / (Y_nat : ℝ) := one_div_le_one_div_of_le hYpos hmpos
  have hsum_bound :
      (∑ m ∈ S, ∑ n ∈ S,
        (c m * star (c n) *
          (∫ t in (-L)..L, (((1 - |t| / L) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)))).re) ≤
      4 * T / (Y_nat : ℝ) + 16 * (Y_nat : ℝ) / T := by
    have hinner : ∀ m ∈ S,
        (∑ n ∈ S,
          (c m * star (c n) *
            (∫ t in (-L)..L, (((1 - |t| / L) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)))).re) ≤
        4 * T / (Y_nat : ℝ) ^ 2 + 16 / T := by
      intro m hm
      have hterm : ∀ n ∈ S,
          (c m * star (c n) *
            (∫ t in (-L)..L, (((1 - |t| / L) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)))).re ≤
          if n = m then 4 * T / (Y_nat : ℝ) ^ 2 else 4 / (T * ((m : ℝ) - (n : ℝ)) ^ 2) := by
        intro n hn
        rw [fejer_integral_exp L (Real.log (m : ℝ) - Real.log (n : ℝ)) hLpos]
        by_cases hnm : n = m
        · subst hnm
          simp only [sub_self, ↓reduceIte]
          have h1 : (c n * star (c n) * (L : ℂ)).re = ‖c n‖ ^ 2 * L := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              ← Complex.ofReal_mul, Complex.ofReal_re]
          rw [h1]
          have hcn := hcm_bound n hn
          have hsq : ‖c n‖ ^ 2 ≤ (1 / (Y_nat : ℝ)) ^ 2 := by nlinarith [norm_nonneg (c n)]
          have : ‖c n‖ ^ 2 * L ≤ (1 / (Y_nat : ℝ)) ^ 2 * L := mul_le_mul_of_nonneg_right hsq (le_of_lt hLpos)
          have hrew : (1 / (Y_nat : ℝ)) ^ 2 * L = 4 * T / (Y_nat : ℝ) ^ 2 := by
            simp only [L]; ring
          linarith
        · have hmpos : (0 : ℝ) < (m : ℝ) := by
            have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : 0 < m)
          have hnpos : (0 : ℝ) < (n : ℝ) := by
            have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
          have hne_log : Real.log (m : ℝ) - Real.log (n : ℝ) ≠ 0 := by
            intro h
            have hmn : (m : ℝ) = (n : ℝ) := Real.log_injOn_pos hmpos hnpos (sub_eq_zero.mp h)
            exact hnm (by exact_mod_cast hmn.symm)
          simp only [hnm, hne_log, ↓reduceIte]
          have hle_re : (c m * star (c n) *
              (((2 * (1 - Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L)) /
                (L * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)) : ℝ) : ℂ)).re ≤
              ‖c m‖ * ‖c n‖ * |2 * (1 - Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L)) /
                (L * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)| := by
            calc
              _ ≤ ‖c m * star (c n) *
                  (((2 * (1 - Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L)) /
                    (L * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)) : ℝ) : ℂ)‖ := Complex.re_le_norm _
              _ = ‖c m‖ * ‖c n‖ * _ := by
                  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
          have hcos : 0 ≤ 1 - Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L) ∧
              1 - Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L) ≤ 2 := by
            have h1 := Real.neg_one_le_cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L)
            have h2 := Real.cos_le_one ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L)
            exact ⟨by linarith, by linarith⟩
          have hfrac_nn : 0 ≤ 2 * (1 - Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L)) /
              (L * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) :=
            div_nonneg (by linarith) (mul_nonneg (le_of_lt hLpos) (sq_nonneg _))
          rw [abs_of_nonneg hfrac_nn] at hle_re
          have hlog_lb : |(m : ℝ) - (n : ℝ)| / (2 * (Y_nat : ℝ)) ≤
              |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
            apply abs_log_sub_log_ge hYpos
            · exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : Y_nat ≤ m)
            · have := (Finset.mem_Icc.mp hm).2; exact_mod_cast this
            · exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : Y_nat ≤ n)
            · have := (Finset.mem_Icc.mp hn).2; exact_mod_cast this
          have hmn_ne : (m : ℝ) - (n : ℝ) ≠ 0 :=
            sub_ne_zero.mpr (by intro h; exact hnm (by exact_mod_cast h.symm))
          have hmn2_pos : 0 < ((m : ℝ) - (n : ℝ)) ^ 2 := sq_pos_of_ne_zero hmn_ne
          have hsq_lb : ((m : ℝ) - (n : ℝ)) ^ 2 / (4 * (Y_nat : ℝ) ^ 2) ≤
              (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2 := by
            have h1 : (|(m : ℝ) - (n : ℝ)| / (2 * (Y_nat : ℝ))) ^ 2 ≤
                |Real.log (m : ℝ) - Real.log (n : ℝ)| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlog_lb 2
            have h2 : (|(m : ℝ) - (n : ℝ)| / (2 * (Y_nat : ℝ))) ^ 2 =
                ((m : ℝ) - (n : ℝ)) ^ 2 / (4 * (Y_nat : ℝ) ^ 2) := by
              rw [div_pow, sq_abs]; ring
            rwa [h2, sq_abs] at h1
          have hfrac_ub : 2 * (1 - Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L)) /
              (L * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) ≤
              4 * (Y_nat : ℝ) ^ 2 / (T * ((m : ℝ) - (n : ℝ)) ^ 2) := by
            have hnum : 2 * (1 - Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L)) ≤ 4 := by linarith
            have hden_pos : 0 < L * (((m : ℝ) - (n : ℝ)) ^ 2 / (4 * (Y_nat : ℝ) ^ 2)) :=
              mul_pos hLpos (div_pos hmn2_pos (by positivity))
            calc
              2 * (1 - Real.cos ((Real.log (m : ℝ) - Real.log (n : ℝ)) * L)) /
                  (L * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)
                ≤ 4 / (L * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ 4 / (L * (((m : ℝ) - (n : ℝ)) ^ 2 / (4 * (Y_nat : ℝ) ^ 2))) :=
                  div_le_div_of_nonneg_left (by norm_num) hden_pos
                    (mul_le_mul_of_nonneg_left hsq_lb (le_of_lt hLpos))
              _ = 4 * (Y_nat : ℝ) ^ 2 / (T * ((m : ℝ) - (n : ℝ)) ^ 2) := by
                  simp only [L]
                  field_simp [ne_of_gt hT, ne_of_gt hYpos, ne_of_gt hmn2_pos]
          have hcmn : ‖c m‖ * ‖c n‖ ≤ (1 / (Y_nat : ℝ)) * (1 / (Y_nat : ℝ)) :=
            mul_le_mul (hcm_bound m hm) (hcm_bound n hn) (norm_nonneg _) (by positivity)
          calc
            _ ≤ ‖c m‖ * ‖c n‖ * (4 * (Y_nat : ℝ) ^ 2 / (T * ((m : ℝ) - (n : ℝ)) ^ 2)) :=
                le_trans hle_re (mul_le_mul_of_nonneg_left hfrac_ub (by positivity))
            _ ≤ (1 / (Y_nat : ℝ)) * (1 / (Y_nat : ℝ)) *
                (4 * (Y_nat : ℝ) ^ 2 / (T * ((m : ℝ) - (n : ℝ)) ^ 2)) :=
                mul_le_mul_of_nonneg_right hcmn (by positivity)
            _ = 4 / (T * ((m : ℝ) - (n : ℝ)) ^ 2) := by
                field_simp [ne_of_gt hYpos, ne_of_gt hT, ne_of_gt hmn2_pos]
      have hsplit_sum :
          ∑ n ∈ S, (if n = m then 4 * T / (Y_nat : ℝ) ^ 2 else 4 / (T * ((m : ℝ) - (n : ℝ)) ^ 2)) =
          4 * T / (Y_nat : ℝ) ^ 2 + ∑ n ∈ S.erase m, 4 / (T * ((m : ℝ) - (n : ℝ)) ^ 2) := by
        rw [← Finset.add_sum_erase S _ hm]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun n hn => ?_
        simp [(Finset.mem_erase.mp hn).1]
      have hoff : ∑ n ∈ S.erase m, 4 / (T * ((m : ℝ) - (n : ℝ)) ^ 2) ≤ 16 / T := by
        have hsplit_er : S.erase m =
            (S.filter (fun n => n < m)) ∪ (S.filter (fun n => m < n)) := by
          ext n
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hne, hnS⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨hnS, hlt⟩
            · exact Or.inr ⟨hnS, hgt⟩
          · rintro (⟨hnS, hlt⟩ | ⟨hnS, hgt⟩)
            · exact ⟨ne_of_lt hlt, hnS⟩
            · exact ⟨ne_of_gt hgt, hnS⟩
        have hdisj : Disjoint (S.filter (fun n => n < m)) (S.filter (fun n => m < n)) := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        rw [hsplit_er, Finset.sum_union hdisj]
        have h1 : ∑ n ∈ S.filter (fun n => n < m), 4 / (T * ((m : ℝ) - (n : ℝ)) ^ 2) ≤ 8 / T := by
          have hbij : ∑ n ∈ S.filter (fun n => n < m), 4 / (T * ((m : ℝ) - (n : ℝ)) ^ 2) =
              ∑ j ∈ (S.filter (fun n => n < m)).image (fun n => m - n),
                (4 / T) * (1 / (j : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun n hn => ?_
              have hlt : n < m := (Finset.mem_filter.mp hn).2
              rw [Nat.cast_sub (le_of_lt hlt)]
              field_simp
            · intro a ha b hb hab
              dsimp only at hab
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega
          have hsub1 : (S.filter (fun n => n < m)).image (fun n => m - n) ⊆ Finset.Icc 1 Y_nat := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
            have hnS := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have hlt := (Finset.mem_filter.mp hn).2
            have hmS := Finset.mem_Icc.mp hm
            rw [Finset.mem_Icc]
            omega
          have hmap : ∑ j ∈ (S.filter (fun n => n < m)).image (fun n => m - n),
                (4 / T) * (1 / (j : ℝ) ^ 2) ≤
              ∑ j ∈ Finset.Icc 1 Y_nat, (4 / T) * (1 / (j : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
          rw [← Finset.mul_sum, ← Finset.mul_sum] at hmap
          have hle2 := sum_inv_sq_le_two Y_nat
          have hmul := mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ 4 / T)
          have hmul8 : (4 / T) * 2 = 8 / T := by ring
          rw [hbij, ← Finset.mul_sum]
          exact le_trans hmap (le_trans hmul (le_of_eq hmul8))
        have h2 : ∑ n ∈ S.filter (fun n => m < n), 4 / (T * ((m : ℝ) - (n : ℝ)) ^ 2) ≤ 8 / T := by
          have hbij : ∑ n ∈ S.filter (fun n => m < n), 4 / (T * ((m : ℝ) - (n : ℝ)) ^ 2) =
              ∑ j ∈ (S.filter (fun n => m < n)).image (fun n => n - m),
                (4 / T) * (1 / (j : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun n hn => ?_
              have hlt : m < n := (Finset.mem_filter.mp hn).2
              rw [Nat.cast_sub (le_of_lt hlt)]
              have : ((n : ℝ) - (m : ℝ)) ^ 2 = ((m : ℝ) - (n : ℝ)) ^ 2 := by ring
              rw [this]
              field_simp
            · intro a ha b hb hab
              dsimp only at hab
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega
          have hsub2 : (S.filter (fun n => m < n)).image (fun n => n - m) ⊆ Finset.Icc 1 Y_nat := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
            have hnS := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have hlt := (Finset.mem_filter.mp hn).2
            have hmS := Finset.mem_Icc.mp hm
            rw [Finset.mem_Icc]
            omega
          have hmap : ∑ j ∈ (S.filter (fun n => m < n)).image (fun n => n - m),
                (4 / T) * (1 / (j : ℝ) ^ 2) ≤
              ∑ j ∈ Finset.Icc 1 Y_nat, (4 / T) * (1 / (j : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
          rw [← Finset.mul_sum, ← Finset.mul_sum] at hmap
          have hle2 := sum_inv_sq_le_two Y_nat
          have hmul := mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ 4 / T)
          have hmul8 : (4 / T) * 2 = 8 / T := by ring
          rw [hbij, ← Finset.mul_sum]
          exact le_trans hmap (le_trans hmul (le_of_eq hmul8))
        have h16 : 8 / T + 8 / T = 16 / T := by ring
        linarith only [h1, h2, h16]
      have hsum_le := Finset.sum_le_sum hterm
      linarith only [hsum_le, hsplit_sum, hoff]
    have hcardS : (S.card : ℝ) = (Y_nat : ℝ) := by
      have hc : S.card = Y_nat := by
        simp only [S, Nat.card_Icc]
        omega
      exact_mod_cast hc
    calc
      ∑ m ∈ S, _ ≤ ∑ _m ∈ S, (4 * T / (Y_nat : ℝ) ^ 2 + 16 / T) := Finset.sum_le_sum hinner
      _ = (S.card : ℝ) * (4 * T / (Y_nat : ℝ) ^ 2 + 16 / T) := by simp; ring
      _ = (Y_nat : ℝ) * (4 * T / (Y_nat : ℝ) ^ 2 + 16 / T) := by rw [hcardS]
      _ = 4 * T / (Y_nat : ℝ) + 16 * (Y_nat : ℝ) / T := by
          field_simp [ne_of_gt hYpos, ne_of_gt hT]
  have h2e : 2 * (4 * T / (Y_nat : ℝ) + 16 * (Y_nat : ℝ) / T) =
      8 * T / (Y_nat : ℝ) + 32 * (Y_nat : ℝ) / T := by ring
  linarith only [hstep1, hstep2, hexpand, hsum_bound, h2e]

set_option maxHeartbeats 800000 in
private lemma midpoint_error_bound (Y_nat : ℕ) (hYnat : 2 ≤ Y_nat) (θ : ℝ) (hθ : θ ≠ 0) :
    let g : ℝ → ℂ := fun x => Complex.exp (-(1 + Complex.I * (θ : ℂ)) * (Real.log x : ℂ))
    ‖∑ m ∈ Finset.Icc (Y_nat + 1) (2 * Y_nat), g (m : ℝ)‖ ≤
      2 / |θ| + (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 2 := by
  intro g
  have hYpos : (0 : ℝ) < (Y_nat : ℝ) := by exact_mod_cast (by omega : 0 < Y_nat)
  let z : ℂ := -(1 + Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ ≤ 1 + |θ| := by
    calc
      ‖z‖ = ‖(1 : ℂ) + Complex.I * (θ : ℂ)‖ := norm_neg _
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (θ : ℂ)‖ := norm_add_le _ _
      _ = 1 + |θ| := by simp
  have hz1_norm : ‖z - 1‖ ≤ 2 + |θ| := by
    calc
      ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + |θ| + 1 := by linarith [norm_one (α := ℂ)]
      _ = 2 + |θ| := by ring
  have hg_norm : ∀ x : ℝ, 0 < x → ‖g x‖ = x⁻¹ := by
    intro x hx
    rw [Complex.norm_exp, re_neg_one_add_I_mul_ofReal, Real.exp_neg, Real.exp_log hx]
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (z * ((x⁻¹ : ℝ) : ℂ) * g x) x := by
    intro x hx
    have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
      (Real.hasDerivAt_log (ne_of_gt hx)).ofReal_comp
    have hmul : HasDerivAt (fun t : ℝ => z * (Real.log t : ℂ)) (z * ((x⁻¹ : ℝ) : ℂ)) x :=
      hlog.const_mul z
    simpa [g, z, mul_comm, mul_left_comm, mul_assoc] using hmul.cexp
  have hg_deriv2 : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => z * ((t⁻¹ : ℝ) : ℂ) * g t)
        (z * (z - 1) * (((x ^ 2)⁻¹ : ℝ) : ℂ) * g x) x := by
    intro x hx
    have hcinv : HasDerivAt (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) (((-(x ^ 2)⁻¹ : ℝ) : ℂ)) x :=
      (hasDerivAt_inv (ne_of_gt hx)).ofReal_comp
    have hprod := (hcinv.const_mul z).mul (hg_deriv x hx)
    convert hprod using 1
    push_cast
    field_simp [ne_of_gt hx]
    ring
  have hcell : ∀ m ∈ Finset.Icc (Y_nat + 1) (2 * Y_nat),
      ‖g (m : ℝ) - ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), g x‖ ≤
        (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3 := by
    intro m hm
    have hm1 : Y_nat + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmY : (Y_nat : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
    have hcont : ContinuousOn g (Set.uIcc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact (hg_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hsym : (∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), g x) - g (m : ℝ) =
        ∫ u in (0 : ℝ)..(1 / 2), (g ((m : ℝ) + u) + g ((m : ℝ) - u) - 2 * g (m : ℝ)) := by
      have hsp : ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), g x =
          (∫ x in ((m : ℝ) - 1 / 2)..(m : ℝ), g x) +
          (∫ x in (m : ℝ)..((m : ℝ) + 1 / 2), g x) := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
        · exact (hcont.mono (by
            rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
            intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable
        · exact (hcont.mono (by
            rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
            intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable
      have hright : ∫ x in (m : ℝ)..((m : ℝ) + 1 / 2), g x =
          ∫ u in (0 : ℝ)..(1 / 2), g ((m : ℝ) + u) := by
        simp
      have hleft : ∫ x in ((m : ℝ) - 1 / 2)..(m : ℝ), g x =
          ∫ u in (0 : ℝ)..(1 / 2), g ((m : ℝ) - u) := by
        simp
      have hconst : g (m : ℝ) = ∫ _u in (0 : ℝ)..(1 / 2), (2 * g (m : ℝ)) := by
        rw [intervalIntegral.integral_const, Complex.real_smul]
        norm_num
        ring
      have hcont_p : ContinuousOn (fun u : ℝ => g ((m : ℝ) + u)) (Set.uIcc 0 (1 / 2)) := by
        refine hcont.comp (continuous_const.add continuous_id).continuousOn ?_
        intro u hu
        rw [Set.uIcc_of_le (by norm_num)] at hu
        rw [Set.uIcc_of_le (by linarith)]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hcont_m : ContinuousOn (fun u : ℝ => g ((m : ℝ) - u)) (Set.uIcc 0 (1 / 2)) := by
        refine hcont.comp (continuous_const.sub continuous_id).continuousOn ?_
        intro u hu
        rw [Set.uIcc_of_le (by norm_num)] at hu
        rw [Set.uIcc_of_le (by linarith)]
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [hsp, hleft, hright]
      nth_rw 1 [hconst]
      rw [← intervalIntegral.integral_add hcont_m.intervalIntegrable hcont_p.intervalIntegrable,
        ← intervalIntegral.integral_sub
          (hcont_m.intervalIntegrable.add hcont_p.intervalIntegrable)
          continuousOn_const.intervalIntegrable]
      refine intervalIntegral.integral_congr fun u _ => by ring
    have hpt_bound : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖g ((m : ℝ) + u) + g ((m : ℝ) - u) - 2 * g (m : ℝ)‖ ≤ 2 * (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3 := by
      intro u hu
      have hcp : ContinuousOn
          (fun s : ℝ => z * ((((m : ℝ) + s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) + s)) (Set.uIcc 0 u) := by
        intro s hs
        rw [Set.uIcc_of_le hu.1] at hs
        have hpos : 0 < (m : ℝ) + s := by linarith [hs.1]
        have h1 : ContinuousAt (fun t : ℝ => z * ((t⁻¹ : ℝ) : ℂ) * g t) ((m : ℝ) + s) :=
          (hg_deriv2 ((m : ℝ) + s) hpos).continuousAt
        exact (h1.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
      have hcm : ContinuousOn
          (fun s : ℝ => z * ((((m : ℝ) - s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) - s)) (Set.uIcc 0 u) := by
        intro s hs
        rw [Set.uIcc_of_le hu.1] at hs
        have hpos : 0 < (m : ℝ) - s := by linarith [hs.2, hu.2]
        have h1 : ContinuousAt (fun t : ℝ => z * ((t⁻¹ : ℝ) : ℂ) * g t) ((m : ℝ) - s) :=
          (hg_deriv2 ((m : ℝ) - s) hpos).continuousAt
        exact (h1.comp (continuousAt_const.sub continuousAt_id)).continuousWithinAt
      have hdiff1 : g ((m : ℝ) + u) - g (m : ℝ) =
          ∫ s in (0 : ℝ)..u, z * ((((m : ℝ) + s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) + s) := by
        have hd : ∀ s ∈ Set.uIcc 0 u, HasDerivAt (fun t : ℝ => g ((m : ℝ) + t))
            (z * ((((m : ℝ) + s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) + s)) s := by
          intro s hs
          rw [Set.uIcc_of_le hu.1] at hs
          have hpos : 0 < (m : ℝ) + s := by linarith [hs.1]
          have hadd : HasDerivAt (fun t : ℝ => (m : ℝ) + t) 1 s := by
            simpa using (hasDerivAt_id s).const_add (m : ℝ)
          have hc := HasDerivAt.scomp s (hg_deriv ((m : ℝ) + s) hpos) hadd
          rw [one_smul] at hc
          exact hc
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcp.intervalIntegrable).symm
      have hdiff2 : g (m : ℝ) - g ((m : ℝ) - u) =
          ∫ s in (0 : ℝ)..u, z * ((((m : ℝ) - s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) - s) := by
        have hd : ∀ s ∈ Set.uIcc 0 u, HasDerivAt (fun t : ℝ => -g ((m : ℝ) - t))
            (z * ((((m : ℝ) - s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) - s)) s := by
          intro s hs
          rw [Set.uIcc_of_le hu.1] at hs
          have hpos : 0 < (m : ℝ) - s := by linarith [hs.2, hu.2]
          have hsub : HasDerivAt (fun t : ℝ => (m : ℝ) - t) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub (m : ℝ)
          have hc := (HasDerivAt.scomp s (hg_deriv ((m : ℝ) - s) hpos) hsub).neg
          rw [neg_one_smul, neg_neg] at hc
          exact hc
        have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcm.intervalIntegrable
        have hsimp : -g ((m : ℝ) - u) - -g ((m : ℝ) - 0) = g (m : ℝ) - g ((m : ℝ) - u) := by
          simp; ring
        rw [hsimp] at hres
        exact hres.symm
      have hcomb : g ((m : ℝ) + u) + g ((m : ℝ) - u) - 2 * g (m : ℝ) =
          ∫ s in (0 : ℝ)..u,
            (z * ((((m : ℝ) + s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) + s) -
             z * ((((m : ℝ) - s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) - s)) := by
        have h1 : g ((m : ℝ) + u) + g ((m : ℝ) - u) - 2 * g (m : ℝ) =
            (g ((m : ℝ) + u) - g (m : ℝ)) - (g (m : ℝ) - g ((m : ℝ) - u)) := by ring
        rw [h1, hdiff1, hdiff2, ← intervalIntegral.integral_sub
          hcp.intervalIntegrable hcm.intervalIntegrable]
      rw [hcomb]
      have hmv : ∀ s ∈ Set.Icc (0 : ℝ) u,
          ‖z * ((((m : ℝ) + s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) + s) -
           z * ((((m : ℝ) - s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) - s)‖ ≤
          2 * (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3 := by
        intro s hs
        have hbound_d2 : ∀ w ∈ Set.Icc ((m : ℝ) - s) ((m : ℝ) + s),
            ‖z * (z - 1) * (((w ^ 2)⁻¹ : ℝ) : ℂ) * g w‖ ≤ (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3 := by
          intro w hw
          have hwY : (Y_nat : ℝ) ≤ w := by linarith [hw.1, hs.2, hu.2]
          have hwpos : 0 < w := lt_of_lt_of_le hYpos hwY
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (pow_pos hwpos 2)), hg_norm w hwpos]
          have hw3 : (w ^ 2)⁻¹ * w⁻¹ ≤ ((Y_nat : ℝ) ^ 3)⁻¹ := by
            have : (w ^ 2)⁻¹ * w⁻¹ = (w ^ 3)⁻¹ := by field_simp [ne_of_gt hwpos]
            rw [this]
            exact inv_anti₀ (pow_pos hYpos 3) (pow_le_pow_left₀ (le_of_lt hYpos) hwY 3)
          have hzprod : ‖z‖ * ‖z - 1‖ ≤ (2 + |θ|) ^ 2 := by
            nlinarith [norm_nonneg z, norm_nonneg (z - 1), abs_nonneg θ]
          calc
            ‖z‖ * ‖z - 1‖ * (w ^ 2)⁻¹ * w⁻¹
              = (‖z‖ * ‖z - 1‖) * ((w ^ 2)⁻¹ * w⁻¹) := by ring
            _ ≤ (2 + |θ|) ^ 2 * ((Y_nat : ℝ) ^ 3)⁻¹ :=
                mul_le_mul hzprod hw3 (by positivity) (by positivity)
            _ = (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3 := by ring
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun t : ℝ => z * ((t⁻¹ : ℝ) : ℂ) * g t)
          (f' := fun t : ℝ => z * (z - 1) * (((t ^ 2)⁻¹ : ℝ) : ℂ) * g t)
          (s := Set.Icc ((m : ℝ) - s) ((m : ℝ) + s))
          (C := (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3)
          (fun w hw => (hg_deriv2 w (by linarith [hw.1, hs.2, hu.2])).hasDerivWithinAt)
          hbound_d2 (convex_Icc _ _)
          ⟨le_refl _, by linarith [hs.1]⟩ ⟨by linarith [hs.1], le_refl _⟩
        have hdist : ‖((m : ℝ) + s) - ((m : ℝ) - s)‖ ≤ 2 := by
          rw [show ((m : ℝ) + s) - ((m : ℝ) - s) = 2 * s by ring, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2, hu.2]
        calc
          _ ≤ ((2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3) * ‖((m : ℝ) + s) - ((m : ℝ) - s)‖ := hmvt
          _ ≤ ((2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3) * 2 :=
              mul_le_mul_of_nonneg_left hdist (by positivity)
          _ = 2 * (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3 := by ring
      have hint_b := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := u) (C := 2 * (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3)
        (f := fun s : ℝ =>
          z * ((((m : ℝ) + s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) + s) -
          z * ((((m : ℝ) - s)⁻¹ : ℝ) : ℂ) * g ((m : ℝ) - s))
        (fun s hs => by
          rw [Set.uIoc_of_le hu.1] at hs
          exact hmv s ⟨le_of_lt hs.1, hs.2⟩)
      have hub : |u - 0| ≤ 1 := by
        rw [sub_zero, abs_of_nonneg hu.1]; linarith [hu.2]
      calc
        _ ≤ (2 * (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3) * |u - 0| := hint_b
        _ ≤ (2 * (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3) * 1 := mul_le_mul_of_nonneg_left hub (by positivity)
        _ = 2 * (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3 := by ring
    rw [norm_sub_rev, hsym]
    have hfin := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1 / 2) (C := 2 * (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3)
      (f := fun u : ℝ => g ((m : ℝ) + u) + g ((m : ℝ) - u) - 2 * g (m : ℝ))
      (fun u hu => by
        rw [Set.uIoc_of_le (by norm_num)] at hu
        exact hpt_bound u ⟨le_of_lt hu.1, hu.2⟩)
    calc
      _ ≤ (2 * (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3) * |(1 / 2 : ℝ) - 0| := hfin
      _ = (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3 := by norm_num; ring
  have htel : ∑ m ∈ Finset.Icc (Y_nat + 1) (2 * Y_nat),
      ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), g x =
      ∫ x in ((Y_nat : ℝ) + 1 / 2)..(2 * (Y_nat : ℝ) + 1 / 2), g x := by
    have hrec : ∀ n : ℕ,
        ∑ m ∈ Finset.Icc (Y_nat + 1) (Y_nat + n),
          ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), g x =
        ∫ x in ((Y_nat : ℝ) + 1 / 2)..((Y_nat : ℝ) + (n : ℝ) + 1 / 2), g x := by
      intro n
      induction n with
      | zero =>
        have hempty : Finset.Icc (Y_nat + 1) (Y_nat + 0) = ∅ := by
          ext x; simp
        rw [hempty, Finset.sum_empty]
        simp
      | succ k ih =>
        have hsp : Finset.Icc (Y_nat + 1) (Y_nat + (k + 1)) =
            insert (Y_nat + (k + 1)) (Finset.Icc (Y_nat + 1) (Y_nat + k)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ih, add_comm]
        have hcast1 : ((Y_nat + (k + 1) : ℕ) : ℝ) - 1 / 2 = (Y_nat : ℝ) + (k : ℝ) + 1 / 2 := by
          push_cast; ring
        have hcast2 : ((Y_nat + (k + 1) : ℕ) : ℝ) + 1 / 2 = (Y_nat : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 / 2 := by
          push_cast; ring
        rw [hcast1, hcast2]
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine ContinuousOn.intervalIntegrable fun x hx => ?_
          rw [Set.uIcc_of_le (by linarith)] at hx
          exact (hg_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · refine ContinuousOn.intervalIntegrable fun x hx => ?_
          rw [Set.uIcc_of_le (by linarith)] at hx
          exact (hg_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
    have h2Y : 2 * Y_nat = Y_nat + Y_nat := by omega
    rw [h2Y, hrec Y_nat]
    have : (Y_nat : ℝ) + (Y_nat : ℝ) + 1 / 2 = 2 * (Y_nat : ℝ) + 1 / 2 := by ring
    rw [this]
  have hint_exact : ‖∫ x in ((Y_nat : ℝ) + 1 / 2)..(2 * (Y_nat : ℝ) + 1 / 2), g x‖ ≤ 2 / |θ| := by
    let H : ℝ → ℂ := fun x =>
      Complex.exp (-Complex.I * (θ : ℂ) * (Real.log x : ℂ)) / (-Complex.I * (θ : ℂ))
    have hden_ne : (-Complex.I * (θ : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hθ)
    have hH : ∀ x ∈ Set.uIcc ((Y_nat : ℝ) + 1 / 2) (2 * (Y_nat : ℝ) + 1 / 2), HasDerivAt H (g x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hxpos : 0 < x := by linarith [hx.1]
      have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
        (Real.hasDerivAt_log (ne_of_gt hxpos)).ofReal_comp
      have hexp := (hlog.const_mul (-Complex.I * (θ : ℂ))).cexp
      have hd := hexp.div_const (-Complex.I * (θ : ℂ))
      convert hd using 1
      have hgx : g x = ((x⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (Real.log x : ℂ)) := by
        simp only [g]
        have hs : -(1 + Complex.I * (θ : ℂ)) * (Real.log x : ℂ) =
            ((-Real.log x : ℝ) : ℂ) + (-Complex.I * (θ : ℂ) * (Real.log x : ℂ)) := by
          push_cast; ring
        rw [hs, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hxpos]
      rw [hgx]
      have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
      field_simp [hden_ne, hθc]
    have hi : IntervalIntegrable g MeasureTheory.volume
        ((Y_nat : ℝ) + 1 / 2) (2 * (Y_nat : ℝ) + 1 / 2) := by
      refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact (hg_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH hi]
    simp only [H]
    rw [← sub_div, norm_div]
    have hnum : ‖Complex.exp (-Complex.I * (θ : ℂ) * (Real.log (2 * (Y_nat : ℝ) + 1 / 2) : ℂ)) -
        Complex.exp (-Complex.I * (θ : ℂ) * (Real.log ((Y_nat : ℝ) + 1 / 2) : ℂ))‖ ≤ 2 := by
      have hn1 : ‖Complex.exp (-Complex.I * (θ : ℂ) * (Real.log (2 * (Y_nat : ℝ) + 1 / 2) : ℂ))‖ = 1 := by
        have hrew : -Complex.I * (θ : ℂ) * (Real.log (2 * (Y_nat : ℝ) + 1 / 2) : ℂ) =
            Complex.I * ((-θ * Real.log (2 * (Y_nat : ℝ) + 1 / 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hrew, Complex.norm_exp_I_mul_ofReal]
      have hn2 : ‖Complex.exp (-Complex.I * (θ : ℂ) * (Real.log ((Y_nat : ℝ) + 1 / 2) : ℂ))‖ = 1 := by
        have hrew : -Complex.I * (θ : ℂ) * (Real.log ((Y_nat : ℝ) + 1 / 2) : ℂ) =
            Complex.I * ((-θ * Real.log ((Y_nat : ℝ) + 1 / 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hrew, Complex.norm_exp_I_mul_ofReal]
      calc
        _ ≤ _ + _ := norm_sub_le _ _
        _ = 2 := by rw [hn1, hn2]; norm_num
    have hdn : ‖-Complex.I * (θ : ℂ)‖ = |θ| := by simp
    rw [hdn]
    exact div_le_div_of_nonneg_right hnum (abs_nonneg θ)
  have hcard : ((Finset.Icc (Y_nat + 1) (2 * Y_nat)).card : ℝ) = (Y_nat : ℝ) := by
    have : (Finset.Icc (Y_nat + 1) (2 * Y_nat)).card = Y_nat := by
      simp [Nat.card_Icc]; omega
    exact_mod_cast this
  calc
    ‖∑ m ∈ Finset.Icc (Y_nat + 1) (2 * Y_nat), g (m : ℝ)‖
      = ‖(∑ m ∈ Finset.Icc (Y_nat + 1) (2 * Y_nat),
          (g (m : ℝ) - ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), g x)) +
          ∫ x in ((Y_nat : ℝ) + 1 / 2)..(2 * (Y_nat : ℝ) + 1 / 2), g x‖ := by
          rw [Finset.sum_sub_distrib, htel, sub_add_cancel]
    _ ≤ ‖∑ m ∈ Finset.Icc (Y_nat + 1) (2 * Y_nat),
          (g (m : ℝ) - ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), g x)‖ +
        ‖∫ x in ((Y_nat : ℝ) + 1 / 2)..(2 * (Y_nat : ℝ) + 1 / 2), g x‖ := norm_add_le _ _
    _ ≤ (∑ m ∈ Finset.Icc (Y_nat + 1) (2 * Y_nat),
          ‖g (m : ℝ) - ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), g x‖) + 2 / |θ| := by
          exact add_le_add (norm_sum_le _ _) hint_exact
    _ ≤ (∑ _m ∈ Finset.Icc (Y_nat + 1) (2 * Y_nat), (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 3) + 2 / |θ| := by
          exact add_le_add (Finset.sum_le_sum hcell) (le_refl _)
    _ = 2 / |θ| + (2 + |θ|) ^ 2 / (Y_nat : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          field_simp [ne_of_gt hYpos]
          ring

set_option maxHeartbeats 800000 in
private lemma lhs_pointwise_lb (k : ℕ) (hk20 : 20 ≤ k) (lam : ℝ) (hlam_pos : 0 < lam)
    (y : ℝ) (hy : y ∈ Set.Icc ((k ^ 16 : ℕ) : ℝ) (3 / 2 * ((k ^ 16 : ℕ) : ℝ))) :
    let Y : ℝ := ((k ^ 16 : ℕ) : ℝ)
    let h1 : ℝ := ((k ^ 8 : ℕ) : ℝ)
    let h2 : ℝ := ((k ^ 10 : ℕ) : ℝ)
    let ω : ℝ := 20 * (k : ℝ) ^ 6
    let α : ℕ → ℂ := fun m => (lam : ℂ) *
      if Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y then
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))
      else 0
    lam ^ 2 / 4 ≤
      ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
          if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h1 then α m else 0) -
       (1 / (h2 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
          if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h2 then α m else 0)‖ ^ 2 := by
  intro Y h1 h2 ω α
  have hk_real : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk20
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hY_eq : Y = (k : ℝ) ^ 16 := by simp [Y]
  have hh1_eq : h1 = (k : ℝ) ^ 8 := by simp [h1]
  have hh2_eq : h2 = (k : ℝ) ^ 10 := by simp [h2]
  have hYpos : 0 < Y := by rw [hY_eq]; positivity
  have hh1pos : 0 < h1 := by rw [hh1_eq]; positivity
  have hh2pos : 0 < h2 := by rw [hh2_eq]; positivity
  have hωpos : 0 < ω := by positivity
  have hh1h2 : h1 ≤ h2 := by rw [hh1_eq, hh2_eq]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hfloor2Y : Nat.floor (2 * Y) = 2 * k ^ 16 := by
    have : 2 * Y = ((2 * k ^ 16 : ℕ) : ℝ) := by push_cast [Y]; ring
    rw [this, Nat.floor_natCast]
  have hypos : 0 < y := lt_of_lt_of_le hYpos hy.1
  let a : ℕ := Nat.floor y
  have ha_le : (a : ℝ) ≤ y := Nat.floor_le (le_of_lt hypos)
  have hy_lt : y < (a : ℝ) + 1 := Nat.lt_floor_add_one y
  have ha_geY : k ^ 16 ≤ a := Nat.le_floor hy.1
  have ha_geY_real : Y ≤ (a : ℝ) := by
    change ((k ^ 16 : ℕ) : ℝ) ≤ (a : ℝ)
    exact_mod_cast ha_geY
  have ha_le32 : (a : ℝ) ≤ 3 / 2 * Y := le_trans ha_le hy.2
  have hh2_room : (a : ℝ) + h2 ≤ 2 * Y := by
    have hh2_le_half : h2 ≤ Y / 2 := by
      rw [hh2_eq, hY_eq]
      have h2k : (2 : ℝ) ≤ (k : ℝ) ^ 6 := by
        calc (2 : ℝ) ≤ (k : ℝ) ^ 1 := by simpa using (by linarith : (2 : ℝ) ≤ (k : ℝ))
          _ ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by omega)
      have : 2 * (k : ℝ) ^ 10 ≤ (k : ℝ) ^ 16 := by
        calc 2 * (k : ℝ) ^ 10 ≤ (k : ℝ) ^ 6 * (k : ℝ) ^ 10 :=
              mul_le_mul_of_nonneg_right h2k (by positivity)
          _ = (k : ℝ) ^ 16 := by ring
      linarith
    linarith
  have hsum_Icc : ∀ (hn : ℕ), (hn : ℝ) ≤ h2 →
      (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
        if y < (m : ℝ) ∧ (m : ℝ) ≤ y + (hn : ℝ) then α m else 0) =
      (lam : ℂ) * ∑ m ∈ Finset.Icc (a + 1) (a + hn),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ)) := by
    intro hn hhn
    rw [hfloor2Y]
    have hsub : Finset.Icc (a + 1) (a + hn) ⊆ Finset.range (2 * k ^ 16 + 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      have hmle : (m : ℝ) ≤ 2 * Y := by
        have : (m : ℝ) ≤ (a : ℝ) + (hn : ℝ) := by exact_mod_cast hm.2
        linarith
      have : m ≤ 2 * k ^ 16 := by
        have h2 : (m : ℝ) ≤ ((2 * k ^ 16 : ℕ) : ℝ) := by
          push_cast; simpa [Y] using hmle
        exact_mod_cast h2
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_Icc.mp hm
      have hcond1 : y < (m : ℝ) := by
        have : (a : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm'.1
        linarith
      have hcond2 : (m : ℝ) ≤ y + (hn : ℝ) := by
        have : (m : ℝ) ≤ (a : ℝ) + (hn : ℝ) := by exact_mod_cast hm'.2
        linarith
      have hcondY : Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
        have hmle : (m : ℝ) ≤ (a : ℝ) + (hn : ℝ) := by exact_mod_cast hm'.2
        exact ⟨by linarith [hy.1], by linarith⟩
      simp [α, hcond1, hcond2, hcondY]
    · intro m _ hmnot
      rw [Finset.mem_Icc] at hmnot
      have hnot : ¬ (y < (m : ℝ) ∧ (m : ℝ) ≤ y + (hn : ℝ)) := by
        rintro ⟨h1m, h2m⟩
        apply hmnot
        constructor
        · have : a < m := by
            by_contra h
            push Not at h
            have : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
            linarith
          omega
        · have hlt : (m : ℝ) < ((a + hn + 1 : ℕ) : ℝ) := by push_cast; linarith
          have : m < a + hn + 1 := by exact_mod_cast hlt
          omega
      simp [hnot]
  have hmean1_close :
      ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
          Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))) -
        Complex.exp (Complex.I * ((ω * Real.log y : ℝ) : ℂ))‖ ≤ 1 / 20 := by
    have hcard1 : ((Finset.Icc (a + 1) (a + k ^ 8)).card : ℂ) = (h1 : ℂ) := by
      have : (Finset.Icc (a + 1) (a + k ^ 8)).card = k ^ 8 := by simp [Nat.card_Icc]
      rw [this]; simp [h1]
    have hhh1_ne : (h1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh1pos)
    have hrew :
        (1 / (h1 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
          Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))) -
        Complex.exp (Complex.I * ((ω * Real.log y : ℝ) : ℂ)) =
        (1 / (h1 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
          (Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ)) -
           Complex.exp (Complex.I * ((ω * Real.log y : ℝ) : ℂ)))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard1, mul_sub]
      field_simp [hhh1_ne]
    rw [hrew, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh1pos]
    have hterm : ∀ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
        ‖Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ)) -
         Complex.exp (Complex.I * ((ω * Real.log y : ℝ) : ℂ))‖ ≤ 1 / 20 := by
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      have hmy : y ≤ (m : ℝ) := by
        have : (a : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm'.1
        linarith
      have hmle : (m : ℝ) - y ≤ h1 := by
        have : (m : ℝ) ≤ (a : ℝ) + h1 := by
          have : (m : ℝ) ≤ ((a + k ^ 8 : ℕ) : ℝ) := by exact_mod_cast hm'.2
          simpa [h1] using this
        linarith
      have hlog_le : Real.log (m : ℝ) - Real.log y ≤ h1 / Y := by
        have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hypos hmy
        rw [← Real.log_div (ne_of_gt hmpos) (ne_of_gt hypos)]
        have h1' := Real.log_le_sub_one_of_pos (div_pos hmpos hypos)
        have h2' : (m : ℝ) / y - 1 = ((m : ℝ) - y) / y := by field_simp [ne_of_gt hypos]
        rw [h2'] at h1'
        have h3' : ((m : ℝ) - y) / y ≤ h1 / Y := by
          calc ((m : ℝ) - y) / y ≤ h1 / y := div_le_div_of_nonneg_right hmle (le_of_lt hypos)
            _ ≤ h1 / Y := div_le_div_of_nonneg_left (le_of_lt hh1pos) hYpos hy.1
        linarith
      have hlog_nn : 0 ≤ Real.log (m : ℝ) - Real.log y :=
        sub_nonneg.mpr (Real.log_le_log hypos hmy)
      have hdiff := norm_exp_I_sub_le (ω * Real.log (m : ℝ)) (ω * Real.log y)
      have habs : |ω * Real.log (m : ℝ) - ω * Real.log y| ≤ 1 / 20 := by
        rw [← mul_sub, abs_mul, abs_of_pos hωpos, abs_of_nonneg hlog_nn]
        have hωh1 : ω * (h1 / Y) = 20 / (k : ℝ) ^ 2 := by
          simp only [ω, hh1_eq, hY_eq]
          field_simp [ne_of_gt hk_pos]
        have hk2 : (20 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 20 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        calc ω * (Real.log (m : ℝ) - Real.log y) ≤ ω * (h1 / Y) :=
              mul_le_mul_of_nonneg_left hlog_le (le_of_lt hωpos)
          _ = 20 / (k : ℝ) ^ 2 := hωh1
          _ ≤ 1 / 20 := hk2
      linarith
    calc
      h1⁻¹ * ‖∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8), _‖
        ≤ h1⁻¹ * ∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8), ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ h1⁻¹ * ∑ _m ∈ Finset.Icc (a + 1) (a + k ^ 8), (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = 1 / 20 := by
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          have : a + k ^ 8 + 1 - (a + 1) = k ^ 8 := by omega
          rw [this]
          change h1⁻¹ * (h1 * (1 / 20)) = 1 / 20
          field_simp [ne_of_gt hh1pos]
  have hmean1_lb : 19 / 20 ≤
      ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
          Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ)))‖ := by
    have h1' : ‖Complex.exp (Complex.I * ((ω * Real.log y : ℝ) : ℂ))‖ = 1 :=
      Complex.norm_exp_I_mul_ofReal _
    have htri := norm_sub_norm_le
      (Complex.exp (Complex.I * ((ω * Real.log y : ℝ) : ℂ)))
      ((1 / (h1 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
          Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))))
    rw [h1', norm_sub_rev] at htri
    linarith
  have hmean2_ub :
      ‖(1 / (h2 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
          Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ)))‖ ≤ 1 / 4 := by
    let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * ((ω * Real.log x : ℝ) : ℂ))
    have he_cont : ∀ x : ℝ, 0 < x → ContinuousAt e x := by
      intro x hx
      have hlog : ContinuousAt Real.log x := Real.continuousAt_log (ne_of_gt hx)
      have h1' : ContinuousAt (fun t : ℝ => ω * Real.log t) x := continuousAt_const.mul hlog
      have h2' : ContinuousAt (fun t : ℝ => ((ω * Real.log t : ℝ) : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp h1'
      exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul h2')
    have he_cell : ∀ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
        ‖e (m : ℝ) - ∫ x in ((m : ℝ) - 1)..(m : ℝ), e x‖ ≤ 1 / 20 := by
      intro m hm
      have hm1 : a + 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmY : Y ≤ (m : ℝ) - 1 := by
        have : (a : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      have hconst : e (m : ℝ) = ∫ _x in ((m : ℝ) - 1)..(m : ℝ), e (m : ℝ) := by
        rw [intervalIntegral.integral_const, Complex.real_smul]
        norm_num
      have hce : ContinuousOn e (Set.uIcc ((m : ℝ) - 1) (m : ℝ)) := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact (he_cont x (by linarith [hx.1])).continuousWithinAt
      nth_rw 1 [hconst]
      rw [← intervalIntegral.integral_sub continuousOn_const.intervalIntegrable hce.intervalIntegrable]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (m : ℝ) - 1) (b := (m : ℝ)) (C := 1 / 20)
        (f := fun x : ℝ => e (m : ℝ) - e x)
        (fun x hx => by
          rw [Set.uIoc_of_le (by linarith)] at hx
          have hxpos : 0 < x := by linarith [hx.1]
          have hle_log : Real.log (m : ℝ) - Real.log x ≤ 1 / Y := by
            have hmpos' : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hxpos hx.2
            rw [← Real.log_div (ne_of_gt hmpos') (ne_of_gt hxpos)]
            have h1' := Real.log_le_sub_one_of_pos (div_pos hmpos' hxpos)
            have h2' : (m : ℝ) / x - 1 = ((m : ℝ) - x) / x := by field_simp [ne_of_gt hxpos]
            rw [h2'] at h1'
            have h3' : ((m : ℝ) - x) / x ≤ 1 / Y := by
              calc ((m : ℝ) - x) / x ≤ 1 / x :=
                    div_le_div_of_nonneg_right (by linarith [hx.1]) (le_of_lt hxpos)
                _ ≤ 1 / Y := one_div_le_one_div_of_le hYpos (by linarith [hx.1])
            linarith
          have hnn_log : 0 ≤ Real.log (m : ℝ) - Real.log x :=
            sub_nonneg.mpr (Real.log_le_log hxpos hx.2)
          have hdn := norm_exp_I_sub_le (ω * Real.log (m : ℝ)) (ω * Real.log x)
          have habs : |ω * Real.log (m : ℝ) - ω * Real.log x| ≤ 1 / 20 := by
            rw [← mul_sub, abs_mul, abs_of_pos hωpos, abs_of_nonneg hnn_log]
            have hωY : ω * (1 / Y) = 20 / (k : ℝ) ^ 10 := by
              simp only [ω, hY_eq]; field_simp [ne_of_gt hk_pos]
            have hk10 : (20 : ℝ) / (k : ℝ) ^ 10 ≤ 1 / 20 := by
              have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            calc ω * (Real.log (m : ℝ) - Real.log x) ≤ ω * (1 / Y) :=
                  mul_le_mul_of_nonneg_left hle_log (le_of_lt hωpos)
              _ = 20 / (k : ℝ) ^ 10 := hωY
              _ ≤ 1 / 20 := hk10
          exact le_trans hdn habs)
      simpa using hb
    have htel_e : ∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
        ∫ x in ((m : ℝ) - 1)..(m : ℝ), e x =
        ∫ x in (a : ℝ)..((a : ℝ) + h2), e x := by
      have hrec : ∀ n : ℕ,
          ∑ m ∈ Finset.Icc (a + 1) (a + n), ∫ x in ((m : ℝ) - 1)..(m : ℝ), e x =
          ∫ x in (a : ℝ)..((a : ℝ) + (n : ℝ)), e x := by
        intro n
        induction n with
        | zero =>
          have : Finset.Icc (a + 1) (a + 0) = ∅ := by ext x; simp
          rw [this, Finset.sum_empty]; simp
        | succ j ih =>
          have hsp : Finset.Icc (a + 1) (a + (j + 1)) =
              insert (a + (j + 1)) (Finset.Icc (a + 1) (a + j)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp), ih, add_comm]
          have hc1 : ((a + (j + 1) : ℕ) : ℝ) - 1 = (a : ℝ) + (j : ℝ) := by push_cast; ring
          have hc2 : ((a + (j + 1) : ℕ) : ℝ) = (a : ℝ) + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hc1, hc2]
          refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
          · refine ContinuousOn.intervalIntegrable fun x hx => ?_
            rw [Set.uIcc_of_le (by linarith)] at hx
            exact (he_cont x (by linarith [hx.1])).continuousWithinAt
          · refine ContinuousOn.intervalIntegrable fun x hx => ?_
            rw [Set.uIcc_of_le (by linarith)] at hx
            exact (he_cont x (by linarith [hx.1])).continuousWithinAt
      exact hrec (k ^ 10)
    have hint_e : ‖∫ x in (a : ℝ)..((a : ℝ) + h2), e x‖ ≤ 4 * Y / ω := by
      let H : ℝ → ℂ := fun x => (x : ℂ) * e x / (1 + Complex.I * (ω : ℂ))
      have hden_ne : (1 + Complex.I * (ω : ℂ)) ≠ 0 := by
        intro h
        have him := congr_arg Complex.im h
        simp at him
        linarith
      have hH : ∀ x ∈ Set.uIcc (a : ℝ) ((a : ℝ) + h2), HasDerivAt H (e x) x := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hxpos : 0 < x := by linarith [hx.1]
        have h1' : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
        have hlog : HasDerivAt (fun t : ℝ => ((ω * Real.log t : ℝ) : ℂ))
            (((ω * x⁻¹ : ℝ) : ℂ)) x :=
          ((Real.hasDerivAt_log (ne_of_gt hxpos)).const_mul ω).ofReal_comp
        have hexp : HasDerivAt e (Complex.I * ((ω * x⁻¹ : ℝ) : ℂ) * e x) x := by
          simpa [e, mul_comm, mul_left_comm, mul_assoc] using (hlog.const_mul Complex.I).cexp
        have hprod := (h1'.mul hexp).div_const (1 + Complex.I * (ω : ℂ))
        convert hprod using 1
        have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos)
        push_cast
        field_simp [hden_ne, hxne]
      have hie : IntervalIntegrable e MeasureTheory.volume (a : ℝ) ((a : ℝ) + h2) := by
        refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact (he_cont x (by linarith [hx.1])).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH hie]
      simp only [H]
      rw [← sub_div, norm_div]
      have hnum : ‖(((a : ℝ) + h2 : ℝ) : ℂ) * e ((a : ℝ) + h2) - (a : ℂ) * e (a : ℝ)‖ ≤ 4 * Y := by
        have hn1 : ‖(((a : ℝ) + h2 : ℝ) : ℂ) * e ((a : ℝ) + h2)‖ = (a : ℝ) + h2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
            Complex.norm_exp_I_mul_ofReal, mul_one]
        have hn2 : ‖(a : ℂ) * e (a : ℝ)‖ = (a : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_exp_I_mul_ofReal, mul_one]
        calc
          _ ≤ ‖(((a : ℝ) + h2 : ℝ) : ℂ) * e ((a : ℝ) + h2)‖ + ‖(a : ℂ) * e (a : ℝ)‖ :=
              norm_sub_le _ _
          _ = ((a : ℝ) + h2) + (a : ℝ) := by rw [hn1, hn2]
          _ ≤ 4 * Y := by linarith
      have hdn : ω ≤ ‖1 + Complex.I * (ω : ℂ)‖ := by
        have him : (1 + Complex.I * (ω : ℂ)).im = ω := by simp
        calc ω = |(1 + Complex.I * (ω : ℂ)).im| := by rw [him, abs_of_pos hωpos]
          _ ≤ ‖1 + Complex.I * (ω : ℂ)‖ := Complex.abs_im_le_norm _
      calc
        _ ≤ 4 * Y / ‖1 + Complex.I * (ω : ℂ)‖ :=
            div_le_div_of_nonneg_right hnum (norm_nonneg _)
        _ ≤ 4 * Y / ω :=
            div_le_div_of_nonneg_left (by positivity) hωpos hdn
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh2pos]
    have h4Y : h2⁻¹ * (4 * Y / ω) = 1 / 5 := by
      simp only [hh2_eq, hY_eq, ω]
      field_simp [ne_of_gt hk_pos]
      norm_num
    calc
      h2⁻¹ * ‖∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10), e (m : ℝ)‖
        = h2⁻¹ * ‖(∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
            (e (m : ℝ) - ∫ x in ((m : ℝ) - 1)..(m : ℝ), e x)) +
            ∫ x in (a : ℝ)..((a : ℝ) + h2), e x‖ := by
            rw [Finset.sum_sub_distrib, htel_e, sub_add_cancel]
      _ ≤ h2⁻¹ * (‖∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
            (e (m : ℝ) - ∫ x in ((m : ℝ) - 1)..(m : ℝ), e x)‖ +
            ‖∫ x in (a : ℝ)..((a : ℝ) + h2), e x‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ h2⁻¹ * ((∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
            ‖e (m : ℝ) - ∫ x in ((m : ℝ) - 1)..(m : ℝ), e x‖) + 4 * Y / ω) :=
            mul_le_mul_of_nonneg_left (add_le_add (norm_sum_le _ _) hint_e) (by positivity)
      _ ≤ h2⁻¹ * ((∑ _m ∈ Finset.Icc (a + 1) (a + k ^ 10), (1 / 20 : ℝ)) + 4 * Y / ω) :=
            mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum he_cell) (le_refl _)) (by positivity)
      _ = 1 / 20 + 1 / 5 := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have : a + k ^ 10 + 1 - (a + 1) = k ^ 10 := by omega
            rw [this, mul_add]
            have hleft_part : h2⁻¹ * (((k ^ 10 : ℕ) : ℝ) * (1 / 20)) = 1 / 20 := by
              change h2⁻¹ * (h2 * (1 / 20)) = 1 / 20
              field_simp [ne_of_gt hh2pos]
            rw [hleft_part, h4Y]
      _ = 1 / 4 := by norm_num
  rw [hsum_Icc (k ^ 8) hh1h2, hsum_Icc (k ^ 10) (le_refl _)]
  have hpull :
      (1 / (h1 : ℂ)) * ((lam : ℂ) * ∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))) -
      (1 / (h2 : ℂ)) * ((lam : ℂ) * ∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))) =
      (lam : ℂ) * ((1 / (h1 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))) -
      (1 / (h2 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ)))) := by ring
  rw [hpull, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos, mul_pow]
  have hdiff_lb : 1 / 2 ≤
      ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))) -
      (1 / (h2 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ)))‖ := by
    have htri := norm_sub_norm_le
      ((1 / (h1 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))))
      ((1 / (h2 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))))
    linarith
  have hsq_lb : (1 / 4 : ℝ) ≤
      ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 8),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))) -
      (1 / (h2 : ℂ)) * (∑ m ∈ Finset.Icc (a + 1) (a + k ^ 10),
        Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ)))‖ ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg lam]

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Refutecb59309c6e5a0c7b4277519c : ¬ (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (Y T0 h1 h2 : ℝ) (α : ℕ → ℂ), 2 ≤ Y → 1 ≤ T0 → 2 ≤ h1 → h1 ≤ h2 → h2 ≤ Y / T0^3 → (∀ m : ℕ, ¬ (Y < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Y) → α m = 0) →
      let F : ℝ → ℂ := fun t => ∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1), α m * Complex.exp (-(1 + Complex.I * (t:ℂ)) * (Real.log (m:ℝ) : ℂ))
      let mean : ℝ → ℝ → ℂ := fun h y => (1 / (h:ℂ)) * ∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1), if y < (m:ℝ) ∧ (m:ℝ) ≤ y + h then α m else 0
      let amax : ℝ := sSup {v : ℝ | ∃ m : ℕ, v = ‖α m‖^2}
      let band : ℝ → ℝ → Set ℝ := fun lo hi => {t : ℝ | lo ≤ |t| ∧ |t| ≤ hi}
      (1 / Y) * MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc Y (2 * Y))) (fun y : ℝ => ‖mean h1 y - mean h2 y‖^2) ≤
        C * (amax / T0^2 + MeasureTheory.integral (MeasureTheory.volume.restrict (band T0 (Y / h1))) (fun t : ℝ => ‖F t‖) + sSup {v : ℝ | ∃ T : ℝ, Y / h1 ≤ T ∧ v = (Y / (T * h1)) * MeasureTheory.integral (MeasureTheory.volume.restrict (band T (2 * T))) (fun t : ℝ => ‖F t‖^2)})) := by
  rintro ⟨C, hCpos, hmain⟩
  let k : ℕ := max 20 (Nat.ceil (32 * 2177 * C) + 1)
  have hk20 : 20 ≤ k := le_max_left _ _
  have hk_real : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk20
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_C : 32 * 2177 * C < (k : ℝ) := by
    have h1 : Nat.ceil (32 * 2177 * C) + 1 ≤ k := le_max_right _ _
    have h2 : 32 * 2177 * C ≤ (Nat.ceil (32 * 2177 * C) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (32 * 2177 * C) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    linarith
  let Y : ℝ := ((k ^ 16 : ℕ) : ℝ)
  let T0 : ℝ := ((k ^ 2 : ℕ) : ℝ)
  let h1 : ℝ := ((k ^ 8 : ℕ) : ℝ)
  let h2 : ℝ := ((k ^ 10 : ℕ) : ℝ)
  let ω : ℝ := 20 * (k : ℝ) ^ 6
  have hY_eq : Y = (k : ℝ) ^ 16 := by simp [Y]
  have hT0_eq : T0 = (k : ℝ) ^ 2 := by simp [T0]
  have hh1_eq : h1 = (k : ℝ) ^ 8 := by simp [h1]
  have hh2_eq : h2 = (k : ℝ) ^ 10 := by simp [h2]
  have hYpos : 0 < Y := by rw [hY_eq]; positivity
  have hh1pos : 0 < h1 := by rw [hh1_eq]; positivity
  have hY2 : 2 ≤ Y := by
    rw [hY_eq]
    calc (2 : ℝ) ≤ (k : ℝ) ^ 1 := by simpa using (by linarith : (2 : ℝ) ≤ (k : ℝ))
      _ ≤ (k : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by omega)
  have hT01 : 1 ≤ T0 := by rw [hT0_eq]; exact one_le_pow₀ (by linarith)
  have hh12 : 2 ≤ h1 := by
    rw [hh1_eq]
    calc (2 : ℝ) ≤ (k : ℝ) ^ 1 := by simpa using (by linarith : (2 : ℝ) ≤ (k : ℝ))
      _ ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
  have hh1h2 : h1 ≤ h2 := by
    rw [hh1_eq, hh2_eq]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hh2Y : h2 ≤ Y / T0 ^ 3 := by
    rw [hh2_eq, hY_eq, hT0_eq, le_div_iff₀ (by positivity)]
    have : (k : ℝ) ^ 10 * ((k : ℝ) ^ 2) ^ 3 = (k : ℝ) ^ 16 := by ring
    linarith
  let lam : ℝ := max 1 (32 * C * (2 * (Y / h1) * (2 * Y + 1)) + 1)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlam_big : 32 * C * (2 * (Y / h1) * (2 * Y + 1)) < lam := by
    have : 32 * C * (2 * (Y / h1) * (2 * Y + 1)) + 1 ≤ lam := le_max_right _ _
    linarith
  let β : ℕ → ℂ := fun m =>
    if Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y then
      Complex.exp (Complex.I * ((ω * Real.log (m : ℝ) : ℝ) : ℂ))
    else 0
  let α : ℕ → ℂ := fun m => (lam : ℂ) * β m
  have hsupp : ∀ m : ℕ, ¬ (Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y) → α m = 0 := by
    intro m hm; simp [α, β, hm]
  have hineq := hmain Y T0 h1 h2 α hY2 hT01 hh12 hh1h2 hh2Y hsupp
  dsimp only at hineq
  have hfloor2Y : Nat.floor (2 * Y) = 2 * k ^ 16 := by
    have : 2 * Y = ((2 * k ^ 16 : ℕ) : ℝ) := by push_cast [Y]; ring
    rw [this, Nat.floor_natCast]
  have hβ_norm : ∀ m : ℕ, ‖β m‖ ≤ 1 := by
    intro m
    by_cases hm : Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y
    · simp only [β, hm, and_self, ↓reduceIte, Complex.norm_exp_I_mul_ofReal, le_refl]
    · simp only [β, hm, ↓reduceIte, norm_zero, zero_le_one]
  have hamax : sSup {v : ℝ | ∃ m : ℕ, v = ‖α m‖ ^ 2} ≤ lam ^ 2 := by
    refine csSup_le ⟨‖α 0‖ ^ 2, 0, rfl⟩ ?_
    rintro v ⟨m, rfl⟩
    simp only [α, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
    have h1' := hβ_norm m
    have hsq : ‖β m‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (β m)]
    nlinarith [sq_nonneg lam]
  let Fβ : ℝ → ℂ := fun t => ∑ m ∈ Finset.Icc (k ^ 16 + 1) (2 * k ^ 16),
    β m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))
  have hFβ_cont : Continuous Fβ := by fun_prop
  have hF_eq : ∀ t : ℝ,
      (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
        α m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))) =
      (lam : ℂ) * Fβ t := by
    intro t
    rw [hfloor2Y]
    have hsub : Finset.Icc (k ^ 16 + 1) (2 * k ^ 16) ⊆ Finset.range (2 * k ^ 16 + 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · simp only [Fβ, α, Finset.mul_sum, mul_assoc]
    · intro m hm hmnot
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc] at hmnot
      have hnot : ¬ (Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y) := by
        intro h
        apply hmnot
        constructor
        · have : ((k ^ 16 : ℕ) : ℝ) < (m : ℝ) := h.1
          have : k ^ 16 < m := by exact_mod_cast this
          omega
        · omega
      simp [α, β, hnot]
  have hFβ_triv : ∀ t : ℝ, ‖Fβ t‖ ≤ 2 * Y + 1 := by
    intro t
    calc
      ‖Fβ t‖ ≤ ∑ m ∈ Finset.Icc (k ^ 16 + 1) (2 * k ^ 16),
          ‖β m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc (k ^ 16 + 1) (2 * k ^ 16), (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          rw [norm_mul, Complex.norm_exp, re_neg_one_add_I_mul_ofReal, Real.exp_neg,
            Real.exp_log hmpos]
          have hinv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
          nlinarith [hβ_norm m, norm_nonneg (β m)]
      _ ≤ 2 * Y + 1 := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
          have hc : 2 * k ^ 16 + 1 - (k ^ 16 + 1) = k ^ 16 := by omega
          rw [hc]
          change Y ≤ 2 * Y + 1
          linarith
  have hterm2 :
      MeasureTheory.integral
        (MeasureTheory.volume.restrict {t : ℝ | T0 ≤ |t| ∧ |t| ≤ Y / h1})
        (fun t : ℝ => ‖∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
          α m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))‖) ≤
      2 * (Y / h1) * (2 * Y + 1) * lam := by
    simp_rw [hF_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
    have hsub : {t : ℝ | T0 ≤ |t| ∧ |t| ≤ Y / h1} ⊆ Set.Icc (-(Y / h1)) (Y / h1) := by
      intro t ht
      rw [Set.mem_Icc]
      exact abs_le.mp ht.2
    have hcont : Continuous (fun t : ℝ => lam * ‖Fβ t‖) := by fun_prop
    have h1' : MeasureTheory.integral
        (MeasureTheory.volume.restrict {t : ℝ | T0 ≤ |t| ∧ |t| ≤ Y / h1})
        (fun t => lam * ‖Fβ t‖) ≤
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (-(Y / h1)) (Y / h1)))
          (fun t => lam * ‖Fβ t‖) :=
      MeasureTheory.setIntegral_mono_set hcont.integrableOn_Icc
        (Filter.Eventually.of_forall (fun t => by positivity))
        (Filter.Eventually.of_forall hsub)
    have h2' : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (-(Y / h1)) (Y / h1)))
        (fun t => lam * ‖Fβ t‖) ≤
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (-(Y / h1)) (Y / h1)))
          (fun _ => lam * (2 * Y + 1)) := by
      refine MeasureTheory.setIntegral_mono_on hcont.integrableOn_Icc
        continuous_const.integrableOn_Icc measurableSet_Icc ?_
      intro t _
      exact mul_le_mul_of_nonneg_left (hFβ_triv t) (le_of_lt hlam_pos)
    have h3' : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (-(Y / h1)) (Y / h1)))
        (fun _ => lam * (2 * Y + 1)) = 2 * (Y / h1) * (2 * Y + 1) * lam := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [div_pos hYpos hh1pos]), smul_eq_mul]
      ring
    linarith only [h1', h2', h3']
  have hterm3 :
      sSup {v : ℝ | ∃ T : ℝ, Y / h1 ≤ T ∧
        v = (Y / (T * h1)) * MeasureTheory.integral
          (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
          (fun t : ℝ => ‖∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            α m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))‖ ^ 2)} ≤
      2176 * lam ^ 2 / (k : ℝ) ^ 2 := by
    have hne : {v : ℝ | ∃ T : ℝ, Y / h1 ≤ T ∧
        v = (Y / (T * h1)) * MeasureTheory.integral
          (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
          (fun t : ℝ => ‖∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            α m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))‖ ^ 2)}.Nonempty :=
      ⟨_, Y / h1, le_refl _, rfl⟩
    refine csSup_le hne ?_
    rintro v ⟨T, hTYh1, rfl⟩
    have hYh1_eq : Y / h1 = (k : ℝ) ^ 8 := by
      rw [hY_eq, hh1_eq]; field_simp [ne_of_gt hk_pos]
    have hTk8 : (k : ℝ) ^ 8 ≤ T := by linarith
    have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hTk8
    have hscale :
        MeasureTheory.integral
          (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
          (fun t : ℝ => ‖∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            α m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))‖ ^ 2) =
        lam ^ 2 * MeasureTheory.integral
          (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
          (fun t : ℝ => ‖Fβ t‖ ^ 2) := by
      simp_rw [hF_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
      rw [MeasureTheory.integral_const_mul]
    rw [hscale]
    have hYnat2 : 2 ≤ k ^ 16 := by
      calc 2 ≤ 20 := by omega
        _ ≤ k := hk20
        _ = k ^ 1 := by simp
        _ ≤ k ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
    by_cases hTsplit : T ≤ (k : ℝ) ^ 13
    · have hpt_Fβ : ∀ t ∈ {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T},
          ‖Fβ t‖ ^ 2 ≤ 32 / T ^ 2 + 512 * T ^ 4 / Y ^ 4 := by
        intro t ht
        have hω_le : ω ≤ T / 2 := by
          have : 40 * (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := by
            have hk40 : (40 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
            calc 40 * (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 6 :=
                  mul_le_mul_of_nonneg_right hk40 (by positivity)
              _ = (k : ℝ) ^ 8 := by ring
          simp only [ω]
          linarith
        have hθ_lb : T / 2 ≤ |t - ω| := by
          have h1' := abs_sub_abs_le_abs_sub t ω
          rw [abs_of_pos (by positivity : 0 < ω)] at h1'
          linarith [ht.1]
        have hθ_ub : |t - ω| ≤ 3 * T := by
          have h1' := abs_sub t ω
          rw [abs_of_pos (by positivity : 0 < ω)] at h1'
          linarith [ht.2]
        have hθ_ne : t - ω ≠ 0 := by
          intro h; rw [h, abs_zero] at hθ_lb; linarith
        have hFβ_g : Fβ t = ∑ m ∈ Finset.Icc (k ^ 16 + 1 : ℕ) (2 * k ^ 16 : ℕ),
            Complex.exp (-(1 + Complex.I * ((t - ω : ℝ) : ℂ)) * (Real.log (m : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm' := Finset.mem_Icc.mp hm
          have hmY : Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
            constructor
            · change ((k ^ 16 : ℕ) : ℝ) < (m : ℝ); exact_mod_cast (by omega : k ^ 16 < m)
            · have h2Ycast : 2 * Y = ((2 * k ^ 16 : ℕ) : ℝ) := by push_cast [Y]; ring
              rw [h2Ycast]
              exact_mod_cast hm'.2
          simp only [β, hmY, and_self, ↓reduceIte]
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hFβ_g]
        have hmid := midpoint_error_bound (k ^ 16) hYnat2 (t - ω) hθ_ne
        have h1' : 2 / |t - ω| ≤ 4 / T := by
          rw [div_le_div_iff₀ (by positivity) hTpos]
          linarith
        have h2' : (2 + |t - ω|) ^ 2 / Y ^ 2 ≤ 16 * T ^ 2 / Y ^ 2 := by
          have hT2 : 2 ≤ T := by
            have : (2 : ℝ) ≤ (k : ℝ) ^ 8 := by
              calc (2 : ℝ) ≤ (k : ℝ) ^ 1 := by simpa using (by linarith : (2 : ℝ) ≤ (k : ℝ))
                _ ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
            linarith
          have h2θ : 2 + |t - ω| ≤ 4 * T := by linarith
          have hsq : (2 + |t - ω|) ^ 2 ≤ (4 * T) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h2θ 2
          have : (4 * T) ^ 2 = 16 * T ^ 2 := by ring
          rw [this] at hsq
          exact div_le_div_of_nonneg_right hsq (by positivity)
        have hnorm_le : ‖∑ m ∈ Finset.Icc (k ^ 16 + 1 : ℕ) (2 * k ^ 16 : ℕ),
            Complex.exp (-(1 + Complex.I * ((t - ω : ℝ) : ℂ)) * (Real.log (m : ℝ) : ℂ))‖ ≤
            4 / T + 16 * T ^ 2 / Y ^ 2 := by
          have hmid' : ‖∑ m ∈ Finset.Icc (k ^ 16 + 1 : ℕ) (2 * k ^ 16 : ℕ),
              Complex.exp (-(1 + Complex.I * ((t - ω : ℝ) : ℂ)) * (Real.log (m : ℝ) : ℂ))‖ ≤
              2 / |t - ω| + (2 + |t - ω|) ^ 2 / Y ^ 2 := hmid
          linarith only [hmid', h1', h2']
        have hsq1 : ‖∑ m ∈ Finset.Icc (k ^ 16 + 1 : ℕ) (2 * k ^ 16 : ℕ),
            Complex.exp (-(1 + Complex.I * ((t - ω : ℝ) : ℂ)) * (Real.log (m : ℝ) : ℂ))‖ ^ 2 ≤
            (4 / T + 16 * T ^ 2 / Y ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        have hsq2 : (4 / T + 16 * T ^ 2 / Y ^ 2) ^ 2 ≤
            2 * (4 / T) ^ 2 + 2 * (16 * T ^ 2 / Y ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (4 / T - 16 * T ^ 2 / Y ^ 2)]
        have hsq3 : 2 * (4 / T) ^ 2 + 2 * (16 * T ^ 2 / Y ^ 2) ^ 2 =
            32 / T ^ 2 + 512 * T ^ 4 / Y ^ 4 := by ring
        linarith only [hsq1, hsq2, hsq3]
      have hcontF : Continuous (fun t : ℝ => ‖Fβ t‖ ^ 2) := by fun_prop
      have hmeas_band : MeasurableSet {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T} :=
        (measurableSet_le measurable_const measurable_abs).inter
          (measurableSet_le measurable_abs measurable_const)
      have hsub_band : {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T} ⊆ Set.Icc (-2 * T) (2 * T) := by
        intro t ht
        have := abs_le.mp ht.2
        exact ⟨by linarith, this.2⟩
      have hint_band : MeasureTheory.integral
          (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
          (fun t => ‖Fβ t‖ ^ 2) ≤ (4 * T) * (32 / T ^ 2 + 512 * T ^ 4 / Y ^ 4) := by
        have h1' : MeasureTheory.integral
            (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
            (fun t => ‖Fβ t‖ ^ 2) ≤
            MeasureTheory.integral
              (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
              (fun _ => 32 / T ^ 2 + 512 * T ^ 4 / Y ^ 4) :=
          MeasureTheory.setIntegral_mono_on
            (hcontF.integrableOn_Icc.mono_set hsub_band)
            (continuous_const.integrableOn_Icc.mono_set hsub_band)
            hmeas_band hpt_Fβ
        have hvol : (MeasureTheory.volume {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}).toReal ≤ 4 * T := by
          have hv : MeasureTheory.volume {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T} ≤
              MeasureTheory.volume (Set.Icc (-2 * T) (2 * T)) :=
            MeasureTheory.measure_mono hsub_band
          have hvfin : MeasureTheory.volume (Set.Icc (-2 * T) (2 * T)) ≠ ⊤ := by
            rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
          calc
            (MeasureTheory.volume {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}).toReal
              ≤ (MeasureTheory.volume (Set.Icc (-2 * T) (2 * T))).toReal :=
                ENNReal.toReal_mono hvfin hv
            _ = 4 * T := by
                rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
        rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul] at h1'
        have h2' : (MeasureTheory.volume {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}).toReal *
            (32 / T ^ 2 + 512 * T ^ 4 / Y ^ 4) ≤
            (4 * T) * (32 / T ^ 2 + 512 * T ^ 4 / Y ^ 4) :=
          mul_le_mul_of_nonneg_right hvol (by positivity)
        linarith only [h1', h2']
      have hcombB : (Y / (T * h1)) * (lam ^ 2 * ((4 * T) * (32 / T ^ 2 + 512 * T ^ 4 / Y ^ 4))) ≤
          2176 * lam ^ 2 / (k : ℝ) ^ 2 := by
        have hrew : (Y / (T * h1)) * (lam ^ 2 * ((4 * T) * (32 / T ^ 2 + 512 * T ^ 4 / Y ^ 4))) =
            lam ^ 2 * (128 * Y / (T ^ 2 * h1) + 2048 * T ^ 4 / (Y ^ 3 * h1)) := by
          field_simp [ne_of_gt hTpos, ne_of_gt hh1pos, ne_of_gt hYpos]
          ring
        rw [hrew]
        have hp1 : 128 * Y / (T ^ 2 * h1) ≤ 128 / (k : ℝ) ^ 2 := by
          have hT2 : ((k : ℝ) ^ 8) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTk8 2
          calc
            128 * Y / (T ^ 2 * h1) ≤ 128 * Y / (((k : ℝ) ^ 8) ^ 2 * h1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_right hT2 (le_of_lt hh1pos))
            _ = 128 / (k : ℝ) ^ 8 := by rw [hY_eq, hh1_eq]; field_simp [ne_of_gt hk_pos]
            _ ≤ 128 / (k : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (pow_le_pow_right₀ (by linarith) (by omega))
        have hp2 : 2048 * T ^ 4 / (Y ^ 3 * h1) ≤ 2048 / (k : ℝ) ^ 2 := by
          have hT4 : T ^ 4 ≤ ((k : ℝ) ^ 13) ^ 4 := pow_le_pow_left₀ (le_of_lt hTpos) hTsplit 4
          calc
            2048 * T ^ 4 / (Y ^ 3 * h1) ≤ 2048 * ((k : ℝ) ^ 13) ^ 4 / (Y ^ 3 * h1) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT4 (by norm_num)) (by positivity)
            _ = 2048 / (k : ℝ) ^ 4 := by rw [hY_eq, hh1_eq]; field_simp [ne_of_gt hk_pos]
            _ ≤ 2048 / (k : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (pow_le_pow_right₀ (by linarith) (by omega))
        have hsum : 128 * Y / (T ^ 2 * h1) + 2048 * T ^ 4 / (Y ^ 3 * h1) ≤ 2176 / (k : ℝ) ^ 2 := by
          have heq : (128 : ℝ) / (k : ℝ) ^ 2 + 2048 / (k : ℝ) ^ 2 = 2176 / (k : ℝ) ^ 2 := by ring
          linarith only [hp1, hp2, heq]
        calc
          lam ^ 2 * (128 * Y / (T ^ 2 * h1) + 2048 * T ^ 4 / (Y ^ 3 * h1))
            ≤ lam ^ 2 * (2176 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
          _ = 2176 * lam ^ 2 / (k : ℝ) ^ 2 := by ring
      calc
        (Y / (T * h1)) * (lam ^ 2 * MeasureTheory.integral
            (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
            (fun t => ‖Fβ t‖ ^ 2))
          ≤ (Y / (T * h1)) * (lam ^ 2 * ((4 * T) * (32 / T ^ 2 + 512 * T ^ 4 / Y ^ 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_band (sq_nonneg _)) (by positivity)
        _ ≤ 2176 * lam ^ 2 / (k : ℝ) ^ 2 := hcombB
    · have hTk13 : (k : ℝ) ^ 13 ≤ T := le_of_not_ge hTsplit
      have hfej := fejer_l2_bound (k ^ 16) hYnat2 T hTpos β hβ_norm
      have hcombA : (Y / (T * h1)) * (lam ^ 2 * (8 * T / Y + 32 * Y / T)) ≤
          2176 * lam ^ 2 / (k : ℝ) ^ 2 := by
        have hrew : (Y / (T * h1)) * (lam ^ 2 * (8 * T / Y + 32 * Y / T)) =
            lam ^ 2 * (8 / h1 + 32 * Y ^ 2 / (T ^ 2 * h1)) := by
          field_simp [ne_of_gt hTpos, ne_of_gt hh1pos, ne_of_gt hYpos]
        rw [hrew]
        have hp1 : 8 / h1 ≤ 8 / (k : ℝ) ^ 2 := by
          rw [hh1_eq]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_right₀ (by linarith) (by omega))
        have hp2 : 32 * Y ^ 2 / (T ^ 2 * h1) ≤ 32 / (k : ℝ) ^ 2 := by
          have hT2 : ((k : ℝ) ^ 13) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTk13 2
          calc
            32 * Y ^ 2 / (T ^ 2 * h1) ≤ 32 * Y ^ 2 / (((k : ℝ) ^ 13) ^ 2 * h1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_right hT2 (le_of_lt hh1pos))
            _ = 32 / (k : ℝ) ^ 2 := by rw [hY_eq, hh1_eq]; field_simp [ne_of_gt hk_pos]
        have hsum : 8 / h1 + 32 * Y ^ 2 / (T ^ 2 * h1) ≤ 2176 / (k : ℝ) ^ 2 := by
          have h40 : (8 : ℝ) / (k : ℝ) ^ 2 + 32 / (k : ℝ) ^ 2 = 40 / (k : ℝ) ^ 2 := by ring
          have hle : (40 : ℝ) / (k : ℝ) ^ 2 ≤ 2176 / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith only [hp1, hp2, h40, hle]
        calc
          lam ^ 2 * (8 / h1 + 32 * Y ^ 2 / (T ^ 2 * h1))
            ≤ lam ^ 2 * (2176 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
          _ = 2176 * lam ^ 2 / (k : ℝ) ^ 2 := by ring
      calc
        (Y / (T * h1)) * (lam ^ 2 * MeasureTheory.integral
            (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
            (fun t => ‖Fβ t‖ ^ 2))
          ≤ (Y / (T * h1)) * (lam ^ 2 * (8 * T / Y + 32 * Y / T)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfej (sq_nonneg _)) (by positivity)
        _ ≤ 2176 * lam ^ 2 / (k : ℝ) ^ 2 := hcombA
  have hlhs_int : MeasureTheory.IntegrableOn
      (fun y : ℝ =>
        ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h1 then α m else 0) -
         (1 / (h2 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h2 then α m else 0)‖ ^ 2)
      (Set.Icc Y (2 * Y)) MeasureTheory.volume := by
    have hmeas_sum : ∀ h : ℝ, Measurable (fun y : ℝ =>
        (1 / (h : ℂ)) * ∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
          if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h then α m else 0) := by
      intro h
      refine Measurable.const_mul (Finset.measurable_sum _ fun m _ => ?_) _
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))
    have hmeas_f : Measurable (fun y : ℝ =>
        ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h1 then α m else 0) -
         (1 / (h2 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h2 then α m else 0)‖ ^ 2) :=
      ((hmeas_sum h1).sub (hmeas_sum h2)).norm.pow_const 2
    have hbound : ∀ y : ℝ,
        ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h1 then α m else 0) -
         (1 / (h2 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h2 then α m else 0)‖ ^ 2 ≤
        (((Nat.floor (2 * Y) + 1 : ℕ) : ℝ) * lam + ((Nat.floor (2 * Y) + 1 : ℕ) : ℝ) * lam) ^ 2 := by
      intro y
      have hsm : ∀ h : ℝ, 2 ≤ h →
          ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h then α m else 0‖ ≤
          ((Nat.floor (2 * Y) + 1 : ℕ) : ℝ) * lam := by
        intro h hh
        rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        have hinv : h⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hsum_le : ‖∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h then α m else 0‖ ≤
            ((Nat.floor (2 * Y) + 1 : ℕ) : ℝ) * lam := by
          calc
            _ ≤ ∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
                ‖if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h then α m else 0‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.range (Nat.floor (2 * Y) + 1), lam := by
                refine Finset.sum_le_sum fun m _ => ?_
                split_ifs
                · simp only [α, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
                  nlinarith [hβ_norm m, norm_nonneg (β m)]
                · simp [le_of_lt hlam_pos]
            _ = ((Nat.floor (2 * Y) + 1 : ℕ) : ℝ) * lam := by simp
        calc
          h⁻¹ * _ ≤ 1 * (((Nat.floor (2 * Y) + 1 : ℕ) : ℝ) * lam) :=
            mul_le_mul hinv hsum_le (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have htr : ‖_ - _‖ ≤ ((Nat.floor (2 * Y) + 1 : ℕ) : ℝ) * lam +
          ((Nat.floor (2 * Y) + 1 : ℕ) : ℝ) * lam :=
        le_trans (norm_sub_le _ _) (add_le_add (hsm h1 hh12) (hsm h2 (le_trans hh12 hh1h2)))
      exact pow_le_pow_left₀ (norm_nonneg _) htr 2
    refine MeasureTheory.Integrable.mono'
      (g := fun _ => (((Nat.floor (2 * Y) + 1 : ℕ) : ℝ) * lam + ((Nat.floor (2 * Y) + 1 : ℕ) : ℝ) * lam) ^ 2)
      continuous_const.integrableOn_Icc
      hmeas_f.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hbound y)
  have hlhs_lb : lam ^ 2 / 8 ≤
      (1 / Y) * MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc Y (2 * Y)))
        (fun y : ℝ =>
          ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
              if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h1 then α m else 0) -
           (1 / (h2 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
              if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h2 then α m else 0)‖ ^ 2) := by
    have hsub : Set.Icc Y (3 / 2 * Y) ⊆ Set.Icc Y (2 * Y) := fun y hy => ⟨hy.1, by linarith [hy.2]⟩
    have h1' : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc Y (3 / 2 * Y)))
        (fun _ => lam ^ 2 / 4) ≤
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc Y (3 / 2 * Y)))
          (fun y : ℝ =>
            ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
                if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h1 then α m else 0) -
             (1 / (h2 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
                if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h2 then α m else 0)‖ ^ 2) :=
      MeasureTheory.setIntegral_mono_on continuous_const.integrableOn_Icc
        (hlhs_int.mono_set hsub) measurableSet_Icc (fun y hy => lhs_pointwise_lb k hk20 lam hlam_pos y hy)
    have h2' : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc Y (3 / 2 * Y)))
        (fun y : ℝ =>
          ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
              if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h1 then α m else 0) -
           (1 / (h2 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
              if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h2 then α m else 0)‖ ^ 2) ≤
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc Y (2 * Y)))
          (fun y : ℝ =>
            ‖(1 / (h1 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
                if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h1 then α m else 0) -
             (1 / (h2 : ℂ)) * (∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
                if y < (m : ℝ) ∧ (m : ℝ) ≤ y + h2 then α m else 0)‖ ^ 2) :=
      MeasureTheory.setIntegral_mono_set hlhs_int
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
    have h3' : MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc Y (3 / 2 * Y)))
        (fun _ => lam ^ 2 / 4) = (Y / 2) * (lam ^ 2 / 4) := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    have h4' : (1 / Y) * ((Y / 2) * (lam ^ 2 / 4)) = lam ^ 2 / 8 := by
      field_simp [ne_of_gt hYpos]
      ring
    have h5' : (1 / Y) * ((Y / 2) * (lam ^ 2 / 4)) ≤
        (1 / Y) * MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc Y (2 * Y))) _ :=
      mul_le_mul_of_nonneg_left (le_trans (by rw [← h3']; exact h1') h2') (by positivity)
    linarith only [h4', h5']
  have ht1_le : sSup {v : ℝ | ∃ m : ℕ, v = ‖α m‖ ^ 2} / T0 ^ 2 ≤ lam ^ 2 / (k : ℝ) ^ 2 := by
    have hT02 : (k : ℝ) ^ 2 ≤ T0 ^ 2 := by
      rw [hT0_eq]
      have : ((k : ℝ) ^ 2) ^ 2 = (k : ℝ) ^ 4 := by ring
      rw [this]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    calc
      sSup {v : ℝ | ∃ m : ℕ, v = ‖α m‖ ^ 2} / T0 ^ 2
        ≤ lam ^ 2 / T0 ^ 2 := div_le_div_of_nonneg_right hamax (by positivity)
      _ ≤ lam ^ 2 / (k : ℝ) ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hT02
  have hpart13 : C * (lam ^ 2 / (k : ℝ) ^ 2 + 2176 * lam ^ 2 / (k : ℝ) ^ 2) < lam ^ 2 / 16 := by
    have hk2_ge : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h1' : C * (2177 / (k : ℝ) ^ 2) < 1 / 16 := by
      have h2' : 2177 * C / (k : ℝ) < 1 / 32 := by
        rw [div_lt_iff₀ hk_pos]
        linarith
      have h3' : 2177 * C / (k : ℝ) ^ 2 ≤ 2177 * C / (k : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hk_pos hk2_ge
      calc C * (2177 / (k : ℝ) ^ 2) = 2177 * C / (k : ℝ) ^ 2 := by ring
        _ ≤ 2177 * C / (k : ℝ) := h3'
        _ < 1 / 32 := h2'
        _ < 1 / 16 := by norm_num
    have hrew : C * (lam ^ 2 / (k : ℝ) ^ 2 + 2176 * lam ^ 2 / (k : ℝ) ^ 2) =
        lam ^ 2 * (C * (2177 / (k : ℝ) ^ 2)) := by ring
    rw [hrew]
    nlinarith [sq_pos_of_pos hlam_pos]
  have hpart2 : C * (2 * (Y / h1) * (2 * Y + 1) * lam) < lam ^ 2 / 16 := by
    have : C * (2 * (Y / h1) * (2 * Y + 1)) < lam / 32 := by linarith
    nlinarith
  have hrhs_lt :
      C * (sSup {v : ℝ | ∃ m : ℕ, v = ‖α m‖ ^ 2} / T0 ^ 2 +
        MeasureTheory.integral (MeasureTheory.volume.restrict {t : ℝ | T0 ≤ |t| ∧ |t| ≤ Y / h1})
          (fun t : ℝ => ‖∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            α m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))‖) +
        sSup {v : ℝ | ∃ T : ℝ, Y / h1 ≤ T ∧
          v = (Y / (T * h1)) * MeasureTheory.integral
            (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
            (fun t : ℝ => ‖∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
              α m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))‖ ^ 2)}) <
      lam ^ 2 / 8 := by
    have h1' : sSup {v : ℝ | ∃ m : ℕ, v = ‖α m‖ ^ 2} / T0 ^ 2 +
        MeasureTheory.integral (MeasureTheory.volume.restrict {t : ℝ | T0 ≤ |t| ∧ |t| ≤ Y / h1})
          (fun t : ℝ => ‖∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
            α m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))‖) +
        sSup {v : ℝ | ∃ T : ℝ, Y / h1 ≤ T ∧
          v = (Y / (T * h1)) * MeasureTheory.integral
            (MeasureTheory.volume.restrict {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T})
            (fun t : ℝ => ‖∑ m ∈ Finset.range (Nat.floor (2 * Y) + 1),
              α m * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (m : ℝ) : ℂ))‖ ^ 2)} ≤
        lam ^ 2 / (k : ℝ) ^ 2 + 2 * (Y / h1) * (2 * Y + 1) * lam +
        2176 * lam ^ 2 / (k : ℝ) ^ 2 := add_le_add (add_le_add ht1_le hterm2) hterm3
    have h2' := mul_le_mul_of_nonneg_left h1' (le_of_lt hCpos)
    have h3' : C * (lam ^ 2 / (k : ℝ) ^ 2 + 2 * (Y / h1) * (2 * Y + 1) * lam +
        2176 * lam ^ 2 / (k : ℝ) ^ 2) =
        C * (lam ^ 2 / (k : ℝ) ^ 2 + 2176 * lam ^ 2 / (k : ℝ) ^ 2) +
        C * (2 * (Y / h1) * (2 * Y + 1) * lam) := by ring
    linarith only [h2', h3', hpart13, hpart2]
  linarith only [hineq, hlhs_lb, hrhs_lt]
