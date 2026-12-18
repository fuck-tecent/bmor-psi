import Mathlib

open MeasureTheory Set Finset

private lemma weightError (a δ C : ℝ) (M : ℕ) (f : ℝ → ℂ) (w : ℝ → ℝ)
    (hd : 0 < δ) (cf : Continuous f) (hf : ∀ x, ‖f x‖ = 1)
    (cw : ContinuousOn w (Ici a)) (hw : AntitoneOn w (Ici a))
    (hn : ∀ x, a ≤ x → 0 ≤ w x)
    (hs : ∀ m : ℕ, m ≤ M →
      ‖(∑ k ∈ range m, f (a + k*δ)) - 1 / (δ:ℂ) * ∫ t in a..(a + m*δ), f t‖ ≤ C) :
    ‖(∑ k ∈ range M, (w (a + k*δ):ℂ) * f (a + k*δ)) -
      1 / (δ:ℂ) * ∫ t in a..(a + M*δ), (w t:ℂ) * f t‖ ≤ (C + 1)*w a := by
  let x := fun k : ℕ => a + k*δ
  let g := fun t => (w t:ℂ) * f t
  let P := fun m => (∑ k ∈ range m, f (x k)) -
    1 / (δ:ℂ) * ∫ t in a..x m, f t
  let Q := fun m => (∑ k ∈ range m, g (x k)) -
    1 / (δ:ℂ) * ∫ t in a..x m, g t
  have hx (k) : a ≤ x k := by unfold x; exact le_add_of_nonneg_right (by positivity)
  have he (k) : x (k+1) = x k + δ := by unfold x; rw [Nat.cast_add_one]; ring
  have hi {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) : IntervalIntegrable g volume u v := by
    have h := cw.mono (show Set.Icc u v ⊆ Ici a from fun t ht => hu.trans ht.1)
    exact ((Complex.continuous_ofReal.comp_continuousOn h).mul
      cf.continuousOn).intervalIntegrable_of_Icc huv
  have hb (m : ℕ) (hm : m ≤ M) :
      ‖Q m - (w (x m):ℂ) * P m‖ ≤ (C+1)*(w a - w (x m)) := by
    induction m with
    | zero => simp [P, Q, x]
    | succ m ih =>
      have hxy : x m ≤ x (m+1) := by rw [he]; linarith
      have hw' := hw (hx m) (hx (m+1)) hxy
      let u := w (x m) - w (x (m+1))
      have hu : 0 ≤ u := sub_nonneg.mpr hw'
      let R := ∫ t in x m..x (m+1), (w (x m):ℂ) * f t - g t
      have hr : ‖R‖ ≤ u * δ := by
        have hz : ∀ t ∈ Set.uIoc (x m) (x (m+1)), ‖(w (x m):ℂ) * f t - g t‖ ≤ u := by
          rw [Set.uIoc_of_le hxy]
          intro t ht
          have h' := (hx m).trans ht.1.le
          unfold g
          rw [← sub_mul, norm_mul, hf, mul_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
              (sub_nonneg.mpr (hw (hx m) h' ht.1.le))]
          exact sub_le_sub le_rfl (hw h' (hx (m+1)) ht.2)
        apply (intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t => (w (x m):ℂ) * f t - g t) hz).trans
        rw [he, add_sub_cancel_left, abs_of_pos hd]
      have hq : Q (m+1) - (w (x (m+1)):ℂ) * P (m+1) =
          Q m - (w (x m):ℂ) * P m + u * P (m+1) + 1 / (δ:ℂ) * R := by
        unfold Q P R u
        rw [intervalIntegral.integral_sub ((cf.intervalIntegrable _ _).const_mul _)
            (hi (hx m) hxy), intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl (hx m)) (hi (hx m) hxy),
          ← intervalIntegral.integral_add_adjacent_intervals
            (cf.intervalIntegrable a (x m)) (cf.intervalIntegrable (x m) (x (m+1))),
          sum_range_succ, sum_range_succ, Complex.ofReal_sub]
        unfold g
        ring
      rw [hq]
      apply (norm_add_le _ _).trans
      apply (add_le_add (norm_add_le _ _) le_rfl).trans
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu, norm_mul,
        norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      apply (add_le_add (add_le_add (ih (by omega))
        (mul_le_mul_of_nonneg_left (show ‖P (m+1)‖ ≤ C from hs _ hm) hu))
        (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1/δ))).trans
      rw [show 1/δ * (u*δ) = u by field_simp]
      unfold u
      exact le_of_eq (by ring)
  change ‖Q M‖ ≤ _
  have h := norm_add_le (Q M - (w (x M):ℂ) * P M) ((w (x M):ℂ) * P M)
  rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hn _ (hx M))] at h
  apply h.trans
  apply (add_le_add (hb M le_rfl)
    (mul_le_mul_of_nonneg_left (show ‖P M‖ ≤ C from hs M le_rfl) (hn _ (hx M)))).trans
  linarith [hn _ (hx M)]

theorem Conjectures.TriangleLogSaving.B01d : (∀ (γ Ta δ γ0 CvdC : ℝ) (M : ℕ) (φ : ℝ → ℝ),
  0 < γ → 0 < Ta → 0 < δ → Ta ≤ γ0 → 0 ≤ CvdC →
  Continuous φ →
  (∀ m : ℕ, m ≤ M →
    ‖(∑ k ∈ Finset.range m, Complex.exp (Complex.I * (φ (γ0 + (k : ℝ) * δ) : ℂ))) -
      (1 / (δ : ℂ)) * ∫ t in γ0..(γ0 + (m : ℝ) * δ), Complex.exp (Complex.I * (φ t : ℂ))‖
      ≤ CvdC) →
  ‖(∑ k ∈ Finset.range M,
      (Real.rpow (γ + (γ0 + (k : ℝ) * δ)) (-3 / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ (γ0 + (k : ℝ) * δ) : ℂ))) -
    (1 / (δ : ℂ)) *
      ∫ t in γ0..(γ0 + (M : ℝ) * δ),
        (Real.rpow (γ + t) (-3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))‖
    ≤ (2 * CvdC + 2) * Real.rpow (γ + Ta) (-3 / 2 : ℝ)) := by
  intro γ T δ a C M φ hγ ht hd ha hc hp hh
  let w := fun t : ℝ => (γ+t)^(-3/2:ℝ)
  let f := fun t => Complex.exp (Complex.I * (φ t:ℂ))
  have hf : Continuous f := by unfold f; fun_prop
  have hn (t : ℝ) : ‖f t‖ = 1 := by
    unfold f
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hw (t : ℝ) (h : a ≤ t) : 0 < γ+t := by linarith
  have cw : ContinuousOn w (Set.Ici a) :=
    (continuousOn_const.add continuousOn_id).rpow_const (fun t h => Or.inl (hw t h).ne')
  have hd' : AntitoneOn w (Set.Ici a) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (hw x hx) (by linarith) (by norm_num)
  have wn (t) (h : a ≤ t) : 0 ≤ w t := Real.rpow_nonneg (hw t h).le _
  apply (weightError a δ C M f w hd hf hn cw hd' wn hh).trans
  exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith) (by norm_num)) (wn _ le_rfl) (by positivity)
