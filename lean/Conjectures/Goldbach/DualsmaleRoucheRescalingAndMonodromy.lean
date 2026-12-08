import Mathlib

/-!
Skeleton for L-goldbach-dualsmale-rouche-rescaling-and-monodromy.

Conventions: d = n+1, PP = the antiderivative of Pp = prod (1 - X / z_j), Qp w = d * PP (w / d),
alpha = (1/d) * sum 1/z_j, g0 a y = -log(1 - a y)/a (model inverse; g0 0 = id).
-/

namespace DSRM

/-! ## Shared definitions (mirror the let-bindings of the frozen statement) -/

noncomputable def Pp (n : ℕ) (z : Fin n → ℂ) : Polynomial ℂ :=
  Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (z j)⁻¹ * Polynomial.X)

noncomputable def PP (n : ℕ) (z : Fin n → ℂ) : Polynomial ℂ :=
  Finset.sum (Finset.range (n + 1))
    (fun m => Polynomial.C ((Pp n z).coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1))

/-- `Qp w = d * PP (w / d)` with `d = n + 1`. -/
noncomputable def Qp (n : ℕ) (z : Fin n → ℂ) : Polynomial ℂ :=
  Polynomial.C ((n + 1 : ℕ) : ℂ) * (PP n z).comp (Polynomial.C ((n + 1 : ℕ) : ℂ)⁻¹ * Polynomial.X)

noncomputable def alpha (n : ℕ) (z : Fin n → ℂ) : ℂ :=
  ((n + 1 : ℕ) : ℂ)⁻¹ * Finset.sum Finset.univ (fun j : Fin n => (z j)⁻¹)

/-- Model inverse: `g0 a y = -log (1 - a y) / a`, and `g0 0 y = y`. -/
noncomputable def g0 (a y : ℂ) : ℂ := if a = 0 then y else -Complex.log (1 - a * y) / a

noncomputable def Wmax (r_a δ : ℝ) : ℝ :=
  (1 + δ) * (-Real.log (1 - r_a * (1 + δ))) / (r_a * (1 + δ))

noncomputable def epsf (d₀ : ℕ) (x : ℝ) : ℝ :=
  ((d₀ - 1 : ℕ) : ℝ) * (-Real.log (1 - x / (d₀ : ℝ)) - x / (d₀ : ℝ))

noncomputable def Iint (r_a δ : ℝ) (d₀ : ℕ) : ℝ :=
  intervalIntegral (fun t : ℝ => (1 + r_a * (1 + δ)) ^ t * (Real.exp (epsf d₀ (t * Wmax r_a δ)) - 1))
    0 1 MeasureTheory.volume

/-! ## Group A: polynomial algebra -/

theorem Pp_natDegree_le (n : ℕ) (z : Fin n → ℂ) : (Pp n z).natDegree ≤ n := by
  unfold Pp
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ((1 : Polynomial ℂ) - Polynomial.C (z j)⁻¹ * Polynomial.X).natDegree ≤ 1 := by
    intro j _
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one]
    exact max_le (Nat.zero_le _) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
  refine (Finset.sum_le_sum h).trans ?_
  simp

theorem PP_derivative (n : ℕ) (z : Fin n → ℂ) : Polynomial.derivative (PP n z) = Pp n z := by
  conv_rhs => rw [Polynomial.as_sum_range' (Pp n z) (n + 1)
    (Nat.lt_succ_of_le (Pp_natDegree_le n z))]
  unfold PP
  rw [Polynomial.derivative_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Polynomial.derivative_C_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  congr 1
  · congr 1
    field_simp

theorem PP_eval_zero (n : ℕ) (z : Fin n → ℂ) : (PP n z).eval 0 = 0 := by
  simp [PP, Polynomial.eval_finsetSum]

theorem Qp_eval (n : ℕ) (z : Fin n → ℂ) (w : ℂ) :
    (Qp n z).eval w = ((n + 1 : ℕ) : ℂ) * (PP n z).eval (w / ((n + 1 : ℕ) : ℂ)) := by
  simp [Qp, Polynomial.eval_comp, div_eq_inv_mul]

theorem Qp_derivative_eval (n : ℕ) (z : Fin n → ℂ) (w : ℂ) :
    (Polynomial.derivative (Qp n z)).eval w
      = ∏ j : Fin n, (1 - (z j)⁻¹ * (w / ((n + 1 : ℕ) : ℂ))) := by
  have hd : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [Qp, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_comp, PP_derivative, Polynomial.derivative_X, mul_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, Pp,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one]
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [div_eq_inv_mul]

theorem Qp_crit (n : ℕ) (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) (c : ℂ)
    (hc : (Polynomial.derivative (Qp n z)).eval c = 0) :
    ∃ k : Fin n, c = ((n + 1 : ℕ) : ℂ) * z k := by
  rw [Qp_derivative_eval, Finset.prod_eq_zero_iff] at hc
  obtain ⟨k, _, hk⟩ := hc
  refine ⟨k, ?_⟩
  have hd : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hzk := hz k
  field_simp at hk
  linear_combination -hk

theorem A_factor_natDegree (c : ℂ) (hc : c ≠ 0) :
    ((1 : Polynomial ℂ) - Polynomial.C c * Polynomial.X).natDegree = 1 := by
  have : (1 : Polynomial ℂ) - Polynomial.C c * Polynomial.X
      = Polynomial.C (-c) * Polynomial.X + Polynomial.C 1 := by
    simp only [Polynomial.C_neg, Polynomial.C_1]; ring
  rw [this]
  exact Polynomial.natDegree_linear (neg_ne_zero.mpr hc)

theorem A_Pp_natDegree (n : ℕ) (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) :
    (Pp n z).natDegree = n := by
  unfold Pp
  rw [Polynomial.natDegree_prod]
  · simp [A_factor_natDegree _ (inv_ne_zero (hz _))]
  · intro j _ h
    have := A_factor_natDegree _ (inv_ne_zero (hz j))
    rw [h] at this
    simp at this

theorem A_Pp_ne_zero (n : ℕ) (z : Fin n → ℂ) : Pp n z ≠ 0 := by
  intro h
  have : (Pp n z).eval 0 = 1 := by
    simp [Pp, Polynomial.eval_prod]
  rw [h] at this
  simp at this

theorem Qp_natDegree (n : ℕ) (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) :
    (Qp n z).natDegree = n + 1 := by
  have hd : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hPP : (PP n z).natDegree = n + 1 := by
    have h0 : (PP n z).natDegree ≠ 0 := by
      intro h
      rw [Polynomial.natDegree_eq_zero] at h
      obtain ⟨x, hx⟩ := h
      have := PP_derivative n z
      rw [← hx, Polynomial.derivative_C] at this
      exact A_Pp_ne_zero n z this.symm
    have h1 := Polynomial.natDegree_derivative (PP n z)
    rw [PP_derivative, A_Pp_natDegree n z hz] at h1
    omega
  unfold Qp
  rw [Polynomial.natDegree_C_mul hd, Polynomial.natDegree_comp, hPP,
    Polynomial.natDegree_C_mul_X _ (inv_ne_zero hd), mul_one]

/-! ## Group B: scalar series bounds -/

theorem B_hasSum_real {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) (-Real.log (1 - x) - x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx0]; exact hx)
  have h2 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at h2
  convert h2 using 2 with n
  push_cast
  ring_nf

theorem norm_log_one_sub_add_le {u : ℂ} (hu : ‖u‖ < 1) :
    ‖Complex.log (1 - u) + u‖ ≤ -Real.log (1 - ‖u‖) - ‖u‖ := by
  have h := Complex.hasSum_taylorSeries_neg_log' hu
  have h2 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at h2
  have hr := B_hasSum_real (norm_nonneg u) hu
  have key : ‖-Complex.log (1 - u) - u‖ ≤ -Real.log (1 - ‖u‖) - ‖u‖ := by
    refine h2.norm_le_of_bounded hr ?_
    intro n
    rw [norm_div, norm_pow]
    apply le_of_eq
    congr 1
    have : ((↑(n + 1) : ℂ) + 1) = (((n + 2 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : Complex.log (1 - u) + u = -(-Complex.log (1 - u) - u) := by ring
  rw [this, norm_neg]
  exact key

theorem norm_cexp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1

theorem phi_nonneg {x : ℝ} (_hx : 0 ≤ x) (hx1 : x < 1) : 0 ≤ -Real.log (1 - x) - x := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
  linarith

theorem phi_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    -Real.log (1 - x) - x ≤ -Real.log (1 - y) - y := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hy1 hx1)
  rw [Real.log_div hy1.ne' hx1.ne'] at h
  have h3 : (1 - y) / (1 - x) - 1 = (x - y) / (1 - x) := by field_simp; ring
  have h4 : (x - y) / (1 - x) ≤ x - y := by
    rw [div_le_iff₀ hx1]
    nlinarith
  linarith

theorem B_coef_le {d₀ d : ℝ} (h2 : 2 ≤ d₀) (hd : d₀ ≤ d) (k : ℕ) (hk : 2 ≤ k) :
    (d - 1) / d ^ k ≤ (d₀ - 1) / d₀ ^ k := by
  have hd0p : 0 < d₀ := by linarith
  have hdp : 0 < d := by linarith
  induction k, hk using Nat.le_induction with
  | base =>
    rw [div_le_div_iff₀ (pow_pos hdp 2) (pow_pos hd0p 2)]
    nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hd),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]
  | succ k hk ih =>
    rw [pow_succ, pow_succ, ← div_div, ← div_div]
    exact div_le_div₀ (div_nonneg (by linarith) (pow_pos hd0p k).le) ih hd0p hd

theorem phi_scale {d₀ d : ℕ} (h2 : 2 ≤ d₀) (hd : d₀ ≤ d) {x : ℝ} (hx : 0 ≤ x) (hxd : x < d₀) :
    ((d : ℝ) - 1) * (-Real.log (1 - x / d) - x / d)
      ≤ ((d₀ : ℝ) - 1) * (-Real.log (1 - x / d₀) - x / d₀) := by
  have h2' : (2 : ℝ) ≤ d₀ := by exact_mod_cast h2
  have hd' : (d₀ : ℝ) ≤ d := by exact_mod_cast hd
  have hd0pos : (0 : ℝ) < d₀ := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hA := (B_hasSum_real (x := x / d) (by positivity)
    (by rw [div_lt_one hdpos]; linarith)).mul_left ((d : ℝ) - 1)
  have hB := (B_hasSum_real (x := x / d₀) (by positivity)
    (by rw [div_lt_one hd0pos]; exact hxd)).mul_left ((d₀ : ℝ) - 1)
  refine hasSum_le (fun n => ?_) hA hB
  have hc := B_coef_le h2' hd' (n + 2) (by omega)
  have e1 : ((d : ℝ) - 1) * ((x / d) ^ (n + 2) / ((n + 2 : ℕ) : ℝ))
      = ((d : ℝ) - 1) / (d : ℝ) ^ (n + 2) * (x ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) := by
    rw [div_pow]; ring
  have e2 : ((d₀ : ℝ) - 1) * ((x / d₀) ^ (n + 2) / ((n + 2 : ℕ) : ℝ))
      = ((d₀ : ℝ) - 1) / (d₀ : ℝ) ^ (n + 2) * (x ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) := by
    rw [div_pow]; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem epsf_nonneg {d₀ : ℕ} (h1 : 1 ≤ d₀) {x : ℝ} (hx : 0 ≤ x) (hxd : x < d₀) :
    0 ≤ epsf d₀ x := by
  have hd0pos : (0 : ℝ) < d₀ := by exact_mod_cast h1
  unfold epsf
  exact mul_nonneg (Nat.cast_nonneg _)
    (phi_nonneg (by positivity) (by rw [div_lt_one hd0pos]; exact hxd))

theorem epsf_mono {d₀ : ℕ} (h1 : 1 ≤ d₀) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < d₀) :
    epsf d₀ x ≤ epsf d₀ y := by
  have hd0pos : (0 : ℝ) < d₀ := by exact_mod_cast h1
  unfold epsf
  exact mul_le_mul_of_nonneg_left
    (phi_mono (by positivity) (div_le_div_of_nonneg_right hxy hd0pos.le)
      (by rw [div_lt_one hd0pos]; exact hy)) (Nat.cast_nonneg _)

theorem Wmax_pos (r_a δ : ℝ) (h1 : 0 < r_a) (h3 : 0 < δ) (h4 : r_a * (1 + δ) < 1) :
    0 < Wmax r_a δ := by
  have hρ : 0 < r_a * (1 + δ) := mul_pos h1 (by linarith)
  have hl : Real.log (1 - r_a * (1 + δ)) < 0 := Real.log_neg (by linarith) (by linarith)
  unfold Wmax
  apply div_pos _ hρ
  apply mul_pos (by linarith) (by linarith)

theorem integrand_intervalIntegrable (r_a δ : ℝ) (d₀ : ℕ) (Wb : ℝ) (h1 : 0 < r_a) (h3 : 0 < δ)
    (h5 : 3 ≤ d₀) (hW0 : 0 ≤ Wb) (hWd : Wb < (d₀ : ℝ)) :
    IntervalIntegrable
      (fun t : ℝ => (1 + r_a * (1 + δ)) ^ t * (Real.exp (epsf d₀ (t * Wb)) - 1))
      MeasureTheory.volume 0 1 := by
  have hd0pos : (0 : ℝ) < d₀ := by
    have : (3 : ℝ) ≤ d₀ := by exact_mod_cast h5
    linarith
  have hbase : (0 : ℝ) < 1 + r_a * (1 + δ) := by
    have : 0 < r_a * (1 + δ) := mul_pos h1 (by linarith)
    linarith
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  apply ContinuousOn.mul
  · exact (continuous_const.rpow continuous_id (fun _ => Or.inl hbase.ne')).continuousOn
  · apply ContinuousOn.sub _ continuousOn_const
    apply Real.continuous_exp.comp_continuousOn
    unfold epsf
    apply ContinuousOn.mul continuousOn_const
    have hc : ContinuousOn (fun t : ℝ => t * Wb / (d₀ : ℝ)) (Set.Icc 0 1) :=
      ((continuous_id.mul continuous_const).div_const _).continuousOn
    apply ContinuousOn.sub _ hc
    apply ContinuousOn.neg
    apply ContinuousOn.log (continuousOn_const.sub hc)
    intro t ht
    have ht1 : t * Wb ≤ Wb := by nlinarith [ht.1, ht.2]
    have : t * Wb / d₀ < 1 := by rw [div_lt_one hd0pos]; linarith
    simp only [Pi.sub_apply]
    linarith

/-! ## Group C: the model inverse g0 -/

theorem g0_zero (a : ℂ) : g0 a 0 = 0 := by
  unfold g0; split_ifs <;> simp

theorem C_slit {u : ℂ} (h : ‖u‖ < 1) : 1 - u ∈ Complex.slitPlane := by
  have := Complex.mem_slitPlane_of_norm_lt_one (z := -u) (by simpa using h)
  simpa [sub_eq_add_neg] using this

theorem C_ne {u : ℂ} (h : ‖u‖ < 1) : 1 - u ≠ 0 := Complex.slitPlane_ne_zero (C_slit h)

theorem C_g0_zero_fun : g0 0 = fun y => y := by
  funext y; simp [g0]

theorem C_g0_fun {a : ℂ} (ha : a ≠ 0) : g0 a = fun y => -Complex.log (1 - a * y) / a := by
  funext y; simp [g0, ha]

theorem g0_hasDerivAt {a y : ℂ} (h : ‖a * y‖ < 1) : HasDerivAt (g0 a) (1 - a * y)⁻¹ y := by
  by_cases ha : a = 0
  · subst ha
    rw [C_g0_zero_fun]; simpa using hasDerivAt_id' y
  · rw [C_g0_fun ha]
    have h1 : HasDerivAt (fun y : ℂ => 1 - a * y) (-a) y := by
      simpa using ((hasDerivAt_id y).const_mul a).const_sub 1
    have h2 := ((h1.clog (C_slit h)).neg).div_const a
    convert h2 using 1
    have := C_ne h
    field_simp

theorem g0_analyticAt {a y : ℂ} (h : ‖a * y‖ < 1) : AnalyticAt ℂ (g0 a) y := by
  by_cases ha : a = 0
  · subst ha
    rw [C_g0_zero_fun]; exact analyticAt_id
  · rw [C_g0_fun ha]
    have h1 : AnalyticAt ℂ (fun y : ℂ => 1 - a * y) y :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    exact ((h1.clog (C_slit h)).neg).div_const

theorem exp_neg_mul_g0 {a y : ℂ} (h : ‖a * y‖ < 1) :
    Complex.exp (-(a * g0 a y)) = 1 - a * y := by
  by_cases ha : a = 0
  · subst ha; simp [g0]
  · have e : -(a * g0 a y) = Complex.log (1 - a * y) := by
      simp only [g0, ha, ite_false]; field_simp
    rw [e, Complex.exp_log (C_ne h)]

theorem norm_g0_le {a y : ℂ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r * R < 1)
    (ha : ‖a‖ ≤ r) (hy : ‖y‖ ≤ R) :
    ‖g0 a y‖ ≤ R * (-Real.log (1 - r * R)) / (r * R) := by
  have hrR0 : 0 < r * R := mul_pos hr hR
  have hlog : r * R ≤ -Real.log (1 - r * R) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - r * R by linarith); linarith
  have hay : ‖a * y‖ ≤ r * R := by
    rw [norm_mul]; exact mul_le_mul ha hy (norm_nonneg _) hr.le
  have hay1 : ‖a * y‖ < 1 := lt_of_le_of_lt hay hrR
  rw [show R * (-Real.log (1 - r * R)) / (r * R) = (-Real.log (1 - r * R)) / r by
    field_simp]
  by_cases ha0 : a = 0
  · subst ha0
    simp only [g0, ite_true]
    rw [le_div_iff₀ hr]; nlinarith
  · simp only [g0, ha0, ite_false]
    have hs := (Complex.hasSum_taylorSeries_neg_log' hay1).div_const a
    have hsr := (Real.hasSum_pow_div_log_of_abs_lt_one (x := r * R)
      (by rw [abs_of_pos hrR0]; exact hrR)).div_const r
    refine hs.norm_le_of_bounded hsr ?_
    intro n
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hnc : ((n:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e1 : (a * y) ^ (n + 1) / ((n:ℂ) + 1) / a = a ^ n * y ^ (n+1) / ((n:ℂ) + 1) := by
      field_simp; ring
    have e2 : (r * R) ^ (n + 1) / ((n:ℝ) + 1) / r = r ^ n * R ^ (n+1) / ((n:ℝ) + 1) := by
      field_simp; ring
    have e3 : ‖(n:ℂ) + 1‖ = (n:ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (n+1)
    rw [e1, e2, norm_div, norm_mul, norm_pow, norm_pow, e3]
    gcongr

theorem integral_g0 {a y : ℂ} (h : ‖a * y‖ < 1) :
    ∫ t in (0 : ℝ)..1, g0 a y * Complex.exp (-(a * ((t : ℂ) * g0 a y))) = y := by
  by_cases ha : a = 0
  · subst ha; simp [g0]
  · set g := g0 a y with hg
    have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -Complex.exp (-(a * ((t : ℂ) * g))) / a)
        (g * Complex.exp (-(a * ((t : ℂ) * g)))) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => ((t : ℂ))) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have h2 : HasDerivAt (fun t : ℝ => -(a * ((t : ℂ) * g))) (-(a * (1 * g))) t :=
        ((h1.mul_const g).const_mul a).neg
      have h3 := (h2.cexp.neg).div_const a
      convert h3 using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) ?_]
    · simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, mul_zero, neg_zero,
        Complex.exp_zero]
      rw [hg, exp_neg_mul_g0 h]
      field_simp; ring
    · apply Continuous.intervalIntegrable
      fun_prop

theorem norm_exp_g0_le {a y : ℂ} {ρ t : ℝ} (h : ‖a * y‖ ≤ ρ) (hρ : ρ < 1) (ht : 0 ≤ t) :
    ‖Complex.exp (-(a * ((t : ℂ) * g0 a y)))‖ ≤ (1 + ρ) ^ t := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) h
  by_cases ha : a = 0
  · subst ha; simp; exact Real.one_le_rpow (by linarith) ht
  · have h1 : ‖a * y‖ < 1 := lt_of_le_of_lt h hρ
    have key : -(a * ((t : ℂ) * g0 a y)) = (t : ℂ) * Complex.log (1 - a * y) := by
      simp only [g0, ha, ite_false]; field_simp
    rw [key, Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re,
      Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ ht
    apply Real.log_le_log (norm_pos_iff.mpr (C_ne h1))
    calc ‖1 - a * y‖ ≤ ‖(1:ℂ)‖ + ‖a * y‖ := norm_sub_le _ _
      _ ≤ 1 + ρ := by rw [norm_one]; linarith

/-! ## Group D: perturbation bound -/

theorem poly_eval_sub_eval_zero_eq_integral (p : Polynomial ℂ) (w : ℂ) :
    p.eval w - p.eval 0
      = ∫ t in (0 : ℝ)..1, w * (Polynomial.derivative p).eval ((t : ℂ) * w) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p.eval ((t : ℂ) * w))
      (w * (Polynomial.derivative p).eval ((t : ℂ) * w)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) (1 * w) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
    have h2 := (Polynomial.hasDerivAt p ((t : ℂ) * w)).comp t h1
    rw [one_mul, mul_comm] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · simp
  · apply Continuous.intervalIntegrable
    fun_prop

theorem Qp_derivative_factor (n : ℕ) (z : Fin n → ℂ) (d₀ : ℕ) (h3 : 3 ≤ d₀) (hd : d₀ ≤ n + 1)
    (hz : ∀ j, 1 ≤ ‖z j‖) (s : ℂ) (hs : ‖s‖ < d₀) :
    ∃ E : ℂ, (Polynomial.derivative (Qp n z)).eval s
        = Complex.exp (-(alpha n z * s)) * Complex.exp E ∧ ‖E‖ ≤ epsf d₀ ‖s‖ := by
  have hDr : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hd0R : ((d₀ : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hx0 : 0 ≤ ‖s‖ / ((n + 1 : ℕ) : ℝ) := by positivity
  have hx1 : ‖s‖ / ((n + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hDr]; linarith
  have hu : ∀ j, ‖(z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ))‖ ≤ ‖s‖ / ((n + 1 : ℕ) : ℝ) := by
    intro j
    rw [norm_mul, norm_inv, norm_div, Complex.norm_natCast]
    have : ‖z j‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hz j)
    calc ‖z j‖⁻¹ * (‖s‖ / ((n + 1 : ℕ) : ℝ)) ≤ 1 * (‖s‖ / ((n + 1 : ℕ) : ℝ)) := by gcongr
      _ = ‖s‖ / ((n + 1 : ℕ) : ℝ) := one_mul _
  have hu1 : ∀ j, ‖(z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ))‖ < 1 := fun j => (hu j).trans_lt hx1
  have hne : ∀ j, 1 - (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ)) ≠ 0 := by
    intro j h
    have h' : (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ)) = 1 := by linear_combination -h
    have h1 := hu1 j
    rw [h', norm_one] at h1
    exact lt_irrefl _ h1
  refine ⟨∑ j, (Complex.log (1 - (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ))) +
    (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ))), ?_, ?_⟩
  · rw [Qp_derivative_eval, ← Complex.exp_add, Finset.sum_add_distrib]
    have hsum : ∑ j, (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ)) = alpha n z * s := by
      unfold alpha
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hsum, show -(alpha n z * s) + (∑ j, Complex.log (1 - (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ)))
      + alpha n z * s) = ∑ j, Complex.log (1 - (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ))) by ring]
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl (fun j _ => (Complex.exp_log (hne j)).symm)
  · calc ‖∑ j, (Complex.log (1 - (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ))) +
          (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ)))‖
        ≤ ∑ j, ‖Complex.log (1 - (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ))) +
          (z j)⁻¹ * (s / ((n + 1 : ℕ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (-Real.log (1 - ‖s‖ / ((n + 1 : ℕ) : ℝ)) - ‖s‖ / ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum (fun j _ => (norm_log_one_sub_add_le (hu1 j)).trans
            (phi_mono (norm_nonneg _) (hu j) hx1))
      _ = (((n + 1 : ℕ) : ℝ) - 1) *
            (-Real.log (1 - ‖s‖ / ((n + 1 : ℕ) : ℝ)) - ‖s‖ / ((n + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ ((d₀ : ℝ) - 1) * (-Real.log (1 - ‖s‖ / (d₀ : ℝ)) - ‖s‖ / (d₀ : ℝ)) :=
          phi_scale (by omega) hd (norm_nonneg _) hs
      _ = epsf d₀ ‖s‖ := by
          unfold epsf
          rw [Nat.cast_sub (by omega), Nat.cast_one]

theorem main_perturbation (r_a δ : ℝ) (d₀ : ℕ) (h1 : 0 < r_a) (h2 : r_a < 1) (h3 : 0 < δ)
    (h4 : r_a * (1 + δ) < 1) (h5 : 3 ≤ d₀) (hW : Wmax r_a δ < (d₀ : ℝ))
    (n : ℕ) (z : Fin n → ℂ) (hd : d₀ ≤ n + 1) (hz : ∀ j, 1 ≤ ‖z j‖) (ha : ‖alpha n z‖ ≤ r_a)
    (y : ℂ) (hy : ‖y‖ ≤ 1 + δ) :
    ‖(Qp n z).eval (g0 (alpha n z) y) - y‖ ≤ Wmax r_a δ * Iint r_a δ d₀ := by
  have hay : ‖alpha n z * y‖ ≤ r_a * (1 + δ) := by
    rw [norm_mul]
    exact mul_le_mul ha hy (norm_nonneg _) h1.le
  have hay1 : ‖alpha n z * y‖ < 1 := hay.trans_lt h4
  have hw : ‖g0 (alpha n z) y‖ ≤ Wmax r_a δ :=
    norm_g0_le (r := r_a) (R := 1 + δ) h1 (by linarith) h4 ha hy
  have hWpos := Wmax_pos r_a δ h1 h3 h4
  have hQ0 : (Qp n z).eval 0 = 0 := by
    rw [Qp_eval, zero_div, PP_eval_zero, mul_zero]
  have hQ := poly_eval_sub_eval_zero_eq_integral (Qp n z) (g0 (alpha n z) y)
  rw [hQ0, sub_zero] at hQ
  have hY := integral_g0 hay1
  have hint1 : IntervalIntegrable (fun t : ℝ => g0 (alpha n z) y *
      (Polynomial.derivative (Qp n z)).eval ((t : ℂ) * g0 (alpha n z) y)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hint2 : IntervalIntegrable (fun t : ℝ => g0 (alpha n z) y *
      Complex.exp (-(alpha n z * ((t : ℂ) * g0 (alpha n z) y)))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hdiff : (Qp n z).eval (g0 (alpha n z) y) - y = ∫ t in (0 : ℝ)..1,
      (g0 (alpha n z) y * (Polynomial.derivative (Qp n z)).eval ((t : ℂ) * g0 (alpha n z) y)
        - g0 (alpha n z) y * Complex.exp (-(alpha n z * ((t : ℂ) * g0 (alpha n z) y)))) := by
    rw [intervalIntegral.integral_sub hint1 hint2, ← hQ]
    nth_rewrite 2 [← hY]
    rfl
  have hgint : IntervalIntegrable (fun t : ℝ => Wmax r_a δ * ((1 + r_a * (1 + δ)) ^ t *
      (Real.exp (epsf d₀ (t * Wmax r_a δ)) - 1))) MeasureTheory.volume 0 1 :=
    (integrand_intervalIntegrable r_a δ d₀ (Wmax r_a δ) h1 h3 h5 hWpos.le hW).const_mul _
  have hIeq : ∫ t in (0 : ℝ)..1, Wmax r_a δ * ((1 + r_a * (1 + δ)) ^ t *
      (Real.exp (epsf d₀ (t * Wmax r_a δ)) - 1)) = Wmax r_a δ * Iint r_a δ d₀ := by
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [hdiff, ← hIeq]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall (fun t ht => ?_)) hgint
  obtain ⟨ht0, ht1⟩ := ht
  set w := g0 (alpha n z) y with hwdef
  have htw : ‖(t : ℂ) * w‖ ≤ t * Wmax r_a δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_of_nonneg_left hw ht0.le
  have htW : t * Wmax r_a δ ≤ Wmax r_a δ := by
    calc t * Wmax r_a δ ≤ 1 * Wmax r_a δ := mul_le_mul_of_nonneg_right ht1 hWpos.le
      _ = Wmax r_a δ := one_mul _
  have htWd : t * Wmax r_a δ < (d₀ : ℝ) := htW.trans_lt hW
  obtain ⟨E, hE, hEn⟩ := Qp_derivative_factor n z d₀ h5 hd hz ((t : ℂ) * w) (htw.trans_lt htWd)
  have hEle : ‖E‖ ≤ epsf d₀ (t * Wmax r_a δ) :=
    hEn.trans (epsf_mono (by omega) (norm_nonneg _) htw htWd)
  have hexpb := norm_exp_g0_le (t := t) hay h4 ht0.le
  have hEb : ‖Complex.exp E - 1‖ ≤ Real.exp (epsf d₀ (t * Wmax r_a δ)) - 1 :=
    (norm_cexp_sub_one_le E).trans (by gcongr)
  rw [hE, show w * (Complex.exp (-(alpha n z * ((t : ℂ) * w))) * Complex.exp E) -
      w * Complex.exp (-(alpha n z * ((t : ℂ) * w)))
      = w * (Complex.exp (-(alpha n z * ((t : ℂ) * w))) * (Complex.exp E - 1)) by ring,
    norm_mul, norm_mul]
  apply mul_le_mul hw _ (by positivity) hWpos.le
  apply mul_le_mul hexpb hEb (norm_nonneg _) (by positivity)

/-! ## Group E: inverse branch on a disc via a compact-domain covering -/

theorem E_val_isLocalHomeomorphOn {R : ℝ} :
    IsLocalHomeomorphOn (Subtype.val : Metric.closedBall (0 : ℂ) R → ℂ)
      (Subtype.val ⁻¹' Metric.ball (0 : ℂ) R) := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  refine ⟨Subtype.val ⁻¹' Metric.ball (0 : ℂ) R,
    (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds hx, ?_⟩
  refine ⟨Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  have : Set.range ((Subtype.val : Metric.closedBall (0 : ℂ) R → ℂ) ∘
      (Subtype.val : (Subtype.val ⁻¹' Metric.ball (0 : ℂ) R : Set (Metric.closedBall (0 : ℂ) R))
        → Metric.closedBall (0 : ℂ) R)) = Metric.ball (0 : ℂ) R := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact u.2
    · intro hw
      exact ⟨⟨⟨w, Metric.ball_subset_closedBall hw⟩, hw⟩, rfl⟩
  change IsOpen (Set.range ((Subtype.val : Metric.closedBall (0 : ℂ) R → ℂ) ∘
      (Subtype.val : (Subtype.val ⁻¹' Metric.ball (0 : ℂ) R : Set (Metric.closedBall (0 : ℂ) R))
        → Metric.closedBall (0 : ℂ) R)))
  rw [this]
  exact Metric.isOpen_ball

theorem E_F_isLocalHomeomorphOn {F : ℂ → ℂ} {R : ℝ}
    (hF : ∀ y ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ F y)
    (hF' : ∀ y ∈ Metric.closedBall (0 : ℂ) R, deriv F y ≠ 0) :
    IsLocalHomeomorphOn F (Metric.ball (0 : ℂ) R) := by
  intro y hy
  have hy' := Metric.ball_subset_closedBall hy
  exact ⟨((hF y hy').hasStrictDerivAt.hasStrictFDerivAt_equiv (hF' y hy')).toOpenPartialHomeomorph F,
    HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, by simp⟩

theorem inverse_branch {F : ℂ → ℂ} {R r1 : ℝ} (hR : 0 < R)
    (hF : ∀ y ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ F y)
    (hF' : ∀ y ∈ Metric.closedBall (0 : ℂ) R, deriv F y ≠ 0)
    (hF0 : F 0 = 0) (hr1 : 0 < r1)
    (hsph : ∀ y : ℂ, ‖y‖ = R → r1 ≤ ‖F y‖) :
    ∃ G : ℂ → ℂ, (∀ v ∈ Metric.ball (0 : ℂ) r1, AnalyticAt ℂ G v) ∧ G 0 = 0 ∧
      ∀ v ∈ Metric.ball (0 : ℂ) r1, ‖G v‖ < R ∧ F (G v) = v := by
  classical
  -- strict interior: a point of the closed ball mapped into ball 0 r1 lies in ball 0 R
  have hint : ∀ y : ℂ, ‖y‖ ≤ R → ‖F y‖ < r1 → ‖y‖ < R := by
    intro y hy hFy
    rcases lt_or_eq_of_le hy with h | h
    · exact h
    · exact absurd (hsph y h) (not_le.mpr hFy)
  have : CompactSpace (Metric.closedBall (0 : ℂ) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  set p : Metric.closedBall (0 : ℂ) R → ℂ := F ∘ Subtype.val with hp_def
  have hpc : Continuous p := by
    rw [continuous_iff_continuousAt]
    intro e
    exact (hF e.1 e.2).continuousAt.comp continuous_subtype_val.continuousAt
  have hloc : IsLocalHomeomorphOn p (p ⁻¹' Metric.ball (0 : ℂ) r1) := by
    refine (IsLocalHomeomorphOn.comp (E_F_isLocalHomeomorphOn hF hF') E_val_isLocalHomeomorphOn
      (fun e he => he)).mono ?_
    intro e he
    have h1 : ‖F e.1‖ < r1 := mem_ball_zero_iff.mp he
    have h2 : ‖e.1‖ ≤ R := mem_closedBall_zero_iff.mp e.2
    exact mem_ball_zero_iff.mpr (hint e.1 h2 h1)
  have hcov : IsCoveringMapOn p (Metric.ball (0 : ℂ) r1) :=
    IsCoveringMapOn.of_isLocalHomeomorphOn hpc hloc
  have : ContractibleSpace (Metric.ball (0 : ℂ) r1) :=
    (convex_ball (0 : ℂ) r1).contractibleSpace (Metric.nonempty_ball.mpr hr1)
  have : LocallyPathConnectedSpace (Metric.ball (0 : ℂ) r1) :=
    Metric.isOpen_ball.locallyPathConnectedSpace
  let f : C(Metric.ball (0 : ℂ) r1, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let a0 : Metric.ball (0 : ℂ) r1 := ⟨0, Metric.mem_ball_self hr1⟩
  let e0 : Metric.closedBall (0 : ℂ) R := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have he0 : p e0 = f a0 := by simp [hp_def, e0, f, a0, hF0]
  obtain ⟨L, ⟨hL0, hLp⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts f he0 (fun a => a.2)
  let G : ℂ → ℂ := fun v => if h : v ∈ Metric.ball (0 : ℂ) r1 then (L ⟨v, h⟩).1 else 0
  have hGv : ∀ v (h : v ∈ Metric.ball (0 : ℂ) r1), G v = (L ⟨v, h⟩).1 := by
    intro v h
    simp only [G, h, dite_true]
  have hFG : ∀ v ∈ Metric.ball (0 : ℂ) r1, F (G v) = v := by
    intro v h
    rw [hGv v h]
    exact congrFun hLp ⟨v, h⟩
  have hGR : ∀ v ∈ Metric.ball (0 : ℂ) r1, ‖G v‖ < R := by
    intro v h
    refine hint (G v) ?_ ?_
    · rw [hGv v h]
      exact mem_closedBall_zero_iff.mp (L ⟨v, h⟩).2
    · rw [hFG v h]
      exact mem_ball_zero_iff.mp h
  have hGc : ContinuousOn G (Metric.ball (0 : ℂ) r1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Metric.ball (0 : ℂ) r1).domRestrict G = fun a => (L a).1 := by
      funext a
      exact hGv a.1 a.2
    rw [this]
    exact continuous_subtype_val.comp L.continuous
  refine ⟨G, ?_, ?_, fun v hv => ⟨hGR v hv, hFG v hv⟩⟩
  · intro v0 hv0
    have hy0 : G v0 ∈ Metric.closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.mpr (hGR v0 hv0).le
    have hA := hF (G v0) hy0
    have hD := hF' (G v0) hy0
    have hψ := hA.analyticAt_localInverse hD
    rw [hFG v0 hv0] at hψ
    refine hψ.congr ?_
    have hGat : ContinuousAt G v0 := hGc.continuousAt (Metric.isOpen_ball.mem_nhds hv0)
    have hev := hGat.eventually (hA.hasStrictDerivAt.eventually_left_inverse hD)
    filter_upwards [hev, Metric.isOpen_ball.mem_nhds hv0] with v hv hvb
    rw [hFG v hvb] at hv
    exact hv
  · rw [hGv 0 (Metric.mem_ball_self hr1)]
    have : (⟨0, Metric.mem_ball_self hr1⟩ : Metric.ball (0 : ℂ) r1) = a0 := rfl
    rw [this, hL0]

/-! ## Group F: monodromy, some critical value lies outside the closed unit disc -/

theorem F1_eraseLead_bound (p : Polynomial ℂ) (w : ℂ) (hw : 1 ≤ ‖w‖) :
    ‖p.eraseLead.eval w‖ * ‖w‖ ≤
      (Finset.sum (Finset.range p.natDegree) (fun i => ‖p.eraseLead.coeff i‖)) * ‖w‖ ^ p.natDegree := by
  rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
  · rw [Polynomial.eval_eq_sum_range' h w, Finset.sum_mul]
    calc ‖∑ i ∈ Finset.range p.natDegree, p.eraseLead.coeff i * w ^ i‖ * ‖w‖
        ≤ (∑ i ∈ Finset.range p.natDegree, ‖p.eraseLead.coeff i * w ^ i‖) * ‖w‖ := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ i ∈ Finset.range p.natDegree, ‖p.eraseLead.coeff i‖ * ‖w‖ ^ (i + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [norm_mul, norm_pow, pow_succ]; ring
      _ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.eraseLead.coeff i‖ * ‖w‖ ^ p.natDegree := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi' : i + 1 ≤ p.natDegree := Finset.mem_range.mp hi
          gcongr
  · rw [h]
    simp only [Polynomial.eval_zero, norm_zero, zero_mul]
    positivity

theorem poly_asymptotic (p : Polynomial ℂ) (hp : p ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : ℂ, K ≤ ‖w‖ →
      ‖p.eval w / (p.leadingCoeff * w ^ p.natDegree) - 1‖ < ε := by
  set S := Finset.sum (Finset.range p.natDegree) (fun i => ‖p.eraseLead.coeff i‖) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hb : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hbn : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr hb
  refine ⟨S / (‖p.leadingCoeff‖ * ε) + 1, by positivity, fun w hw => ?_⟩
  have hK1 : 1 ≤ ‖w‖ := le_trans (by linarith [show 0 ≤ S / (‖p.leadingCoeff‖ * ε) by positivity]) hw
  have hw0 : 0 < ‖w‖ := by linarith
  have hw0' : w ≠ 0 := norm_pos_iff.mp hw0
  have hden : p.leadingCoeff * w ^ p.natDegree ≠ 0 := mul_ne_zero hb (pow_ne_zero _ hw0')
  have heq : p.eval w / (p.leadingCoeff * w ^ p.natDegree) - 1
      = p.eraseLead.eval w / (p.leadingCoeff * w ^ p.natDegree) := by
    have hp' : p.eval w = p.eraseLead.eval w + p.leadingCoeff * w ^ p.natDegree := by
      have h := congrArg (Polynomial.eval w) (Polynomial.eraseLead_add_C_mul_X_pow p)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X] at h
      exact h.symm
    rw [hp', add_div, div_self hden]; ring
  rw [heq, norm_div, norm_mul, norm_pow, div_lt_iff₀ (by positivity)]
  have hB := F1_eraseLead_bound p w hK1
  have hSlt : S < ε * ‖p.leadingCoeff‖ * ‖w‖ := by
    have h1 : S / (‖p.leadingCoeff‖ * ε) < ‖w‖ := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hpow : 0 < ‖w‖ ^ p.natDegree := by positivity
  have : ‖p.eraseLead.eval w‖ * ‖w‖ < ε * (‖p.leadingCoeff‖ * ‖w‖ ^ p.natDegree) * ‖w‖ := by
    calc ‖p.eraseLead.eval w‖ * ‖w‖ ≤ S * ‖w‖ ^ p.natDegree := hB
      _ < (ε * ‖p.leadingCoeff‖ * ‖w‖) * ‖w‖ ^ p.natDegree := by gcongr
      _ = ε * (‖p.leadingCoeff‖ * ‖w‖ ^ p.natDegree) * ‖w‖ := by ring
  exact lt_of_mul_lt_mul_right this hw0.le
theorem no_periodic_lift (p : Polynomial ℂ) (hdeg : 2 ≤ p.natDegree) (c : ℝ) (H : ℂ → ℂ)
    (hH : ContinuousOn H {z : ℂ | c < z.re})
    (hper : ∀ z : ℂ, c < z.re → H (z + 2 * Real.pi * Complex.I) = H z)
    (hlift : ∀ z : ℂ, c < z.re → p.eval (H z) = Complex.exp z) : False := by
  have hp : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 1) hdeg
  have hb : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hDpos : 0 < p.natDegree := by omega
  have hDne : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast (by omega : p.natDegree ≠ 0)
  obtain ⟨K, hK0, hK⟩ := poly_asymptotic p hp (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn
    (Polynomial.continuous p).continuousOn
  set c1 : ℝ := max c (Real.log (|M| + 1)) with hc1
  set U : Set ℂ := {z : ℂ | c1 < z.re} with hU
  have hUc : ∀ z ∈ U, c < z.re := fun z hz => lt_of_le_of_lt (le_max_left _ _) hz
  have hHK : ∀ z ∈ U, K < ‖H z‖ := by
    intro z hz
    by_contra hcon
    simp only [not_lt] at hcon
    have h1 := hM (H z) (by simpa [Metric.mem_closedBall, dist_zero_right] using hcon)
    rw [hlift z (hUc z hz), Complex.norm_exp] at h1
    have h2 : Real.log (|M| + 1) < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    have h3 : |M| + 1 < Real.exp z.re := by
      calc |M| + 1 = Real.exp (Real.log (|M| + 1)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp z.re := Real.exp_lt_exp.mpr h2
    linarith [le_abs_self M]
  have hH0 : ∀ z ∈ U, H z ≠ 0 := by
    intro z hz h
    have := hHK z hz
    rw [h, norm_zero] at this
    linarith
  set q : ℂ → ℂ := fun z => p.eval (H z) / (p.leadingCoeff * (H z) ^ p.natDegree) with hq
  have hq_slit : ∀ z ∈ U, q z ∈ Complex.slitPlane := by
    intro z hz
    have h := hK (H z) (hHK z hz).le
    have h2 := Complex.mem_slitPlane_of_norm_lt_one (z := q z - 1) (by simp only [q]; linarith)
    simpa using h2
  set u : ℂ → ℂ := fun z => H z * Complex.exp (Complex.log (q z) / p.natDegree)
    * Complex.exp (-z / p.natDegree) with hu
  have hu_pow : ∀ z ∈ U, (u z) ^ p.natDegree = p.leadingCoeff⁻¹ := by
    intro z hz
    have hq0 : q z ≠ 0 := Complex.slitPlane_ne_zero (hq_slit z hz)
    have e1 : (p.natDegree : ℂ) * (Complex.log (q z) / p.natDegree) = Complex.log (q z) := by
      field_simp
    have e2 : (p.natDegree : ℂ) * (-z / p.natDegree) = -z := by
      field_simp
    simp only [hu]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, e1, e2,
      Complex.exp_log hq0]
    simp only [hq]
    rw [hlift z (hUc z hz), Complex.exp_neg]
    have hHz := hH0 z hz
    have hez := Complex.exp_ne_zero z
    field_simp
  have hHU : ContinuousOn H U := hH.mono (fun z hz => hUc z hz)
  have hqU : ContinuousOn q U := by
    apply ContinuousOn.div ((Polynomial.continuous p).comp_continuousOn hHU)
    · exact continuousOn_const.mul (hHU.pow _)
    · intro z hz
      exact mul_ne_zero hb (pow_ne_zero _ (hH0 z hz))
  have huU : ContinuousOn u U := by
    apply ContinuousOn.mul (ContinuousOn.mul hHU _) _
    · exact ((hqU.clog hq_slit).div_const _).cexp
    · exact ((continuous_neg.div_const _).cexp).continuousOn
  set T : Set ℂ := ((Polynomial.nthRoots p.natDegree p.leadingCoeff⁻¹).toFinset : Set ℂ) with hT
  have hTd : IsDiscrete T := (Finset.finite_toSet _).isDiscrete
  have hmaps : Set.MapsTo u U T := by
    intro z hz
    simp only [hT, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots hDpos).mpr (hu_pow z hz)
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt c1).isPreconnected
  set z0 : ℂ := ((c1 + 1 : ℝ) : ℂ) with hz0_def
  have hz0 : z0 ∈ U := by
    simp only [hU, hz0_def, Set.mem_ofPred_eq, Complex.ofReal_re]
    linarith
  have hz1 : z0 + 2 * Real.pi * Complex.I ∈ U := by
    simp only [hU, hz0_def, Set.mem_ofPred_eq]
    simp
  have heq := hpre.constant_of_mapsTo hTd huU hmaps hz1 hz0
  have hu0 : u z0 ≠ 0 := by
    intro h
    have := hu_pow z0 hz0
    rw [h, zero_pow (by omega)] at this
    exact hb (inv_eq_zero.mp this.symm)
  have hper0 := hper z0 (hUc z0 hz0)
  have hA : u (z0 + 2 * Real.pi * Complex.I)
      = u z0 * Complex.exp (-(2 * Real.pi * Complex.I) / p.natDegree) := by
    simp only [hu, hq, hper0]
    rw [mul_assoc (H z0 * _), ← Complex.exp_add]
    congr 2
    ring
  rw [hA] at heq
  have hone : Complex.exp (-(2 * Real.pi * Complex.I) / p.natDegree) = 1 := by
    exact mul_left_cancel₀ hu0 (heq.trans (mul_one _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hone
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have e : (2 * Real.pi * Complex.I : ℂ) * ((n : ℂ) * (p.natDegree : ℂ) + 1) = 0 := by
    have h1 : -(2 * Real.pi * Complex.I) / (p.natDegree : ℂ) * (p.natDegree : ℂ)
        = -(2 * Real.pi * Complex.I) := div_mul_cancel₀ _ hDne
    rw [hn] at h1
    linear_combination h1
  rcases mul_eq_zero.mp e with h | h
  · exact h2pi h
  · have hz : (n * (p.natDegree : ℤ) + 1 : ℤ) = 0 := by exact_mod_cast h
    have hd2 : (2 : ℤ) ≤ (p.natDegree : ℤ) := by exact_mod_cast hdeg
    rcases le_or_gt 0 n with hn0 | hn0
    · nlinarith
    · nlinarith

theorem F2_lift_exists (p : Polynomial ℂ) {s : Set ℂ}
    (cov : IsCoveringMapOn (fun x => p.eval x) s) {U : Set ℂ} (hUc : Convex ℝ U)
    (hUo : IsOpen U) {z0 : ℂ} (hz0 : z0 ∈ U) (hs : ∀ z ∈ U, Complex.exp z ∈ s) {e0 : ℂ}
    (he0 : p.eval e0 = Complex.exp z0) :
    ∃ F : ℂ → ℂ, ContinuousOn F U ∧ F z0 = e0 ∧ ∀ z ∈ U, p.eval (F z) = Complex.exp z := by
  classical
  have : ContractibleSpace U := hUc.contractibleSpace ⟨z0, hz0⟩
  have : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  let f : C(U, ℂ) := ⟨fun z => Complex.exp z.1, by fun_prop⟩
  obtain ⟨Ht, ⟨hHt0, hHt⟩, -⟩ := cov.existsUnique_continuousMap_lifts f (a₀ := ⟨z0, hz0⟩)
    (e₀ := e0) he0 (fun a => hs a.1 a.2)
  refine ⟨fun z => if h : z ∈ U then Ht ⟨z, h⟩ else 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict (fun z => if h : z ∈ U then Ht ⟨z, h⟩ else 0) = Ht := by
      funext x
      simp [Set.domRestrict, x.2]
    rw [this]
    exact Ht.continuous
  · simp [hz0, hHt0]
  · intro z hz
    simp only [hz, dite_true]
    exact congrFun hHt ⟨z, hz⟩

theorem F2_lift_unique (p : Polynomial ℂ) {s : Set ℂ}
    (cov : IsCoveringMapOn (fun x => p.eval x) s) {U : Set ℂ} (hUc : Convex ℝ U)
    (hUo : IsOpen U) {z0 : ℂ} (hz0 : z0 ∈ U) (hs : ∀ z ∈ U, Complex.exp z ∈ s) {F1 F2 : ℂ → ℂ}
    (h1 : ContinuousOn F1 U) (h2 : ContinuousOn F2 U)
    (hp1 : ∀ z ∈ U, p.eval (F1 z) = Complex.exp z) (hp2 : ∀ z ∈ U, p.eval (F2 z) = Complex.exp z)
    (h0 : F1 z0 = F2 z0) : ∀ z ∈ U, F1 z = F2 z := by
  have : ContractibleSpace U := hUc.contractibleSpace ⟨z0, hz0⟩
  have : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  let f : C(U, ℂ) := ⟨fun z => Complex.exp z.1, by fun_prop⟩
  have hu := cov.existsUnique_continuousMap_lifts f (a₀ := ⟨z0, hz0⟩) (e₀ := F1 z0)
    (hp1 z0 hz0) (fun a => hs a.1 a.2)
  let G1 : C(U, ℂ) := ⟨U.domRestrict F1, h1.domRestrict⟩
  let G2 : C(U, ℂ) := ⟨U.domRestrict F2, h2.domRestrict⟩
  have hG : G1 = G2 := hu.unique (y₁ := G1) (y₂ := G2) ⟨rfl, funext fun x => hp1 x.1 x.2⟩
    ⟨h0.symm, funext fun x => hp2 x.1 x.2⟩
  intro z hz
  exact congrArg (fun G : C(U, ℂ) => G ⟨z, hz⟩) hG

theorem periodic_lift_of_section (p : Polynomial ℂ) {r1 : ℝ} (hr1 : 1 < r1) (g : ℂ → ℂ)
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) r1))
    (hpg : ∀ y ∈ Metric.ball (0 : ℂ) r1, p.eval (g y) = y)
    (hcrit : ∀ c, (Polynomial.derivative p).eval c = 0 → ‖p.eval c‖ ≤ 1) :
    ∃ (c : ℝ) (H : ℂ → ℂ), ContinuousOn H {z : ℂ | c < z.re} ∧
      (∀ z : ℂ, c < z.re → H (z + 2 * Real.pi * Complex.I) = H z) ∧
      (∀ z : ℂ, c < z.re → p.eval (H z) = Complex.exp z) := by
  let s : Set ℂ := ((fun x => p.eval x) '' {k | (Polynomial.derivative p).eval k = 0})ᶜ
  have cov : IsCoveringMapOn (fun x => p.eval x) s := p.isCoveringMapOn_eval
  have hsout : ∀ y : ℂ, 1 < ‖y‖ → y ∈ s := by
    rintro y hy ⟨k, hk, rfl⟩
    exact absurd (hcrit k hk) (not_le.mpr hy)
  have hr : 1 < (1 + r1) / 2 := by linarith
  have hrr1 : (1 + r1) / 2 < r1 := by linarith
  have hcc1 : Real.log ((1 + r1) / 2) < Real.log r1 := Real.log_lt_log (by linarith) hrr1
  set c : ℝ := Real.log ((1 + r1) / 2) with hc_def
  set c1 : ℝ := Real.log r1 with hc1_def
  let U : Set ℂ := {z : ℂ | c < z.re}
  let S : Set ℂ := {z : ℂ | c < z.re} ∩ {z : ℂ | z.re < c1}
  have hUc : Convex ℝ U := convex_halfSpace_re_gt c
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hSc : Convex ℝ S := (convex_halfSpace_re_gt c).inter (convex_halfSpace_re_lt c1)
  have hSo : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hSU : S ⊆ U := fun z hz => hz.1
  have hexpU : ∀ z ∈ U, Complex.exp z ∈ s := by
    intro z hz
    apply hsout
    rw [Complex.norm_exp]
    have h1 : Real.exp c < Real.exp z.re := Real.exp_lt_exp.mpr hz
    rw [hc_def, Real.exp_log (by linarith)] at h1
    linarith
  have hexpS : ∀ z ∈ S, Complex.exp z ∈ Metric.ball (0 : ℂ) r1 := by
    intro z hz
    rw [mem_ball_zero_iff, Complex.norm_exp]
    have h1 : Real.exp z.re < Real.exp c1 := Real.exp_lt_exp.mpr hz.2
    rwa [hc1_def, Real.exp_log (by linarith)] at h1
  let z0 : ℂ := (((c + c1) / 2 : ℝ) : ℂ)
  have hz0S : z0 ∈ S := by
    refine ⟨?_, ?_⟩ <;> simp only [Set.mem_ofPred_eq, z0, Complex.ofReal_re] <;> linarith
  have hz0U : z0 ∈ U := hSU hz0S
  have hshift : ∀ z : ℂ, (z + 2 * Real.pi * Complex.I).re = z.re := by
    intro z
    simp
  have hexp_shift : ∀ z : ℂ, Complex.exp (z + 2 * Real.pi * Complex.I) = Complex.exp z := by
    intro z
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨Ht, hHtc, hHt0, hHtp⟩ := F2_lift_exists p cov hUc hUo hz0U hexpU
    (hpg _ (hexpS z0 hz0S))
  -- Step 1: Ht agrees with g ∘ exp on the strip
  have hagree : ∀ z ∈ S, Ht z = g (Complex.exp z) := by
    refine F2_lift_unique p cov hSc hSo hz0S (fun z hz => hexpU z (hSU hz))
      (hHtc.mono hSU) ?_ (fun z hz => hHtp z (hSU hz)) (fun z hz => hpg _ (hexpS z hz)) hHt0
    exact hg.comp Complex.continuous_exp.continuousOn (fun z hz => hexpS z hz)
  have hz0S' : z0 + 2 * Real.pi * Complex.I ∈ S := by
    refine ⟨?_, ?_⟩ <;> simp only [Set.mem_ofPred_eq, hshift] <;> [exact hz0S.1; exact hz0S.2]
  have hstep : Ht (z0 + 2 * Real.pi * Complex.I) = Ht z0 := by
    rw [hagree _ hz0S', hexp_shift, hHt0]
  -- Step 2: the shifted lift equals Ht
  have hmaps : Set.MapsTo (fun z : ℂ => z + 2 * Real.pi * Complex.I) U U := by
    intro z hz
    simp only [U, Set.mem_ofPred_eq, hshift]
    exact hz
  have hper : ∀ z ∈ U, Ht (z + 2 * Real.pi * Complex.I) = Ht z := by
    refine F2_lift_unique p cov hUc hUo hz0U hexpU
      (hHtc.comp (continuous_id.add continuous_const).continuousOn hmaps) hHtc ?_ hHtp hstep
    intro z hz
    show p.eval (Ht (z + 2 * Real.pi * Complex.I)) = Complex.exp z
    rw [hHtp _ (hmaps hz), hexp_shift]
  exact ⟨c, Ht, hHtc, fun z hz => hper z hz, fun z hz => hHtp z hz⟩

theorem exists_critical_value_gt (p : Polynomial ℂ) (hdeg : 2 ≤ p.natDegree) {r1 : ℝ}
    (hr1 : 1 < r1) (g : ℂ → ℂ) (hg : ContinuousOn g (Metric.ball (0 : ℂ) r1))
    (hpg : ∀ y ∈ Metric.ball (0 : ℂ) r1, p.eval (g y) = y) :
    ∃ c, (Polynomial.derivative p).eval c = 0 ∧ 1 < ‖p.eval c‖ := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  obtain ⟨c, H, hH1, hH2, hH3⟩ := periodic_lift_of_section p hr1 g hg hpg h
  exact no_periodic_lift p hdeg c H hH1 hH2 hH3

/-! ## Group G: assembly of Part 1 -/

theorem F_analyticAt (n : ℕ) (z : Fin n → ℂ) {y : ℂ} (hy : ‖alpha n z * y‖ < 1) :
    AnalyticAt ℂ (fun y => (Qp n z).eval (g0 (alpha n z) y)) y := by
  have hp : AnalyticAt ℂ (fun w => (Qp n z).eval w) (g0 (alpha n z) y) :=
    (Polynomial.differentiable (Qp n z)).analyticAt _
  exact hp.comp (g0_analyticAt hy)

theorem F_deriv_ne_zero (r_a δ : ℝ) (d₀ : ℕ) (h1 : 0 < r_a) (h3 : 0 < δ)
    (h4 : r_a * (1 + δ) < 1) (h5 : 3 ≤ d₀) (hW : Wmax r_a δ < (d₀ : ℝ))
    (n : ℕ) (z : Fin n → ℂ) (hd : d₀ ≤ n + 1) (hz : ∀ j, 1 ≤ ‖z j‖) (ha : ‖alpha n z‖ ≤ r_a)
    (y : ℂ) (hy : ‖y‖ ≤ 1 + δ) :
    deriv (fun y => (Qp n z).eval (g0 (alpha n z) y)) y ≠ 0 := by
  have hρ : r_a * (1 + δ) < 1 := h4
  have hαy : ‖alpha n z * y‖ < 1 := by
    rw [norm_mul]
    calc ‖alpha n z‖ * ‖y‖ ≤ r_a * (1 + δ) := mul_le_mul ha hy (norm_nonneg _) h1.le
      _ < 1 := hρ
  have hD : HasDerivAt (fun y => (Qp n z).eval (g0 (alpha n z) y))
      ((Polynomial.derivative (Qp n z)).eval (g0 (alpha n z) y) * (1 - alpha n z * y)⁻¹) y :=
    (Polynomial.hasDerivAt (Qp n z) (g0 (alpha n z) y)).comp y (g0_hasDerivAt hαy)
  rw [hD.deriv]
  have hne : ∀ u : ℂ, ‖u‖ < 1 → (1 : ℂ) - u ≠ 0 := by
    intro u hu h
    have : u = 1 := by linear_combination -h
    rw [this, norm_one] at hu
    exact lt_irrefl _ hu
  apply mul_ne_zero
  · rw [Qp_derivative_eval, Finset.prod_ne_zero_iff]
    intro j _
    apply hne
    have hw : ‖g0 (alpha n z) y‖ ≤ Wmax r_a δ :=
      norm_g0_le (r := r_a) (R := 1 + δ) h1 (by linarith) hρ ha hy
    have hzj : ‖(z j)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (hz j)
    have hdpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hd' : (d₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    have hq : ‖g0 (alpha n z) y / ((n + 1 : ℕ) : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_natCast, div_lt_one hdpos]
      linarith
    rw [norm_mul]
    calc ‖(z j)⁻¹‖ * ‖g0 (alpha n z) y / ((n + 1 : ℕ) : ℂ)‖
        ≤ 1 * ‖g0 (alpha n z) y / ((n + 1 : ℕ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hzj (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hq
  · exact inv_ne_zero (hne _ hαy)

theorem part1 (r_a δ : ℝ) (d₀ : ℕ) (h1 : 0 < r_a) (h2 : r_a < 1) (h3 : 0 < δ)
    (h4 : r_a * (1 + δ) < 1) (h5 : 3 ≤ d₀) (hW : Wmax r_a δ < (d₀ : ℝ))
    (hI : Wmax r_a δ * Iint r_a δ d₀ < δ)
    (n : ℕ) (z : Fin n → ℂ) (hd : d₀ ≤ n + 1) (hz : ∀ j, 1 ≤ ‖z j‖) (ha : ‖alpha n z‖ ≤ r_a) :
    (∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) ∧
        Set.InjOn g (Metric.closedBall (0 : ℂ) 1) ∧ g 0 = 0 ∧
        ∀ y ∈ Metric.closedBall (0 : ℂ) 1,
          ((n + 1 : ℕ) : ℂ) * (PP n z).eval (g y / ((n + 1 : ℕ) : ℂ)) = y) ∧
      (∃ k : Fin n, 1 < ((n + 1 : ℕ) : ℝ) * ‖(PP n z).eval (z k)‖) := by
  have hz0 : ∀ j, z j ≠ 0 := by
    intro j h
    have := hz j
    rw [h, norm_zero] at this
    linarith
  have hαy : ∀ y : ℂ, ‖y‖ ≤ 1 + δ → ‖alpha n z * y‖ < 1 := by
    intro y hy
    rw [norm_mul]
    calc ‖alpha n z‖ * ‖y‖ ≤ r_a * (1 + δ) := mul_le_mul ha hy (norm_nonneg _) h1.le
      _ < 1 := h4
  have hr1 : 1 < 1 + δ - Wmax r_a δ * Iint r_a δ d₀ := by linarith
  have hsph : ∀ y : ℂ, ‖y‖ = 1 + δ →
      1 + δ - Wmax r_a δ * Iint r_a δ d₀ ≤ ‖(Qp n z).eval (g0 (alpha n z) y)‖ := by
    intro y hy
    have hm := main_perturbation r_a δ d₀ h1 h2 h3 h4 h5 hW n z hd hz ha y hy.le
    have ht := norm_sub_norm_le y ((Qp n z).eval (g0 (alpha n z) y))
    rw [norm_sub_rev] at ht
    linarith
  obtain ⟨G, hGan, hG0, hG⟩ := inverse_branch
    (F := fun y => (Qp n z).eval (g0 (alpha n z) y)) (R := 1 + δ)
    (r1 := 1 + δ - Wmax r_a δ * Iint r_a δ d₀) (by linarith)
    (fun y hy => F_analyticAt n z (hαy y (mem_closedBall_zero_iff.mp hy)))
    (fun y hy => F_deriv_ne_zero r_a δ d₀ h1 h3 h4 h5 hW n z hd hz ha y
      (mem_closedBall_zero_iff.mp hy))
    (by simp [g0_zero, Qp_eval, PP_eval_zero]) (by linarith) hsph
  have hgan : ∀ v ∈ Metric.ball (0 : ℂ) (1 + δ - Wmax r_a δ * Iint r_a δ d₀),
      AnalyticAt ℂ (fun v => g0 (alpha n z) (G v)) v :=
    fun v hv => (g0_analyticAt (hαy _ (hG v hv).1.le)).comp (hGan v hv)
  have hQg : ∀ v ∈ Metric.ball (0 : ℂ) (1 + δ - Wmax r_a δ * Iint r_a δ d₀),
      (Qp n z).eval (g0 (alpha n z) (G v)) = v := fun v hv => (hG v hv).2
  have hsub : Metric.closedBall (0 : ℂ) 1
      ⊆ Metric.ball (0 : ℂ) (1 + δ - Wmax r_a δ * Iint r_a δ d₀) :=
    Metric.closedBall_subset_ball hr1
  refine ⟨⟨fun v => g0 (alpha n z) (G v), fun v hv => hgan v (hsub hv), ?_, ?_, ?_⟩, ?_⟩
  · intro y1 hy1 y2 hy2 h
    have e1 := hQg y1 (hsub hy1)
    have e2 := hQg y2 (hsub hy2)
    simp only at h
    rw [h, e2] at e1
    exact e1.symm
  · simp [hG0, g0_zero]
  · intro y hy
    rw [← Qp_eval]
    exact hQg y (hsub hy)
  · have hn : 2 ≤ n := by omega
    have hdeg : 2 ≤ (Qp n z).natDegree := by rw [Qp_natDegree n z hz0]; omega
    have hgc : ContinuousOn (fun v => g0 (alpha n z) (G v))
        (Metric.ball (0 : ℂ) (1 + δ - Wmax r_a δ * Iint r_a δ d₀)) :=
      fun v hv => (hgan v hv).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc1⟩ := exists_critical_value_gt (Qp n z) hdeg hr1 _ hgc hQg
    obtain ⟨k, rfl⟩ := Qp_crit n z hz0 c hc
    refine ⟨k, ?_⟩
    have hd0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [Qp_eval, mul_div_cancel_left₀ _ hd0, norm_mul, Complex.norm_natCast] at hc1
    exact hc1

/-! ## Group H: generic numerics (majorants and exact polynomial integral) -/

theorem neg_log_one_sub_le_of_sum {ρ Lb : ℝ} (N : ℕ) (h1 : ρ < 1) (hLb : 0 ≤ Lb)
    (h : 1 / (1 - ρ) ≤ ∑ i ∈ Finset.range N, Lb ^ i / (i.factorial : ℝ)) :
    -Real.log (1 - ρ) ≤ Lb := by
  have hpos : 0 < 1 - ρ := by linarith
  rw [← Real.log_inv, Real.log_le_iff_le_exp (inv_pos.mpr hpos)]
  calc (1 - ρ)⁻¹ = 1 / (1 - ρ) := (one_div _).symm
    _ ≤ _ := h
    _ ≤ Real.exp Lb := Real.sum_le_exp_of_nonneg hLb N

theorem integral_majorant (ρ a b : ℝ) :
    ∫ t in (0 : ℝ)..1, (1 + ρ * t) * ((a * t ^ 2 + b * t ^ 3) + 3 / 4 * (a * t ^ 2 + b * t ^ 3) ^ 2)
      = a / 3 + b / 4 + 3 / 4 * (a ^ 2 / 5 + a * b / 3 + b ^ 2 / 7)
        + ρ * (a / 4 + b / 5 + 3 / 4 * (a ^ 2 / 6 + 2 * a * b / 7 + b ^ 2 / 8)) := by
  have h : ∀ t : ℝ, (1 + ρ * t) * ((a * t ^ 2 + b * t ^ 3) + 3 / 4 * (a * t ^ 2 + b * t ^ 3) ^ 2)
      = a * t ^ 2 + b * t ^ 3 + (3 / 4 * a ^ 2) * t ^ 4 + (3 / 2 * a * b) * t ^ 5
        + (3 / 4 * b ^ 2) * t ^ 6 + ρ * a * t ^ 3 + ρ * b * t ^ 4 + (3 / 4 * ρ * a ^ 2) * t ^ 5
        + (3 / 2 * ρ * a * b) * t ^ 6 + (3 / 4 * ρ * b ^ 2) * t ^ 7 := by
    intro t; ring
  simp_rw [h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => a * t ^ 3 / 3 + b * t ^ 4 / 4 + (3 / 4 * a ^ 2) * t ^ 5 / 5
      + (3 / 2 * a * b) * t ^ 6 / 6 + (3 / 4 * b ^ 2) * t ^ 7 / 7 + ρ * a * t ^ 4 / 4
      + ρ * b * t ^ 5 / 5 + (3 / 4 * ρ * a ^ 2) * t ^ 6 / 6 + (3 / 2 * ρ * a * b) * t ^ 7 / 7
      + (3 / 4 * ρ * b ^ 2) * t ^ 8 / 8)]
  · ring
  · intro t _
    have := ((((((((((hasDerivAt_pow 3 t).const_mul a).div_const 3).add
      (((hasDerivAt_pow 4 t).const_mul b).div_const 4)).add
      (((hasDerivAt_pow 5 t).const_mul (3 / 4 * a ^ 2)).div_const 5)).add
      (((hasDerivAt_pow 6 t).const_mul (3 / 2 * a * b)).div_const 6)).add
      (((hasDerivAt_pow 7 t).const_mul (3 / 4 * b ^ 2)).div_const 7)).add
      (((hasDerivAt_pow 4 t).const_mul (ρ * a)).div_const 4)).add
      (((hasDerivAt_pow 5 t).const_mul (ρ * b)).div_const 5)).add
      (((hasDerivAt_pow 6 t).const_mul (3 / 4 * ρ * a ^ 2)).div_const 6)).add
      (((hasDerivAt_pow 7 t).const_mul (3 / 2 * ρ * a * b)).div_const 7)
    have h2 := this.add (((hasDerivAt_pow 8 t).const_mul (3 / 4 * ρ * b ^ 2)).div_const 8)
    convert h2 using 1
    push_cast
    ring
  · apply Continuous.intervalIntegrable; fun_prop

/-- Cubic majorant of `phi y = -log (1 - y) - y`: the tail `sum_{m >= 3} y^m / m` is at most
`(1/3) sum_{m >= 3} y^m`. -/
theorem H_phi_le_cubic {y c : ℝ} (hy0 : 0 ≤ y) (hyc : y ≤ c) (hc : c < 1) :
    -Real.log (1 - y) - y ≤ y ^ 2 / 2 + y ^ 3 / (3 * (1 - c)) := by
  have hy1 : y < 1 := lt_of_le_of_lt hyc hc
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |y| < 1 by rw [abs_of_nonneg hy0]; exact hy1)
  have hs3 := (hasSum_nat_add_iff' 2).mpr hs
  have hg := (hasSum_geometric_of_lt_one hy0 hy1).mul_left (y ^ 3 / 3)
  have hterm : ∀ n : ℕ, y ^ (n + 2 + 1) / (((n + 2 : ℕ) : ℝ) + 1) ≤ y ^ 3 / 3 * y ^ n := by
    intro n
    rw [show y ^ 3 / 3 * y ^ n = y ^ (n + 2 + 1) / 3 by ring]
    apply div_le_div_of_nonneg_left (pow_nonneg hy0 _) (by norm_num)
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hle := hasSum_le hterm hs3 hg
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hle
  norm_num at hle
  have h1y : 0 < 1 - y := by linarith
  have h1c : 0 < 1 - c := by linarith
  have hfin : y ^ 3 / 3 * (1 - y)⁻¹ ≤ y ^ 3 / (3 * (1 - c)) := by
    rw [show y ^ 3 / 3 * (1 - y)⁻¹ = y ^ 3 / (3 * (1 - y)) by field_simp]
    apply div_le_div_of_nonneg_left (pow_nonneg hy0 _) (by positivity)
    linarith
  linarith

theorem integrand_le_majorant (r_a δ : ℝ) (d₀ : ℕ) (Wb a b : ℝ) (h1 : 0 < r_a) (h3 : 0 < δ)
    (h4 : r_a * (1 + δ) < 1) (h5 : 3 ≤ d₀) (hW0 : 0 ≤ Wb) (hWd : Wb < (d₀ : ℝ))
    (ha : ((d₀ : ℝ) - 1) * Wb ^ 2 / (2 * (d₀ : ℝ) ^ 2) ≤ a)
    (hb : ((d₀ : ℝ) - 1) * Wb ^ 3 / (3 * (d₀ : ℝ) ^ 3 * (1 - Wb / d₀)) ≤ b)
    (hab : a + b ≤ 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + r_a * (1 + δ)) ^ t * (Real.exp (epsf d₀ (t * Wb)) - 1)
      ≤ (1 + r_a * (1 + δ) * t) * ((a * t ^ 2 + b * t ^ 3) + 3 / 4 * (a * t ^ 2 + b * t ^ 3) ^ 2) := by
  have hρ0 : 0 < r_a * (1 + δ) := mul_pos h1 (by linarith)
  have hd0 : (3 : ℝ) ≤ d₀ := by exact_mod_cast h5
  have hdpos : (0 : ℝ) < d₀ := by linarith
  have hc1 : Wb / d₀ < 1 := (div_lt_one hdpos).mpr hWd
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = t * Wb / d₀ := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (mul_nonneg ht0 hW0) hdpos.le
  have hyc : y ≤ Wb / d₀ := by
    rw [hy]
    apply div_le_div_of_nonneg_right _ hdpos.le
    nlinarith
  have hy1 : y < 1 := lt_of_le_of_lt hyc hc1
  have hphi := H_phi_le_cubic hy0 hyc hc1
  have hphi0 := phi_nonneg hy0 hy1
  have hcast : ((d₀ - 1 : ℕ) : ℝ) = (d₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have heps : epsf d₀ (t * Wb) = ((d₀ : ℝ) - 1) * (-Real.log (1 - y) - y) := by
    unfold epsf; rw [hcast, ← hy]
  have hA0 : 0 ≤ ((d₀ : ℝ) - 1) * Wb ^ 2 / (2 * (d₀ : ℝ) ^ 2) := by
    apply div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
  have hB0 : 0 ≤ ((d₀ : ℝ) - 1) * Wb ^ 3 / (3 * (d₀ : ℝ) ^ 3 * (1 - Wb / d₀)) := by
    apply div_nonneg (mul_nonneg (by linarith) (pow_nonneg hW0 3))
    exact mul_nonneg (by positivity) (by linarith)
  have ha0 : 0 ≤ a := hA0.trans ha
  have hb0 : 0 ≤ b := hB0.trans hb
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have hepsu : epsf d₀ (t * Wb) ≤ a * t ^ 2 + b * t ^ 3 := by
    rw [heps]
    have key : ((d₀ : ℝ) - 1) * (y ^ 2 / 2 + y ^ 3 / (3 * (1 - Wb / d₀)))
        = t ^ 2 * (((d₀ : ℝ) - 1) * Wb ^ 2 / (2 * (d₀ : ℝ) ^ 2))
          + t ^ 3 * (((d₀ : ℝ) - 1) * Wb ^ 3 / (3 * (d₀ : ℝ) ^ 3 * (1 - Wb / d₀))) := by
      have hK : (1 - Wb / (d₀ : ℝ)) ≠ 0 := by linarith
      have hdne : (d₀ : ℝ) ≠ 0 := hdpos.ne'
      rw [hy]
      generalize hK' : (1 - Wb / (d₀ : ℝ)) = K at hK ⊢
      field_simp
    calc ((d₀ : ℝ) - 1) * (-Real.log (1 - y) - y)
        ≤ ((d₀ : ℝ) - 1) * (y ^ 2 / 2 + y ^ 3 / (3 * (1 - Wb / d₀))) :=
          mul_le_mul_of_nonneg_left hphi (by linarith)
      _ = _ := key
      _ ≤ t ^ 2 * a + t ^ 3 * b := by
          linarith [mul_le_mul_of_nonneg_left ha ht2, mul_le_mul_of_nonneg_left hb ht3]
      _ = a * t ^ 2 + b * t ^ 3 := by ring
  have heps0 : 0 ≤ epsf d₀ (t * Wb) := by
    rw [heps]; exact mul_nonneg (by linarith) hphi0
  have hu0 : 0 ≤ a * t ^ 2 + b * t ^ 3 := by
    linarith [mul_nonneg ha0 ht2, mul_nonneg hb0 ht3]
  have hu1 : a * t ^ 2 + b * t ^ 3 ≤ 1 := by
    have h2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
    have h3' : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1
    have : a * t ^ 2 ≤ a := by nlinarith
    have : b * t ^ 3 ≤ b := by nlinarith
    linarith
  have hexp := Real.exp_bound' hu0 hu1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
  norm_num at hexp
  have hE : Real.exp (epsf d₀ (t * Wb)) - 1
      ≤ (a * t ^ 2 + b * t ^ 3) + 3 / 4 * (a * t ^ 2 + b * t ^ 3) ^ 2 := by
    have := Real.exp_le_exp.mpr hepsu
    linarith
  have hB : (1 + r_a * (1 + δ)) ^ t ≤ 1 + r_a * (1 + δ) * t := by
    have := rpow_one_add_le_one_add_mul_self (s := r_a * (1 + δ)) (by linarith) ht0 ht1
    linarith [mul_comm t (r_a * (1 + δ))]
  exact mul_le_mul hB hE (sub_nonneg.mpr (Real.one_le_exp heps0))
    (add_nonneg zero_le_one (mul_nonneg hρ0.le ht0))

theorem Iint_le (r_a δ : ℝ) (d₀ : ℕ) (Wb : ℝ) (h1 : 0 < r_a) (h3 : 0 < δ)
    (h4 : r_a * (1 + δ) < 1) (h5 : 3 ≤ d₀) (hWb : Wmax r_a δ ≤ Wb) (hWd : Wb < (d₀ : ℝ)) :
    0 ≤ Iint r_a δ d₀ ∧
      Iint r_a δ d₀ ≤ ∫ t in (0 : ℝ)..1, (1 + r_a * (1 + δ)) ^ t * (Real.exp (epsf d₀ (t * Wb)) - 1) := by
  have hWpos := Wmax_pos r_a δ h1 h3 h4
  have hWmd : Wmax r_a δ < d₀ := lt_of_le_of_lt hWb hWd
  have hd1 : 1 ≤ d₀ := by omega
  have hρ0 : 0 < r_a * (1 + δ) := mul_pos h1 (by linarith)
  unfold Iint
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    apply mul_nonneg (Real.rpow_nonneg (by linarith) _)
    rw [sub_nonneg]
    apply Real.one_le_exp
    apply epsf_nonneg hd1 (mul_nonneg ht.1 hWpos.le)
    calc t * Wmax r_a δ ≤ 1 * Wmax r_a δ := mul_le_mul_of_nonneg_right ht.2 hWpos.le
      _ = Wmax r_a δ := one_mul _
      _ < d₀ := hWmd
  · apply intervalIntegral.integral_mono_on zero_le_one
      (integrand_intervalIntegrable r_a δ d₀ (Wmax r_a δ) h1 h3 h5 hWpos.le hWmd)
      (integrand_intervalIntegrable r_a δ d₀ Wb h1 h3 h5 (hWpos.le.trans hWb) hWd)
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
    rw [sub_le_sub_iff_right, Real.exp_le_exp]
    apply epsf_mono hd1 (mul_nonneg ht.1 hWpos.le) (mul_le_mul_of_nonneg_left hWb ht.1)
    calc t * Wb ≤ 1 * Wb := mul_le_mul_of_nonneg_right ht.2 (hWpos.le.trans hWb)
      _ = Wb := one_mul _
      _ < d₀ := hWd

theorem numeric_bound (r_a δ : ℝ) (d₀ : ℕ) (Lb Wb a b : ℝ)
    (h1 : 0 < r_a) (h3 : 0 < δ) (h4 : r_a * (1 + δ) < 1) (h5 : 3 ≤ d₀)
    (hL : -Real.log (1 - r_a * (1 + δ)) ≤ Lb)
    (hWb : (1 + δ) * Lb / (r_a * (1 + δ)) ≤ Wb) (hWd : Wb < (d₀ : ℝ))
    (ha : ((d₀ : ℝ) - 1) * Wb ^ 2 / (2 * (d₀ : ℝ) ^ 2) ≤ a)
    (hb : ((d₀ : ℝ) - 1) * Wb ^ 3 / (3 * (d₀ : ℝ) ^ 3 * (1 - Wb / d₀)) ≤ b)
    (hab : a + b ≤ 1)
    (hJ : Wb * (a / 3 + b / 4 + 3 / 4 * (a ^ 2 / 5 + a * b / 3 + b ^ 2 / 7)
        + r_a * (1 + δ) * (a / 4 + b / 5 + 3 / 4 * (a ^ 2 / 6 + 2 * a * b / 7 + b ^ 2 / 8))) < δ) :
    Wmax r_a δ < (d₀ : ℝ) ∧ Wmax r_a δ * Iint r_a δ d₀ < δ := by
  have hρ0 : 0 < r_a * (1 + δ) := mul_pos h1 (by linarith)
  have hWpos := Wmax_pos r_a δ h1 h3 h4
  have hWle : Wmax r_a δ ≤ Wb := by
    refine le_trans ?_ hWb
    unfold Wmax
    gcongr
  have hWb0 : 0 ≤ Wb := hWpos.le.trans hWle
  refine ⟨lt_of_le_of_lt hWle hWd, ?_⟩
  obtain ⟨hI0, hI⟩ := Iint_le r_a δ d₀ Wb h1 h3 h4 h5 hWle hWd
  have hmaj := intervalIntegral.integral_mono_on zero_le_one
    (integrand_intervalIntegrable r_a δ d₀ Wb h1 h3 h5 hWb0 hWd)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (fun t ht => integrand_le_majorant r_a δ d₀ Wb a b h1 h3 h4 h5 hWb0 hWd ha hb hab t ht.1 ht.2)
  rw [integral_majorant] at hmaj
  calc Wmax r_a δ * Iint r_a δ d₀ ≤ Wb * Iint r_a δ d₀ := mul_le_mul_of_nonneg_right hWle hI0
    _ ≤ _ := mul_le_mul_of_nonneg_left (hI.trans hmaj) hWb0
    _ < δ := hJ

/-! ## Group I: the four numeric instances of Part 2 -/

theorem inst1 : Wmax (1 / 2) (6 / 25) < ((9 : ℕ) : ℝ) ∧
    Wmax (1 / 2) (6 / 25) * Iint (1 / 2) (6 / 25) 9 < 6 / 25 := by
  have hL : -Real.log (1 - 1 / 2 * (1 + 6 / 25)) ≤ (121 / 125 : ℝ) :=
    neg_log_one_sub_le_of_sum 12 (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  exact numeric_bound (1 / 2) (6 / 25) 9 (121 / 125) (242 / 125) (1851 / 10000) (339 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem inst2 : Wmax (3 / 5) (19 / 100) < ((14 : ℕ) : ℝ) ∧
    Wmax (3 / 5) (19 / 100) * Iint (3 / 5) (19 / 100) 14 < 19 / 100 := by
  have hL : -Real.log (1 - 3 / 5 * (1 + 19 / 100)) ≤ (313 / 250 : ℝ) :=
    neg_log_one_sub_le_of_sum 12 (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  exact numeric_bound (3 / 5) (19 / 100) 14 (313 / 250) (2087 / 1000) (289 / 2000) (169 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem inst3 : Wmax (7 / 10) (3 / 20) < ((25 : ℕ) : ℝ) ∧
    Wmax (7 / 10) (3 / 20) * Iint (7 / 10) (3 / 20) 25 < 3 / 20 := by
  have hL : -Real.log (1 - 7 / 10 * (1 + 3 / 20)) ≤ (327 / 200 : ℝ) :=
    neg_log_one_sub_le_of_sum 14 (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  exact numeric_bound (7 / 10) (3 / 20) 25 (327 / 200) (292 / 125) (131 / 1250) (9 / 1250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem inst4 : Wmax (17 / 20) (2 / 25) < ((96 : ℕ) : ℝ) ∧
    Wmax (17 / 20) (2 / 25) * Iint (17 / 20) (2 / 25) 96 < 2 / 25 := by
  have hL : -Real.log (1 - 17 / 20 * (1 + 2 / 25)) ≤ (1251 / 500 : ℝ) :=
    neg_log_one_sub_le_of_sum 16 (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  exact numeric_bound (17 / 20) (2 / 25) 96 (1251 / 500) (368 / 125) (447 / 10000) (1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DSRM

theorem Conjectures.Goldbach.DualsmaleRoucheRescalingAndMonodromy : ((∀ (r_a δ : ℝ) (d₀ : ℕ), 0 < r_a → r_a < 1 → 0 < δ → r_a * (1 + δ) < 1 → 3 ≤ d₀ → let ρ : ℝ := r_a * (1 + δ); let W_max : ℝ := (1 + δ) * (-Real.log (1 - ρ)) / ρ; let ε_d₀ : ℝ → ℝ := fun x => ((d₀ - 1 : ℕ) : ℝ) * (-Real.log (1 - x / (d₀ : ℝ)) - x / (d₀ : ℝ)); W_max < (d₀ : ℝ) → W_max * intervalIntegral (fun t : ℝ => (1 + ρ) ^ t * (Real.exp (ε_d₀ (t * W_max)) - 1)) 0 1 MeasureTheory.volume < δ → ∀ (n : ℕ) (ζ : Fin n → ℂ), d₀ ≤ n + 1 → (∀ j : Fin n, 1 ≤ ‖ζ j‖) → ‖((n + 1 : ℕ) : ℂ)⁻¹ * Finset.sum Finset.univ (fun j : Fin n => (ζ j)⁻¹)‖ ≤ r_a → let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X); let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)); (∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) ∧ Set.InjOn g (Metric.closedBall (0 : ℂ) 1) ∧ g 0 = 0 ∧ ∀ y ∈ Metric.closedBall (0 : ℂ) 1, ((n + 1 : ℕ) : ℂ) * P.eval (g y / ((n + 1 : ℕ) : ℂ)) = y) ∧ (∃ k : Fin n, 1 < ((n + 1 : ℕ) : ℝ) * ‖P.eval (ζ k)‖)) ∧ (∀ (n : ℕ) (ζ : Fin n → ℂ), 1 ≤ n → (∀ j : Fin n, ‖ζ j‖ = 1) → let α : ℂ := ((n + 1 : ℕ) : ℂ)⁻¹ * Finset.sum Finset.univ (fun j : Fin n => (ζ j)⁻¹); let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X); let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)); ((9 ≤ n + 1 ∧ ‖α‖ ≤ (1 : ℝ) / 2) ∨ (14 ≤ n + 1 ∧ ‖α‖ ≤ (3 : ℝ) / 5) ∨ (25 ≤ n + 1 ∧ ‖α‖ ≤ (7 : ℝ) / 10) ∨ (96 ≤ n + 1 ∧ ‖α‖ ≤ (17 : ℝ) / 20)) → ∃ k : Fin n, 1 < ((n + 1 : ℕ) : ℝ) * ‖P.eval (ζ k) / ζ k‖)) := by
  refine ⟨?_, ?_⟩
  · intro r_a δ d₀ h1 h2 h3 h4 h5 ρ W ε hW hI n ζ hd hz ha P' P
    exact DSRM.part1 r_a δ d₀ h1 h2 h3 h4 h5 hW hI n ζ hd hz ha
  · intro n ζ _hn hz α P' P hcase
    have hz' : ∀ j, 1 ≤ ‖ζ j‖ := fun j => (hz j).ge
    have key : ∀ (r_a δ : ℝ) (d₀ : ℕ), 0 < r_a → r_a < 1 → 0 < δ → r_a * (1 + δ) < 1 →
        3 ≤ d₀ → (DSRM.Wmax r_a δ < (d₀ : ℝ) ∧ DSRM.Wmax r_a δ * DSRM.Iint r_a δ d₀ < δ) →
        d₀ ≤ n + 1 → ‖α‖ ≤ r_a →
        ∃ k : Fin n, 1 < ((n + 1 : ℕ) : ℝ) * ‖P.eval (ζ k) / ζ k‖ := by
      intro r_a δ d₀ h1 h2 h3 h4 h5 hnum hd ha
      obtain ⟨k, hk⟩ := (DSRM.part1 r_a δ d₀ h1 h2 h3 h4 h5 hnum.1 hnum.2 n ζ hd hz' ha).2
      refine ⟨k, ?_⟩
      rw [norm_div, hz k, div_one]
      exact hk
    rcases hcase with ⟨hd, ha⟩ | ⟨hd, ha⟩ | ⟨hd, ha⟩ | ⟨hd, ha⟩
    · exact key (1 / 2) (6 / 25) 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) DSRM.inst1 hd ha
    · exact key (3 / 5) (19 / 100) 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) DSRM.inst2 hd ha
    · exact key (7 / 10) (3 / 20) 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) DSRM.inst3 hd ha
    · exact key (17 / 20) (2 / 25) 96 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) DSRM.inst4 hd ha
