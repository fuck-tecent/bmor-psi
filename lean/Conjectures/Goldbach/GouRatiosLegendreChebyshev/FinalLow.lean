import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalDefs
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.ZetaBounds

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

namespace FL

/-! ### Fubini for continuous functions on boxes -/

/-- Swap of two interval integrals for a jointly continuous function. -/
theorem swap2 {F : ℝ → ℝ → ℂ} (hF : Continuous F.uncurry) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- Moving the first of three interval integrals to the innermost position. -/
theorem swap3 {F : ℝ → ℝ → ℝ → ℂ} (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (a b c d e f : ℝ) :
    ∫ t in a..b, ∫ y in c..d, ∫ w in e..f, F t y w =
      ∫ y in c..d, ∫ w in e..f, ∫ t in a..b, F t y w := by
  have h0 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (w : ℝ) => F p.1 p.2 w) :=
    hF.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2))
  have h1 : Continuous (Function.uncurry fun t y => ∫ w in e..f, F t y w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h0 e f
  rw [swap2 h1]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have h2 : Continuous (Function.uncurry fun t w => F t y w) :=
    hF.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, y, q.2))
  exact swap2 h2 a b e f

/-! ### Cauchy-Schwarz on an interval -/

theorem cs_aux {I1 I2 L m : ℝ} (hL : 0 < L) (hm : m * L = I1)
    (h0 : 0 ≤ I2 - 2 * m * I1 + m ^ 2 * L) : I1 ^ 2 ≤ L * I2 := by
  have h := mul_nonneg hL.le h0
  have key : L * (I2 - 2 * m * I1 + m ^ 2 * L) = L * I2 - I1 ^ 2 := by
    rw [← hm]
    ring
  linarith

/-- Cauchy-Schwarz against the constant function on an interval. -/
theorem cs {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hL : 0 < b - a := sub_pos.mpr hlt
  have hm : (∫ x in a..b, f x) / (b - a) * (b - a) = ∫ x in a..b, f x := by
    field_simp
  refine cs_aux hL hm ?_
  generalize (∫ x in a..b, f x) / (b - a) = m
  have h0 : 0 ≤ ∫ x in a..b, (f x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have h1 : ∫ x in a..b, (f x - m) ^ 2 =
      (∫ x in a..b, f x ^ 2) - 2 * m * (∫ x in a..b, f x) + m ^ 2 * (b - a) := by
    have he : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x => by ring
    simp_rw [he]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    · ring
    · exact (hf.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul hf).intervalIntegrable _ _
    · exact ((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [h1] at h0
  exact h0

/-! ### The second difference of a power as a double integral -/

theorem int_cpow_inner {s : ℂ} (hs : 0 < s.re) (a b y : ℝ) :
    ∫ w in a..b, ((w + y : ℝ) : ℂ) ^ (s - 1) =
      (((b + y : ℝ) : ℂ) ^ s - ((a + y : ℝ) : ℂ) ^ s) / s := by
  have h : ∫ w in a..b, ((w + y : ℝ) : ℂ) ^ (s - 1) =
      ∫ u in (a + y)..(b + y), (u : ℂ) ^ (s - 1) :=
    intervalIntegral.integral_comp_add_right (fun u : ℝ => (u : ℂ) ^ (s - 1)) y
  have hre : -1 < (s - 1).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  rw [h, integral_cpow (Or.inl hre)]
  simp only [sub_add_cancel]

theorem int_cpow_outer {s : ℂ} (hs : 0 < s.re) (b Θ : ℝ) :
    ∫ y in (0 : ℝ)..Θ, ((b + y : ℝ) : ℂ) ^ s =
      (((b + Θ : ℝ) : ℂ) ^ (s + 1) - (b : ℂ) ^ (s + 1)) / (s + 1) := by
  have h : ∫ y in (0 : ℝ)..Θ, ((b + y : ℝ) : ℂ) ^ s =
      ∫ u in (b + 0)..(b + Θ), (u : ℂ) ^ s :=
    intervalIntegral.integral_comp_add_left (fun u : ℝ => (u : ℂ) ^ s) b
  rw [h, integral_cpow (Or.inl (by linarith)), add_zero]

theorem second_diff {s : ℂ} (hs : 0 < s.re) (a b Θ : ℝ) :
    ∫ y in (0 : ℝ)..Θ, ∫ w in a..b, ((w + y : ℝ) : ℂ) ^ (s - 1) =
      ((((b + Θ : ℝ) : ℂ) ^ (s + 1) - (b : ℂ) ^ (s + 1)) -
        (((a + Θ : ℝ) : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1))) / (s * (s + 1)) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h2
    linarith
  simp_rw [int_cpow_inner hs]
  have hc : ∀ c : ℝ, Continuous fun y : ℝ => ((c + y : ℝ) : ℂ) ^ s := fun c =>
    (Complex.continuous_ofReal_cpow_const hs).comp (continuous_const.add continuous_id)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((hc b).intervalIntegrable _ _) ((hc a).intervalIntegrable _ _),
    int_cpow_outer hs, int_cpow_outer hs]
  field_simp

theorem d2E_eq {d : ℝ} (hd : 0 < d) (a₁ b₁ Θ t : ℝ) :
    d2E d a₁ b₁ Θ t = Zl ((d : ℂ) + (t : ℂ) * I) *
      ∫ y in (0 : ℝ)..Θ, ∫ w in a₁..b₁, ((w + y : ℝ) : ℂ) ^ ((d : ℂ) + (t : ℂ) * I - 1) := by
  have hs : 0 < ((d : ℂ) + (t : ℂ) * I).re := by simpa using hd
  have hs0 : (d : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hs1 : (d : ℂ) + (t : ℂ) * I + 1 ≠ 0 := by
    intro h
    have h2 := congrArg Complex.re h
    simp at h2
    linarith
  rw [second_diff hs]
  unfold d2E explicitIntegrand
  field_simp
  ring

/-! ### The clamped kernel -/

/-- Clamp from below, used to make the kernel globally continuous. -/
def cl (a u : ℝ) : ℝ := max u a

theorem cl_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < cl a u := lt_max_of_lt_right ha

theorem le_cl (a u : ℝ) : a ≤ cl a u := le_max_right _ _

theorem cl_eq {a u : ℝ} (h : a ≤ u) : cl a u = u := max_eq_left h

theorem cl_continuous (a : ℝ) : Continuous (cl a) := continuous_id.max continuous_const

theorem rp_continuous {a : ℝ} (ha : 0 < a) (e : ℝ) : Continuous fun u : ℝ => (cl a u) ^ e :=
  (cl_continuous a).rpow_const fun u => Or.inl (cl_pos ha u).ne'

theorem logcl_continuous {a : ℝ} (ha : 0 < a) : Continuous fun u : ℝ => Real.log (cl a u) :=
  (cl_continuous a).log fun u => (cl_pos ha u).ne'

/-- The kernel `Zl(s) u^(s-1)` written with a real power and a phase, clamped in `u`. -/
def ker (d a t u : ℝ) : ℂ :=
  Zl ((d : ℂ) + (t : ℂ) * I) * (((cl a u) ^ (d - 1) : ℝ) : ℂ) *
    Complex.exp (I * (t : ℂ) * ((Real.log (cl a u) : ℝ) : ℂ))

theorem ker_continuous (hRH : RiemannHypothesis) {d a : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 < a) : Continuous fun p : ℝ × ℝ => ker d a p.1 p.2 := by
  unfold ker
  have hZ : Continuous fun p : ℝ × ℝ => Zl ((d : ℂ) + (p.1 : ℂ) * I) :=
    (Zl_line_continuous hRH hd hd1).comp continuous_fst
  have h1 : Continuous fun p : ℝ × ℝ => (((cl a p.2) ^ (d - 1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((rp_continuous ha (d - 1)).comp continuous_snd)
  have h3 : Continuous fun p : ℝ × ℝ => ((Real.log (cl a p.2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((logcl_continuous ha).comp continuous_snd)
  have h4 : Continuous fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ =>
      Complex.exp (I * (p.1 : ℂ) * ((Real.log (cl a p.2) : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp ((continuous_const.mul h4).mul h3)
  exact (hZ.mul h1).mul h2

theorem ker_eq_cpow {d a u : ℝ} (ha : 0 < a) (hu : a ≤ u) (t : ℝ) :
    ker d a t u = Zl ((d : ℂ) + (t : ℂ) * I) * (u : ℂ) ^ ((d : ℂ) + (t : ℂ) * I - 1) := by
  have hu0 : 0 < u := lt_of_lt_of_le ha hu
  have hne : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  have hexp : (d : ℂ) + (t : ℂ) * I - 1 = ((d - 1 : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast
    ring
  unfold ker
  rw [cl_eq hu, mul_assoc, hexp, Complex.cpow_add _ _ hne, Complex.ofReal_cpow hu0.le,
    Complex.cpow_def_of_ne_zero hne ((t : ℂ) * I), ← Complex.ofReal_log hu0.le]
  congr 3
  ring

theorem ker_int_t (d a H₁ H₂ u : ℝ) :
    ∫ t in H₁..H₂, ker d a t u =
      (((cl a u) ^ (d - 1) : ℝ) : ℂ) * Bfun d H₁ H₂ (Real.log (cl a u)) := by
  unfold Bfun
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [ker]
  ring

theorem d2E_eq_ker {d a₁ b₁ Θ : ℝ} (hd : 0 < d) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 ≤ Θ)
    (t : ℝ) :
    d2E d a₁ b₁ Θ t = ∫ y in (0 : ℝ)..Θ, ∫ w in a₁..b₁, ker d a₁ t (w + y) := by
  rw [d2E_eq hd, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hΘ] at hy
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w hw => ?_
  rw [Set.uIcc_of_le hab] at hw
  exact (ker_eq_cpow ha₁ (by linarith [hy.1, hw.1]) t).symm

/-! ### The block transform -/

theorem Bfun_continuous (hRH : RiemannHypothesis) {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (H₁ H₂ : ℝ) : Continuous fun τ : ℝ => Bfun d H₁ H₂ τ := by
  have hu : Continuous (Function.uncurry fun (τ : ℝ) (t : ℝ) =>
      Zl ((d : ℂ) + (t : ℂ) * I) * Complex.exp (I * (t : ℂ) * (τ : ℂ))) := by
    have hZ : Continuous fun p : ℝ × ℝ => Zl ((d : ℂ) + (p.2 : ℂ) * I) :=
      (Zl_line_continuous hRH hd hd1).comp continuous_snd
    have h4 : Continuous fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp continuous_snd
    have h3 : Continuous fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact hZ.mul (Complex.continuous_exp.comp ((continuous_const.mul h4).mul h3))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu H₁ H₂

theorem Bl_continuous (hRH : RiemannHypothesis) {d a : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 < a) (H₁ H₂ : ℝ) :
    Continuous fun u : ℝ => Bfun d H₁ H₂ (Real.log (cl a u)) :=
  (Bfun_continuous hRH hd hd1 H₁ H₂).comp (logcl_continuous ha)

theorem ker3_continuous (hRH : RiemannHypothesis) {d a : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 < a) : Continuous fun p : ℝ × ℝ × ℝ => ker d a p.1 (p.2.2 + p.2.1) := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.2 + p.2.1) := by fun_prop
  have h := (ker_continuous hRH hd hd1 ha).comp hc
  exact h

theorem int_d2E_eq1 {d a₁ b₁ Θ : ℝ} (hd : 0 < d)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 ≤ Θ) (H₁ H₂ : ℝ) :
    ∫ t in H₁..H₂, d2E d a₁ b₁ Θ t =
      ∫ t in H₁..H₂, ∫ y in (0 : ℝ)..Θ, ∫ w in a₁..b₁, ker d a₁ t (w + y) :=
  intervalIntegral.integral_congr fun t _ => d2E_eq_ker hd ha₁ hab hΘ t

theorem int_d2E_eq2 (hRH : RiemannHypothesis) {d a₁ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (b₁ Θ H₁ H₂ : ℝ) :
    ∫ t in H₁..H₂, ∫ y in (0 : ℝ)..Θ, ∫ w in a₁..b₁, ker d a₁ t (w + y) =
      ∫ y in (0 : ℝ)..Θ, ∫ w in a₁..b₁, ∫ t in H₁..H₂, ker d a₁ t (w + y) :=
  swap3 (F := fun t y w => ker d a₁ t (w + y)) (ker3_continuous hRH hd hd1 ha₁) H₁ H₂ 0 Θ a₁ b₁

theorem int_d2E_eq3 (d a₁ b₁ Θ H₁ H₂ : ℝ) :
    ∫ y in (0 : ℝ)..Θ, ∫ w in a₁..b₁, ∫ t in H₁..H₂, ker d a₁ t (w + y) =
      ∫ y in (0 : ℝ)..Θ, ∫ w in a₁..b₁,
        (((cl a₁ (w + y)) ^ (d - 1) : ℝ) : ℂ) * Bfun d H₁ H₂ (Real.log (cl a₁ (w + y))) :=
  intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun w _ => ker_int_t d a₁ H₁ H₂ (w + y)

/-- After Fubini: the block integral of the second difference in terms of the transform. -/
theorem int_d2E_eq (hRH : RiemannHypothesis) {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 ≤ Θ) (H₁ H₂ : ℝ) :
    ∫ t in H₁..H₂, d2E d a₁ b₁ Θ t =
      ∫ y in (0 : ℝ)..Θ, ∫ w in a₁..b₁,
        (((cl a₁ (w + y)) ^ (d - 1) : ℝ) : ℂ) * Bfun d H₁ H₂ (Real.log (cl a₁ (w + y))) :=
  ((int_d2E_eq1 (by linarith) ha₁ hab hΘ H₁ H₂).trans
    (int_d2E_eq2 hRH hd hd1 ha₁ b₁ Θ H₁ H₂)).trans (int_d2E_eq3 d a₁ b₁ Θ H₁ H₂)

/-! ### Bounds -/

theorem inner_bound (hRH : RiemannHypothesis) {d a₁ b₁ Θ y : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hy0 : 0 ≤ y) (hyΘ : y ≤ Θ) (H₁ H₂ : ℝ) :
    ‖∫ w in a₁..b₁,
        (((cl a₁ (w + y)) ^ (d - 1) : ℝ) : ℂ) * Bfun d H₁ H₂ (Real.log (cl a₁ (w + y)))‖ ≤
      a₁ ^ (d - 1) * ∫ u in a₁..(b₁ + Θ), ‖Bfun d H₁ H₂ (Real.log (cl a₁ u))‖ := by
  have hB := Bl_continuous hRH hd hd1 ha₁ H₁ H₂
  have hN : Continuous fun u : ℝ => ‖Bfun d H₁ H₂ (Real.log (cl a₁ u))‖ := hB.norm
  have hsh : Continuous fun w : ℝ => w + y := continuous_id.add continuous_const
  have hR : Continuous fun w : ℝ => (((cl a₁ (w + y)) ^ (d - 1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((rp_continuous ha₁ (d - 1)).comp hsh)
  have hBs : Continuous fun w : ℝ => Bfun d H₁ H₂ (Real.log (cl a₁ (w + y))) := hB.comp hsh
  have hNs : Continuous fun w : ℝ => ‖Bfun d H₁ H₂ (Real.log (cl a₁ (w + y)))‖ := hBs.norm
  have hrp : 0 ≤ a₁ ^ (d - 1) := Real.rpow_nonneg ha₁.le _
  have hshift : ∫ w in a₁..b₁, ‖Bfun d H₁ H₂ (Real.log (cl a₁ (w + y)))‖ =
      ∫ u in (a₁ + y)..(b₁ + y), ‖Bfun d H₁ H₂ (Real.log (cl a₁ u))‖ :=
    intervalIntegral.integral_comp_add_right
      (fun u : ℝ => ‖Bfun d H₁ H₂ (Real.log (cl a₁ u))‖) y
  calc ‖∫ w in a₁..b₁,
        (((cl a₁ (w + y)) ^ (d - 1) : ℝ) : ℂ) * Bfun d H₁ H₂ (Real.log (cl a₁ (w + y)))‖
      ≤ ∫ w in a₁..b₁,
        ‖(((cl a₁ (w + y)) ^ (d - 1) : ℝ) : ℂ) * Bfun d H₁ H₂ (Real.log (cl a₁ (w + y)))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ w in a₁..b₁, a₁ ^ (d - 1) * ‖Bfun d H₁ H₂ (Real.log (cl a₁ (w + y)))‖ := by
        refine intervalIntegral.integral_mono_on hab ((hR.mul hBs).norm.intervalIntegrable _ _)
          ((continuous_const.mul hNs).intervalIntegrable _ _) fun w _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (cl_pos ha₁ _).le _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos ha₁ (le_cl a₁ _) (by linarith)) (norm_nonneg _)
    _ = a₁ ^ (d - 1) * ∫ u in (a₁ + y)..(b₁ + y), ‖Bfun d H₁ H₂ (Real.log (cl a₁ u))‖ := by
        rw [intervalIntegral.integral_const_mul, hshift]
    _ ≤ a₁ ^ (d - 1) * ∫ u in a₁..(b₁ + Θ), ‖Bfun d H₁ H₂ (Real.log (cl a₁ u))‖ := by
        refine mul_le_mul_of_nonneg_left ?_ hrp
        exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
          (Filter.Eventually.of_forall fun u => norm_nonneg _) (hN.intervalIntegrable _ _)

theorem outer_bound (hRH : RiemannHypothesis) {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 ≤ Θ) (H₁ H₂ : ℝ) :
    ‖∫ t in H₁..H₂, d2E d a₁ b₁ Θ t‖ ≤
      Θ * a₁ ^ (d - 1) * ∫ u in a₁..(b₁ + Θ), ‖Bfun d H₁ H₂ (Real.log (cl a₁ u))‖ := by
  rw [int_d2E_eq hRH hd hd1 ha₁ hab hΘ]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Θ)
    (C := a₁ ^ (d - 1) * ∫ u in a₁..(b₁ + Θ), ‖Bfun d H₁ H₂ (Real.log (cl a₁ u))‖)
    (f := fun y => ∫ w in a₁..b₁,
        (((cl a₁ (w + y)) ^ (d - 1) : ℝ) : ℂ) * Bfun d H₁ H₂ (Real.log (cl a₁ (w + y))))
    (fun y hy => by
      rw [Set.uIoc_of_le hΘ] at hy
      exact inner_bound hRH hd hd1 ha₁ hab hy.1.le hy.2 H₁ H₂)
  rw [sub_zero, abs_of_nonneg hΘ] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- Change of variables `u = exp v` in the mean square. -/
theorem cov (hRH : RiemannHypothesis) {d a₁ c : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hac : a₁ ≤ c) (H₁ H₂ : ℝ) :
    ∫ u in a₁..c, ‖Bfun d H₁ H₂ (Real.log (cl a₁ u))‖ ^ 2 =
      ∫ v in (Real.log a₁)..(Real.log c), ‖Bfun d H₁ H₂ v‖ ^ 2 * Real.exp v := by
  have hg : Continuous fun v : ℝ => ‖Bfun d H₁ H₂ v‖ ^ 2 * Real.exp v :=
    ((Bfun_continuous hRH hd hd1 H₁ H₂).norm.pow 2).mul Real.continuous_exp
  have hpos : ∀ x ∈ Set.uIcc a₁ c, 0 < x := fun x hx => by
    rw [Set.uIcc_of_le hac] at hx
    exact lt_of_lt_of_le ha₁ hx.1
  have h := intervalIntegral.integral_comp_mul_deriv (a := a₁) (b := c) (f := Real.log)
    (f' := fun u => u⁻¹) (g := fun v => ‖Bfun d H₁ H₂ v‖ ^ 2 * Real.exp v)
    (fun x hx => Real.hasDerivAt_log (hpos x hx).ne')
    (continuousOn_id.inv₀ fun x hx => (hpos x hx).ne') hg
  rw [← h]
  refine intervalIntegral.integral_congr fun u hu => ?_
  have hu0 : 0 < u := hpos u hu
  rw [Set.uIcc_of_le hac] at hu
  simp only [Function.comp]
  rw [cl_eq hu.1, Real.exp_log hu0]
  field_simp

theorem meansq_bound (hRH : RiemannHypothesis) {d a₁ c Q : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hac : a₁ ≤ c) (H₁ H₂ : ℝ)
    (hQ : ∫ v in (Real.log a₁)..(Real.log c), ‖Bfun d H₁ H₂ v‖ ^ 2 ≤ Q) :
    ∫ u in a₁..c, ‖Bfun d H₁ H₂ (Real.log (cl a₁ u))‖ ^ 2 ≤ c * Q := by
  have hc0 : 0 < c := lt_of_lt_of_le ha₁ hac
  have hBc := Bfun_continuous hRH hd hd1 H₁ H₂
  have hN2 : Continuous fun v : ℝ => ‖Bfun d H₁ H₂ v‖ ^ 2 := hBc.norm.pow 2
  rw [cov hRH hd hd1 ha₁ hac]
  calc ∫ v in (Real.log a₁)..(Real.log c), ‖Bfun d H₁ H₂ v‖ ^ 2 * Real.exp v
      ≤ ∫ v in (Real.log a₁)..(Real.log c), c * ‖Bfun d H₁ H₂ v‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on (Real.log_le_log ha₁ hac)
          ((hN2.mul Real.continuous_exp).intervalIntegrable _ _)
          ((continuous_const.mul hN2).intervalIntegrable _ _) fun v hv => ?_
        have hev : Real.exp v ≤ c := by
          calc Real.exp v ≤ Real.exp (Real.log c) := Real.exp_le_exp.mpr hv.2
            _ = c := Real.exp_log hc0
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hev (sq_nonneg _)
    _ = c * ∫ v in (Real.log a₁)..(Real.log c), ‖Bfun d H₁ H₂ v‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ c * Q := mul_le_mul_of_nonneg_left hQ hc0.le

end FL

/-- Low form of a block: the trapezoid weight is an average of indicator windows, and the
block is controlled by the mean square of the block transform over the window. -/
theorem low_block (hRH : RiemannHypothesis) {d a₁ b₁ Θ H₁ H₂ Q : ℝ} (hd : 1 / 2 < d)
    (hd1 : d < 1) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) (h12 : H₁ ≤ H₂)
    (hQ : ∫ v in (Real.log a₁)..(Real.log (b₁ + Θ)), ‖Bfun d H₁ H₂ v‖ ^ 2 ≤ Q) :
    ‖∫ t in H₁..H₂, d2E d a₁ b₁ Θ t‖ ≤
      Θ * a₁ ^ (d - 1) * Real.sqrt ((b₁ + Θ - a₁) * ((b₁ + Θ) * Q)) := by
  have _h12 := h12
  have hac : a₁ ≤ b₁ + Θ := by linarith
  have hN : Continuous fun u : ℝ => ‖Bfun d H₁ H₂ (Real.log (FL.cl a₁ u))‖ :=
    (FL.Bl_continuous hRH hd hd1 ha₁ H₁ H₂).norm
  have h1 := FL.outer_bound hRH hd hd1 ha₁ hab hΘ.le H₁ H₂
  have h2 := FL.cs hN hac
  have h3 := FL.meansq_bound hRH hd hd1 ha₁ hac H₁ H₂ hQ
  have h4 : (∫ u in a₁..(b₁ + Θ), ‖Bfun d H₁ H₂ (Real.log (FL.cl a₁ u))‖) ^ 2 ≤
      (b₁ + Θ - a₁) * ((b₁ + Θ) * Q) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
  have h5 : (∫ u in a₁..(b₁ + Θ), ‖Bfun d H₁ H₂ (Real.log (FL.cl a₁ u))‖) ≤
      Real.sqrt ((b₁ + Θ - a₁) * ((b₁ + Θ) * Q)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h4)
  exact h1.trans (mul_le_mul_of_nonneg_left h5
    (mul_nonneg hΘ.le (Real.rpow_nonneg ha₁.le _)))

end

end GouLegendre
