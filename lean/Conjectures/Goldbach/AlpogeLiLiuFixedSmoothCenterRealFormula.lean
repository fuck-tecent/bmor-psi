import Conjectures.Goldbach.GmSmoothedExplicitFormula

open GoldbachR581

open MeasureTheory Set Filter Complex DirichletCharacter
open scoped Topology ContDiff

namespace FixedSmoothReal

private noncomputable def W (u : ℝ) :=
  Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))

private lemma W_smooth : ContDiff ℝ ∞ W := by
  unfold W
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma W_zero {u : ℝ} (hu : u ∉ Icc (3/8 : ℝ) (5/8)) : W u = 0 := by
  by_cases h : u < 3/8
  · simp [W, Real.smoothTransition.zero_of_nonpos (show 16*(u-3/8) ≤ 0 by linarith)]
  · have h' : 5/8 < u := lt_of_not_ge fun he => hu ⟨le_of_not_gt h, he⟩
    simp [W, Real.smoothTransition.zero_of_nonpos (show 16*(5/8-u) ≤ 0 by linarith)]

private noncomputable def H (x t : ℝ) := W (Real.exp t / x) / Real.sqrt x

private lemma H_smooth (x : ℝ) : ContDiff ℝ ∞ (H x) :=
  (W_smooth.comp (Real.contDiff_exp.div_const x)).div_const _

private lemma H_supp {x : ℝ} (hx : 0 < x) :
    tsupport (H x) ⊆ Icc (Real.log (3/8*x)) (Real.log (5/8*x)) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hm : Real.exp t / x ∈ Icc (3/8 : ℝ) (5/8) := by
    by_contra hn
    exact ht (by simp [H, W_zero hn])
  exact ⟨(Real.log_le_iff_le_exp (by positivity)).2 ((le_div_iff₀ hx).mp hm.1),
    (Real.le_log_iff_exp_le (by positivity)).2 ((div_le_iff₀ hx).mp hm.2)⟩

private noncomputable def E {N : ℕ} (χ : DirichletCharacter ℂ N) (z : ℂ) :=
  ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-z))

private lemma factor_analytic {N : ℕ} (χ : DirichletCharacter ℂ N) (z : ℂ) :
    AnalyticAt ℂ (E χ) z := by
  unfold E
  apply Finset.analyticAt_fun_prod
  intro p hp
  have h : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hsl : (p : ℂ) ∈ Complex.slitPlane := by
    exact Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  fun_prop (disch := assumption)

private lemma factor_ne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : 0 < z.re) : E χ z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have hnorm : ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ 1 := by
    let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact χ.primitiveCharacter.norm_le_one _
  have hlt : ‖χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ)^(-z)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos h.pos, Complex.neg_re]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hnorm).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h.one_lt) (by linarith))
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hlt
  exact lt_irrefl _ hlt

private lemma eq_factor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    [NeZero χ.conductor] {z : ℂ} (hz : z ≠ 1) :
    χ.LFunction z = χ.primitiveCharacter.LFunction z * E χ z := by
  simpa only [χ.changeLevel_primitiveCharacter, E] using
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (Or.inr hz)

private lemma order_transfer {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    [NeZero χ.conductor] {z : ℂ} (hz : z ≠ 1) (hpos : 0 < z.re) :
    analyticOrderNatAt χ.LFunction z = analyticOrderNatAt χ.primitiveCharacter.LFunction z := by
  have he : χ.LFunction =ᶠ[𝓝 z] χ.primitiveCharacter.LFunction * E χ := by
    filter_upwards [eventually_ne_nhds hz] with w hw using eq_factor χ hw
  have ha : AnalyticAt ℂ χ.primitiveCharacter.LFunction z := by
    apply DifferentiableOn.analyticAt _ (isOpen_ne.mem_nhds hz)
    intro w hw
    exact (χ.primitiveCharacter.differentiableAt_LFunction w (Or.inl hw)).differentiableWithinAt
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr he, analyticOrderAt_mul ha (factor_analytic χ z),
    (factor_analytic χ z).analyticOrderAt_eq_zero.mpr (factor_ne χ hpos), add_zero]


private noncomputable def K (x : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  (W u : ℂ) * ((x*u : ℝ) : ℂ)^z / (u : ℂ) / (Real.sqrt x : ℂ)

private lemma lap_K {x : ℝ} (hx : 0 < x) (z : ℂ) :
    laplaceTransform (H x) z = ∫ u in Icc (3/8 : ℝ) (5/8), K x z u := by
  let f := fun t : ℝ => (H x t : ℂ) * Complex.exp (z * (t : ℂ))
  change (∫ t, f t) = _
  calc
    _ = ∫ t : ℝ, f (t + Real.log x) := (integral_add_right_eq_self f _).symm
    _ = ∫ t : ℝ, Real.exp t • K x z (Real.exp t) := by
      apply integral_congr_ae
      filter_upwards with t
      have hpos : 0 < x * Real.exp t := mul_pos hx (Real.exp_pos t)
      have hn : ((x * Real.exp t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
      simp only [f, H, Real.exp_add, Real.exp_log hx, mul_div_cancel_right₀ _ hx.ne',
        K, Complex.real_smul, Complex.ofReal_div, Complex.cpow_def_of_ne_zero hn,
        ← Complex.ofReal_log hpos.le, Real.log_mul hx.ne' (Real.exp_pos t).ne',
        Real.log_exp, Complex.ofReal_add]
      rw [show (Real.log x : ℂ) + (t : ℂ) = (t : ℂ) + (Real.log x : ℂ) by ring,
        mul_comm ((t : ℂ) + (Real.log x : ℂ)) z]
      field_simp
    _ = ∫ u in Ioi (0 : ℝ), K x z u := integral_comp_exp _
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      · exact measurableSet_Ioi
      · intro u hu
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/8) hu.1
      · intro u hu
        simp [K, W_zero hu.2]

private lemma lap_critical {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z.re = 1/2) :
    laplaceTransform (H x) z = (x : ℂ)^(Complex.I * (z.im : ℂ)) *
      ∫ u in Icc (3/8 : ℝ) (5/8), (W u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)) := by
  rw [lap_K hx, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  have hp : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/8) hu.1
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hs : (x : ℂ) ^ (1/2 : ℂ) = (Real.sqrt x : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]; norm_num
  have hz' : z = (1/2 : ℂ) + I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_im, Complex.mul_re, hz]
  have he : -(1/2 : ℂ) + I * (z.im : ℂ) = z - 1 := by linear_combination -hz'
  dsimp only
  rw [he, Complex.cpow_sub _ _ hu0, Complex.cpow_one, K, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hx.le hp.le, show (x : ℂ)^z = (Real.sqrt x : ℂ) * (x : ℂ)^(I*(z.im : ℂ)) by
      conv_lhs => rw [hz', Complex.cpow_add _ _ hx0, hs]]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne']

private lemma prime_eq {N : ℕ} [NeZero N] {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    mangoldtSum ψ (H N) = (1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod q) * (W ((n : ℝ)/N) : ℂ) := by
  classical
  have hx : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold mangoldtSum
  rw [tsum_eq_sum (s := Finset.Icc 1 N), Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    simp only [H, Real.exp_log hn', Complex.ofReal_div]
    ring
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp
    have hnN : N < n := lt_of_not_ge fun h => hn (Finset.mem_Icc.mpr ⟨hp,h⟩)
    have h1 : 1 < (n : ℝ)/N := (one_lt_div hx).mpr (by exact_mod_cast hnN)
    have hm : (n : ℝ)/N ∉ Icc (3/8 : ℝ) (5/8) := fun hi => by linarith [hi.2]
    simp [H, Real.exp_log (by exact_mod_cast hp : 0 < (n : ℝ)), W_zero hm]

private noncomputable def amp (x u : ℝ) := W u / (x*u) / u / Real.sqrt x
private noncomputable def rat (x u : ℝ) := ((x*u)^2)⁻¹

private lemma amp_cont {x : ℝ} (hx : 0 < x) :
    ContinuousOn (amp x) (Icc (3/8 : ℝ) (5/8)) := by
  intro u hu
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  exact (((W_smooth.continuous.continuousAt.div (continuousAt_const.mul continuousAt_id)
    (mul_pos hx hp).ne').div continuousAt_id hp.ne').div_const _).continuousWithinAt

private lemma trivial_kernel {x : ℝ} (k : ℕ) (u : ℝ) :
    K x (-(2 * (k : ℂ) + 1)) u = ((amp x u * rat x u ^ k : ℝ) : ℂ) := by
  have he : (2 * (k : ℂ) + 1) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [K, he, Complex.cpow_neg, Complex.cpow_natCast, pow_succ, pow_mul]
  simp only [amp, rat, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, mul_inv_rev, inv_pow, div_eq_mul_inv]
  ring

private lemma geo_integral {x : ℝ} (hx : 8 ≤ x) :
    (∑' k : ℕ, ∫ u in Icc (3/8 : ℝ) (5/8), amp x u * rat x u ^ k) =
      ∫ u in Icc (3/8 : ℝ) (5/8), amp x u / (1 - rat x u) := by
  let S := Icc (3/8 : ℝ) (5/8)
  have hpos : 0 < x := by linarith
  have ha := amp_cont hpos
  have hr {u : ℝ} (hu : u ∈ S) : 0 ≤ rat x u ∧ rat x u ≤ 1/2 := by
    have hu' : 3/8 ≤ u := hu.1
    have hxu : 3 ≤ x*u := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu')]
    constructor
    · unfold rat; positivity
    · rw [rat, inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
      nlinarith [sq_nonneg (x*u-3)]
  have hc : ContinuousOn (rat x) S := by
    intro u hu
    have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    exact (((continuousAt_const.mul continuousAt_id).pow 2).inv₀ (pow_ne_zero _ (mul_pos hpos hp).ne')).continuousWithinAt
  have hgeo := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hint : IntegrableOn (fun u => |amp x u| * (1-(1/2 : ℝ))⁻¹) S :=
    (ha.abs.mul continuousOn_const).integrableOn_compact isCompact_Icc
  apply HasSum.tsum_eq
  apply hasSum_integral_of_dominated_convergence (fun k u => |amp x u| * (1/2 : ℝ)^k)
  · intro k
    exact ((ha.mul (hc.pow k)).aestronglyMeasurable measurableSet_Icc)
  · intro k
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hr hu).1 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr hu).1 (hr hu).2 _) (abs_nonneg _)
  · exact .of_forall fun u => hgeo.summable.mul_left _
  · exact hint.congr (.of_forall fun u => (hgeo.mul_left |amp x u|).tsum_eq.symm)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (hr hu).1 ((hr hu).2.trans_lt (by norm_num))).mul_left (amp x u)

private lemma trivial_eq {x : ℝ} (hx : 8 ≤ x) {q : ℕ} (ψ : DirichletCharacter ℂ q)
    (hq : q ≠ 1) (ho : ψ.Odd) :
    (∑' k, laplaceTransform (H x) (dirichletTrivialZero ψ k)) =
      ((x ^ (-(3/2 : ℝ)) * ∫ u in Icc (3/8 : ℝ) (5/8),
        W u * u^(-2 : ℝ) / (1 - (x*u)^(-2 : ℝ)) : ℝ) : ℂ) := by
  have hp : 0 < x := by linarith
  simp_rw [dirichletTrivialZero, ite_eq_right hq, ite_eq_right ho.not_even, lap_K hp, trivial_kernel,
    integral_complex_ofReal]
  rw [← Complex.ofReal_tsum, geo_integral hx, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  dsimp only
  have hu' : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have he : x^(-(3/2 : ℝ)) = (x * Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hp.le, show (3/2 : ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add hp, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [he, Real.rpow_neg hu'.le, Real.rpow_neg (mul_pos hp hu').le]
  norm_num [amp, rat, Real.rpow_two, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma order_int {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z ≠ 1) : dirichletOrder ψ z = (analyticOrderNatAt ψ.LFunction z : ℤ) := by
  have ha := analyticAt_dirichletL_of_regular_parameter (χ := ψ) (Or.inl hz)
  have hm := meromorphicOrderAt_dirichletL_ne_top ψ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt ψ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

private lemma critical_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    [NeZero χ.conductor]
    (hgrh : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.primitiveCharacter.LFunction z = 0 → z.re = 1/2) :
    (∑' z, dirichletCriticalZeroTerm χ.primitiveCharacter (laplaceTransform (H N)) z) =
      ∑' z : {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0},
        (analyticOrderNatAt χ.LFunction z.val : ℂ) * (N : ℂ)^(I * (z.val.im : ℂ)) *
          (∫ u in Icc (3/8 : ℝ) (5/8), (W u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + I * (z.val.im : ℂ))) := by
  classical
  let F := dirichletCriticalZeroTerm χ.primitiveCharacter (laplaceTransform (H N))
  let S := {z : ℂ | z.re = 1/2 ∧ χ.LFunction z = 0}
  have hs : Function.support F ⊆ S := by
    intro z hz
    change F z ≠ 0 at hz
    by_cases hm : z.re ∈ Ioo (0 : ℝ) 1
    · have h1 : z ≠ 1 := fun h => by simpa [h] using hm.2
      have hL : χ.primitiveCharacter.LFunction z = 0 := by
        by_contra hne
        have ha := analyticAt_dirichletL_of_regular_parameter (χ := χ.primitiveCharacter) (Or.inl h1)
        have h0 := ha.analyticOrderAt_eq_zero.mpr hne
        exact hz (by simp [F, dirichletCriticalZeroTerm, hm, order_int _ h1, analyticOrderNatAt, h0])
      exact ⟨hgrh z hm.1 hm.2 hL, by rw [eq_factor χ h1, hL, zero_mul]⟩
    · exact False.elim (hz (by simp [F, dirichletCriticalZeroTerm, hm]))
  calc
    _ = ∑' z : S, F (z : ℂ) := (tsum_subtype_eq_of_support_subset hs).symm
    _ = _ := by
      apply tsum_congr
      intro z
      have hz := z.property.1
      change z.val.re = 1/2 at hz
      have hp : 0 < z.val.re := by rw [hz]; norm_num
      have hr : z.val.re < 1 := by rw [hz]; norm_num
      have hne : z.val ≠ 1 := fun h => by simp [h] at hr
      have hx : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
      change dirichletCriticalZeroTerm _ _ _ = _
      rw [dirichletCriticalZeroTerm, ite_eq_left (show z.val.re ∈ Ioo (0 : ℝ) 1 from ⟨hp,hr⟩),
        order_int _ hne, ← order_transfer χ hne hp, lap_critical hx hz]
      push_cast
      ring

end FixedSmoothReal

open FixedSmoothReal
theorem Conjectures.Goldbach.AlpogeLiLiuFixedSmoothCenterRealFormula : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let zeroTerm : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ z =>
        (analyticOrderNatAt χ.LFunction z : ℂ) *
          (N : ℂ)^(Complex.I * (z.im : ℂ)) *
          (∫ u in Set.Icc (3/8 : ℝ) (5/8),
            (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
    let zeroSet : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → Type :=
      fun N _ χ => {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let converges : Prop := ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          Summable (fun z : zeroSet N χ => ‖zeroTerm N χ z.val‖)
        let primitivePrime : DirichletCharacter ℂ N → ℂ := fun χ =>
          (1/Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              χ.primitiveCharacter (n : ZMod χ.conductor) * (window ((n : ℝ)/N) : ℂ)
        let tau : ℝ := (N : ℝ)^(-(3/2 : ℝ)) *
          ∫ u in Set.Icc (3/8 : ℝ) (5/8),
            window u * u^(-2 : ℝ) / (1 - ((N : ℝ)*u)^(-2 : ℝ))
        converges →
          ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
            χ.LFunction (1/2 : ℂ) = 0 →
            (∑' z : zeroSet N χ, zeroTerm N χ z.val).re = -(primitivePrime χ).re - tau) := by
  classical
  dsimp only
  intro N hN _ hgrh inst _ χ hodd _
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have ho : χ.primitiveCharacter.Odd := by
    change χ.primitiveCharacter (-1 : ZMod χ.conductor) = -1
    calc
      _ = χ (-1 : ZMod N) := by
        have hc : IsCoprime (-1 : ℤ) (N : ℤ) := ⟨-1, 0, by ring⟩
        simpa only [Int.cast_neg, Int.cast_one] using χ.primitiveCharacter_apply_of_isCoprime hc
      _ = _ := hodd
  have hq : χ.conductor ≠ 1 := by
    intro he
    have ht := (χ.eq_one_iff_conductor_eq_one).2 he
    rw [ht] at hodd
    have hunit : IsUnit (-1 : ZMod N) := isUnit_one.neg
    rw [MulChar.one_apply hunit] at hodd
    norm_num at hodd
  have hx : (8 : ℝ) ≤ N := by exact_mod_cast (show 8 ≤ N by omega)
  have hpos : 0 < (N : ℝ) := by linarith
  have h := mangoldtSum_eq_full_zero_sums χ.primitiveCharacter_isPrimitive
    (H_smooth N) (H_supp hpos) (Real.log_pos (by linarith : 1 < 3/8*(N : ℝ)))
  rw [ite_eq_right hq, zero_sub, prime_eq, trivial_eq hx _ hq ho,
    critical_eq χ (hgrh _ inferInstance χ.conductor_dvd_level _ χ.primitiveCharacter_isPrimitive)] at h
  have hr := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hr
  dsimp only [W] at hr
  linarith only [hr]
