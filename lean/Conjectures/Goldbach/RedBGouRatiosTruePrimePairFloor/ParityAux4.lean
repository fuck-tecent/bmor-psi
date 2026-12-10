import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ParityAux3

/-!
Helpers for `kernel_mix`: the mixed coefficient by two one-variable Cauchy formulas, the honest
reciprocal of `zetaQ (1 - u)` near `u = 0`, and differentiability of the elementary factors.
-/

namespace GouB2

/-- Two applications of the one-variable Cauchy formula. -/
lemma mixCoeff_eq (r : ℝ) (hr : 0 < r) (f Φ : ℂ → ℂ → ℂ)
    (hf : ∀ u v, ‖u‖ = r → ‖v‖ = r → f u v = u * v * Φ u v)
    (h1 : ∀ u, ‖u‖ = r → DiffContOnCl ℂ (fun v => Φ u v) (Metric.ball 0 r))
    (h2 : DiffContOnCl ℂ (fun u => Φ u 0) (Metric.ball 0 r)) :
    mixCoeff r f = Φ 0 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have inner : ∀ u, ‖u‖ = r → circleIntegral (fun v => f u v / (u ^ 2 * v ^ 2)) 0 r =
      u⁻¹ * ((2 * (Real.pi : ℂ) * Complex.I) * Φ u 0) := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu
      linarith
    have e : Set.EqOn (fun v => f u v / (u ^ 2 * v ^ 2))
        (fun v => u⁻¹ • ((v - 0)⁻¹ • Φ u v)) (Metric.sphere 0 r) := by
      intro v hv
      have hv' : ‖v‖ = r := mem_sphere_zero_iff_norm.mp hv
      have hv0 : v ≠ 0 := by
        intro h
        rw [h, norm_zero] at hv'
        linarith
      simp only [smul_eq_mul, sub_zero]
      rw [hf u v hu hv']
      field_simp
    rw [circleIntegral.integral_congr hr.le e, circleIntegral.integral_smul,
      (h1 u hu).circleIntegral_sub_inv_smul h0]
    simp only [smul_eq_mul]
  have outer : circleIntegral
      (fun u => circleIntegral (fun v => f u v / (u ^ 2 * v ^ 2)) 0 r) 0 r =
      (2 * (Real.pi : ℂ) * Complex.I) * ((2 * (Real.pi : ℂ) * Complex.I) * Φ 0 0) := by
    have e : Set.EqOn (fun u => circleIntegral (fun v => f u v / (u ^ 2 * v ^ 2)) 0 r)
        (fun u => (2 * (Real.pi : ℂ) * Complex.I) • ((u - 0)⁻¹ • Φ u 0))
        (Metric.sphere 0 r) := by
      intro u hu
      have hu' := mem_sphere_zero_iff_norm.mp hu
      simp only [smul_eq_mul, sub_zero]
      rw [inner u hu']
      ring
    rw [circleIntegral.integral_congr hr.le e, circleIntegral.integral_smul,
      h2.circleIntegral_sub_inv_smul h0]
    simp only [smul_eq_mul]
  have key : ∀ c : ℂ, c ≠ 0 → (c⁻¹) ^ 2 * (c * (c * Φ 0 0)) = Φ 0 0 := by
    intro c hc
    field_simp
  unfold mixCoeff
  rw [outer]
  exact key _ hI

/-- The entire function `(s - 1) ζ(s)`. -/
noncomputable def zOne : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1

lemma zOne_of_ne_one {s : ℂ} (hs : s ≠ 1) : zOne s = (s - 1) * riemannZeta s := by
  unfold zOne DirichletCharacter.LFunctionTrivChar₁
  rw [Function.update_of_ne hs]
  simp [DirichletCharacter.LFunctionTrivChar]

lemma zOne_one : zOne 1 = 1 := by
  simp [zOne, DirichletCharacter.LFunctionTrivChar₁]

lemma differentiable_zOne : Differentiable ℂ zOne :=
  DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

lemma zeta_ne_zero_of_GRH (hGRH : GRH) (w : ℂ) (hw : 1 / 2 < w.re) : riemannZeta w ≠ 0 := by
  by_cases h1 : 1 ≤ w.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · rw [not_le] at h1
    intro hz
    have := hGRH 1 (1 : DirichletCharacter ℂ 1) w (by linarith) h1
      (by rw [DirichletCharacter.LFunction_modOne_eq]; exact hz)
    linarith

/-- The honest `(1 / zetaQ (1 - u)) / u`. -/
noncomputable def gq (q : ℕ) (u : ℂ) : ℂ :=
  -(zOne (1 - u))⁻¹ * (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(1 - u))))⁻¹

lemma inv_zetaQ_one_sub (q : ℕ) (u : ℂ) (hu : u ≠ 0) : (zetaQ q (1 - u))⁻¹ = u * gq q u := by
  have h1 : (1 : ℂ) - u ≠ 1 := by
    intro h
    apply hu
    linear_combination (-1 : ℂ) * h
  have hz := zOne_of_ne_one h1
  have hz' : riemannZeta (1 - u) = zOne (1 - u) / (-u) := by
    rw [hz, eq_div_iff (neg_ne_zero.mpr hu)]
    ring
  unfold zetaQ gq
  rw [hz', mul_inv, inv_div]
  ring

lemma local_ne_zero (p : ℕ) (hp : p.Prime) (w : ℂ) (hw : 0 < w.re) :
    1 - (p : ℂ) ^ (-w) ≠ 0 := by
  intro h
  have h1 : ‖(p : ℂ) ^ (-w)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have h2 : (p : ℂ) ^ (-w) = 1 := by linear_combination (-1 : ℂ) * h
  rw [h2, norm_one] at h1
  exact lt_irrefl _ h1

lemma differentiableAt_prod_local (q : ℕ) (w : ℂ) :
    DifferentiableAt ℂ (fun w => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))) w := by
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hneg : DifferentiableAt ℂ (fun w : ℂ => -w) w := differentiableAt_id.neg
  exact (differentiableAt_const _).sub (hneg.const_cpow (Or.inl hp0))

lemma differentiableAt_zetaQ (q : ℕ) (w : ℂ) (hw : w ≠ 1) : DifferentiableAt ℂ (zetaQ q) w := by
  show DifferentiableAt ℂ
    (fun s => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) w
  exact (differentiableAt_riemannZeta hw).mul (differentiableAt_prod_local q w)

lemma differentiableAt_gq (hGRH : GRH) (q : ℕ) (u : ℂ) (hu : ‖u‖ < 1 / 2) :
    DifferentiableAt ℂ (gq q) u := by
  have hure := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm u) hu)
  have hre : (1 - u).re = 1 - u.re := by rw [Complex.sub_re, Complex.one_re]
  have hz : zOne (1 - u) ≠ 0 := by
    by_cases h : u = 0
    · rw [h, sub_zero, zOne_one]
      exact one_ne_zero
    · have h1 : (1 : ℂ) - u ≠ 1 := by
        intro h'
        apply h
        linear_combination (-1 : ℂ) * h'
      rw [zOne_of_ne_one h1]
      refine mul_ne_zero ?_ (zeta_ne_zero_of_GRH hGRH _ (by rw [hre]; linarith [hure.2]))
      intro h'
      apply h
      linear_combination (-1 : ℂ) * h'
  have hP : ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(1 - u))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp =>
      local_ne_zero p (Nat.prime_of_mem_primeFactors hp) _ (by rw [hre]; linarith [hure.2]))
  have hsub : DifferentiableAt ℂ (fun u : ℂ => 1 - u) u :=
    (differentiableAt_const _).sub differentiableAt_id
  have d1 : DifferentiableAt ℂ (fun u => zOne (1 - u)) u :=
    (differentiable_zOne _).comp u hsub
  have d2 : DifferentiableAt ℂ
      (fun u => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(1 - u)))) u :=
    (differentiableAt_prod_local q (1 - u)).comp u hsub
  show DifferentiableAt ℂ (fun u => -(zOne (1 - u))⁻¹ *
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(1 - u))))⁻¹) u
  exact ((d1.inv hz).neg).mul (d2.inv hP)

lemma differentiableAt_Xqe (q e : ℕ) (hq : 0 < q) (a : ℂ) (ha : a.re < 1) :
    DifferentiableAt ℂ (Xqe q e) a := by
  have hbase : (q : ℂ) / (Real.pi : ℂ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast hq.ne') (by exact_mod_cast Real.pi_ne_zero)
  have hsub : DifferentiableAt ℂ (fun s : ℂ => 1 / 2 - s) a :=
    (differentiableAt_const _).sub differentiableAt_id
  have d1 : DifferentiableAt ℂ (fun s : ℂ => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s)) a :=
    hsub.const_cpow (Or.inl hbase)
  have d2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma ((1 - s + (e : ℂ)) / 2)) a := by
    have hG : DifferentiableAt ℂ Complex.Gamma ((1 - a + (e : ℂ)) / 2) :=
      Complex.differentiableAt_Gamma _ (fun m hm => by
        have h := congrArg Complex.re hm
        have h' : ((1 - a + (e : ℂ)) / 2).re = (1 - a.re + e) / 2 := by simp
        rw [h', Complex.neg_re, Complex.natCast_re] at h
        have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h2 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        linarith)
    have hin : DifferentiableAt ℂ (fun s : ℂ => (1 - s + (e : ℂ)) / 2) a :=
      (((differentiableAt_const _).sub differentiableAt_id).add
        (differentiableAt_const _)).div_const 2
    exact hG.comp a hin
  have d3 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma ((s + (e : ℂ)) / 2))⁻¹) a := by
    have hin : DifferentiableAt ℂ (fun s : ℂ => (s + (e : ℂ)) / 2) a :=
      (differentiableAt_id.add (differentiableAt_const _)).div_const 2
    exact (Complex.differentiable_one_div_Gamma _).comp a hin
  refine ((d1.mul d2).mul d3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Xqe]
  exact div_eq_mul_inv _ _

lemma differentiableAt_Xdiff_left (q : ℕ) [NeZero q] (b a : ℂ) (ha : a.re < 1) :
    DifferentiableAt ℂ (fun a => Xdiff q a b) a := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold Xdiff
  exact (((differentiableAt_const _).mul (differentiableAt_Xqe q 0 hq a ha)).mul
    (differentiableAt_const _)).sub
    (((differentiableAt_const _).mul (differentiableAt_Xqe q 1 hq a ha)).mul
      (differentiableAt_const _))

lemma differentiableAt_Xdiff_right (q : ℕ) [NeZero q] (a b : ℂ) (hb : b.re < 1) :
    DifferentiableAt ℂ (fun b => Xdiff q a b) b := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold Xdiff
  exact ((differentiableAt_const _).mul (differentiableAt_Xqe q 0 hq b hb)).sub
    ((differentiableAt_const _).mul (differentiableAt_Xqe q 1 hq b hb))

end GouB2
