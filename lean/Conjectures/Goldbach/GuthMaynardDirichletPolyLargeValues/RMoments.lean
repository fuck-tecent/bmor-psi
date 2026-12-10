import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.Defs

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology
open scoped BigOperators

private def rm_bumpObj : ContDiffBump (0 : ℝ) :=
  ⟨3, 4, by norm_num, by norm_num⟩

private def rm_bump (x : ℝ) : ℝ := rm_bumpObj x

private lemma rm_bump_nonneg (x : ℝ) : 0 ≤ rm_bump x := rm_bumpObj.nonneg

private lemma rm_bump_le_one (x : ℝ) : rm_bump x ≤ 1 := rm_bumpObj.le_one

private lemma rm_bump_contDiff : ContDiff ℝ (⊤ : ℕ∞) rm_bump := rm_bumpObj.contDiff

private lemma rm_bump_hasCompactSupport : HasCompactSupport rm_bump :=
  rm_bumpObj.hasCompactSupport

private lemma rm_bump_one_of_abs_le {x : ℝ} (hx : |x| ≤ 3) : rm_bump x = 1 := by
  apply rm_bumpObj.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hx

private lemma rm_bump_eq_zero_of_abs_ge {x : ℝ} (hx : 4 ≤ |x|) : rm_bump x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (rm_bumpObj : ℝ → ℝ) := hne
  rw [rm_bumpObj.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  change |x| < (4 : ℝ) at hmem
  linarith

private lemma rm_log_ten_le_three : Real.log 10 ≤ 3 := by
  have hexp_half : (3 : ℝ) / 2 ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hexp3 : (10 : ℝ) ≤ Real.exp 3 := by
    have hpow : ((3 : ℝ) / 2) ^ 6 ≤ (Real.exp (1 / 2 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) hexp_half 6
    have hrew : (Real.exp (1 / 2 : ℝ)) ^ 6 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hrew] at hpow
    linarith [hpow, (by norm_num : (10 : ℝ) ≤ ((3 : ℝ) / 2) ^ 6)]
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp3

private lemma rm_norm_exp_imag (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma rm_ibp_step {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) {ω : ℝ} (hω : ω ≠ 0) :
    ∫ x : ℝ, φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) =
      -(1 / ((ω : ℂ) * Complex.I)) *
        ∫ x : ℝ, deriv φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
  have hbdd : Bornology.IsBounded (tsupport φ) := hsupp.isBounded
  rcases hbdd.subset_closedBall (0 : ℝ) with ⟨A, hA⟩
  set B : ℝ := max A 1 + 1 with hB_def
  have hB_pos : 0 < B := by positivity
  have hφ_zero : ∀ x : ℝ, B ≤ |x| → φ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport φ := subset_tsupport φ hne
    have hball := hA hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    have : A < B := by
      rw [hB_def]
      linarith [le_max_left A 1]
    linarith
  have hd_zero : ∀ x : ℝ, B ≤ |x| → deriv φ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport (deriv φ) := subset_tsupport (deriv φ) hne
    have hball := hA (tsupport_deriv_subset hmem)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    have : A < B := by
      rw [hB_def]
      linarith [le_max_left A 1]
    linarith
  have hφ_diff : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x :=
    fun x => (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hωc_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hωI_ne : ((ω : ℂ) * Complex.I) ≠ 0 := mul_ne_zero hωc_ne Complex.I_ne_zero
  let F : ℝ → ℂ := fun x =>
    φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) / ((ω : ℂ) * Complex.I)
  let G : ℝ → ℂ := fun x =>
    (deriv φ x / ((ω : ℂ) * Complex.I) + φ x) *
      Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))
  have hFG : ∀ x : ℝ, HasDerivAt F (G x) x := by
    intro x
    have hexp_arg : HasDerivAt (fun y : ℝ => (ω : ℂ) * Complex.I * (y : ℂ))
        ((ω : ℂ) * Complex.I) x := by
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul ((ω : ℂ) * Complex.I)
    have hexp : HasDerivAt (fun y : ℝ => Complex.exp ((ω : ℂ) * Complex.I * (y : ℂ)))
        (Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) * ((ω : ℂ) * Complex.I)) x :=
      hexp_arg.cexp
    have hmul := (hφ_diff x).mul hexp
    have hdiv := hmul.div_const ((ω : ℂ) * Complex.I)
    convert hdiv using 1
    dsimp only [G]
    field_simp [hωc_ne, Complex.I_ne_zero]
  have hcont_exp : Continuous (fun x : ℝ => Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) := by
    fun_prop
  have hcont_φ : Continuous φ := hφ.continuous
  have hdφ : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hcont_dφ : Continuous (deriv φ) := hdφ.continuous
  have hcont_G : Continuous G := by
    dsimp only [G]
    fun_prop
  have hFTC : ∫ x in (-B)..B, G x = F B - F (-B) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFG x)
      (hcont_G.intervalIntegrable (-B) B)
  have hFB : F B = 0 := by
    dsimp only [F]
    rw [hφ_zero B (by rw [abs_of_pos hB_pos])]
    simp
  have hFmB : F (-B) = 0 := by
    dsimp only [F]
    rw [hφ_zero (-B) (by rw [abs_neg, abs_of_pos hB_pos])]
    simp
  rw [hFB, hFmB, sub_self] at hFTC
  have hint_eq_ivl : ∀ (g : ℝ → ℂ), Continuous g → (∀ x : ℝ, B ≤ |x| → g x = 0) →
      ∫ x : ℝ, g x = ∫ x in (-B)..B, g x := by
    intro g hg hgz
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Ioc (-B) B
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      by_cases hxB : x = -B
      · subst hxB
        exact (hgz (-B) (by rw [abs_neg, abs_of_pos hB_pos])).symm
      · have habs : B ≤ |x| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with h1 | h2
          · have : -x ≥ B := by linarith
            exact le_trans this (neg_le_abs x)
          · exact le_trans h2.le (le_abs_self x)
        exact (hgz x habs).symm
  have h1 : Continuous (fun x => φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) :=
    hcont_φ.mul hcont_exp
  have h2 : Continuous (fun x => deriv φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) :=
    hcont_dφ.mul hcont_exp
  have h1z : ∀ x : ℝ, B ≤ |x| → φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) = 0 := by
    intro x hx; rw [hφ_zero x hx, zero_mul]
  have h2z : ∀ x : ℝ, B ≤ |x| → deriv φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) = 0 := by
    intro x hx; rw [hd_zero x hx, zero_mul]
  have hsplit : ∫ x in (-B)..B, G x =
      (1 / ((ω : ℂ) * Complex.I)) *
        (∫ x in (-B)..B, deriv φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) +
      (∫ x in (-B)..B, φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) := by
    have hGe : ∀ x, G x =
        (1 / ((ω : ℂ) * Complex.I)) * (deriv φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) +
        φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
      intro x; dsimp only [G]; ring
    simp_rw [hGe]
    rw [intervalIntegral.integral_add
      ((h2.const_mul _).intervalIntegrable (-B) B) (h1.intervalIntegrable (-B) B),
      intervalIntegral.integral_const_mul]
  rw [hint_eq_ivl _ h1 h1z, hint_eq_ivl _ h2 h2z]
  rw [hsplit] at hFTC
  linear_combination hFTC

private lemma rm_ibp_bound :
    ∀ (k : ℕ) {φ : ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ {ω : ℝ}, ω ≠ 0 →
      ‖∫ x : ℝ, φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))‖ ≤
        (∫ x : ℝ, ‖iteratedDeriv k φ x‖) / |ω| ^ k := by
  intro k
  induction k with
  | zero =>
    intro φ hφ hsupp ω _
    simp only [iteratedDeriv_zero, pow_zero, div_one]
    calc
      ‖∫ x : ℝ, φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))‖
          ≤ ∫ x : ℝ, ‖φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ x : ℝ, ‖φ x‖ := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [norm_mul]
            have h1 : ‖Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))‖ = 1 := by
              have heq : (ω : ℂ) * Complex.I * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [heq]
              exact rm_norm_exp_imag (ω * x)
            rw [h1, mul_one]
  | succ k ih =>
    intro φ hφ hsupp ω hω
    rw [rm_ibp_step hφ hsupp hω, norm_mul, norm_neg, one_div, norm_inv, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hdφ : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    have hdsupp : HasCompactSupport (deriv φ) := hsupp.deriv
    have hrec := ih hdφ hdsupp hω
    have hiter : ∀ x, iteratedDeriv k (deriv φ) x = iteratedDeriv (k + 1) φ x := by
      intro x
      exact (congrFun (iteratedDeriv_succ' (n := k) (f := φ)) x).symm
    simp_rw [hiter] at hrec
    calc
      |ω|⁻¹ * ‖∫ x : ℝ, deriv φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))‖
          ≤ |ω|⁻¹ * ((∫ x : ℝ, ‖iteratedDeriv (k + 1) φ x‖) / |ω| ^ k) :=
            mul_le_mul_of_nonneg_left hrec (inv_nonneg.mpr (abs_nonneg ω))
      _ = (∫ x : ℝ, ‖iteratedDeriv (k + 1) φ x‖) / |ω| ^ (k + 1) := by
            rw [pow_succ']
            field_simp [abs_ne_zero.mpr hω]

private lemma rm_bump_complex_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (rm_bump x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp rm_bump_contDiff

private lemma rm_bump_complex_hasCompactSupport :
    HasCompactSupport (fun x : ℝ => (rm_bump x : ℂ)) :=
  rm_bump_hasCompactSupport.comp_left Complex.ofReal_zero

private lemma rm_bump_integral_nonneg (k : ℕ) :
    0 ≤ ∫ x : ℝ, ‖iteratedDeriv k (fun y : ℝ => (rm_bump y : ℂ)) x‖ :=
  MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)

private lemma rm_bump_integral_zero_le :
    ‖∫ x : ℝ, (rm_bump x : ℂ) * Complex.exp ((0 : ℂ) * Complex.I * (x : ℂ))‖ ≤
      ∫ x : ℝ, ‖iteratedDeriv 0 (fun y : ℝ => (rm_bump y : ℂ)) x‖ := by
  simp only [iteratedDeriv_zero, zero_mul, Complex.exp_zero, mul_one]
  exact MeasureTheory.norm_integral_le_integral_norm _

private lemma rm_integral_Icc_le_exp_subst {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ v in Set.Icc (1 / 10 : ℝ) 10, g v ≤
      10 * ∫ x in Set.Icc (-Real.log 10) (Real.log 10), g (Real.exp x) := by
  have hlog_pos : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 10 : ℝ) ≤ 10)]
  rw [← intervalIntegral.integral_of_le (by linarith : -Real.log 10 ≤ Real.log 10)]
  have hsub :
      ∫ x in (-Real.log 10)..(Real.log 10), Real.exp x * g (Real.exp x) =
        ∫ v in (1 / 10 : ℝ)..10, g v := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (a := -Real.log 10) (b := Real.log 10)
      (f := Real.exp) (f' := Real.exp) (g := g)
      (fun x _ => Real.hasDerivAt_exp x)
      Real.continuous_exp.continuousOn
      hg_cont
    have ha : Real.exp (-Real.log 10) = (1 / 10 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have hb : Real.exp (Real.log 10) = (10 : ℝ) := Real.exp_log (by norm_num)
    rw [ha, hb] at h
    convert h using 1
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    dsimp only [Function.comp_def]
    ring
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  have hc1 : Continuous (fun x : ℝ => Real.exp x * g (Real.exp x)) :=
    Real.continuous_exp.mul (hg_cont.comp Real.continuous_exp)
  have hc2 : Continuous (fun x : ℝ => 10 * g (Real.exp x)) :=
    (hg_cont.comp Real.continuous_exp).const_mul 10
  refine intervalIntegral.integral_mono_on (by linarith)
    (hc1.intervalIntegrable (-Real.log 10) (Real.log 10))
    (hc2.intervalIntegrable (-Real.log 10) (Real.log 10)) ?_
  intro x hx
  have hexp_le : Real.exp x ≤ 10 := by
    calc Real.exp x ≤ Real.exp (Real.log 10) := Real.exp_le_exp.mpr hx.2
      _ = 10 := Real.exp_log (by norm_num)
  exact mul_le_mul_of_nonneg_right hexp_le (hg_nn (Real.exp x))

private lemma rm_gmR_exp {R : ℕ} (t : Fin R → ℝ) (x : ℝ) :
    gmR t (Real.exp x) =
      Finset.sum Finset.univ (fun i : Fin R =>
        Complex.exp ((t i : ℂ) * Complex.I * (x : ℂ))) := by
  unfold gmR
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abs_of_pos (Real.exp_pos x), Real.log_exp]

private lemma rm_gmR_exp_continuous {R : ℕ} (t : Fin R → ℝ) :
    Continuous (fun x : ℝ => gmR t (Real.exp x)) := by
  have heq : (fun x : ℝ => gmR t (Real.exp x)) =
      fun x : ℝ => Finset.sum Finset.univ (fun i : Fin R =>
        Complex.exp ((t i : ℂ) * Complex.I * (x : ℂ))) :=
    funext (rm_gmR_exp t)
  rw [heq]
  fun_prop

private lemma rm_gmR_continuousOn_pos {R : ℕ} (t : Fin R → ℝ) :
    Continuous (fun v : ℝ => ‖gmR t (max v (1 / 20))‖) := by
  have hpos : ∀ v : ℝ, (0 : ℝ) < max v (1 / 20) := fun v =>
    lt_of_lt_of_le (by norm_num) (le_max_right v _)
  have hne : ∀ v : ℝ, |max v (1 / 20)| ≠ 0 := fun v => (abs_pos.mpr (hpos v).ne').ne'
  have hlog : Continuous (fun v : ℝ => Real.log |max v (1 / 20)|) :=
    (continuous_abs.comp (continuous_id.max continuous_const)).log hne
  have hcont : Continuous (fun v : ℝ => gmR t (max v (1 / 20))) := by
    unfold gmR
    fun_prop
  exact continuous_norm.comp hcont

private lemma rm_norm_sq_gmR_exp {R : ℕ} (t : Fin R → ℝ) (x : ℝ) :
    ((‖gmR t (Real.exp x)‖ ^ 2 : ℝ) : ℂ) =
      Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R =>
          Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (x : ℂ)))) := by
  rw [rm_gmR_exp]
  set S : ℂ := Finset.sum Finset.univ (fun i : Fin R =>
    Complex.exp ((t i : ℂ) * Complex.I * (x : ℂ)))
  have h1 : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1]
  have hconj : starRingEnd ℂ S =
      Finset.sum Finset.univ (fun j : Fin R =>
        Complex.exp (-((t j : ℂ) * Complex.I * (x : ℂ)))) := by
    simp only [S, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma rm_norm_pow4_gmR_exp {R : ℕ} (t : Fin R → ℝ) (x : ℝ) :
    ((‖gmR t (Real.exp x)‖ ^ 4 : ℝ) : ℂ) =
      Finset.sum Finset.univ (fun q : Fin R × Fin R × Fin R × Fin R =>
        Complex.exp (((t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2 : ℝ) : ℂ) * Complex.I * (x : ℂ))) := by
  have hsq : ((‖gmR t (Real.exp x)‖ ^ 4 : ℝ) : ℂ) =
      ((‖gmR t (Real.exp x)‖ ^ 2 : ℝ) : ℂ) * ((‖gmR t (Real.exp x)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsq, rm_norm_sq_gmR_exp]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma rm_energy_ge_sq {R : ℕ} (t : Fin R → ℝ) :
    (R : ℝ) ^ 2 ≤ gmEnergy t := by
  unfold gmEnergy
  let diag : Finset (Fin R × Fin R × Fin R × Fin R) :=
    (Finset.univ : Finset (Fin R × Fin R)).image (fun p => (p.1, p.2, p.1, p.2))
  have hinj : Function.Injective (fun p : Fin R × Fin R => (p.1, p.2, p.1, p.2)) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have hsub : diag ⊆ (Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).filter
      (fun q => |t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2| ≤ 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hzero : t p.1 + t p.2 - t p.1 - t p.2 = 0 := by ring
    rw [hzero, abs_zero]
    norm_num
  have hcard : diag.card = R * R := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hle : R * R ≤ ((Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).filter
      (fun q => |t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2| ≤ 1)).card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hcast : ((R * R : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hle
  simpa [pow_two] using hcast

theorem r_l2_bound :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℕ) (T : ℝ) (t : Fin R → ℝ),
        2 ≤ T → InIcc T t → IsSep (T ^ η) t →
        ∫ v in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v‖ ^ 2 ≤ C * (R : ℝ) := by
  intro η hη
  let k : ℕ := Nat.ceil (1 / η)
  have hk_eta : (1 : ℝ) ≤ (k : ℝ) * η := by
    have h1 : 1 / η ≤ (k : ℝ) := Nat.le_ceil (1 / η)
    exact (div_le_iff₀ hη).mp h1
  let B0 : ℝ := ∫ x : ℝ, ‖iteratedDeriv 0 (fun y : ℝ => (rm_bump y : ℂ)) x‖
  let Bk : ℝ := ∫ x : ℝ, ‖iteratedDeriv k (fun y : ℝ => (rm_bump y : ℂ)) x‖
  have hB0_nn : 0 ≤ B0 := rm_bump_integral_nonneg 0
  have hBk_nn : 0 ≤ Bk := rm_bump_integral_nonneg k
  refine ⟨10 * (B0 + 2 * Bk) + 1, by linarith, ?_⟩
  intro R T t hT hI hS
  by_cases hR0 : R = 0
  · subst hR0
    have hzero : ∀ v : ℝ, ‖gmR t v‖ ^ 2 = 0 := by
      intro v; unfold gmR; simp [Finset.univ_eq_empty]
    simp [hzero]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0)
  have hT_pos : (0 : ℝ) < T := by linarith
  have hT_ge1 : (1 : ℝ) ≤ T := by linarith
  have hTη_ge1 : (1 : ℝ) ≤ T ^ η := Real.one_le_rpow hT_ge1 hη.le
  have hTη_pos : (0 : ℝ) < T ^ η := by linarith
  have hR_le : (R : ℝ) ≤ 2 * T := by
    have h1 := card_le_of_isSep_inIcc hT_pos.le hTη_pos hI hS
    have h2 : T / T ^ η ≤ T := div_le_self hT_pos.le hTη_ge1
    linarith
  have hstep1 : ∫ v in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v‖ ^ 2 ≤
      10 * ∫ x in Set.Icc (-Real.log 10) (Real.log 10), ‖gmR t (Real.exp x)‖ ^ 2 := by
    let g : ℝ → ℝ := fun v => ‖gmR t (max v (1 / 20))‖ ^ 2
    have hcong : ∫ v in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v‖ ^ 2 =
        ∫ v in Set.Icc (1 / 10 : ℝ) 10, g v := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun v hv => ?_)
      dsimp only [g]
      rw [max_eq_left (by linarith [hv.1])]
    have hcong2 : ∫ x in Set.Icc (-Real.log 10) (Real.log 10), g (Real.exp x) =
        ∫ x in Set.Icc (-Real.log 10) (Real.log 10), ‖gmR t (Real.exp x)‖ ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
      dsimp only [g]
      have hexp_ge : (1 / 10 : ℝ) ≤ Real.exp x := by
        calc (1 / 10 : ℝ) = Real.exp (-Real.log 10) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
          _ ≤ Real.exp x := Real.exp_le_exp.mpr hx.1
      rw [max_eq_left (by linarith)]
    rw [hcong, ← hcong2]
    exact rm_integral_Icc_le_exp_subst
      ((rm_gmR_continuousOn_pos t).pow 2) (fun _ => sq_nonneg _)
  have hint_bump : Integrable (fun x : ℝ => rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2) := by
    have hcont : Continuous (fun x : ℝ => rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2) :=
      rm_bump_contDiff.continuous.mul ((continuous_norm.comp (rm_gmR_exp_continuous t)).pow 2)
    have hsupp : HasCompactSupport (fun x : ℝ => rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2) :=
      rm_bump_hasCompactSupport.mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hstep2 : ∫ x in Set.Icc (-Real.log 10) (Real.log 10), ‖gmR t (Real.exp x)‖ ^ 2 ≤
      ∫ x : ℝ, rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 := by
    calc
      ∫ x in Set.Icc (-Real.log 10) (Real.log 10), ‖gmR t (Real.exp x)‖ ^ 2
          = ∫ x in Set.Icc (-Real.log 10) (Real.log 10),
              rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
            have habs : |x| ≤ 3 := abs_le.mpr
              ⟨by linarith [hx.1, rm_log_ten_le_three], by linarith [hx.2, rm_log_ten_le_three]⟩
            rw [rm_bump_one_of_abs_le habs, one_mul]
      _ ≤ ∫ x : ℝ, rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 :=
            MeasureTheory.setIntegral_le_integral hint_bump
              (Filter.Eventually.of_forall fun x => mul_nonneg (rm_bump_nonneg x) (sq_nonneg _))
  have hstep3 : ∫ x : ℝ, rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 ≤
      (B0 + 2 * Bk) * (R : ℝ) := by
    have hnn : 0 ≤ ∫ x : ℝ, rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 :=
      MeasureTheory.integral_nonneg (fun x => mul_nonneg (rm_bump_nonneg x) (sq_nonneg _))
    have hCeq : ((∫ x : ℝ, rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 : ℝ) : ℂ) =
        Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            ∫ x : ℝ, (rm_bump x : ℂ) *
              Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (x : ℂ)))) := by
      have hcomm : ((∫ x : ℝ, rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 : ℝ) : ℂ) =
          ∫ x : ℝ, ((rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hint_bump).symm
      rw [hcomm]
      have hterm_int : ∀ i j : Fin R, Integrable (fun x : ℝ =>
          (rm_bump x : ℂ) * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (x : ℂ))) := by
        intro i j
        refine (rm_bump_complex_contDiff.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport ?_
        exact rm_bump_complex_hasCompactSupport.mul_right
      have hpt : (fun x : ℝ => ((rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 : ℝ) : ℂ)) =
          fun x : ℝ => Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R =>
              (rm_bump x : ℂ) * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (x : ℂ)))) := by
        funext x
        rw [Complex.ofReal_mul, rm_norm_sq_gmR_exp, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
      rw [hpt, MeasureTheory.integral_finsetSum Finset.univ]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        exact MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hterm_int i j)
      · intro i _
        exact MeasureTheory.integrable_finsetSum Finset.univ (fun j _ => hterm_int i j)
    have hnorm : ∫ x : ℝ, rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 =
        ‖Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            ∫ x : ℝ, (rm_bump x : ℂ) *
              Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (x : ℂ))))‖ := by
      rw [← hCeq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnorm]
    have htri : ‖Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R =>
          ∫ x : ℝ, (rm_bump x : ℂ) *
            Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (x : ℂ))))‖ ≤
        Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            ‖∫ x : ℝ, (rm_bump x : ℂ) *
              Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (x : ℂ))‖)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    have hpair : ∀ i j : Fin R,
        ‖∫ x : ℝ, (rm_bump x : ℂ) *
          Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (x : ℂ))‖ ≤
          if i = j then B0 else Bk / T := by
      intro i j
      split_ifs with hij
      · subst hij
        simp only [sub_self, Complex.ofReal_zero]
        exact rm_bump_integral_zero_le
      · have hsep : T ^ η ≤ |t i - t j| := hS i j hij
        have hne : t i - t j ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hsep
          linarith
        have hibp := rm_ibp_bound k rm_bump_complex_contDiff rm_bump_complex_hasCompactSupport hne
        have hpow_ge : T ≤ |t i - t j| ^ k := by
          calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
            _ ≤ T ^ ((k : ℝ) * η) := Real.rpow_le_rpow_of_exponent_le hT_ge1 hk_eta
            _ = (T ^ η) ^ (k : ℝ) := by rw [mul_comm, Real.rpow_mul hT_pos.le]
            _ = (T ^ η) ^ k := Real.rpow_natCast (T ^ η) k
            _ ≤ |t i - t j| ^ k := pow_le_pow_left₀ hTη_pos.le hsep k
        exact hibp.trans (div_le_div_of_nonneg_left hBk_nn hT_pos hpow_ge)
    have hsum_le : Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R =>
          if i = j then B0 else Bk / T)) ≤ (B0 + 2 * Bk) * (R : ℝ) := by
      have hinner : ∀ i : Fin R,
          Finset.sum Finset.univ (fun j : Fin R => if i = j then B0 else Bk / T) ≤
            B0 + (R : ℝ) * (Bk / T) := by
        intro i
        calc
          Finset.sum Finset.univ (fun j : Fin R => if i = j then B0 else Bk / T)
              ≤ Finset.sum Finset.univ (fun j : Fin R => (if i = j then B0 else 0) + Bk / T) := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                split_ifs
                · linarith [div_nonneg hBk_nn hT_pos.le]
                · linarith
          _ = B0 + (R : ℝ) * (Bk / T) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i (fun _ => B0)]
                simp [Finset.sum_const, nsmul_eq_mul]
      have h1 : Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R => if i = j then B0 else Bk / T)) ≤
          (R : ℝ) * (B0 + (R : ℝ) * (Bk / T)) := by
        calc
          _ ≤ Finset.sum Finset.univ (fun _ : Fin R => B0 + (R : ℝ) * (Bk / T)) :=
                Finset.sum_le_sum (fun i _ => hinner i)
          _ = (R : ℝ) * (B0 + (R : ℝ) * (Bk / T)) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hRT : (R : ℝ) * (Bk / T) ≤ 2 * Bk := by
        have hdiv : (R : ℝ) / T ≤ 2 := (div_le_iff₀ hT_pos).mpr hR_le
        calc (R : ℝ) * (Bk / T) = ((R : ℝ) / T) * Bk := by ring
          _ ≤ 2 * Bk := mul_le_mul_of_nonneg_right hdiv hBk_nn
      calc
        _ ≤ (R : ℝ) * (B0 + (R : ℝ) * (Bk / T)) := h1
        _ ≤ (R : ℝ) * (B0 + 2 * Bk) :=
              mul_le_mul_of_nonneg_left (by linarith) hR_pos.le
        _ = (B0 + 2 * Bk) * (R : ℝ) := by ring
    exact htri.trans ((Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))).trans hsum_le)
  calc
    ∫ v in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v‖ ^ 2
        ≤ 10 * ∫ x in Set.Icc (-Real.log 10) (Real.log 10), ‖gmR t (Real.exp x)‖ ^ 2 := hstep1
    _ ≤ 10 * ∫ x : ℝ, rm_bump x * ‖gmR t (Real.exp x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ ≤ 10 * ((B0 + 2 * Bk) * (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep3 (by norm_num)
    _ ≤ (10 * (B0 + 2 * Bk) + 1) * (R : ℝ) := by nlinarith

theorem r_l4_bound :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℕ) (T : ℝ) (t : Fin R → ℝ),
        2 ≤ T → InIcc T t → IsSep 1 t →
        ∫ v in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v‖ ^ 4 ≤ C * T ^ η * gmEnergy t := by
  intro η hη
  let k : ℕ := Nat.ceil (2 / η)
  have hk_eta : (2 : ℝ) ≤ (k : ℝ) * η := by
    have h1 : 2 / η ≤ (k : ℝ) := Nat.le_ceil (2 / η)
    exact (div_le_iff₀ hη).mp h1
  let B0 : ℝ := ∫ x : ℝ, ‖iteratedDeriv 0 (fun y : ℝ => (rm_bump y : ℂ)) x‖
  let Bk : ℝ := ∫ x : ℝ, ‖iteratedDeriv k (fun y : ℝ => (rm_bump y : ℂ)) x‖
  have hB0_nn : 0 ≤ B0 := rm_bump_integral_nonneg 0
  have hBk_nn : 0 ≤ Bk := rm_bump_integral_nonneg k
  refine ⟨10 * (B0 + 4 * Bk) + 1, by linarith, ?_⟩
  intro R T t hT hI hS
  by_cases hR0 : R = 0
  · subst hR0
    have hzero : ∀ v : ℝ, ‖gmR t v‖ ^ 4 = 0 := by
      intro v; unfold gmR; simp [Finset.univ_eq_empty]
    simp only [hzero, MeasureTheory.integral_zero]
    have hE_nn : 0 ≤ gmEnergy t := gmEnergy_nonneg t
    have hT_nn : 0 ≤ T ^ η := Real.rpow_nonneg (by linarith) η
    positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0)
  have hT_pos : (0 : ℝ) < T := by linarith
  have hT_ge1 : (1 : ℝ) ≤ T := by linarith
  let L : ℝ := T ^ η
  have hL_ge1 : (1 : ℝ) ≤ L := Real.one_le_rpow hT_ge1 hη.le
  have hL_pos : (0 : ℝ) < L := by linarith
  have hR_le : (R : ℝ) ≤ 2 * T := by
    have h1 := card_le_of_isSep_inIcc hT_pos.le (by norm_num : (0 : ℝ) < 1) hI hS
    linarith
  have hE_ge : (R : ℝ) ^ 2 ≤ gmEnergy t := rm_energy_ge_sq t
  have hE_nn : 0 ≤ gmEnergy t := gmEnergy_nonneg t
  have hstep1 : ∫ v in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v‖ ^ 4 ≤
      10 * ∫ x in Set.Icc (-Real.log 10) (Real.log 10), ‖gmR t (Real.exp x)‖ ^ 4 := by
    let g : ℝ → ℝ := fun v => ‖gmR t (max v (1 / 20))‖ ^ 4
    have hcong : ∫ v in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v‖ ^ 4 =
        ∫ v in Set.Icc (1 / 10 : ℝ) 10, g v := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun v hv => ?_)
      dsimp only [g]
      rw [max_eq_left (by linarith [hv.1])]
    have hcong2 : ∫ x in Set.Icc (-Real.log 10) (Real.log 10), g (Real.exp x) =
        ∫ x in Set.Icc (-Real.log 10) (Real.log 10), ‖gmR t (Real.exp x)‖ ^ 4 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
      dsimp only [g]
      have hexp_ge : (1 / 10 : ℝ) ≤ Real.exp x := by
        calc (1 / 10 : ℝ) = Real.exp (-Real.log 10) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
          _ ≤ Real.exp x := Real.exp_le_exp.mpr hx.1
      rw [max_eq_left (by linarith)]
    rw [hcong, ← hcong2]
    exact rm_integral_Icc_le_exp_subst
      ((rm_gmR_continuousOn_pos t).pow 4) (fun _ => by positivity)
  have hbump_scaled_supp : HasCompactSupport (fun x : ℝ => rm_bump (x / L)) := by
    have h1 := rm_bump_hasCompactSupport.comp_homeomorph
      (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL_pos.ne'))
    convert h1 using 1
    funext x
    simp [div_eq_mul_inv]
  have hbump_scaled_cont : Continuous (fun x : ℝ => rm_bump (x / L)) :=
    rm_bump_contDiff.continuous.comp (continuous_id.div_const L)
  have hint_bump : Integrable (fun x : ℝ => rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4) := by
    have hcont : Continuous (fun x : ℝ => rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4) :=
      hbump_scaled_cont.mul ((continuous_norm.comp (rm_gmR_exp_continuous t)).pow 4)
    exact hcont.integrable_of_hasCompactSupport hbump_scaled_supp.mul_right
  have hstep2 : ∫ x in Set.Icc (-Real.log 10) (Real.log 10), ‖gmR t (Real.exp x)‖ ^ 4 ≤
      ∫ x : ℝ, rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 := by
    calc
      ∫ x in Set.Icc (-Real.log 10) (Real.log 10), ‖gmR t (Real.exp x)‖ ^ 4
          = ∫ x in Set.Icc (-Real.log 10) (Real.log 10),
              rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
            have habs : |x| ≤ 3 := abs_le.mpr
              ⟨by linarith [hx.1, rm_log_ten_le_three], by linarith [hx.2, rm_log_ten_le_three]⟩
            have habs_div : |x / L| ≤ 3 := by
              rw [abs_div, abs_of_pos hL_pos]
              exact (div_le_self (abs_nonneg x) hL_ge1).trans habs
            rw [rm_bump_one_of_abs_le habs_div, one_mul]
      _ ≤ ∫ x : ℝ, rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 :=
            MeasureTheory.setIntegral_le_integral hint_bump
              (Filter.Eventually.of_forall fun x => mul_nonneg (rm_bump_nonneg _) (by positivity))
  have hscale_int : ∀ ω : ℝ,
      ∫ x : ℝ, (rm_bump (x / L) : ℂ) * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) =
        (L : ℂ) * ∫ y : ℝ, (rm_bump y : ℂ) *
          Complex.exp (((L * ω : ℝ) : ℂ) * Complex.I * (y : ℂ)) := by
    intro ω
    have h := MeasureTheory.Measure.integral_comp_div
      (g := fun y : ℝ => (rm_bump y : ℂ) * Complex.exp (((L * ω : ℝ) : ℂ) * Complex.I * (y : ℂ))) L
    have hrew : ∀ x : ℝ,
        (rm_bump (x / L) : ℂ) * Complex.exp (((L * ω : ℝ) : ℂ) * Complex.I * ((x / L : ℝ) : ℂ)) =
        (rm_bump (x / L) : ℂ) * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
      intro x
      congr 2
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hL_pos.ne']
    simp_rw [hrew] at h
    rw [h, abs_of_pos hL_pos, Complex.real_smul]
  have hstep3 : ∫ x : ℝ, rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 ≤
      (B0 + 4 * Bk) * L * gmEnergy t := by
    have hnn : 0 ≤ ∫ x : ℝ, rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 :=
      MeasureTheory.integral_nonneg (fun x => mul_nonneg (rm_bump_nonneg _) (by positivity))
    let ωf : Fin R × Fin R × Fin R × Fin R → ℝ :=
      fun q => t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2
    have hCeq : ((∫ x : ℝ, rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 : ℝ) : ℂ) =
        Finset.sum Finset.univ (fun q : Fin R × Fin R × Fin R × Fin R =>
          ∫ x : ℝ, (rm_bump (x / L) : ℂ) * Complex.exp ((ωf q : ℂ) * Complex.I * (x : ℂ))) := by
      have hcomm : ((∫ x : ℝ, rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 : ℝ) : ℂ) =
          ∫ x : ℝ, ((rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hint_bump).symm
      rw [hcomm]
      have hterm_int : ∀ q : Fin R × Fin R × Fin R × Fin R, Integrable (fun x : ℝ =>
          (rm_bump (x / L) : ℂ) * Complex.exp ((ωf q : ℂ) * Complex.I * (x : ℂ))) := by
        intro q
        refine ((Complex.continuous_ofReal.comp hbump_scaled_cont).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
        exact (hbump_scaled_supp.comp_left Complex.ofReal_zero).mul_right
      have hpt : (fun x : ℝ => ((rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 : ℝ) : ℂ)) =
          fun x : ℝ => Finset.sum Finset.univ (fun q : Fin R × Fin R × Fin R × Fin R =>
            (rm_bump (x / L) : ℂ) * Complex.exp ((ωf q : ℂ) * Complex.I * (x : ℂ))) := by
        funext x
        rw [Complex.ofReal_mul, rm_norm_pow4_gmR_exp, Finset.mul_sum]
      rw [hpt, MeasureTheory.integral_finsetSum Finset.univ (fun q _ => hterm_int q)]
    have hnorm : ∫ x : ℝ, rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 =
        ‖Finset.sum Finset.univ (fun q : Fin R × Fin R × Fin R × Fin R =>
          ∫ x : ℝ, (rm_bump (x / L) : ℂ) * Complex.exp ((ωf q : ℂ) * Complex.I * (x : ℂ)))‖ := by
      rw [← hCeq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnorm]
    have htri := norm_sum_le Finset.univ (fun q : Fin R × Fin R × Fin R × Fin R =>
      ∫ x : ℝ, (rm_bump (x / L) : ℂ) * Complex.exp ((ωf q : ℂ) * Complex.I * (x : ℂ)))
    have hterm : ∀ q : Fin R × Fin R × Fin R × Fin R,
        ‖∫ x : ℝ, (rm_bump (x / L) : ℂ) * Complex.exp ((ωf q : ℂ) * Complex.I * (x : ℂ))‖ ≤
          (if |ωf q| ≤ 1 then L * B0 else 0) + L * (Bk / T ^ 2) := by
      intro q
      rw [hscale_int (ωf q), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos]
      split_ifs with hle
      · have h0 : ‖∫ y : ℝ, (rm_bump y : ℂ) *
            Complex.exp (((L * ωf q : ℝ) : ℂ) * Complex.I * (y : ℂ))‖ ≤ B0 := by
          calc
            ‖∫ y : ℝ, (rm_bump y : ℂ) *
                Complex.exp (((L * ωf q : ℝ) : ℂ) * Complex.I * (y : ℂ))‖
                ≤ ∫ y : ℝ, ‖(rm_bump y : ℂ) *
                    Complex.exp (((L * ωf q : ℝ) : ℂ) * Complex.I * (y : ℂ))‖ :=
                  MeasureTheory.norm_integral_le_integral_norm _
            _ = B0 := by
                  dsimp only [B0]
                  simp only [iteratedDeriv_zero]
                  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
                  dsimp only
                  rw [norm_mul]
                  have heq : ((L * ωf q : ℝ) : ℂ) * Complex.I * (y : ℂ) =
                      ((L * ωf q * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
                  rw [heq, rm_norm_exp_imag, mul_one]
        have h1 : L * ‖∫ y : ℝ, (rm_bump y : ℂ) *
            Complex.exp (((L * ωf q : ℝ) : ℂ) * Complex.I * (y : ℂ))‖ ≤ L * B0 :=
          mul_le_mul_of_nonneg_left h0 hL_pos.le
        have h2 : 0 ≤ L * (Bk / T ^ 2) := by positivity
        linarith
      · push Not at hle
        have hLω_gt : L < |L * ωf q| := by
          rw [abs_mul, abs_of_pos hL_pos]
          nlinarith
        have hne : L * ωf q ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hLω_gt
          linarith
        have hibp := rm_ibp_bound k rm_bump_complex_contDiff rm_bump_complex_hasCompactSupport hne
        have hpow_ge : T ^ 2 ≤ |L * ωf q| ^ k := by
          calc T ^ 2 = T ^ (2 : ℝ) := (Real.rpow_natCast T 2).symm
            _ ≤ T ^ ((k : ℝ) * η) := Real.rpow_le_rpow_of_exponent_le hT_ge1 hk_eta
            _ = (T ^ η) ^ (k : ℝ) := by rw [mul_comm, Real.rpow_mul hT_pos.le]
            _ = L ^ k := Real.rpow_natCast L k
            _ ≤ |L * ωf q| ^ k := pow_le_pow_left₀ hL_pos.le hLω_gt.le k
        have hdiv : Bk / |L * ωf q| ^ k ≤ Bk / T ^ 2 :=
          div_le_div_of_nonneg_left hBk_nn (by positivity) hpow_ge
        have hmul := mul_le_mul_of_nonneg_left (hibp.trans hdiv) hL_pos.le
        linarith
    have hsum1 : Finset.sum Finset.univ (fun q : Fin R × Fin R × Fin R × Fin R =>
        if |ωf q| ≤ 1 then L * B0 else 0) = L * B0 * gmEnergy t := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, gmEnergy, ωf]
      ring
    have hsum2 : Finset.sum Finset.univ (fun _ : Fin R × Fin R × Fin R × Fin R =>
        L * (Bk / T ^ 2)) ≤ 4 * Bk * L * gmEnergy t := by
      have hcard : (Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).card =
          R * R * R * R := by
        simp [Fintype.card_prod, mul_assoc]
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have hR4 : ((R * R * R * R : ℕ) : ℝ) ≤ 4 * T ^ 2 * gmEnergy t := by
        have h1 : ((R * R * R * R : ℕ) : ℝ) = (R : ℝ) ^ 2 * (R : ℝ) ^ 2 := by
          push_cast; ring
        have hR2 : (R : ℝ) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
        rw [h1]
        exact mul_le_mul hR2 hE_ge (sq_nonneg _) (by positivity)
      calc
        ((R * R * R * R : ℕ) : ℝ) * (L * (Bk / T ^ 2))
            ≤ (4 * T ^ 2 * gmEnergy t) * (L * (Bk / T ^ 2)) :=
              mul_le_mul_of_nonneg_right hR4 (by positivity)
        _ = 4 * Bk * L * gmEnergy t := by
              field_simp [hT_pos.ne']
    calc
      ‖Finset.sum Finset.univ (fun q : Fin R × Fin R × Fin R × Fin R =>
          ∫ x : ℝ, (rm_bump (x / L) : ℂ) * Complex.exp ((ωf q : ℂ) * Complex.I * (x : ℂ)))‖
          ≤ Finset.sum Finset.univ (fun q : Fin R × Fin R × Fin R × Fin R =>
              (if |ωf q| ≤ 1 then L * B0 else 0) + L * (Bk / T ^ 2)) :=
            htri.trans (Finset.sum_le_sum (fun q _ => hterm q))
      _ = Finset.sum Finset.univ (fun q : Fin R × Fin R × Fin R × Fin R =>
              if |ωf q| ≤ 1 then L * B0 else 0) +
          Finset.sum Finset.univ (fun _ : Fin R × Fin R × Fin R × Fin R =>
              L * (Bk / T ^ 2)) := Finset.sum_add_distrib
      _ ≤ L * B0 * gmEnergy t + 4 * Bk * L * gmEnergy t := by linarith [hsum1, hsum2]
      _ = (B0 + 4 * Bk) * L * gmEnergy t := by ring
  calc
    ∫ v in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v‖ ^ 4
        ≤ 10 * ∫ x in Set.Icc (-Real.log 10) (Real.log 10), ‖gmR t (Real.exp x)‖ ^ 4 := hstep1
    _ ≤ 10 * ∫ x : ℝ, rm_bump (x / L) * ‖gmR t (Real.exp x)‖ ^ 4 :=
          mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ ≤ 10 * ((B0 + 4 * Bk) * L * gmEnergy t) :=
          mul_le_mul_of_nonneg_left hstep3 (by norm_num)
    _ ≤ (10 * (B0 + 4 * Bk) + 1) * T ^ η * gmEnergy t := by
          have hLE : 0 ≤ L * gmEnergy t := mul_nonneg hL_pos.le hE_nn
          nlinarith

end
end GMProof
