import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.RMoments
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.AffineEquidistD

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform


-- Section A: Calculus, IBP, convolution derivatives, and Cauchy-Schwarz helpers

lemma s3_norm_exp_imag (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

lemma s3_ibp_step {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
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
    have hball := hA (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    have : A < B := by rw [hB_def]; linarith [le_max_left A 1]
    linarith
  have hd_zero : ∀ x : ℝ, B ≤ |x| → deriv φ x = 0 := by
    intro x hx
    by_contra hne
    have hball := hA (tsupport_deriv_subset (subset_tsupport (deriv φ) hne))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    have : A < B := by rw [hB_def]; linarith [le_max_left A 1]
    linarith
  have hφ_diff : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x :=
    fun x => (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hωc_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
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
    have hdiv := ((hφ_diff x).mul hexp).div_const ((ω : ℂ) * Complex.I)
    convert hdiv using 1
    dsimp only [G]
    field_simp [hωc_ne, Complex.I_ne_zero]
  have hcont_exp : Continuous (fun x : ℝ => Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) := by
    fun_prop
  have hcont_φ : Continuous φ := hφ.continuous
  have hdφ : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hcont_dφ : Continuous (deriv φ) := hdφ.continuous
  have hcont_G : Continuous G := by dsimp only [G]; fun_prop
  have hFTC : ∫ x in (-B)..B, G x = F B - F (-B) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFG x)
      (hcont_G.intervalIntegrable (-B) B)
  have hFB : F B = 0 := by
    dsimp only [F]; rw [hφ_zero B (by rw [abs_of_pos hB_pos])]; simp
  have hFmB : F (-B) = 0 := by
    dsimp only [F]; rw [hφ_zero (-B) (by rw [abs_neg, abs_of_pos hB_pos])]; simp
  rw [hFB, hFmB, sub_self] at hFTC
  have hint_eq_ivl : ∀ (g : ℝ → ℂ), Continuous g → (∀ x : ℝ, B ≤ |x| → g x = 0) →
      ∫ x : ℝ, g x = ∫ x in (-B)..B, g x := by
    intro g _ hgz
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
          · exact le_trans (by linarith : B ≤ -x) (neg_le_abs x)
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

lemma s3_ibp_bound :
    ∀ (k : ℕ) {φ : ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ {ω : ℝ}, ω ≠ 0 →
      ‖∫ x : ℝ, φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))‖ ≤
        (∫ x : ℝ, ‖iteratedDeriv k φ x‖) / |ω| ^ k := by
  intro k
  induction k with
  | zero =>
    intro φ _ _ ω _
    simp only [iteratedDeriv_zero, pow_zero, div_one]
    calc
      ‖∫ x : ℝ, φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))‖
          ≤ ∫ x : ℝ, ‖φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ x : ℝ, ‖φ x‖ := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [norm_mul]
            have heq : (ω : ℂ) * Complex.I * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [heq, s3_norm_exp_imag, mul_one]
  | succ k ih =>
    intro φ hφ hsupp ω hω
    rw [s3_ibp_step hφ hsupp hω, norm_mul, norm_neg, one_div, norm_inv, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hdφ : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    have hrec := ih hdφ hsupp.deriv hω
    have hiter : ∀ x, iteratedDeriv k (deriv φ) x = iteratedDeriv (k + 1) φ x :=
      fun x => (congrFun (iteratedDeriv_succ' (n := k) (f := φ)) x).symm
    simp_rw [hiter] at hrec
    calc
      |ω|⁻¹ * ‖∫ x : ℝ, deriv φ x * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))‖
          ≤ |ω|⁻¹ * ((∫ x : ℝ, ‖iteratedDeriv (k + 1) φ x‖) / |ω| ^ k) :=
            mul_le_mul_of_nonneg_left hrec (inv_nonneg.mpr (abs_nonneg ω))
      _ = (∫ x : ℝ, ‖iteratedDeriv (k + 1) φ x‖) / |ω| ^ (k + 1) := by
            rw [pow_succ']
            field_simp [abs_ne_zero.mpr hω]

lemma s3_gmFourier_eq (f : ℝ → ℂ) (ξ : ℝ) :
    gmFourier f ξ =
      ∫ v : ℝ, f v * Complex.exp (((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (v : ℂ)) := by
  unfold gmFourier
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

lemma s3_contDiff_iteratedDeriv (m : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m φ) := by
  induction m generalizing φ with
  | zero => simpa using hφ
  | succ m ih =>
    rw [iteratedDeriv_succ']
    exact ih (contDiff_infty_iff_deriv.mp hφ).2

lemma s3_hasCompactSupport_iteratedDeriv :
    ∀ (m : ℕ) {φ : ℝ → ℝ}, HasCompactSupport φ → HasCompactSupport (iteratedDeriv m φ) := by
  intro m
  induction m with
  | zero => intro φ h; simpa using h
  | succ m ih =>
    intro φ h
    have hfun : iteratedDeriv (m + 1) φ = iteratedDeriv m (deriv φ) :=
      iteratedDeriv_succ'
    rw [hfun]
    exact ih h.deriv

lemma s3_gmFourier_ibp_real (k : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖gmFourier (fun x => (φ x : ℂ)) ξ‖ ≤
      (∫ x : ℝ, |iteratedDeriv k φ x|) / (2 * Real.pi * |ξ|) ^ k := by
  rw [s3_gmFourier_eq]
  have hω_ne : -2 * Real.pi * ξ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
  have hφc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ
  have hsuppc : HasCompactSupport (fun x : ℝ => (φ x : ℂ)) :=
    hsupp.comp_left Complex.ofReal_zero
  have hb := s3_ibp_bound k hφc hsuppc hω_ne
  have habs : |-2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos]
  rw [habs] at hb
  have hiter_c : ∀ m : ℕ, ∀ x : ℝ,
      iteratedDeriv m (fun y : ℝ => (φ y : ℂ)) x = ((iteratedDeriv m φ x : ℝ) : ℂ) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ihm =>
      intro x
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv m (fun y : ℝ => (φ y : ℂ)) =
          fun y : ℝ => ((iteratedDeriv m φ y : ℝ) : ℂ) := funext ihm
      rw [hfun]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv m φ) x :=
        ((s3_contDiff_iteratedDeriv m hφ).differentiable (by simp)).differentiableAt
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv
  have hnorm_eq : (∫ x : ℝ, ‖iteratedDeriv k (fun y : ℝ => (φ y : ℂ)) x‖) =
      ∫ x : ℝ, |iteratedDeriv k φ x| := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hiter_c k x, Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm_eq] at hb

lemma s3_tsupport_iteratedDeriv_subset (φ : ℝ → ℝ) :
    ∀ k : ℕ, tsupport (iteratedDeriv k φ) ⊆ tsupport φ := by
  intro k
  induction k with
  | zero => simp
  | succ m ihm =>
    have h1 : iteratedDeriv (m + 1) φ = deriv (iteratedDeriv m φ) := iteratedDeriv_succ
    rw [h1]
    exact tsupport_deriv_subset.trans ihm

lemma s3_exists_unif_bound_iteratedDeriv {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≤ n, ∀ x : ℝ, |iteratedDeriv m φ x| ≤ M := by
  intro n
  induction n with
  | zero =>
    rcases hsupp.exists_bound_of_continuous hφ.continuous with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro m hm x
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    simp only [iteratedDeriv_zero]
    exact (Real.norm_eq_abs _ ▸ hC x).trans (le_max_left _ _)
  | succ n ih =>
    rcases ih with ⟨M1, hM1_nn, hM1⟩
    have hc : Continuous (iteratedDeriv (n + 1) φ) := (s3_contDiff_iteratedDeriv (n + 1) hφ).continuous
    have hs : HasCompactSupport (iteratedDeriv (n + 1) φ) := s3_hasCompactSupport_iteratedDeriv (n + 1) hsupp
    rcases hs.exists_bound_of_continuous hc with ⟨C, hC⟩
    refine ⟨max M1 (max C 0), le_trans hM1_nn (le_max_left _ _), ?_⟩
    intro m hm x
    rcases Nat.of_le_succ hm with hle | rfl
    · exact (hM1 m hle x).trans (le_max_left _ _)
    · exact (Real.norm_eq_abs _ ▸ hC x).trans ((le_max_left C 0).trans (le_max_right _ _))

lemma s3_iteratedDeriv_mul_unif :
    ∀ (n : ℕ) {f g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ {Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      (∀ m ≤ n, ∀ x : ℝ, |iteratedDeriv m f x| ≤ Mf) →
      (∀ m ≤ n, ∀ x : ℝ, |iteratedDeriv m g x| ≤ Mg) →
      ∀ x : ℝ, |iteratedDeriv n (fun y => f y * g y) x| ≤ 2 ^ n * Mf * Mg := by
  intro n
  induction n with
  | zero =>
    intro f g _ _ Mf Mg hMf _ hfB hgB x
    simp only [iteratedDeriv_zero, pow_zero, one_mul, abs_mul]
    exact mul_le_mul (hfB 0 le_rfl x) (hgB 0 le_rfl x) (abs_nonneg _) hMf
  | succ n ih =>
    intro f g hf hg Mf Mg hMf hMg hfB hgB x
    have hderiv_mul : deriv (fun y => f y * g y) =
        fun y => deriv f y * g y + f y * deriv g y := by
      funext y
      exact deriv_mul ((hf.differentiable (by simp)).differentiableAt)
        ((hg.differentiable (by simp)).differentiableAt)
    have hdf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hdg : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => deriv f y * g y) := hdf.mul hg
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y => f y * deriv g y) := hf.mul hdg
    rw [iteratedDeriv_succ', hderiv_mul]
    have hadd : iteratedDeriv n (fun y => deriv f y * g y + f y * deriv g y) x =
        iteratedDeriv n (fun y => deriv f y * g y) x +
        iteratedDeriv n (fun y => f y * deriv g y) x :=
      iteratedDeriv_fun_add
        ((h1.of_le (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt)
        ((h2.of_le (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt)
    rw [hadd]
    have hdfB : ∀ m ≤ n, ∀ y, |iteratedDeriv m (deriv f) y| ≤ Mf := by
      intro m hm y
      have heq : iteratedDeriv m (deriv f) y = iteratedDeriv (m + 1) f y :=
        (congrFun (iteratedDeriv_succ' (n := m) (f := f)) y).symm
      rw [heq]
      exact hfB (m + 1) (Nat.succ_le_succ hm) y
    have hdgB : ∀ m ≤ n, ∀ y, |iteratedDeriv m (deriv g) y| ≤ Mg := by
      intro m hm y
      have heq : iteratedDeriv m (deriv g) y = iteratedDeriv (m + 1) g y :=
        (congrFun (iteratedDeriv_succ' (n := m) (f := g)) y).symm
      rw [heq]
      exact hgB (m + 1) (Nat.succ_le_succ hm) y
    have hb1 := ih hdf hg hMf hMg hdfB (fun m hm => hgB m (Nat.le_succ_of_le hm)) x
    have hb2 := ih hf hdg hMf hMg (fun m hm => hfB m (Nat.le_succ_of_le hm)) hdgB x
    calc
      |iteratedDeriv n (fun y => deriv f y * g y) x +
          iteratedDeriv n (fun y => f y * deriv g y) x|
          ≤ |iteratedDeriv n (fun y => deriv f y * g y) x| +
            |iteratedDeriv n (fun y => f y * deriv g y) x| := abs_add_le _ _
      _ ≤ 2 ^ n * Mf * Mg + 2 ^ n * Mf * Mg := by linarith
      _ = 2 ^ (n + 1) * Mf * Mg := by ring

lemma s3_conv_hasDerivAt {B : ℝ} (hB : 0 < B)
    {φ g : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (u₀ : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ u' : ℝ, B * φ (B * (u - u')) * g u')
      (B * ∫ u' : ℝ, B * deriv φ (B * (u₀ - u')) * g u') u₀ := by
  have hdφ : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  rcases hφ_supp.deriv.exists_bound_of_continuous hdφ.continuous with ⟨M, hM⟩
  let F : ℝ → ℝ → ℝ := fun u u' => B * φ (B * (u - u')) * g u'
  let F' : ℝ → ℝ → ℝ := fun u u' => B * (B * deriv φ (B * (u - u'))) * g u'
  let bound : ℝ → ℝ := fun u' => B * (B * M) * |g u'|
  have hF_cont : ∀ u : ℝ, Continuous (F u) := by
    intro u; dsimp only [F]
    exact (continuous_const.mul (hφ.continuous.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).mul hg_cont
  have hF'_cont : ∀ u : ℝ, Continuous (F' u) := by
    intro u; dsimp only [F']
    exact (continuous_const.mul (continuous_const.mul (hdφ.continuous.comp
      (continuous_const.mul (continuous_const.sub continuous_id))))).mul hg_cont
  have hF_int : Integrable (F u₀) volume :=
    (hF_cont u₀).integrable_of_hasCompactSupport hg_supp.mul_left
  have hbound_int : Integrable bound volume :=
    (continuous_const.mul (continuous_abs.comp hg_cont)).integrable_of_hasCompactSupport
      ((hg_supp.comp_left abs_zero).mul_left)
  have hbound_le : ∀ᵐ u' ∂volume, ∀ u ∈ (Set.univ : Set ℝ), ‖F' u u'‖ ≤ bound u' := by
    refine Filter.Eventually.of_forall (fun u' u _ => ?_)
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hB]
    have hdle : |deriv φ (B * (u - u'))| ≤ M := by
      simpa [Real.norm_eq_abs] using hM (B * (u - u'))
    have h1 : B * (B * |deriv φ (B * (u - u'))|) ≤ B * (B * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdle hB.le) hB.le
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hdiff : ∀ᵐ u' ∂volume, ∀ u ∈ (Set.univ : Set ℝ), HasDerivAt (fun v => F v u') (F' u u') u := by
    refine Filter.Eventually.of_forall (fun u' u _ => ?_)
    dsimp only [F, F']
    have hlin : HasDerivAt (fun v : ℝ => B * (v - u')) B u := by
      have h1 : HasDerivAt (fun v : ℝ => v - u') 1 u := (hasDerivAt_id u).sub_const u'
      simpa using h1.const_mul B
    have hφd : HasDerivAt φ (deriv φ (B * (u - u'))) (B * (u - u')) :=
      (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
    have hmul := ((hφd.comp u hlin).const_mul B).mul_const (g u')
    exact hmul.congr_deriv (by ring)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := bound) Filter.univ_mem
    (Filter.Eventually.of_forall fun u => (hF_cont u).aestronglyMeasurable)
    hF_int (hF'_cont u₀).aestronglyMeasurable hbound_le hbound_int hdiff).2
  convert hmain using 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
  dsimp only [F']; ring

lemma s3_conv_contDiff_nat {B : ℝ} (hB : 0 < B)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∀ n : ℕ, ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ContDiff ℝ (n : WithTop ℕ∞) (fun u : ℝ => ∫ u' : ℝ, B * φ (B * (u - u')) * g u') := by
  intro n
  induction n with
  | zero =>
    intro φ hφ hφ_supp
    rw [Nat.cast_zero, contDiff_zero]
    have hdiff : Differentiable ℝ (fun u : ℝ => ∫ u' : ℝ, B * φ (B * (u - u')) * g u') :=
      fun u => (s3_conv_hasDerivAt hB hφ hφ_supp hg_cont hg_supp u).differentiableAt
    exact hdiff.continuous
  | succ n ih =>
    intro φ hφ hφ_supp
    have hdiff : Differentiable ℝ (fun u : ℝ => ∫ u' : ℝ, B * φ (B * (u - u')) * g u') :=
      fun u => (s3_conv_hasDerivAt hB hφ hφ_supp hg_cont hg_supp u).differentiableAt
    have hderiv_eq : deriv (fun u : ℝ => ∫ u' : ℝ, B * φ (B * (u - u')) * g u') =
        fun u : ℝ => B * ∫ u' : ℝ, B * deriv φ (B * (u - u')) * g u' := by
      funext u
      exact (s3_conv_hasDerivAt hB hφ hφ_supp hg_cont hg_supp u).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h => by simp at h, ?_⟩
    rw [hderiv_eq]
    exact contDiff_const.mul (ih (contDiff_infty_iff_deriv.mp hφ).2 hφ_supp.deriv)

lemma s3_conv_contDiff {B : ℝ} (hB : 0 < B)
    {φ g : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => ∫ u' : ℝ, B * φ (B * (u - u')) * g u') :=
  contDiff_infty.mpr (fun n => s3_conv_contDiff_nat hB hg_cont hg_supp n hφ hφ_supp)

lemma s3_conv_iteratedDeriv {B : ℝ} (hB : 0 < B)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∀ m : ℕ, ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ u : ℝ, iteratedDeriv m (fun v : ℝ => ∫ u' : ℝ, B * φ (B * (v - u')) * g u') u =
        ∫ u' : ℝ, B ^ (m + 1) * iteratedDeriv m φ (B * (u - u')) * g u' := by
  intro m
  induction m with
  | zero => intro φ _ _ u; simp
  | succ m ih =>
    intro φ hφ hφ_supp u
    have hderiv_eq : deriv (fun v : ℝ => ∫ u' : ℝ, B * φ (B * (v - u')) * g u') =
        fun v : ℝ => B * ∫ u' : ℝ, B * deriv φ (B * (v - u')) * g u' := by
      funext v
      exact (s3_conv_hasDerivAt hB hφ hφ_supp hg_cont hg_supp v).deriv
    rw [iteratedDeriv_succ', hderiv_eq]
    have hsmul : (fun v : ℝ => B * ∫ u' : ℝ, B * deriv φ (B * (v - u')) * g u') =
        fun v : ℝ => B • ∫ u' : ℝ, B * deriv φ (B * (v - u')) * g u' := by
      funext v; rw [smul_eq_mul]
    rw [hsmul, iteratedDeriv_fun_const_smul_field (n := m) (c := B), smul_eq_mul]
    rw [ih (contDiff_infty_iff_deriv.mp hφ).2 hφ_supp.deriv u, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
    dsimp only
    have hiter : iteratedDeriv m (deriv φ) (B * (u - u')) =
        iteratedDeriv (m + 1) φ (B * (u - u')) :=
      (congrFun (iteratedDeriv_succ' (n := m) (f := φ)) _).symm
    rw [hiter, pow_succ']
    ring

lemma s3_integral_cauchy_schwarz {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, f x * g x ∂μ
  set C : ℝ := ∫ x, g x ^ 2 ∂μ
  have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ :=
      MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 - (2 * t) * (f x * g x)) + g x ^ 2 := by
      funext x; ring
    rw [hexp] at hnn
    have h1 : Integrable (fun x => t ^ 2 * f x ^ 2) μ := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * f x ^ 2 - (2 * t) * (f x * g x)) μ := h1.sub h2
    rw [MeasureTheory.integral_add h12 hg2,
      MeasureTheory.integral_sub h1 h2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0] at hq
      have hcalc : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
      linarith
    rw [hB0, ← hA0]; norm_num
  · have hq := hquad (B / A)
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']
      ring
    rw [hcalc] at hq
    have hdiv : B ^ 2 / A ≤ C := by linarith
    have hmul := (div_le_iff₀ hApos).mp hdiv
    linarith

lemma s3_integral_inv_subst_le {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc (1 / 5 : ℝ) 5))
    (hh_nn : ∀ u ∈ Set.Icc (1 / 5 : ℝ) 5, 0 ≤ h u) :
    ∫ v in Set.Icc (1 / 5 : ℝ) 5, h (1 / v) ≤
      25 * ∫ u in Set.Icc (1 / 5 : ℝ) 5, h u := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 5 : ℝ) ≤ 5)]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 5 : ℝ) ≤ 5)]
  have hsub : ∫ v in (1 / 5 : ℝ)..5, h (1 / v) * (-(1 / v ^ 2)) =
      ∫ u in (5 : ℝ)..(1 / 5), h u := by
    have hder : ∀ v ∈ Set.uIcc (1 / 5 : ℝ) 5,
        HasDerivAt (fun x : ℝ => 1 / x) (-(1 / v ^ 2)) v := by
      intro v hv
      rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 5)] at hv
      have hv_ne : v ≠ 0 := by linarith [hv.1]
      have h1 := hasDerivAt_inv hv_ne
      convert h1 using 1
      · funext x; rw [one_div]
      · rw [one_div]
    have hf'_cont : ContinuousOn (fun v : ℝ => -(1 / v ^ 2)) (Set.uIcc (1 / 5 : ℝ) 5) := by
      rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 5)]
      intro v hv
      have hv_ne : v ≠ 0 := by linarith [hv.1]
      exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hv_ne)).neg.continuousWithinAt
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := (1 / 5 : ℝ)) (b := 5) (f := fun x : ℝ => 1 / x)
      (f' := fun v : ℝ => -(1 / v ^ 2)) (g := h)
      hder hf'_cont ?_
    · have ha : (1 : ℝ) / (1 / 5 : ℝ) = 5 := by norm_num
      rw [ha] at hcomp
      exact hcomp
    · refine hh_cont.mono ?_
      rintro y ⟨v, hv, rfl⟩
      rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 5)] at hv
      have hv_pos : 0 < v := by linarith [hv.1]
      constructor
      · exact (le_div_iff₀ hv_pos).mpr (by linarith [hv.2])
      · exact (div_le_iff₀ hv_pos).mpr (by linarith [hv.1])
  have hpos_eq : ∫ v in (1 / 5 : ℝ)..5, h (1 / v) / v ^ 2 = ∫ u in (1 / 5 : ℝ)..5, h u := by
    have hneg : -(∫ v in (1 / 5 : ℝ)..5, h (1 / v) * (-(1 / v ^ 2))) =
        ∫ u in (1 / 5 : ℝ)..5, h u := by
      rw [hsub, intervalIntegral.integral_symm (1 / 5 : ℝ) 5, neg_neg]
    rw [← hneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun v _ => by ring)
  rw [← hpos_eq, ← intervalIntegral.integral_const_mul]
  have hmaps : Set.MapsTo (fun v : ℝ => 1 / v) (Set.Icc (1 / 5 : ℝ) 5) (Set.Icc (1 / 5 : ℝ) 5) := by
    intro v hv
    have hv_pos : 0 < v := by linarith [hv.1]
    exact ⟨(le_div_iff₀ hv_pos).mpr (by linarith [hv.2]), (div_le_iff₀ hv_pos).mpr (by linarith [hv.1])⟩
  have hinv_cont : ContinuousOn (fun v : ℝ => 1 / v) (Set.Icc (1 / 5 : ℝ) 5) :=
    continuousOn_const.div continuousOn_id (fun v hv => by linarith [hv.1])
  have hc1 : ContinuousOn (fun v : ℝ => h (1 / v)) (Set.Icc (1 / 5 : ℝ) 5) :=
    hh_cont.comp hinv_cont hmaps
  have hc2 : ContinuousOn (fun v : ℝ => 25 * (h (1 / v) / v ^ 2)) (Set.Icc (1 / 5 : ℝ) 5) :=
    continuousOn_const.mul (hc1.div (continuousOn_id.pow 2) (fun v hv => pow_ne_zero 2 (by linarith [hv.1])))
  refine intervalIntegral.integral_mono_on (by norm_num)
    (hc1.intervalIntegrable_of_Icc (by norm_num))
    (hc2.intervalIntegrable_of_Icc (by norm_num)) ?_
  intro v hv
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos (by linarith [hv.1])
  have hv2_le : v ^ 2 ≤ 25 := by nlinarith [hv.1, hv.2]
  have hh_v : 0 ≤ h (1 / v) := hh_nn (1 / v) (hmaps hv)
  have h1 : h (1 / v) * v ^ 2 ≤ 25 * h (1 / v) := by nlinarith
  have h2 : h (1 / v) ≤ (25 * h (1 / v)) / v ^ 2 := (le_div_iff₀ hv2_pos).mpr h1
  calc h (1 / v) ≤ (25 * h (1 / v)) / v ^ 2 := h2
    _ = 25 * (h (1 / v) / v ^ 2) := by ring

-- Section B: Fixed smooth bumps s3_psi1, s3_psi2, s3_psi3

def s3_psi1Obj : ContDiffBump (401 / 40 : ℝ) :=
  ⟨397 / 40, 399 / 40, by norm_num, by norm_num⟩

def s3_psi1 (u : ℝ) : ℝ := s3_psi1Obj u

lemma s3_psi1_nonneg (u : ℝ) : 0 ≤ s3_psi1 u := s3_psi1Obj.nonneg
lemma s3_psi1_le_one (u : ℝ) : s3_psi1 u ≤ 1 := s3_psi1Obj.le_one
lemma s3_psi1_contDiff : ContDiff ℝ (⊤ : ℕ∞) s3_psi1 := s3_psi1Obj.contDiff
lemma s3_psi1_hasCompactSupport : HasCompactSupport s3_psi1 := s3_psi1Obj.hasCompactSupport

lemma s3_psi1_one_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (1 / 10 : ℝ) 10) :
    s3_psi1 u = 1 := by
  apply s3_psi1Obj.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |u - 401 / 40| ≤ 397 / 40
  exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩

lemma s3_psi1_eq_zero_of_not_mem_Icc {u : ℝ} (hu : u ∉ Set.Icc (1 / 20 : ℝ) 20) :
    s3_psi1 u = 0 := by
  by_contra hne
  have hmem : u ∈ Function.support (s3_psi1Obj : ℝ → ℝ) := hne
  rw [s3_psi1Obj.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  change |u - 401 / 40| < 399 / 40 at hmem
  have habs := abs_lt.mp hmem
  exact hu ⟨by linarith [habs.1], by linarith [habs.2]⟩

def s3_psi2Obj : ContDiffBump (101 / 20 : ℝ) :=
  ⟨97 / 20, 99 / 20, by norm_num, by norm_num⟩

def s3_psi2 (u : ℝ) : ℝ := s3_psi2Obj u

lemma s3_psi2_nonneg (u : ℝ) : 0 ≤ s3_psi2 u := s3_psi2Obj.nonneg
lemma s3_psi2_le_one (u : ℝ) : s3_psi2 u ≤ 1 := s3_psi2Obj.le_one
lemma s3_psi2_contDiff : ContDiff ℝ (⊤ : ℕ∞) s3_psi2 := s3_psi2Obj.contDiff
lemma s3_psi2_hasCompactSupport : HasCompactSupport s3_psi2 := s3_psi2Obj.hasCompactSupport

lemma s3_psi2_one_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (1 / 5 : ℝ) 5) :
    s3_psi2 u = 1 := by
  apply s3_psi2Obj.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |u - 101 / 20| ≤ 97 / 20
  exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩

lemma s3_psi2_eq_zero_of_not_mem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo (1 / 10 : ℝ) 10) :
    s3_psi2 u = 0 := by
  by_contra hne
  have hmem : u ∈ Function.support (s3_psi2Obj : ℝ → ℝ) := hne
  rw [s3_psi2Obj.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  change |u - 101 / 20| < 99 / 20 at hmem
  have habs := abs_lt.mp hmem
  exact hu ⟨by linarith [habs.1], by linarith [habs.2]⟩

def s3_psi3Obj : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def s3_psi3 (x : ℝ) : ℝ := s3_psi3Obj x

lemma s3_psi3_nonneg (x : ℝ) : 0 ≤ s3_psi3 x := s3_psi3Obj.nonneg
lemma s3_psi3_le_one (x : ℝ) : s3_psi3 x ≤ 1 := s3_psi3Obj.le_one
lemma s3_psi3_contDiff : ContDiff ℝ (⊤ : ℕ∞) s3_psi3 := s3_psi3Obj.contDiff
lemma s3_psi3_hasCompactSupport : HasCompactSupport s3_psi3 := s3_psi3Obj.hasCompactSupport

lemma s3_psi3_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : s3_psi3 x = 1 := by
  apply s3_psi3Obj.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hx

lemma s3_psi3_eq_zero_of_abs_ge {x : ℝ} (hx : 2 ≤ |x|) : s3_psi3 x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (s3_psi3Obj : ℝ → ℝ) := hne
  rw [s3_psi3Obj.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  change |x| < (2 : ℝ) at hmem
  linarith

lemma s3_psi3_integral_le_four : ∫ x : ℝ, s3_psi3 x ≤ 4 := by
  have hint : Integrable s3_psi3 volume :=
    s3_psi3_contDiff.continuous.integrable_of_hasCompactSupport s3_psi3_hasCompactSupport
  have hsupp_eq : ∫ x : ℝ, s3_psi3 x = ∫ x in Set.Icc (-2 : ℝ) 2, s3_psi3 x := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      have habs : 2 ≤ |x| := by
        rcases hx with h1 | h2
        · exact le_trans (by linarith : 2 ≤ -x) (neg_le_abs x)
        · exact le_trans h2.le (le_abs_self x)
      exact s3_psi3_eq_zero_of_abs_ge habs
  rw [hsupp_eq]
  calc
    ∫ x in Set.Icc (-2 : ℝ) 2, s3_psi3 x
        ≤ ∫ _x in Set.Icc (-2 : ℝ) 2, (1 : ℝ) :=
          MeasureTheory.setIntegral_mono_on hint.integrableOn
            continuous_const.integrableOn_Icc measurableSet_Icc (fun x _ => s3_psi3_le_one x)
    _ = 4 := by
          rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num

-- Section C: Symmetry, triple integral, and non-stationary phase bound for gmIm

lemma s3_gmR_inv {R : ℕ} (t : Fin R → ℝ) {v : ℝ} (hv : 0 < v) :
    gmR t (1 / v) = starRingEnd ℂ (gmR t v) := by
  unfold gmR
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.exp_conj]
  congr 1
  rw [abs_of_pos (one_div_pos.mpr hv), abs_of_pos hv, one_div, Real.log_inv]
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]

lemma s3_norm_gmR_le {R : ℕ} (t : Fin R → ℝ) (v : ℝ) :
    ‖gmR t v‖ ≤ (R : ℝ) := by
  unfold gmR
  calc
    ‖Finset.sum Finset.univ (fun i : Fin R =>
        Complex.exp ((t i : ℂ) * Complex.I * (Real.log |v| : ℂ)))‖
        ≤ Finset.sum Finset.univ (fun i : Fin R =>
            ‖Complex.exp ((t i : ℂ) * Complex.I * (Real.log |v| : ℂ))‖) := norm_sum_le _ _
    _ = (R : ℝ) := by
          have h1 : ∀ i : Fin R, ‖Complex.exp ((t i : ℂ) * Complex.I * (Real.log |v| : ℂ))‖ = 1 := by
            intro i
            have heq : (t i : ℂ) * Complex.I * (Real.log |v| : ℂ) =
                ((t i * Real.log |v| : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq]
            exact s3_norm_exp_imag _
          simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma s3_gmR_continuousOn_pos {R : ℕ} (t : Fin R → ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun v : ℝ => gmR t (max v c)) := by
  have hne : ∀ v : ℝ, |max v c| ≠ 0 :=
    fun v => (abs_pos.mpr (lt_of_lt_of_le hc (le_max_right v c)).ne').ne'
  have hlog : Continuous (fun v : ℝ => Real.log |max v c|) :=
    (continuous_abs.comp (continuous_id.max continuous_const)).log hne
  unfold gmR
  fun_prop

lemma s3_gmH_conj (τ u : ℝ) :
    starRingEnd ℂ (gmH τ u) = gmH (-τ) u := by
  unfold gmH
  split_ifs with hu
  · rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  · simp

lemma s3_gmHhat_conj (τ ξ : ℝ) :
    starRingEnd ℂ (gmHhat τ ξ) = gmHhat (-τ) (-ξ) := by
  unfold gmHhat
  rw [s3_gmFourier_eq, s3_gmFourier_eq, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [map_mul, s3_gmH_conj, ← Complex.exp_conj]
  congr 2
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma s3_gmIm_cycle (N : ℕ) {R : ℕ} (t : Fin R → ℝ) (m₁ m₂ m₃ : ℤ) :
    gmIm N t m₁ m₂ m₃ = gmIm N t m₂ m₃ m₁ := by
  unfold gmIm
  refine congrArg (((N : ℂ) ^ 3) * ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma s3_gmIm_conj_swap (N : ℕ) {R : ℕ} (t : Fin R → ℝ) (m₁ m₂ m₃ : ℤ) :
    starRingEnd ℂ (gmIm N t m₁ m₂ m₃) = gmIm N t (-m₂) (-m₁) (-m₃) := by
  unfold gmIm
  rw [map_mul, map_pow, Complex.conj_natCast, map_sum]
  refine congrArg (((N : ℂ) ^ 3) * ·) ?_
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  have hmid :
      Finset.sum Finset.univ (fun j : Fin R =>
        Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun k : Fin R =>
            starRingEnd ℂ (gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) *
              gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) *
              gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)))))) =
      Finset.sum Finset.univ (fun j : Fin R =>
        Finset.sum Finset.univ (fun k : Fin R =>
          Finset.sum Finset.univ (fun i : Fin R =>
            starRingEnd ℂ (gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) *
              gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) *
              gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)))))) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hmid, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, map_mul, s3_gmHhat_conj, s3_gmHhat_conj, s3_gmHhat_conj]
  have h1 : -(t i - t j) = t j - t i := by ring
  have h2 : -(t j - t k) = t k - t j := by ring
  have h3 : -(t k - t i) = t i - t k := by ring
  have hm1 : -((m₁ : ℝ) * (N : ℝ)) = (((-m₁ : ℤ) : ℝ) * (N : ℝ)) := by push_cast; ring
  have hm2 : -((m₂ : ℝ) * (N : ℝ)) = (((-m₂ : ℤ) : ℝ) * (N : ℝ)) := by push_cast; ring
  have hm3 : -((m₃ : ℝ) * (N : ℝ)) = (((-m₃ : ℤ) : ℝ) * (N : ℝ)) := by push_cast; ring
  rw [h1, h2, h3, hm1, hm2, hm3]
  ring

lemma s3_gmS3Trunc_le_six_ordered (N M_max : ℕ) {R : ℕ} (t : Fin R → ℝ) :
    ‖gmS3Trunc N M_max t‖ ≤
      6 * Finset.sum ((Finset.Icc (-(M_max : ℤ)) (M_max : ℤ) ×ˢ
          Finset.Icc (-(M_max : ℤ)) (M_max : ℤ) ×ˢ
          Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)).filter
          (fun m => m.1 ≠ 0 ∧ m.2.1 ≠ 0 ∧ m.2.2 ≠ 0 ∧ |m.1| ≤ |m.2.1| ∧ |m.2.1| ≤ |m.2.2|))
        (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) := by
  let I : Finset ℤ := Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)
  let box : Finset (ℤ × ℤ × ℤ) := I ×ˢ I ×ˢ I
  let S : Finset (ℤ × ℤ × ℤ) := box.filter (fun m => m.1 ≠ 0 ∧ m.2.1 ≠ 0 ∧ m.2.2 ≠ 0)
  let S_ord : Finset (ℤ × ℤ × ℤ) :=
    box.filter (fun m => m.1 ≠ 0 ∧ m.2.1 ≠ 0 ∧ m.2.2 ≠ 0 ∧ |m.1| ≤ |m.2.1| ∧ |m.2.1| ≤ |m.2.2|)
  have hrew : gmS3Trunc N M_max t =
      Finset.sum S (fun m => gmIm N t m.1 m.2.1 m.2.2) := by
    unfold gmS3Trunc
    simp only [S, box, I, Finset.sum_filter, Finset.sum_product]
  rw [hrew]
  have htri : ‖Finset.sum S (fun m => gmIm N t m.1 m.2.1 m.2.2)‖ ≤
      Finset.sum S (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) := norm_sum_le _ _
  let g1 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun m => (m.1, m.2.1, m.2.2)
  let g2 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun m => (m.2.1, m.2.2, m.1)
  let g3 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun m => (m.2.2, m.1, m.2.1)
  let g4 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun m => (-m.2.1, -m.1, -m.2.2)
  let g5 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun m => (-m.2.2, -m.2.1, -m.1)
  let g6 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun m => (-m.1, -m.2.2, -m.2.1)
  let fval : ℤ × ℤ × ℤ → ℝ := fun m => if m ∈ S_ord then ‖gmIm N t m.1 m.2.1 m.2.2‖ else 0
  have hinv_norm : ∀ m : ℤ × ℤ × ℤ,
      ‖gmIm N t (g1 m).1 (g1 m).2.1 (g1 m).2.2‖ = ‖gmIm N t m.1 m.2.1 m.2.2‖ ∧
      ‖gmIm N t (g2 m).1 (g2 m).2.1 (g2 m).2.2‖ = ‖gmIm N t m.1 m.2.1 m.2.2‖ ∧
      ‖gmIm N t (g3 m).1 (g3 m).2.1 (g3 m).2.2‖ = ‖gmIm N t m.1 m.2.1 m.2.2‖ ∧
      ‖gmIm N t (g4 m).1 (g4 m).2.1 (g4 m).2.2‖ = ‖gmIm N t m.1 m.2.1 m.2.2‖ ∧
      ‖gmIm N t (g5 m).1 (g5 m).2.1 (g5 m).2.2‖ = ‖gmIm N t m.1 m.2.1 m.2.2‖ ∧
      ‖gmIm N t (g6 m).1 (g6 m).2.1 (g6 m).2.2‖ = ‖gmIm N t m.1 m.2.1 m.2.2‖ := by
    intro ⟨a, b, c⟩
    have hc1 := s3_gmIm_cycle N t a b c
    have hc2 := s3_gmIm_cycle N t b c a
    have hs1 := s3_gmIm_conj_swap N t a b c
    have hs2 := s3_gmIm_conj_swap N t b c a
    have hs3 := s3_gmIm_conj_swap N t c a b
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [g2]; rw [← hc1]
    · dsimp only [g3]; rw [← hc2, ← hc1]
    · dsimp only [g4]; rw [← hs1, Complex.norm_conj]
    · dsimp only [g5]; rw [← hs2, Complex.norm_conj, ← hc1]
    · dsimp only [g6]; rw [← hs3, Complex.norm_conj, ← hc2, ← hc1]
  have hmemI : ∀ x : ℤ, x ∈ I → -x ∈ I := by
    intro x hx; simp only [I, Finset.mem_Icc] at hx ⊢; omega
  have hpt : ∀ m ∈ S, ‖gmIm N t m.1 m.2.1 m.2.2‖ ≤
      fval (g1 m) + fval (g2 m) + fval (g3 m) + fval (g4 m) + fval (g5 m) + fval (g6 m) := by
    intro m hm
    have hnn : ∀ p, 0 ≤ fval p := fun p => by dsimp only [fval]; split_ifs <;> positivity
    rcases m with ⟨a, b, c⟩
    simp only [S, box, Finset.mem_filter, Finset.mem_product] at hm
    rcases hm with ⟨⟨haI, hbI, hcI⟩, ha0, hb0, hc0⟩
    have hns := hinv_norm (a, b, c)
    have hcases : (|a| ≤ |b| ∧ |b| ≤ |c|) ∨ (|b| ≤ |c| ∧ |c| ≤ |a|) ∨
        (|c| ≤ |a| ∧ |a| ≤ |b|) ∨ (|b| ≤ |a| ∧ |a| ≤ |c|) ∨
        (|c| ≤ |b| ∧ |b| ≤ |a|) ∨ (|a| ≤ |c| ∧ |c| ≤ |b|) := by
      rcases le_total |a| |b| with h1 | h1 <;>
      rcases le_total |b| |c| with h2 | h2 <;>
      rcases le_total |a| |c| with h3 | h3 <;> omega
    rcases hcases with h | h | h | h | h | h
    · have hm1 : g1 (a, b, c) ∈ S_ord := by
        simp only [S_ord, box, g1, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨haI, hbI, hcI⟩, ha0, hb0, hc0, h.1, h.2⟩
      have hv : fval (g1 (a, b, c)) = ‖gmIm N t a b c‖ := by dsimp only [fval]; simp only [hm1, ite_true]; exact hns.1
      linarith [hnn (g2 (a, b, c)), hnn (g3 (a, b, c)), hnn (g4 (a, b, c)),
        hnn (g5 (a, b, c)), hnn (g6 (a, b, c))]
    · have hm2 : g2 (a, b, c) ∈ S_ord := by
        simp only [S_ord, box, g2, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hbI, hcI, haI⟩, hb0, hc0, ha0, h.1, h.2⟩
      have hv : fval (g2 (a, b, c)) = ‖gmIm N t a b c‖ := by dsimp only [fval]; simp only [hm2, ite_true]; exact hns.2.1
      linarith [hnn (g1 (a, b, c)), hnn (g3 (a, b, c)), hnn (g4 (a, b, c)),
        hnn (g5 (a, b, c)), hnn (g6 (a, b, c))]
    · have hm3 : g3 (a, b, c) ∈ S_ord := by
        simp only [S_ord, box, g3, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hcI, haI, hbI⟩, hc0, ha0, hb0, h.1, h.2⟩
      have hv : fval (g3 (a, b, c)) = ‖gmIm N t a b c‖ := by dsimp only [fval]; simp only [hm3, ite_true]; exact hns.2.2.1
      linarith [hnn (g1 (a, b, c)), hnn (g2 (a, b, c)), hnn (g4 (a, b, c)),
        hnn (g5 (a, b, c)), hnn (g6 (a, b, c))]
    · have hm4 : g4 (a, b, c) ∈ S_ord := by
        simp only [S_ord, box, g4, Finset.mem_filter, Finset.mem_product, abs_neg, neg_ne_zero]
        exact ⟨⟨hmemI b hbI, hmemI a haI, hmemI c hcI⟩, hb0, ha0, hc0, h.1, h.2⟩
      have hv : fval (g4 (a, b, c)) = ‖gmIm N t a b c‖ := by dsimp only [fval]; simp only [hm4, ite_true]; exact hns.2.2.2.1
      linarith [hnn (g1 (a, b, c)), hnn (g2 (a, b, c)), hnn (g3 (a, b, c)),
        hnn (g5 (a, b, c)), hnn (g6 (a, b, c))]
    · have hm5 : g5 (a, b, c) ∈ S_ord := by
        simp only [S_ord, box, g5, Finset.mem_filter, Finset.mem_product, abs_neg, neg_ne_zero]
        exact ⟨⟨hmemI c hcI, hmemI b hbI, hmemI a haI⟩, hc0, hb0, ha0, h.1, h.2⟩
      have hv : fval (g5 (a, b, c)) = ‖gmIm N t a b c‖ := by dsimp only [fval]; simp only [hm5, ite_true]; exact hns.2.2.2.2.1
      linarith [hnn (g1 (a, b, c)), hnn (g2 (a, b, c)), hnn (g3 (a, b, c)),
        hnn (g4 (a, b, c)), hnn (g6 (a, b, c))]
    · have hm6 : g6 (a, b, c) ∈ S_ord := by
        simp only [S_ord, box, g6, Finset.mem_filter, Finset.mem_product, abs_neg, neg_ne_zero]
        exact ⟨⟨hmemI a haI, hmemI c hcI, hmemI b hbI⟩, ha0, hc0, hb0, h.1, h.2⟩
      have hv : fval (g6 (a, b, c)) = ‖gmIm N t a b c‖ := by dsimp only [fval]; simp only [hm6, ite_true]; exact hns.2.2.2.2.2
      linarith [hnn (g1 (a, b, c)), hnn (g2 (a, b, c)), hnn (g3 (a, b, c)),
        hnn (g4 (a, b, c)), hnn (g5 (a, b, c))]
  have hsum_bij : ∀ (g ginv : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ),
      (∀ m ∈ S, g m ∈ S) → (∀ m ∈ S, ginv m ∈ S) →
      (∀ m ∈ S, ginv (g m) = m) → (∀ m ∈ S, g (ginv m) = m) →
      Finset.sum S (fun m => fval (g m)) = Finset.sum S_ord (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) := by
    intro g ginv hg hginv hlg hrg
    have heq : Finset.sum S (fun m => fval (g m)) = Finset.sum S fval := by
      refine Finset.sum_bij (fun m _ => g m) hg ?_ ?_ (fun _ _ => rfl)
      · intro a ha b hb hab
        have := congrArg ginv hab
        rwa [hlg a ha, hlg b hb] at this
      · intro b hb
        exact ⟨ginv b, hginv b hb, hrg b hb⟩
    rw [heq]
    have hsub : S_ord ⊆ S := by
      intro m hm; simp only [S, S_ord, Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
    simp only [fval]
    rw [← Finset.sum_filter]
    congr 1; ext m
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hm => hsub hm
  have hs1 : Finset.sum S (fun m => fval (g1 m)) =
      Finset.sum S_ord (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) :=
    hsum_bij g1 g1 (fun _ h => h) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl)
  have hs2 : Finset.sum S (fun m => fval (g2 m)) =
      Finset.sum S_ord (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) :=
    hsum_bij g2 g3
      (fun ⟨a, b, c⟩ h => by simp only [S, box, g2, Finset.mem_filter, Finset.mem_product] at h ⊢; tauto)
      (fun ⟨a, b, c⟩ h => by simp only [S, box, g3, Finset.mem_filter, Finset.mem_product] at h ⊢; tauto)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hs3 : Finset.sum S (fun m => fval (g3 m)) =
      Finset.sum S_ord (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) :=
    hsum_bij g3 g2
      (fun ⟨a, b, c⟩ h => by simp only [S, box, g3, Finset.mem_filter, Finset.mem_product] at h ⊢; tauto)
      (fun ⟨a, b, c⟩ h => by simp only [S, box, g2, Finset.mem_filter, Finset.mem_product] at h ⊢; tauto)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hs4 : Finset.sum S (fun m => fval (g4 m)) =
      Finset.sum S_ord (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) :=
    hsum_bij g4 g4
      (fun ⟨a, b, c⟩ h => by
        simp only [S, box, g4, Finset.mem_filter, Finset.mem_product, neg_ne_zero] at h ⊢
        exact ⟨⟨hmemI b h.1.2.1, hmemI a h.1.1, hmemI c h.1.2.2⟩, h.2.2.1, h.2.1, h.2.2.2⟩)
      (fun ⟨a, b, c⟩ h => by
        simp only [S, box, g4, Finset.mem_filter, Finset.mem_product, neg_ne_zero] at h ⊢
        exact ⟨⟨hmemI b h.1.2.1, hmemI a h.1.1, hmemI c h.1.2.2⟩, h.2.2.1, h.2.1, h.2.2.2⟩)
      (fun ⟨a, b, c⟩ _ => by simp [g4]) (fun ⟨a, b, c⟩ _ => by simp [g4])
  have hs5 : Finset.sum S (fun m => fval (g5 m)) =
      Finset.sum S_ord (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) :=
    hsum_bij g5 g5
      (fun ⟨a, b, c⟩ h => by
        simp only [S, box, g5, Finset.mem_filter, Finset.mem_product, neg_ne_zero] at h ⊢
        exact ⟨⟨hmemI c h.1.2.2, hmemI b h.1.2.1, hmemI a h.1.1⟩, h.2.2.2, h.2.2.1, h.2.1⟩)
      (fun ⟨a, b, c⟩ h => by
        simp only [S, box, g5, Finset.mem_filter, Finset.mem_product, neg_ne_zero] at h ⊢
        exact ⟨⟨hmemI c h.1.2.2, hmemI b h.1.2.1, hmemI a h.1.1⟩, h.2.2.2, h.2.2.1, h.2.1⟩)
      (fun ⟨a, b, c⟩ _ => by simp [g5]) (fun ⟨a, b, c⟩ _ => by simp [g5])
  have hs6 : Finset.sum S (fun m => fval (g6 m)) =
      Finset.sum S_ord (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) :=
    hsum_bij g6 g6
      (fun ⟨a, b, c⟩ h => by
        simp only [S, box, g6, Finset.mem_filter, Finset.mem_product, neg_ne_zero] at h ⊢
        exact ⟨⟨hmemI a h.1.1, hmemI c h.1.2.2, hmemI b h.1.2.1⟩, h.2.1, h.2.2.2, h.2.2.1⟩)
      (fun ⟨a, b, c⟩ h => by
        simp only [S, box, g6, Finset.mem_filter, Finset.mem_product, neg_ne_zero] at h ⊢
        exact ⟨⟨hmemI a h.1.1, hmemI c h.1.2.2, hmemI b h.1.2.1⟩, h.2.1, h.2.2.2, h.2.2.1⟩)
      (fun ⟨a, b, c⟩ _ => by simp [g6]) (fun ⟨a, b, c⟩ _ => by simp [g6])
  calc
    ‖Finset.sum S (fun m => gmIm N t m.1 m.2.1 m.2.2)‖
        ≤ Finset.sum S (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) := htri
    _ ≤ Finset.sum S (fun m => fval (g1 m) + fval (g2 m) + fval (g3 m) +
          fval (g4 m) + fval (g5 m) + fval (g6 m)) := Finset.sum_le_sum hpt
    _ = 6 * Finset.sum S_ord (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) := by
          simp only [Finset.sum_add_distrib, hs1, hs2, hs3, hs4, hs5, hs6]
          ring

def s3_w2 (u₃ v₁ v₂ : ℝ) : ℝ :=
  u₃ ^ 2 * gmBump u₃ ^ 2 * gmBump (v₁ * u₃) ^ 2 * gmBump (v₂ * u₃) ^ 2

lemma s3_w2_eq_zero_of_u3 {u₃ v₁ v₂ : ℝ} (hu : u₃ ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2)) :
    s3_w2 u₃ v₁ v₂ = 0 := by
  unfold s3_w2; rw [gmBump_eq_zero_of_not_mem_Ioo hu]; ring

lemma s3_w2_eq_zero_of_v1 {u₃ v₁ v₂ : ℝ} (hv : v₁ ∉ Set.Ioo (1 / 5 : ℝ) 5) :
    s3_w2 u₃ v₁ v₂ = 0 := by
  by_cases hu : u₃ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
  · unfold s3_w2
    have hvu : v₁ * u₃ ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := by
      intro hmem; apply hv; constructor <;> nlinarith [hu.1, hu.2, hmem.1, hmem.2]
    rw [gmBump_eq_zero_of_not_mem_Ioo hvu]; ring
  · exact s3_w2_eq_zero_of_u3 hu

lemma s3_w2_eq_zero_of_v2 {u₃ v₁ v₂ : ℝ} (hv : v₂ ∉ Set.Ioo (1 / 5 : ℝ) 5) :
    s3_w2 u₃ v₁ v₂ = 0 := by
  by_cases hu : u₃ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
  · unfold s3_w2
    have hvu : v₂ * u₃ ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := by
      intro hmem; apply hv; constructor <;> nlinarith [hu.1, hu.2, hmem.1, hmem.2]
    rw [gmBump_eq_zero_of_not_mem_Ioo hvu]; ring
  · exact s3_w2_eq_zero_of_u3 hu

lemma s3_w2_eq_zero_of_ratio {u₃ v₁ v₂ : ℝ} (hr : v₂ / v₁ ∉ Set.Ioo (1 / 5 : ℝ) 5) :
    s3_w2 u₃ v₁ v₂ = 0 := by
  by_cases hu : u₃ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
  · by_cases h1 : v₁ * u₃ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
    · by_cases h2 : v₂ * u₃ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
      · exfalso; apply hr
        have hu_pos : 0 < u₃ := by linarith [hu.1]
        have hv1_pos : 0 < v₁ := by nlinarith [h1.1, hu.2]
        have hrat : v₂ / v₁ = (v₂ * u₃) / (v₁ * u₃) := by field_simp [hu_pos.ne', hv1_pos.ne']
        rw [hrat]
        constructor
        · rw [lt_div_iff₀ (by linarith [h1.1])]; linarith [h1.2, h2.1]
        · rw [div_lt_iff₀ (by linarith [h1.1])]; linarith [h1.1, h2.2]
      · unfold s3_w2; rw [gmBump_eq_zero_of_not_mem_Ioo h2]; ring
    · unfold s3_w2; rw [gmBump_eq_zero_of_not_mem_Ioo h1]; ring
  · exact s3_w2_eq_zero_of_u3 hu

def s3_K (N : ℕ) (m₁ m₂ m₃ : ℤ) (v₁ v₂ : ℝ) : ℂ :=
  gmFourier (fun u₃ => (s3_w2 u₃ v₁ v₂ : ℂ))
    ((N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ)))

lemma s3_K_eq_zero_of_not_ratio (N : ℕ) (m₁ m₂ m₃ : ℤ) {v₁ v₂ : ℝ}
    (hr : v₂ / v₁ ∉ Set.Ioo (1 / 5 : ℝ) 5) :
    s3_K N m₁ m₂ m₃ v₁ v₂ = 0 := by
  unfold s3_K
  rw [s3_gmFourier_eq]
  have hzero : (fun u₃ : ℝ => (s3_w2 u₃ v₁ v₂ : ℂ) *
      Complex.exp (((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))) : ℝ) : ℂ) *
        Complex.I * (u₃ : ℂ))) = fun _ => 0 := by
    funext u₃; rw [s3_w2_eq_zero_of_ratio hr]; simp
  rw [hzero, MeasureTheory.integral_zero]

lemma s3_norm_K_le (N : ℕ) (m₁ m₂ m₃ : ℤ) (v₁ v₂ : ℝ) :
    ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ ≤ 13 := by
  unfold s3_K
  rw [s3_gmFourier_eq]
  have h1 : ‖∫ u₃ : ℝ, (s3_w2 u₃ v₁ v₂ : ℂ) *
      Complex.exp (((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))) : ℝ) : ℂ) *
        Complex.I * (u₃ : ℂ))‖ ≤ ∫ u₃ : ℝ, |s3_w2 u₃ v₁ v₂| := by
    calc
      _ ≤ ∫ u₃ : ℝ, ‖(s3_w2 u₃ v₁ v₂ : ℂ) *
            Complex.exp (((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))) : ℝ) : ℂ) *
              Complex.I * (u₃ : ℂ))‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ u₃ : ℝ, |s3_w2 u₃ v₁ v₂| := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u₃ => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have heq : ((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))) : ℝ) : ℂ) *
                Complex.I * (u₃ : ℂ) =
                (((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))) * u₃) : ℝ) : ℂ) *
                Complex.I := by push_cast; ring
            rw [heq, s3_norm_exp_imag, mul_one]
  have hsupp_eq : ∫ u₃ : ℝ, |s3_w2 u₃ v₁ v₂| =
      ∫ u₃ in Set.Icc (1 / 2 : ℝ) (5 / 2), |s3_w2 u₃ v₁ v₂| := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u₃ => ?_)
    by_cases hu : u₃ ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]; dsimp only
      rw [s3_w2_eq_zero_of_u3 (fun h => hu ⟨h.1.le, h.2.le⟩), abs_zero]
  have hcont : Continuous (fun u₃ : ℝ => |s3_w2 u₃ v₁ v₂|) := by
    unfold s3_w2
    have hb : Continuous gmBump := gmBump_contDiff.continuous
    fun_prop
  have h2 : ∫ u₃ in Set.Icc (1 / 2 : ℝ) (5 / 2), |s3_w2 u₃ v₁ v₂| ≤
      ∫ _u₃ in Set.Icc (1 / 2 : ℝ) (5 / 2), (25 / 4 : ℝ) := by
    refine MeasureTheory.setIntegral_mono_on hcont.integrableOn_Icc
      continuous_const.integrableOn_Icc measurableSet_Icc (fun u₃ hu => ?_)
    have hw_nn : 0 ≤ s3_w2 u₃ v₁ v₂ := by unfold s3_w2; positivity
    rw [abs_of_nonneg hw_nn]
    unfold s3_w2
    have hb1 : gmBump u₃ ^ 2 ≤ 1 := by nlinarith [gmBump_nonneg u₃, gmBump_le_one u₃]
    have hb2 : gmBump (v₁ * u₃) ^ 2 ≤ 1 := by nlinarith [gmBump_nonneg (v₁ * u₃), gmBump_le_one (v₁ * u₃)]
    have hb3 : gmBump (v₂ * u₃) ^ 2 ≤ 1 := by nlinarith [gmBump_nonneg (v₂ * u₃), gmBump_le_one (v₂ * u₃)]
    have hu2 : u₃ ^ 2 ≤ 25 / 4 := by nlinarith [hu.1, hu.2]
    have hprod1 : u₃ ^ 2 * gmBump u₃ ^ 2 ≤ 25 / 4 := by nlinarith [sq_nonneg (gmBump u₃)]
    have hprod2 : u₃ ^ 2 * gmBump u₃ ^ 2 * gmBump (v₁ * u₃) ^ 2 ≤ 25 / 4 := by
      nlinarith [sq_nonneg (gmBump (v₁ * u₃)), sq_nonneg u₃, sq_nonneg (gmBump u₃)]
    nlinarith [sq_nonneg (gmBump (v₂ * u₃)), sq_nonneg u₃, sq_nonneg (gmBump u₃), sq_nonneg (gmBump (v₁ * u₃))]
  have h3 : ∫ _u₃ in Set.Icc (1 / 2 : ℝ) (5 / 2), (25 / 4 : ℝ) = 25 / 2 := by
    rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith [h1, hsupp_eq, h2, h3]

lemma s3_K_continuous (N : ℕ) (m₁ m₂ m₃ : ℤ) :
    Continuous (fun p : ℝ × ℝ => s3_K N m₁ m₂ m₃ p.1 p.2) := by
  unfold s3_K
  simp_rw [s3_gmFourier_eq]
  have hb : Continuous gmBump := gmBump_contDiff.continuous
  refine continuous_of_dominated
    (bound := fun u₃ : ℝ => (25 / 4 : ℝ) * gmBump u₃ ^ 2) ?_ ?_ ?_ ?_
  · intro p
    have hw : Continuous (fun u₃ : ℝ => (s3_w2 u₃ p.1 p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((((continuous_id.pow 2).mul (hb.pow 2)).mul
          ((hb.comp (continuous_const.mul continuous_id)).pow 2)).mul
          ((hb.comp (continuous_const.mul continuous_id)).pow 2))
    have he : Continuous (fun u₃ : ℝ =>
        Complex.exp (((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * p.1 + (m₂ : ℝ) * p.2 + (m₃ : ℝ))) : ℝ) : ℂ) *
          Complex.I * (u₃ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact (hw.mul he).aestronglyMeasurable
  · intro p
    refine Filter.Eventually.of_forall (fun u₃ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have heq : ((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * p.1 + (m₂ : ℝ) * p.2 + (m₃ : ℝ))) : ℝ) : ℂ) *
        Complex.I * (u₃ : ℂ) =
        (((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * p.1 + (m₂ : ℝ) * p.2 + (m₃ : ℝ))) * u₃) : ℝ) : ℂ) *
        Complex.I := by push_cast; ring
    rw [heq, s3_norm_exp_imag, mul_one]
    unfold s3_w2; rw [abs_of_nonneg (by positivity)]
    by_cases hu : u₃ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
    · have hu2 : u₃ ^ 2 ≤ 25 / 4 := by nlinarith [hu.1, hu.2]
      have hb1 : gmBump (p.1 * u₃) ^ 2 ≤ 1 := by nlinarith [gmBump_nonneg (p.1 * u₃), gmBump_le_one (p.1 * u₃)]
      have hb2 : gmBump (p.2 * u₃) ^ 2 ≤ 1 := by nlinarith [gmBump_nonneg (p.2 * u₃), gmBump_le_one (p.2 * u₃)]
      have h1 : u₃ ^ 2 * gmBump u₃ ^ 2 ≤ 25 / 4 * gmBump u₃ ^ 2 :=
        mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)
      have h2 : u₃ ^ 2 * gmBump u₃ ^ 2 * gmBump (p.1 * u₃) ^ 2 ≤ 25 / 4 * gmBump u₃ ^ 2 := by
        nlinarith [sq_nonneg (gmBump (p.1 * u₃)), sq_nonneg u₃, sq_nonneg (gmBump u₃)]
      nlinarith [sq_nonneg (gmBump (p.2 * u₃)), sq_nonneg u₃, sq_nonneg (gmBump u₃), sq_nonneg (gmBump (p.1 * u₃))]
    · rw [gmBump_eq_zero_of_not_mem_Ioo hu]; simp
  · have hsupp2 : HasCompactSupport (fun u₃ : ℝ => gmBump u₃ ^ 2) :=
      gmBump_hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
    exact (continuous_const.mul (hb.pow 2)).integrable_of_hasCompactSupport hsupp2.mul_left
  · refine Filter.Eventually.of_forall (fun u₃ => ?_)
    have hw : Continuous (fun p : ℝ × ℝ => (s3_w2 u₃ p.1 p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.mul ((hb.comp (continuous_fst.mul continuous_const)).pow 2)).mul
          ((hb.comp (continuous_snd.mul continuous_const)).pow 2))
    have hlin : Continuous (fun p : ℝ × ℝ =>
        -2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * p.1 + (m₂ : ℝ) * p.2 + (m₃ : ℝ)))) :=
      continuous_const.mul (continuous_const.mul
        (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add continuous_const))
    have he : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * p.1 + (m₂ : ℝ) * p.2 + (m₃ : ℝ))) : ℝ) : ℂ) *
          Complex.I * (u₃ : ℂ))) :=
      Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp hlin).mul continuous_const).mul continuous_const)
    exact hw.mul he

lemma s3_K_ibp_bound (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ (N : ℕ) (m₁ m₂ m₃ : ℤ) (v₁ v₂ : ℝ),
      v₁ ∈ Set.Icc (1 / 5 : ℝ) 5 → v₂ ∈ Set.Icc (1 / 5 : ℝ) 5 →
      let ω : ℝ := (N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))
      ω ≠ 0 → ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ ≤ Ck / |ω| ^ k := by
  let a : ℝ → ℝ := fun u => u ^ 2 * gmBump u ^ 2
  let b : ℝ → ℝ := fun u => gmBump u ^ 2
  have ha_cd : ContDiff ℝ (⊤ : ℕ∞) a := (contDiff_id.pow 2).mul (gmBump_contDiff.pow 2)
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) b := gmBump_contDiff.pow 2
  have hb_supp : HasCompactSupport b :=
    gmBump_hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  have ha_supp : HasCompactSupport a := hb_supp.mul_left
  rcases s3_exists_unif_bound_iteratedDeriv ha_cd ha_supp k with ⟨Ma, hMa_nn, hMa⟩
  rcases s3_exists_unif_bound_iteratedDeriv hb_cd hb_supp k with ⟨Mb, hMb_nn, hMb⟩
  let M_all : ℝ := 2 ^ k * Ma * (2 ^ k * (5 ^ k * Mb) * (5 ^ k * Mb))
  have hMall_nn : 0 ≤ M_all := by positivity
  let Ck : ℝ := 2 * M_all / (2 * Real.pi) ^ k + 1
  have hpi_pos : 0 < (2 * Real.pi) ^ k := by positivity
  refine ⟨Ck, by positivity, ?_⟩
  intro N m₁ m₂ m₃ v₁ v₂ hv₁ hv₂ ω hω
  unfold s3_K
  have hw2_eq : (fun u₃ : ℝ => s3_w2 u₃ v₁ v₂) =
      fun u₃ : ℝ => a u₃ * (b (v₁ * u₃) * b (v₂ * u₃)) := by
    funext u₃; unfold s3_w2; dsimp only [a, b]; ring
  have hbv1_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u => b (v₁ * u)) :=
    hb_cd.comp (contDiff_const.mul contDiff_id)
  have hbv2_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u => b (v₂ * u)) :=
    hb_cd.comp (contDiff_const.mul contDiff_id)
  have hw2_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u₃ => s3_w2 u₃ v₁ v₂) := by
    rw [hw2_eq]; exact ha_cd.mul (hbv1_cd.mul hbv2_cd)
  have hw2_supp : HasCompactSupport (fun u₃ => s3_w2 u₃ v₁ v₂) := by
    rw [hw2_eq]; exact ha_supp.mul_right
  have hibp := s3_gmFourier_ibp_real k hw2_cd hw2_supp hω
  have hbv_bound : ∀ {v : ℝ}, v ∈ Set.Icc (1 / 5 : ℝ) 5 →
      ∀ m ≤ k, ∀ u : ℝ, |iteratedDeriv m (fun y => b (v * y)) u| ≤ 5 ^ k * Mb := by
    intro v hv m hm u
    have hcomp := congrFun (iteratedDeriv_comp_const_mul (n := m)
      (hb_cd.of_le (by simp : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) v) u
    rw [hcomp, abs_mul, abs_pow, abs_of_pos (by linarith [hv.1])]
    have hvp : v ^ m ≤ 5 ^ k :=
      (pow_le_pow_left₀ (by linarith [hv.1]) hv.2 m).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hm)
    exact mul_le_mul hvp (hMb m hm (v * u)) (abs_nonneg _) (by positivity)
  have hbc_bound : ∀ m ≤ k, ∀ u : ℝ,
      |iteratedDeriv m (fun y => b (v₁ * y) * b (v₂ * y)) u| ≤
        2 ^ k * (5 ^ k * Mb) * (5 ^ k * Mb) := by
    intro m hm u
    have h1 := s3_iteratedDeriv_mul_unif m hbv1_cd hbv2_cd (by positivity) (by positivity)
      (fun j hj => hbv_bound hv₁ j (hj.trans hm))
      (fun j hj => hbv_bound hv₂ j (hj.trans hm)) u
    have h2 : (2 : ℝ) ^ m ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
    have hfac : 0 ≤ (5 ^ k * Mb) * (5 ^ k * Mb) := by positivity
    calc
      |iteratedDeriv m (fun y => b (v₁ * y) * b (v₂ * y)) u|
          ≤ 2 ^ m * (5 ^ k * Mb) * (5 ^ k * Mb) := h1
      _ = 2 ^ m * ((5 ^ k * Mb) * (5 ^ k * Mb)) := by ring
      _ ≤ 2 ^ k * ((5 ^ k * Mb) * (5 ^ k * Mb)) := mul_le_mul_of_nonneg_right h2 hfac
      _ = 2 ^ k * (5 ^ k * Mb) * (5 ^ k * Mb) := by ring
  have hall_bound : ∀ u : ℝ, |iteratedDeriv k (fun y => s3_w2 y v₁ v₂) u| ≤ M_all := by
    intro u; rw [hw2_eq]
    exact s3_iteratedDeriv_mul_unif k ha_cd (hbv1_cd.mul hbv2_cd) hMa_nn (by positivity)
      hMa hbc_bound u
  have hzero_out : ∀ u : ℝ, u ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) →
      iteratedDeriv k (fun y => s3_w2 y v₁ v₂) u = 0 := by
    intro u hu
    by_contra hne
    have hmem : u ∈ tsupport (fun y => s3_w2 y v₁ v₂) :=
      s3_tsupport_iteratedDeriv_subset (fun y => s3_w2 y v₁ v₂) k (subset_tsupport _ hne)
    have hsub_Icc : tsupport (fun y => s3_w2 y v₁ v₂) ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
      refine closure_minimal ?_ isClosed_Icc
      intro y hy; by_contra hnot
      exact hy (s3_w2_eq_zero_of_u3 (fun h => hnot ⟨h.1.le, h.2.le⟩))
    exact hu (hsub_Icc hmem)
  have hint_le : ∫ u : ℝ, |iteratedDeriv k (fun y => s3_w2 y v₁ v₂) u| ≤ 2 * M_all := by
    have hcont : Continuous (fun u : ℝ => |iteratedDeriv k (fun y => s3_w2 y v₁ v₂) u|) :=
      continuous_abs.comp (s3_contDiff_iteratedDeriv k hw2_cd).continuous
    have heq : ∫ u : ℝ, |iteratedDeriv k (fun y => s3_w2 y v₁ v₂) u| =
        ∫ u in Set.Icc (1 / 2 : ℝ) (5 / 2), |iteratedDeriv k (fun y => s3_w2 y v₁ v₂) u| := by
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]; dsimp only
        rw [hzero_out u hu, abs_zero]
    rw [heq]
    calc
      ∫ u in Set.Icc (1 / 2 : ℝ) (5 / 2), |iteratedDeriv k (fun y => s3_w2 y v₁ v₂) u|
          ≤ ∫ _u in Set.Icc (1 / 2 : ℝ) (5 / 2), M_all :=
            MeasureTheory.setIntegral_mono_on hcont.integrableOn_Icc
              continuous_const.integrableOn_Icc measurableSet_Icc (fun u _ => hall_bound u)
      _ = 2 * M_all := by
            rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by norm_num)]
            norm_num
  have hpow_mul : (2 * Real.pi * |ω|) ^ k = (2 * Real.pi) ^ k * |ω| ^ k := mul_pow _ _ k
  have habs_pos : 0 < |ω| ^ k := pow_pos (abs_pos.mpr hω) k
  calc
    ‖gmFourier (fun u₃ => (s3_w2 u₃ v₁ v₂ : ℂ)) ω‖
        ≤ (∫ u : ℝ, |iteratedDeriv k (fun y => s3_w2 y v₁ v₂) u|) / (2 * Real.pi * |ω|) ^ k := hibp
    _ ≤ (2 * M_all) / ((2 * Real.pi) ^ k * |ω| ^ k) := by
          rw [hpow_mul]; exact div_le_div_of_nonneg_right hint_le (by positivity)
    _ = (2 * M_all / (2 * Real.pi) ^ k) / |ω| ^ k := by rw [div_div]
    _ ≤ Ck / |ω| ^ k := div_le_div_of_nonneg_right (by dsimp only [Ck]; linarith) habs_pos.le

lemma s3_gmH_cont (τ : ℝ) : Continuous (gmH τ) := by
  have heq : gmH τ = fun u : ℝ =>
      ((gmBump u ^ 2 : ℝ) : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (max u (1 / 4)) : ℂ)) := by
    funext u; unfold gmH
    by_cases hu : u ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
    · have hu_pos : 0 < u := by linarith [hu.1]
      simp only [hu_pos, ite_true]
      rw [max_eq_left (by linarith [hu.1])]
    · rw [gmBump_eq_zero_of_not_mem_Ioo hu]; simp
  rw [heq]
  have hlog : Continuous (fun u : ℝ => Real.log (max u (1 / 4))) :=
    (continuous_id.max continuous_const).log
      (fun u => (lt_of_lt_of_le (by norm_num) (le_max_right u _)).ne')
  have hb : Continuous gmBump := gmBump_contDiff.continuous
  fun_prop

lemma s3_gmH_supp (τ : ℝ) : HasCompactSupport (gmH τ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 5 / 2)) ?_
  intro u hu; by_contra hnot; apply hu
  unfold gmH
  split_ifs
  · rw [gmBump_eq_zero_of_not_mem_Ioo (fun h => hnot ⟨h.1.le, h.2.le⟩)]; simp
  · rfl

lemma s3_norm_gmHhat_le_two (τ ξ : ℝ) : ‖gmHhat τ ξ‖ ≤ 2 := by
  unfold gmHhat
  rw [s3_gmFourier_eq]
  calc
    ‖∫ u : ℝ, gmH τ u * Complex.exp (((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (u : ℂ))‖
        ≤ ∫ u : ℝ, ‖gmH τ u * Complex.exp (((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (u : ℂ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ u : ℝ, ‖gmH τ u‖ := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only; rw [norm_mul]
          have heq : ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (u : ℂ) =
              (((-2 * Real.pi * ξ * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [heq, s3_norm_exp_imag, mul_one]
    _ = ∫ u in Set.Icc (1 / 2 : ℝ) (5 / 2), ‖gmH τ u‖ := by
          rw [← MeasureTheory.integral_indicator measurableSet_Icc]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
          · rw [Set.indicator_of_mem hu]
          · rw [Set.indicator_of_notMem hu]; dsimp only
            unfold gmH
            split_ifs
            · rw [gmBump_eq_zero_of_not_mem_Ioo (fun h => hu ⟨h.1.le, h.2.le⟩)]; simp
            · simp
    _ ≤ ∫ _u in Set.Icc (1 / 2 : ℝ) (5 / 2), (1 : ℝ) := by
          refine MeasureTheory.setIntegral_mono_on
            (continuous_norm.comp (s3_gmH_cont τ)).integrableOn_Icc
            continuous_const.integrableOn_Icc measurableSet_Icc (fun u _ => ?_)
          unfold gmH
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have heq : (τ : ℂ) * Complex.I * (Real.log u : ℂ) =
                ((τ * Real.log u : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, s3_norm_exp_imag, mul_one]
            nlinarith [gmBump_nonneg u, gmBump_le_one u]
          · simp
    _ = 2 := by
          rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num

set_option maxHeartbeats 600000 in
lemma s3_gmIm_eq_double_integral (N : ℕ) {R : ℕ} (t : Fin R → ℝ) (m₁ m₂ m₃ : ℤ) :
    gmIm N t m₁ m₂ m₃ =
      ((N : ℂ) ^ 3) *
        ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
          ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
            s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂) := by
  unfold gmIm
  congr 1
  let efun : ℤ → ℝ → ℂ := fun m u =>
    Complex.exp (((-2 * Real.pi * ((m : ℝ) * (N : ℝ)) : ℝ) : ℂ) * Complex.I * (u : ℂ))
  have hstep_ijk : ∀ i j k : Fin R,
      gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) *
      gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) *
      gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)) =
      ∫ u₃ : ℝ, ∫ u₂ : ℝ, ∫ u₁ : ℝ,
        (gmH (t i - t j) u₁ * efun m₁ u₁) *
        (gmH (t j - t k) u₂ * efun m₂ u₂) *
        (gmH (t k - t i) u₃ * efun m₃ u₃) := by
    intro i j k
    unfold gmHhat
    rw [s3_gmFourier_eq, s3_gmFourier_eq, s3_gmFourier_eq]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u₃ => ?_)
    dsimp only
    rw [mul_assoc]
    have h23 :
        (∫ v : ℝ, gmH (t j - t k) v *
          Complex.exp (((-2 * Real.pi * ((m₂ : ℝ) * (N : ℝ)) : ℝ) : ℂ) * Complex.I * (v : ℂ))) *
        (gmH (t k - t i) u₃ *
          Complex.exp (((-2 * Real.pi * ((m₃ : ℝ) * (N : ℝ)) : ℝ) : ℂ) * Complex.I * (u₃ : ℂ))) =
        ∫ u₂ : ℝ, (gmH (t j - t k) u₂ *
          Complex.exp (((-2 * Real.pi * ((m₂ : ℝ) * (N : ℝ)) : ℝ) : ℂ) * Complex.I * (u₂ : ℂ))) *
          (gmH (t k - t i) u₃ *
            Complex.exp (((-2 * Real.pi * ((m₃ : ℝ) * (N : ℝ)) : ℝ) : ℂ) * Complex.I * (u₃ : ℂ))) :=
      (MeasureTheory.integral_mul_const _ _).symm
    rw [h23, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u₂ => ?_)
    dsimp only
    rw [← MeasureTheory.integral_mul_const]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
    dsimp only [efun]; ring
  simp_rw [hstep_ijk]
  let Fq : (Fin R × Fin R × Fin R) → ℝ → ℝ → ℝ → ℂ := fun q u₃ u₂ u₁ =>
    (gmH (t q.1 - t q.2.1) u₁ * efun m₁ u₁) *
    (gmH (t q.2.1 - t q.2.2) u₂ * efun m₂ u₂) *
    (gmH (t q.2.2 - t q.1) u₃ * efun m₃ u₃)
  have hprod_sum :
      Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R =>
          Finset.sum Finset.univ (fun k : Fin R =>
            ∫ u₃ : ℝ, ∫ u₂ : ℝ, ∫ u₁ : ℝ, Fq (i, j, k) u₃ u₂ u₁))) =
      Finset.sum (Finset.univ : Finset (Fin R × Fin R × Fin R)) (fun q =>
        ∫ u₃ : ℝ, ∫ u₂ : ℝ, ∫ u₁ : ℝ, Fq q u₃ u₂ u₁) := by
    simp_rw [Fintype.sum_prod_type]
  rw [hprod_sum]
  have hefun_cont : ∀ m : ℤ, Continuous (efun m) := fun m =>
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hterm_int1 : ∀ (q : Fin R × Fin R × Fin R) (u₃ u₂ : ℝ),
      Integrable (fun u₁ : ℝ => Fq q u₃ u₂ u₁) volume := by
    intro q u₃ u₂
    have hc : Continuous (fun u₁ : ℝ => Fq q u₃ u₂ u₁) :=
      (((s3_gmH_cont (t q.1 - t q.2.1)).mul (hefun_cont m₁)).mul continuous_const).mul continuous_const
    have hs : HasCompactSupport (fun u₁ : ℝ => Fq q u₃ u₂ u₁) :=
      (((s3_gmH_supp (t q.1 - t q.2.1)).mul_right).mul_right).mul_right
    exact hc.integrable_of_hasCompactSupport hs
  have hterm_int2 : ∀ (q : Fin R × Fin R × Fin R) (u₃ : ℝ),
      Integrable (fun u₂ : ℝ => ∫ u₁ : ℝ, Fq q u₃ u₂ u₁) volume := by
    intro q u₃
    have heq : (fun u₂ : ℝ => ∫ u₁ : ℝ, Fq q u₃ u₂ u₁) =
        fun u₂ : ℝ => (∫ u₁ : ℝ, gmH (t q.1 - t q.2.1) u₁ * efun m₁ u₁) *
          (gmH (t q.2.1 - t q.2.2) u₂ * efun m₂ u₂) * (gmH (t q.2.2 - t q.1) u₃ * efun m₃ u₃) := by
      funext u₂; dsimp only [Fq]
      rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_mul_const]
    rw [heq]
    have hc : Continuous (fun u₂ : ℝ => (∫ u₁ : ℝ, gmH (t q.1 - t q.2.1) u₁ * efun m₁ u₁) *
        (gmH (t q.2.1 - t q.2.2) u₂ * efun m₂ u₂) * (gmH (t q.2.2 - t q.1) u₃ * efun m₃ u₃)) :=
      (continuous_const.mul ((s3_gmH_cont (t q.2.1 - t q.2.2)).mul (hefun_cont m₂))).mul continuous_const
    have hs : HasCompactSupport (fun u₂ : ℝ => (∫ u₁ : ℝ, gmH (t q.1 - t q.2.1) u₁ * efun m₁ u₁) *
        (gmH (t q.2.1 - t q.2.2) u₂ * efun m₂ u₂) * (gmH (t q.2.2 - t q.1) u₃ * efun m₃ u₃)) :=
      (((s3_gmH_supp (t q.2.1 - t q.2.2)).mul_right).mul_left).mul_right
    exact hc.integrable_of_hasCompactSupport hs
  have hterm_int3 : ∀ (q : Fin R × Fin R × Fin R),
      Integrable (fun u₃ : ℝ => ∫ u₂ : ℝ, ∫ u₁ : ℝ, Fq q u₃ u₂ u₁) volume := by
    intro q
    have heq : (fun u₃ : ℝ => ∫ u₂ : ℝ, ∫ u₁ : ℝ, Fq q u₃ u₂ u₁) =
        fun u₃ : ℝ => (∫ u₁ : ℝ, gmH (t q.1 - t q.2.1) u₁ * efun m₁ u₁) *
          (∫ u₂ : ℝ, gmH (t q.2.1 - t q.2.2) u₂ * efun m₂ u₂) *
          (gmH (t q.2.2 - t q.1) u₃ * efun m₃ u₃) := by
      funext u₃; dsimp only [Fq]
      simp_rw [MeasureTheory.integral_mul_const]
      rw [MeasureTheory.integral_const_mul]
    rw [heq]
    have hc : Continuous (fun u₃ : ℝ => (∫ u₁ : ℝ, gmH (t q.1 - t q.2.1) u₁ * efun m₁ u₁) *
        (∫ u₂ : ℝ, gmH (t q.2.1 - t q.2.2) u₂ * efun m₂ u₂) *
        (gmH (t q.2.2 - t q.1) u₃ * efun m₃ u₃)) :=
      continuous_const.mul ((s3_gmH_cont (t q.2.2 - t q.1)).mul (hefun_cont m₃))
    have hs : HasCompactSupport (fun u₃ : ℝ => (∫ u₁ : ℝ, gmH (t q.1 - t q.2.1) u₁ * efun m₁ u₁) *
        (∫ u₂ : ℝ, gmH (t q.2.1 - t q.2.2) u₂ * efun m₂ u₂) *
        (gmH (t q.2.2 - t q.1) u₃ * efun m₃ u₃)) :=
      ((s3_gmH_supp (t q.2.2 - t q.1)).mul_right).mul_left
    exact hc.integrable_of_hasCompactSupport hs
  rw [← MeasureTheory.integral_finsetSum Finset.univ (fun q _ => hterm_int3 q)]
  have hinner_pull : ∀ u₃ : ℝ,
      Finset.sum (Finset.univ : Finset (Fin R × Fin R × Fin R)) (fun q =>
        ∫ u₂ : ℝ, ∫ u₁ : ℝ, Fq q u₃ u₂ u₁) =
      ∫ u₂ : ℝ, ∫ u₁ : ℝ,
        ((gmBump u₁ ^ 2 * gmBump u₂ ^ 2 * gmBump u₃ ^ 2 : ℝ) : ℂ) *
        (efun m₁ u₁ * efun m₂ u₂ * efun m₃ u₃) *
        (gmR t (u₁ / u₃) * gmR t (u₂ / u₁) * gmR t (u₃ / u₂)) := by
    intro u₃
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun q _ => hterm_int2 q u₃)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u₂ => ?_)
    dsimp only
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun q _ => hterm_int1 q u₃ u₂)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
    dsimp only
    by_cases h1 : u₁ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
    · by_cases h2 : u₂ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
      · by_cases h3 : u₃ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
        · have hu1 : 0 < u₁ := by linarith [h1.1]
          have hu2 : 0 < u₂ := by linarith [h2.1]
          have hu3 : 0 < u₃ := by linarith [h3.1]
          unfold gmR
          simp_rw [Fintype.sum_prod_type]
          have hprod_R :
              (Finset.sum Finset.univ (fun i : Fin R =>
                Complex.exp ((t i : ℂ) * Complex.I * (Real.log |u₁ / u₃| : ℂ)))) *
              (Finset.sum Finset.univ (fun j : Fin R =>
                Complex.exp ((t j : ℂ) * Complex.I * (Real.log |u₂ / u₁| : ℂ)))) *
              (Finset.sum Finset.univ (fun k : Fin R =>
                Complex.exp ((t k : ℂ) * Complex.I * (Real.log |u₃ / u₂| : ℂ)))) =
              Finset.sum Finset.univ (fun i : Fin R =>
                Finset.sum Finset.univ (fun j : Fin R =>
                  Finset.sum Finset.univ (fun k : Fin R =>
                    Complex.exp ((t i : ℂ) * Complex.I * (Real.log |u₁ / u₃| : ℂ)) *
                    Complex.exp ((t j : ℂ) * Complex.I * (Real.log |u₂ / u₁| : ℂ)) *
                    Complex.exp ((t k : ℂ) * Complex.I * (Real.log |u₃ / u₂| : ℂ))))) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have h1 : Complex.exp ((t i : ℂ) * Complex.I * (Real.log |u₁ / u₃| : ℂ)) *
                Finset.sum Finset.univ (fun j : Fin R =>
                  Complex.exp ((t j : ℂ) * Complex.I * (Real.log |u₂ / u₁| : ℂ))) =
                Finset.sum Finset.univ (fun j : Fin R =>
                  Complex.exp ((t i : ℂ) * Complex.I * (Real.log |u₁ / u₃| : ℂ)) *
                  Complex.exp ((t j : ℂ) * Complex.I * (Real.log |u₂ / u₁| : ℂ))) :=
              Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.mul_sum]
          rw [hprod_R, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          dsimp only [Fq]; unfold gmH
          simp only [hu1, hu2, hu3, ite_true]
          rw [abs_of_pos (div_pos hu1 hu3), abs_of_pos (div_pos hu2 hu1), abs_of_pos (div_pos hu3 hu2),
            Real.log_div hu1.ne' hu3.ne', Real.log_div hu2.ne' hu1.ne', Real.log_div hu3.ne' hu2.ne']
          have hexp_eq :
              Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log u₁ : ℂ)) *
              Complex.exp (((t j - t k : ℝ) : ℂ) * Complex.I * (Real.log u₂ : ℂ)) *
              Complex.exp (((t k - t i : ℝ) : ℂ) * Complex.I * (Real.log u₃ : ℂ)) =
              Complex.exp ((t i : ℂ) * Complex.I * ((Real.log u₁ - Real.log u₃ : ℝ) : ℂ)) *
              Complex.exp ((t j : ℂ) * Complex.I * ((Real.log u₂ - Real.log u₁ : ℝ) : ℂ)) *
              Complex.exp ((t k : ℂ) * Complex.I * ((Real.log u₃ - Real.log u₂ : ℝ) : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; push_cast; ring
          push_cast at hexp_eq ⊢
          linear_combination ((gmBump u₁ : ℂ) ^ 2 * (gmBump u₂ : ℂ) ^ 2 * (gmBump u₃ : ℂ) ^ 2 *
            efun m₁ u₁ * efun m₂ u₂ * efun m₃ u₃) * hexp_eq
        · have hz : gmBump u₃ = 0 := gmBump_eq_zero_of_not_mem_Ioo h3
          have h0 : ∀ q : Fin R × Fin R × Fin R, Fq q u₃ u₂ u₁ = 0 := by
            intro q; dsimp only [Fq]; unfold gmH; split_ifs <;> simp [hz]
          simp [h0, hz]
      · have hz : gmBump u₂ = 0 := gmBump_eq_zero_of_not_mem_Ioo h2
        have h0 : ∀ q : Fin R × Fin R × Fin R, Fq q u₃ u₂ u₁ = 0 := by
          intro q; dsimp only [Fq]; unfold gmH; split_ifs <;> simp [hz]
        simp [h0, hz]
    · have hz : gmBump u₁ = 0 := gmBump_eq_zero_of_not_mem_Ioo h1
      have h0 : ∀ q : Fin R × Fin R × Fin R, Fq q u₃ u₂ u₁ = 0 := by
        intro q; dsimp only [Fq]; unfold gmH; split_ifs <;> simp [hz]
      simp [h0, hz]
  simp_rw [hinner_pull]
  let H : ℝ → ℝ → ℝ → ℂ := fun u₃ v₁ v₂ =>
    (s3_w2 u₃ v₁ v₂ : ℂ) *
      Complex.exp (((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))) : ℝ) : ℂ) *
        Complex.I * (u₃ : ℂ)) *
      gmR t (max v₁ (1 / 10)) * gmR t (max (v₂ / max v₁ (1 / 10)) (1 / 10)) *
      gmR t (1 / max v₂ (1 / 10))
  have hsubst : ∀ u₃ : ℝ,
      ∫ u₂ : ℝ, ∫ u₁ : ℝ,
        ((gmBump u₁ ^ 2 * gmBump u₂ ^ 2 * gmBump u₃ ^ 2 : ℝ) : ℂ) *
        (efun m₁ u₁ * efun m₂ u₂ * efun m₃ u₃) *
        (gmR t (u₁ / u₃) * gmR t (u₂ / u₁) * gmR t (u₃ / u₂)) =
      ∫ v₂ : ℝ, ∫ v₁ : ℝ, H u₃ v₁ v₂ := by
    intro u₃
    by_cases h3 : u₃ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2)
    · have hu3 : 0 < u₃ := by linarith [h3.1]
      have hcomp2 := MeasureTheory.Measure.integral_comp_mul_left
        (g := fun u₂ : ℝ => ∫ u₁ : ℝ,
          ((gmBump u₁ ^ 2 * gmBump u₂ ^ 2 * gmBump u₃ ^ 2 : ℝ) : ℂ) *
          (efun m₁ u₁ * efun m₂ u₂ * efun m₃ u₃) *
          (gmR t (u₁ / u₃) * gmR t (u₂ / u₁) * gmR t (u₃ / u₂))) u₃
      have h2_eq : ∫ u₂ : ℝ, ∫ u₁ : ℝ,
            ((gmBump u₁ ^ 2 * gmBump u₂ ^ 2 * gmBump u₃ ^ 2 : ℝ) : ℂ) *
            (efun m₁ u₁ * efun m₂ u₂ * efun m₃ u₃) *
            (gmR t (u₁ / u₃) * gmR t (u₂ / u₁) * gmR t (u₃ / u₂)) =
          (u₃ : ℂ) * ∫ v₂ : ℝ, ∫ u₁ : ℝ,
            ((gmBump u₁ ^ 2 * gmBump (u₃ * v₂) ^ 2 * gmBump u₃ ^ 2 : ℝ) : ℂ) *
            (efun m₁ u₁ * efun m₂ (u₃ * v₂) * efun m₃ u₃) *
            (gmR t (u₁ / u₃) * gmR t (u₃ * v₂ / u₁) * gmR t (u₃ / (u₃ * v₂))) := by
        rw [hcomp2, abs_inv, abs_of_pos hu3, Complex.real_smul, ← mul_assoc]
        have : (u₃ : ℂ) * ((u₃⁻¹ : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu3.ne')]
        rw [this, one_mul]
      rw [h2_eq, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v₂ => ?_)
      dsimp only
      have hcomp1 := MeasureTheory.Measure.integral_comp_mul_left
        (g := fun u₁ : ℝ =>
          ((gmBump u₁ ^ 2 * gmBump (u₃ * v₂) ^ 2 * gmBump u₃ ^ 2 : ℝ) : ℂ) *
          (efun m₁ u₁ * efun m₂ (u₃ * v₂) * efun m₃ u₃) *
          (gmR t (u₁ / u₃) * gmR t (u₃ * v₂ / u₁) * gmR t (u₃ / (u₃ * v₂)))) u₃
      have h1_eq : ∫ u₁ : ℝ,
            ((gmBump u₁ ^ 2 * gmBump (u₃ * v₂) ^ 2 * gmBump u₃ ^ 2 : ℝ) : ℂ) *
            (efun m₁ u₁ * efun m₂ (u₃ * v₂) * efun m₃ u₃) *
            (gmR t (u₁ / u₃) * gmR t (u₃ * v₂ / u₁) * gmR t (u₃ / (u₃ * v₂))) =
          (u₃ : ℂ) * ∫ v₁ : ℝ,
            ((gmBump (u₃ * v₁) ^ 2 * gmBump (u₃ * v₂) ^ 2 * gmBump u₃ ^ 2 : ℝ) : ℂ) *
            (efun m₁ (u₃ * v₁) * efun m₂ (u₃ * v₂) * efun m₃ u₃) *
            (gmR t (u₃ * v₁ / u₃) * gmR t (u₃ * v₂ / (u₃ * v₁)) * gmR t (u₃ / (u₃ * v₂))) := by
        rw [hcomp1, abs_inv, abs_of_pos hu3, Complex.real_smul, ← mul_assoc]
        have : (u₃ : ℂ) * ((u₃⁻¹ : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu3.ne')]
        rw [this, one_mul]
      rw [h1_eq, ← mul_assoc, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v₁ => ?_)
      dsimp only
      by_cases hv1 : v₁ ∈ Set.Ioo (1 / 5 : ℝ) 5
      · by_cases hv2 : v₂ ∈ Set.Ioo (1 / 5 : ℝ) 5
        · by_cases hrat : v₂ / v₁ ∈ Set.Ioo (1 / 5 : ℝ) 5
          · have hmax1 : max v₁ (1 / 10 : ℝ) = v₁ := max_eq_left (by linarith [hv1.1])
            have hmax2 : max v₂ (1 / 10 : ℝ) = v₂ := max_eq_left (by linarith [hv2.1])
            have hmaxr : max (v₂ / v₁) (1 / 10 : ℝ) = v₂ / v₁ := max_eq_left (by linarith [hrat.1])
            have hr1 : u₃ * v₁ / u₃ = v₁ := mul_div_cancel_left₀ v₁ hu3.ne'
            have hr2 : u₃ * v₂ / (u₃ * v₁) = v₂ / v₁ := mul_div_mul_left v₂ v₁ hu3.ne'
            have hr3 : u₃ / (u₃ * v₂) = 1 / v₂ := by
              field_simp [hu3.ne', (by linarith [hv2.1] : v₂ ≠ 0)]
            have hefun_mul : efun m₁ (u₃ * v₁) * efun m₂ (u₃ * v₂) * efun m₃ u₃ =
                Complex.exp (((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))) : ℝ) : ℂ) *
                  Complex.I * (u₃ : ℂ)) := by
              dsimp only [efun]
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1; push_cast; ring
            dsimp only [H]
            rw [hmax1, hmax2, hmaxr, hr1, hr2, hr3, hefun_mul]
            unfold s3_w2
            rw [mul_comm u₃ v₁, mul_comm u₃ v₂]
            push_cast; ring
          · have hzero : s3_w2 u₃ v₁ v₂ = 0 := s3_w2_eq_zero_of_ratio hrat
            have h0L : gmBump (u₃ * v₁) ^ 2 * gmBump (u₃ * v₂) ^ 2 * gmBump u₃ ^ 2 = 0 := by
              unfold s3_w2 at hzero
              rw [mul_comm u₃ v₁, mul_comm u₃ v₂]
              have hu3_ne : u₃ ^ 2 ≠ 0 := pow_ne_zero 2 hu3.ne'
              have hfac : u₃ ^ 2 * (gmBump (v₁ * u₃) ^ 2 * gmBump (v₂ * u₃) ^ 2 * gmBump u₃ ^ 2) = 0 := by
                linarith
              exact (mul_eq_zero.mp hfac).resolve_left hu3_ne
            dsimp only [H]; rw [hzero, h0L]; simp
        · have hzero : s3_w2 u₃ v₁ v₂ = 0 := s3_w2_eq_zero_of_v2 hv2
          have h0L : gmBump (u₃ * v₂) = 0 := by
            rw [mul_comm]; apply gmBump_eq_zero_of_not_mem_Ioo
            intro hm; apply hv2; constructor <;> nlinarith [h3.1, h3.2, hm.1, hm.2]
          dsimp only [H]; rw [hzero, h0L]; simp
      · have hzero : s3_w2 u₃ v₁ v₂ = 0 := s3_w2_eq_zero_of_v1 hv1
        have h0L : gmBump (u₃ * v₁) = 0 := by
          rw [mul_comm]; apply gmBump_eq_zero_of_not_mem_Ioo
          intro hm; apply hv1; constructor <;> nlinarith [h3.1, h3.2, hm.1, hm.2]
        dsimp only [H]; rw [hzero, h0L]; simp
    · have hz : gmBump u₃ = 0 := gmBump_eq_zero_of_not_mem_Ioo h3
      have hH0 : ∀ v₁ v₂, H u₃ v₁ v₂ = 0 := by
        intro v₁ v₂; dsimp only [H]; rw [s3_w2_eq_zero_of_u3 h3]; simp
      simp [hz, hH0]
  simp_rw [hsubst]
  have hH_cont : Continuous (fun q : ℝ × (ℝ × ℝ) => H q.1 q.2.1 q.2.2) := by
    dsimp only [H, s3_w2]
    have hb : Continuous gmBump := gmBump_contDiff.continuous
    have hR : Continuous (fun v : ℝ => gmR t (max v (1 / 10))) :=
      s3_gmR_continuousOn_pos t (by norm_num)
    have hR_inv : Continuous (fun v : ℝ => gmR t (1 / max v (1 / 10))) := by
      have heq : (fun v : ℝ => gmR t (1 / max v (1 / 10))) =
          fun v : ℝ => starRingEnd ℂ (gmR t (max v (1 / 10))) :=
        funext fun v => s3_gmR_inv t (lt_of_lt_of_le (by norm_num) (le_max_right v _))
      rw [heq]
      exact Complex.continuous_conj.comp hR
    have hpos1 : ∀ q : ℝ × (ℝ × ℝ), max q.2.1 (1 / 10 : ℝ) ≠ 0 :=
      fun q => (lt_of_lt_of_le (by norm_num) (le_max_right q.2.1 _)).ne'
    have hR_div : Continuous (fun q : ℝ × (ℝ × ℝ) =>
        gmR t (max (q.2.2 / max q.2.1 (1 / 10 : ℝ)) (1 / 10 : ℝ))) :=
      hR.comp ((continuous_snd.comp continuous_snd).div
        ((continuous_fst.comp continuous_snd).max continuous_const) hpos1)
    have hq1 : Continuous (fun q : ℝ × (ℝ × ℝ) => q.1) := continuous_fst
    have hq21 : Continuous (fun q : ℝ × (ℝ × ℝ) => q.2.1) := continuous_fst.comp continuous_snd
    have hq22 : Continuous (fun q : ℝ × (ℝ × ℝ) => q.2.2) := continuous_snd.comp continuous_snd
    have hw_cont : Continuous (fun q : ℝ × (ℝ × ℝ) =>
        ((q.1 ^ 2 * gmBump q.1 ^ 2 * gmBump (q.2.1 * q.1) ^ 2 * gmBump (q.2.2 * q.1) ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((((hq1.pow 2).mul ((hb.comp hq1).pow 2)).mul ((hb.comp (hq21.mul hq1)).pow 2)).mul
          ((hb.comp (hq22.mul hq1)).pow 2))
    have hphase : Continuous (fun q : ℝ × (ℝ × ℝ) =>
        -2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * q.2.1 + (m₂ : ℝ) * q.2.2 + (m₃ : ℝ)))) :=
      continuous_const.mul (continuous_const.mul
        (((continuous_const.mul hq21).add (continuous_const.mul hq22)).add continuous_const))
    have hexp_cont : Continuous (fun q : ℝ × (ℝ × ℝ) =>
        Complex.exp (((-2 * Real.pi * ((N : ℝ) * ((m₁ : ℝ) * q.2.1 + (m₂ : ℝ) * q.2.2 + (m₃ : ℝ))) : ℝ) : ℂ) *
          Complex.I * (q.1 : ℂ))) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp hphase).mul continuous_const).mul
          (Complex.continuous_ofReal.comp hq1))
    exact (((hw_cont.mul hexp_cont).mul (hR.comp hq21)).mul hR_div).mul (hR_inv.comp hq22)
  have hH_supp : HasCompactSupport (fun q : ℝ × (ℝ × ℝ) => H q.1 q.2.1 q.2.2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
        IsCompact (Set.Icc (1 / 2 : ℝ) (5 / 2) ×ˢ (Set.Icc (1 / 5 : ℝ) 5 ×ˢ Set.Icc (1 / 5 : ℝ) 5))) ?_
    rintro ⟨u₃, v₁, v₂⟩ hne
    by_contra hnot; apply hne; dsimp only [H]
    by_cases h1 : u₃ ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · by_cases h2 : v₁ ∈ Set.Icc (1 / 5 : ℝ) 5
      · by_cases h3 : v₂ ∈ Set.Icc (1 / 5 : ℝ) 5
        · exact (hnot ⟨h1, h2, h3⟩).elim
        · rw [s3_w2_eq_zero_of_v2 (fun h => h3 ⟨h.1.le, h.2.le⟩)]; simp
      · rw [s3_w2_eq_zero_of_v1 (fun h => h2 ⟨h.1.le, h.2.le⟩)]; simp
    · rw [s3_w2_eq_zero_of_u3 (fun h => h1 ⟨h.1.le, h.2.le⟩)]; simp
  have hH_int : Integrable (fun q : ℝ × (ℝ × ℝ) => H q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod volume)) :=
    hH_cont.integrable_of_hasCompactSupport hH_supp
  have hswap12 : ∀ u₃ : ℝ,
      ∫ v₂ : ℝ, ∫ v₁ : ℝ, H u₃ v₁ v₂ = ∫ v₁ : ℝ, ∫ v₂ : ℝ, H u₃ v₁ v₂ := by
    intro u₃
    have hc : Continuous (fun p : ℝ × ℝ => H u₃ p.2 p.1) :=
      hH_cont.comp (f := fun p : ℝ × ℝ => (u₃, p.2, p.1))
        (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
    have hs : HasCompactSupport (fun p : ℝ × ℝ => H u₃ p.2 p.1) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (1 / 5 : ℝ) 5 ×ˢ Set.Icc (1 / 5 : ℝ) 5)) ?_
      rintro ⟨v₂, v₁⟩ hne; by_contra hnot; apply hne; dsimp only [H]
      by_cases h2 : v₂ ∈ Set.Icc (1 / 5 : ℝ) 5
      · by_cases h1 : v₁ ∈ Set.Icc (1 / 5 : ℝ) 5
        · exact (hnot ⟨h2, h1⟩).elim
        · rw [s3_w2_eq_zero_of_v1 (fun h => h1 ⟨h.1.le, h.2.le⟩)]; simp
      · rw [s3_w2_eq_zero_of_v2 (fun h => h2 ⟨h.1.le, h.2.le⟩)]; simp
    exact MeasureTheory.integral_integral_swap (hc.integrable_of_hasCompactSupport hs)
  simp_rw [hswap12]
  have hprod_eq :
      (∫ u₃ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, H u₃ v₁ v₂) =
      ∫ v₁ : ℝ, ∫ v₂ : ℝ, ∫ u₃ : ℝ, H u₃ v₁ v₂ := by
    have h1 : (∫ u₃ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, H u₃ v₁ v₂) =
        ∫ u₃ : ℝ, ∫ p : ℝ × ℝ, H u₃ p.1 p.2 := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u₃ => ?_)
      have hc : Continuous (fun p : ℝ × ℝ => H u₃ p.1 p.2) :=
        hH_cont.comp (f := fun p : ℝ × ℝ => (u₃, p)) (continuous_const.prodMk continuous_id)
      have hs : HasCompactSupport (fun p : ℝ × ℝ => H u₃ p.1 p.2) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (1 / 5 : ℝ) 5 ×ˢ Set.Icc (1 / 5 : ℝ) 5)) ?_
        rintro ⟨v₁, v₂⟩ hne; by_contra hnot; apply hne; dsimp only [H]
        by_cases h1 : v₁ ∈ Set.Icc (1 / 5 : ℝ) 5
        · by_cases h2 : v₂ ∈ Set.Icc (1 / 5 : ℝ) 5
          · exact (hnot ⟨h1, h2⟩).elim
          · rw [s3_w2_eq_zero_of_v2 (fun h => h2 ⟨h.1.le, h.2.le⟩)]; simp
        · rw [s3_w2_eq_zero_of_v1 (fun h => h1 ⟨h.1.le, h.2.le⟩)]; simp
      exact (MeasureTheory.integral_prod _ (hc.integrable_of_hasCompactSupport hs)).symm
    have h2 : (∫ u₃ : ℝ, ∫ p : ℝ × ℝ, H u₃ p.1 p.2) =
        ∫ p : ℝ × ℝ, ∫ u₃ : ℝ, H u₃ p.1 p.2 :=
      MeasureTheory.integral_integral_swap hH_int
    have h3 : (∫ p : ℝ × ℝ, ∫ u₃ : ℝ, H u₃ p.1 p.2) =
        ∫ v₁ : ℝ, ∫ v₂ : ℝ, ∫ u₃ : ℝ, H u₃ v₁ v₂ :=
      MeasureTheory.integral_prod _ hH_int.swap.integral_prod_left
    rw [h1, h2, h3]
  rw [hprod_eq]
  have hv1_eq : (∫ v₁ : ℝ, ∫ v₂ : ℝ, ∫ u₃ : ℝ, H u₃ v₁ v₂) =
      ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, ∫ v₂ : ℝ, ∫ u₃ : ℝ, H u₃ v₁ v₂ := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v₁ => ?_)
    by_cases hv1 : v₁ ∈ Set.Icc (1 / 5 : ℝ) 5
    · rw [Set.indicator_of_mem hv1]
    · rw [Set.indicator_of_notMem hv1]
      have hz : ∀ v₂ u₃, H u₃ v₁ v₂ = 0 := by
        intro v₂ u₃; dsimp only [H]
        rw [s3_w2_eq_zero_of_v1 (fun h => hv1 ⟨h.1.le, h.2.le⟩)]; simp
      simp [hz]
  rw [hv1_eq]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun v₁ hv₁ => ?_)
  have hv2_eq : (∫ v₂ : ℝ, ∫ u₃ : ℝ, H u₃ v₁ v₂) =
      ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, ∫ u₃ : ℝ, H u₃ v₁ v₂ := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v₂ => ?_)
    by_cases hv2 : v₂ ∈ Set.Icc (1 / 5 : ℝ) 5
    · rw [Set.indicator_of_mem hv2]
    · rw [Set.indicator_of_notMem hv2]
      have hz : ∀ u₃, H u₃ v₁ v₂ = 0 := by
        intro u₃; dsimp only [H]
        rw [s3_w2_eq_zero_of_v2 (fun h => hv2 ⟨h.1.le, h.2.le⟩)]; simp
      simp [hz]
  rw [hv2_eq]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun v₂ hv₂ => ?_)
  by_cases hrat : v₂ / v₁ ∈ Set.Ioo (1 / 5 : ℝ) 5
  · have hmax1 : max v₁ (1 / 10 : ℝ) = v₁ := max_eq_left (by linarith [hv₁.1])
    have hmax2 : max v₂ (1 / 10 : ℝ) = v₂ := max_eq_left (by linarith [hv₂.1])
    have hmaxr : max (v₂ / v₁) (1 / 10 : ℝ) = v₂ / v₁ := max_eq_left (by linarith [hrat.1])
    dsimp only [H]
    rw [hmax1, hmax2, hmaxr]
    simp_rw [MeasureTheory.integral_mul_const]
    unfold s3_K
    rw [s3_gmFourier_eq]
  · have hK0 : s3_K N m₁ m₂ m₃ v₁ v₂ = 0 := s3_K_eq_zero_of_not_ratio N m₁ m₂ m₃ hrat
    have hH0 : ∀ u₃, H u₃ v₁ v₂ = 0 := by
      intro u₃; dsimp only [H]; rw [s3_w2_eq_zero_of_ratio hrat]; simp
    simp [hK0, hH0]

-- Section D: Smoothed function s3_f, GoodAffineFn check, and L1/L2 bounds

def s3_g {R : ℕ} (t : Fin R → ℝ) (u : ℝ) : ℝ :=
  s3_psi2 u * ‖gmR t u‖ ^ 2

lemma s3_g_eq_max {R : ℕ} (t : Fin R → ℝ) (u : ℝ) :
    s3_g t u = s3_psi2 u * ‖gmR t (max u (1 / 20))‖ ^ 2 := by
  unfold s3_g
  by_cases hu : u ∈ Set.Ioo (1 / 10 : ℝ) 10
  · rw [max_eq_left (by linarith [hu.1])]
  · rw [s3_psi2_eq_zero_of_not_mem_Ioo hu, zero_mul, zero_mul]

lemma s3_g_cont {R : ℕ} (t : Fin R → ℝ) : Continuous (s3_g t) := by
  have heq : s3_g t = fun u => s3_psi2 u * ‖gmR t (max u (1 / 20))‖ ^ 2 := funext (s3_g_eq_max t)
  rw [heq]
  exact s3_psi2_contDiff.continuous.mul ((continuous_norm.comp (s3_gmR_continuousOn_pos t (by norm_num))).pow 2)

lemma s3_g_supp {R : ℕ} (t : Fin R → ℝ) : HasCompactSupport (s3_g t) :=
  s3_psi2_hasCompactSupport.mul_right

lemma s3_g_nonneg {R : ℕ} (t : Fin R → ℝ) (u : ℝ) : 0 ≤ s3_g t u :=
  mul_nonneg (s3_psi2_nonneg u) (sq_nonneg _)

lemma s3_g_le_Rsq {R : ℕ} (t : Fin R → ℝ) (u : ℝ) : s3_g t u ≤ (R : ℝ) ^ 2 := by
  unfold s3_g
  have h1 : ‖gmR t u‖ ^ 2 ≤ (R : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (s3_norm_gmR_le t u) 2
  nlinarith [s3_psi2_nonneg u, s3_psi2_le_one u, sq_nonneg (‖gmR t u‖)]

def s3_f1 (B : ℝ) {R : ℕ} (t : Fin R → ℝ) (u : ℝ) : ℝ :=
  ∫ u' : ℝ, B * s3_psi3 (B * (u - u')) * s3_g t u'

def s3_f (B : ℝ) {R : ℕ} (t : Fin R → ℝ) (u : ℝ) : ℝ :=
  s3_psi1 u * s3_f1 B t u

lemma s3_f1_nonneg {B : ℝ} (hB : 0 < B) {R : ℕ} (t : Fin R → ℝ) (u : ℝ) :
    0 ≤ s3_f1 B t u :=
  MeasureTheory.integral_nonneg (fun u' =>
    mul_nonneg (mul_nonneg hB.le (s3_psi3_nonneg _)) (s3_g_nonneg t u'))

lemma s3_f_nonneg {B : ℝ} (hB : 0 < B) {R : ℕ} (t : Fin R → ℝ) (u : ℝ) :
    0 ≤ s3_f B t u :=
  mul_nonneg (s3_psi1_nonneg u) (s3_f1_nonneg hB t u)

lemma s3_f_contDiff {B : ℝ} (hB : 0 < B) {R : ℕ} (t : Fin R → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (s3_f B t) :=
  s3_psi1_contDiff.mul (s3_conv_contDiff hB s3_psi3_contDiff s3_psi3_hasCompactSupport
    (s3_g_cont t) (s3_g_supp t))

lemma s3_f_supp {B : ℝ} {R : ℕ} (t : Fin R → ℝ) : HasCompactSupport (s3_f B t) :=
  s3_psi1_hasCompactSupport.mul_right

lemma s3_f_zero_out {B : ℝ} {R : ℕ} (t : Fin R → ℝ) {u : ℝ}
    (hu : u ∉ Set.Icc (1 / 20 : ℝ) 20) : s3_f B t u = 0 := by
  unfold s3_f; rw [s3_psi1_eq_zero_of_not_mem_Icc hu, zero_mul]

lemma s3_abs_log_le_two_mul_sub {u : ℝ} (hu1 : 7 / 8 ≤ u) (_hu2 : u ≤ 9 / 8) :
    |Real.log u| ≤ 2 * |u - 1| := by
  have hu_pos : 0 < u := by linarith
  by_cases h1 : 1 ≤ u
  · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg h1
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (by linarith : 0 ≤ u - 1)]
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  · push Not at h1
    have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le h1.le
    rw [abs_of_nonpos hlog_np, abs_of_nonpos (by linarith : u - 1 ≤ 0)]
    have hinv : Real.log (1 / u) ≤ 1 / u - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hu_pos)
    rw [one_div, Real.log_inv, ← one_div] at hinv
    have hbound : 1 / u - 1 ≤ 2 * (1 - u) := by
      have : (1 / u - 1) * u = 1 - u := by field_simp [hu_pos.ne']
      nlinarith
    linarith

lemma s3_cos_ge_half_of_abs_le_half {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ Real.cos θ := by
  have hpi : (1 / 2 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have h1 : |θ| ≤ Real.pi / 3 := le_trans hθ hpi
  have hcos : Real.cos (Real.pi / 3) ≤ Real.cos |θ| :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg θ, by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
  rw [Real.cos_abs, Real.cos_pi_div_three] at hcos
  exact hcos


end
end GMProof
