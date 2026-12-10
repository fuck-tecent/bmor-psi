import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.LogDerivBound
namespace GouSmoothedLine
open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression GouLogDerivBound
open scoped Topology Interval
/- Adapted with credit from accepted WindowOneEighteenth contour shift. -/
theorem poly_exp {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    (3+x)^3 * Real.exp (-a*x) ≤ C * Real.exp (-(a/2)*x) := by
  refine ⟨(2/a)^3 * 6 * Real.exp (a/2*3), by positivity, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (a/2*(3+x)) (by positivity) 3
  rw [div_le_iff₀ (by positivity)] at h
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6, mul_pow] at h
  have h3 : (3+x)^3 ≤ (2/a)^3 * 6 * Real.exp (a/2*(3+x)) := by
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ (2/a)^3 by positivity)
    calc
      _ = (2/a)^3 * ((a/2)^3 * (3+x)^3) := by field_simp
      _ ≤ _ := this
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq
  have he : Real.exp (a/2*(3+x)) * Real.exp (-a*x) = Real.exp (a/2*3) * Real.exp (-(a/2)*x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination ((2/a)^3*6) * he

/-- pointwise exponential decay of the Mellin integrand right of the critical line -/
theorem integrand_decay {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ s : ℂ, 1/2 + η ≤ s.re → s.re ≤ 2 → 1/4 ≤ ‖s - 1‖ →
      ‖twistIntegrand χ z s‖ ≤ C * Real.exp (-a * |s.im|) := by
  obtain ⟨B, hB, hker⟩ := gammaKernel_strip_bound hz
  let a := z.re/‖z‖
  have ha : 0 < a := div_pos hz (hz.trans_le (Complex.re_le_norm z))
  obtain ⟨C, hC, hpe⟩ := poly_exp ha
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hK := ldC_pos hη
  refine ⟨ldC η * q * B * C, a/2, by positivity, half_pos ha, fun s h0 h1 h2 => ?_⟩
  have hl := logDeriv_strip χ hprim hGRH hη h0 h1 h2
  have hk := hker s (by linarith) h1
  have hlog : Real.log ((q:ℝ) * (2 + |s.im|)) ≤ q * (3 + |s.im|) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (q:ℝ) * (2 + |s.im|) by positivity)
    nlinarith [abs_nonneg s.im]
  rw [twistIntegrand, norm_mul, norm_neg]
  calc
    _ ≤ (ldC η * (q * (3 + |s.im|))) * (B*(3+|s.im|)^2*Real.exp (-a*|s.im|)) :=
      mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left hlog hK.le)) hk (norm_nonneg _) (by positivity)
    _ = (ldC η * q * B) * ((3+|s.im|)^3 * Real.exp (-a*|s.im|)) := by ring
    _ ≤ (ldC η * q * B) * (C * Real.exp (-(a/2)*|s.im|)) :=
      mul_le_mul_of_nonneg_left (hpe _ (abs_nonneg _)) (by positivity)
    _ = _ := by ring

theorem exp_abs_integrable {a : ℝ} (ha : 0 < a) : Integrable (fun t : ℝ => Real.exp (-a*|t|)) := by
  have h := damped_abs_mass (T := 1/(2*a)) (by positivity)
  have he : (fun t : ℝ => Real.exp (-|t|/(2*(1/(2*a))))) = fun t : ℝ => Real.exp (-a*|t|) := by
    ext t; congr 1; field_simp
  rw [he] at h
  by_contra hn
  rw [integral_undef hn] at h
  have : 0 < 4*(1/(2*a)) := by positivity
  linarith

theorem integrand_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {σ : ℝ} (hσ : 1/2 < σ) (hσ1 : σ ≠ 1) {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun t : ℝ => twistIntegrand χ z (vertical σ t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s := vertical σ t
  have hsr : s.re = σ := by simp [s, vertical]
  have hne : s ≠ 1 := by intro h; rw [h] at hsr; exact hσ1 (by simpa using hsr.symm)
  have hL : χ.LFunction s ≠ 0 := by
    intro h0
    by_cases h1 : s.re < 1
    · have := hGRH s (by rw [hsr]; linarith) h1 h0
      rw [hsr] at this; linarith
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hne) (not_lt.mp h1) h0
  have han : AnalyticAt ℂ χ.LFunction s := by
    have h : AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ : Set ℂ) :=
      (show DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) from fun w hw =>
        (DirichletCharacter.differentiableAt_LFunction χ w (.inl hw)).differentiableWithinAt).analyticOnNhd
        isOpen_compl_singleton
    exact h s hne
  have hA : AnalyticAt ℂ (twistIntegrand χ z) s :=
    (han.deriv.div han hL).neg.mul (gammaKernel_analyticAt hz (by rw [hsr]; linarith))
  exact hA.continuousAt.comp (f := fun u : ℝ => vertical σ u) (by unfold vertical; fun_prop)

/-- Shifting the contour to `Re s = σ = 1/2 + η` under GRH crosses only the pole at one. -/
theorem smoothedTwist_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun t : ℝ => twistIntegrand χ z (vertical (1/2+η) t)) ∧
    smoothedTwist χ z - (if χ=1 then z⁻¹ else 0) =
      (1/(2*Real.pi):ℝ) • ∫ t : ℝ, twistIntegrand χ z (vertical (1/2+η) t) := by
  classical
  let σ := 1/2+η
  let F := twistIntegrand χ z
  obtain ⟨C, a, hC, ha, hdec⟩ := integrand_decay χ hprim hGRH hη hz
  have hre (σ t : ℝ) : (vertical σ t).re = σ := by simp [vertical]
  have him (σ t : ℝ) : (vertical σ t).im = t := by simp [vertical]
  have hIexp := (exp_abs_integrable ha).const_mul C
  have hσn (t : ℝ) : 1/4 ≤ ‖vertical σ t - 1‖ := by
    have h := Complex.abs_re_le_norm (vertical σ t - 1)
    rw [Complex.sub_re, hre, Complex.one_re, abs_of_nonpos (by dsimp [σ]; linarith)] at h
    dsimp [σ] at h ⊢; linarith
  have h2n (t : ℝ) : 1/4 ≤ ‖vertical 2 t - 1‖ := by
    have h := Complex.abs_re_le_norm (vertical 2 t - 1)
    rw [Complex.sub_re, hre, Complex.one_re] at h
    norm_num at h ⊢; linarith
  have hIσ : Integrable (fun t : ℝ => F (vertical σ t)) := by
    apply hIexp.mono' (integrand_continuous χ hGRH (by dsimp [σ]; linarith) (by dsimp [σ]; linarith) hz).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    have h := hdec (vertical σ t) (by rw [hre]) (by rw [hre]; dsimp [σ]; linarith) (hσn t)
    rwa [him] at h
  have hI2 : Integrable (fun t : ℝ => F (vertical 2 t)) := by
    apply hIexp.mono' (integrand_continuous χ hGRH (by norm_num) (by norm_num) hz).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    have h := hdec (vertical 2 t) (by rw [hre]; linarith) (by rw [hre]) (h2n t)
    rwa [him] at h
  let T := fun n : ℕ => (n:ℝ)+1
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hTn : Tendsto (fun n => -T n) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  let H := fun y : ℝ => ∫ x : ℝ in σ..2, F ((x:ℂ)+(y:ℂ)*I)
  have hH (y : ℝ) (hy : 1 ≤ |y|) : ‖H y‖ ≤ 2*C*Real.exp (-a*|y|) := by
    have hb : ∀ x ∈ Ι σ 2, ‖F ((x:ℂ)+(y:ℂ)*I)‖ ≤ C*Real.exp (-a*|y|) := by
      intro x hx
      rw [uIoc_of_le (by dsimp [σ]; linarith)] at hx
      have hn : 1/4 ≤ ‖vertical x y - 1‖ := by
        have h := Complex.abs_im_le_norm (vertical x y - 1)
        rw [Complex.sub_im, him, Complex.one_im, sub_zero] at h
        linarith
      have h := hdec (vertical x y) (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2) hn
      rwa [him] at h
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    apply h.trans
    rw [abs_of_nonneg (show 0 ≤ 2-σ by dsimp [σ]; linarith)]
    have hp : 0 ≤ C*Real.exp (-a*|y|) := by positivity
    have : 2 - σ ≤ 2 := by dsimp [σ]; linarith
    nlinarith only [mul_le_mul_of_nonneg_left this hp]
  have hexp : Tendsto (fun n => 2*C*Real.exp (-a*T n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => -a*T n) atTop atBot := hT.const_mul_atTop_of_neg (neg_neg_of_pos ha)
    simpa using (Real.tendsto_exp_atBot.comp h).const_mul (2*C)
  have hT1 (n : ℕ) : 1 ≤ T n := by dsimp [T]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hHp : Tendsto (fun n => H (T n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by
      have h := hH (T n) (by rw [abs_of_pos (by linarith [hT1 n])]; exact hT1 n)
      rwa [abs_of_pos (by linarith [hT1 n])] at h) hexp
  have hHm : Tendsto (fun n => H (-T n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by
      have h := hH (-T n) (by rw [abs_neg, abs_of_pos (by linarith [hT1 n])]; exact hT1 n)
      rwa [abs_neg, abs_of_pos (by linarith [hT1 n])] at h) hexp
  have hV2 := intervalIntegral_tendsto_integral hI2 hTn hT
  have hVσ := intervalIntegral_tendsto_integral hIσ hTn hT
  have hrect (n : ℕ) : H (-T n) - H (T n) + I * (∫ t in (-T n)..T n, F (vertical 2 t))
      - I * (∫ t in (-T n)..T n, F (vertical σ t)) = (2*Real.pi*I)*(if χ=1 then z⁻¹ else 0) := by
    have h := character_weighted_rectangle χ (gammaKernel z)
      (fun _ hs => gammaKernel_analyticAt hz hs) (a := σ) (b := 2) (u := -T n) (v := T n)
      (by dsimp [σ]; linarith) (by dsimp [σ]; linarith) (by norm_num) (by linarith [hT1 n]) (by linarith [hT1 n])
      ∅ (by
        intro w
        simp only [Finset.notMem_empty, false_iff]
        rintro ⟨hbox, hw1, hw0⟩
        have hwr : σ ≤ w.re := hbox.1.1
        by_cases hlt : w.re < 1
        · have := hGRH w (by dsimp [σ] at hwr; linarith) hlt hw0
          dsimp [σ] at hwr; linarith
        · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hw1) (not_lt.mp hlt) hw0)
      (by simp)
    have hmass : gammaKernel z 1 = z⁻¹ := by simp [gammaKernel,Complex.cpow_neg_one]
    rw [Finset.sum_empty, sub_zero, hmass] at h
    exact h
  have hlim := (((hHm.sub hHp).add (hV2.const_mul I)).sub (hVσ.const_mul I))
  have heq := tendsto_nhds_unique (tendsto_const_nhds (x := (2*Real.pi*I)*(if χ=1 then z⁻¹ else 0)))
    (hlim.congr hrect)
  refine ⟨hIσ, ?_⟩
  rw [smoothedTwist_eq_right_integral χ hz]
  change (1/(2*Real.pi):ℝ) • (∫ t : ℝ, F (vertical 2 t)) - _ = (1/(2*Real.pi):ℝ) • ∫ t : ℝ, F (vertical σ t)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set A := ∫ t : ℝ, F (vertical 2 t)
  set B := ∫ t : ℝ, F (vertical σ t)
  set m : ℂ := if χ=1 then z⁻¹ else 0
  have e : A - B = 2*Real.pi*m := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination -heq
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  linear_combination e

end GouSmoothedLine
