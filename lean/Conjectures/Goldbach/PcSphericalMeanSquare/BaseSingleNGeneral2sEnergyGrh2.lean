import Mathlib
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseSingleNGeneral2sEnergyGrh1

namespace SphMS
/-!
Selberg's GRH short-interval mean-square bound for every primitive Dirichlet character `χ (mod q)` (`q ≥ 1`),
split cleanly into low-frequency (`|Im ρ| ≤ X/h`), high-frequency (`X/h < |Im ρ| ≤ X^4`), and pointwise decomposition lemmas.
-/

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators

noncomputable section

namespace SingleN2sSelberg

private lemma continuousAt_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (x : ℝ)
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun y : ℝ => ((y : ℂ) ^ c)) (c * ((x : ℂ) ^ (c - 1))) x := by
  have heq : (fun y : ℝ => ((y : ℂ) ^ c)) =ᶠ[nhds x] (fun y : ℝ => Complex.exp (c * (Real.log y : ℂ))) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => by
      dsimp only
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le, mul_comm]
  have hd_log : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hd_exp : HasDerivAt (fun y : ℝ => Complex.exp (c * (Real.log y : ℂ)))
      (Complex.exp (c * (Real.log x : ℂ)) * (c * ((x⁻¹ : ℝ) : ℂ))) x :=
    (hd_log.const_mul c).cexp
  have hval : Complex.exp (c * (Real.log x : ℂ)) * (c * ((x⁻¹ : ℝ) : ℂ)) = c * ((x : ℂ) ^ (c - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
    have hlogx : Complex.exp (-(Real.log x : ℂ)) = ((x⁻¹ : ℝ) : ℂ) := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx, Complex.ofReal_inv]
    rw [show (Real.log x : ℂ) * (c - 1) = c * (Real.log x : ℂ) + -(Real.log x : ℂ) by ring,
      Complex.exp_add, hlogx]; ring
  rw [hval] at hd_exp
  exact hd_exp.congr_of_eventuallyEq heq

private lemma continuousAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (c : ℂ) :
    ContinuousAt (fun y : ℝ => ((y : ℂ) ^ c)) x :=
  (hasDerivAt_ofReal_cpow_const hx c).continuousAt

private lemma continuousAt_ofReal_add_cpow_const {a x : ℝ} (hx : 0 < a + x) (c : ℂ) :
    ContinuousAt (fun y : ℝ => (((a + y : ℝ) : ℂ) ^ c)) x :=
  (continuousAt_ofReal_cpow_const hx c).comp (f := fun y : ℝ => a + y) (continuousAt_const.add continuousAt_id)

private lemma continuousAt_ofReal_add_right_cpow_const {a x : ℝ} (hx : 0 < x + a) (c : ℂ) :
    ContinuousAt (fun y : ℝ => (((y + a : ℝ) : ℂ) ^ c)) x :=
  (continuousAt_ofReal_cpow_const hx c).comp (f := fun y : ℝ => y + a) (continuousAt_id.add continuousAt_const)

private lemma continuousOn_zero_diff_sum (Z : Finset ℂ) (c : ℂ → ℂ) {a b h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    ContinuousOn (fun x : ℝ => ‖∑ ρ ∈ Z, c ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ))‖ ^ 2) (Set.Icc a b) := by
  refine (ContinuousOn.norm ?_).pow 2
  intro x hx
  refine (continuousAt_sum_finset Z _ x fun ρ _ => ?_).continuousWithinAt
  exact continuousAt_const.mul ((continuousAt_ofReal_add_right_cpow_const (by linarith [hx.1]) ρ).sub
    (continuousAt_ofReal_cpow_const (by linarith [hx.1]) ρ))

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

private lemma log_24_le_4 : Real.log (24 : ℝ) ≤ 4 := by
  have h24 : (24 : ℝ) ≤ Real.exp 4 := by
    have := Real.exp_one_gt_d9
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc (24 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  rw [← Real.log_exp 4]
  exact Real.log_le_log (by norm_num) h24

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 := Real.exp_one_lt_d9
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma telescoping_inv_sq_sum (a b : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hpt : ∀ m ∈ Finset.Icc a b, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (show 2 ≤ m by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hm_pos) (mul_pos hm1_pos hm_pos)]
    nlinarith only [hm2]
  refine (Finset.sum_le_sum hpt).trans ?_
  by_cases hle : a ≤ b
  · have heq : ∀ n : ℕ, a ≤ n → ∑ m ∈ Finset.Icc a n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
        1 / ((a : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast; ring
    rw [heq b hle]
    have hnn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
    exact div_nonneg zero_le_one (by linarith)

/-- Low-frequency zero mean-square bound (`|Im ρ| ≤ X / h`). -/
private lemma selberg_low_zero_L2 (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {X h δ T : ℝ} (hX : 1000 ≤ X) (hqX : (q : ℝ) ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X / 100)
    (hδpos : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0) :
    let Z_lo := Z.filter (fun ρ => |ρ.im| ≤ X / h)
    let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
    let S_lo (x : ℝ) : ℂ := ∑ ρ ∈ Z_lo, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)
    ∫ x in (X / 8)..(2 * X), ‖S_lo x‖ ^ 2 ≤
      500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * h * X * (Real.log X) ^ 2 := by
  intro Z_lo mult S_lo
  classical
  have hXpos : 0 < X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ X by linarith)]
  have hmellin_le2 : ∀ ρ ∈ Z, ‖mellin δ ρ‖ ≤ 2 := by
    intro ρ hρ
    have hρZ := (hZ ρ).mp hρ
    have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
    have hne : ρ ≠ 0 := fun h' => by simp [h'] at hρZ
    refine (norm_mellin_le_exp hδpos hne).trans ?_
    rw [hre, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  let F (y : ℝ) : ℂ := ∑ ρ ∈ Z_lo, (mult ρ * mellin δ ρ) * ((y : ℂ) ^ (ρ - 1))
  have hftc : ∀ (x : ℝ), X / 8 ≤ x → S_lo x = ∫ τ in (0 : ℝ)..h, F (x + τ) := by
    intro x hx
    dsimp only [S_lo, F]
    rw [intervalIntegral_sum_finset]
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [intervalIntegral.integral_const_mul]
      have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
      have hρne : ρ ≠ 0 := fun h' => by simp [h'] at hρZ
      have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun t : ℝ => (((x + t : ℝ) : ℂ) ^ ρ) / ρ) (((x + τ : ℝ) : ℂ) ^ (ρ - 1)) τ := by
        intro τ hτ
        rw [Set.uIcc_of_le (by linarith)] at hτ
        have hpos : 0 < x + τ := by linarith [hτ.1]
        have h2 : HasDerivAt (fun t : ℝ => (((x + t : ℝ) : ℂ) ^ ρ)) (ρ * (((x + τ : ℝ) : ℂ) ^ (ρ - 1))) τ := by
          have hadd : HasDerivAt (fun t : ℝ => x + t) 1 τ := by simpa using (hasDerivAt_id τ).const_add x
          have hc := (hasDerivAt_ofReal_cpow_const hpos ρ).scomp τ hadd
          simpa only [Function.comp_def, one_smul] using hc
        convert h2.div_const ρ using 1
        field_simp [hρne]
      have hcont_t : ContinuousOn (fun τ : ℝ => (((x + τ : ℝ) : ℂ) ^ (ρ - 1))) (Set.uIcc 0 h) := by
        intro τ hτ
        rw [Set.uIcc_of_le (by linarith)] at hτ
        exact (continuousAt_ofReal_add_cpow_const (by linarith [hτ.1]) (ρ - 1)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_t.intervalIntegrable]
      simp only [add_zero]; ring
    · intro ρ _
      have hcont_t : ContinuousOn (fun τ : ℝ => (mult ρ * mellin δ ρ) * (((x + τ : ℝ) : ℂ) ^ (ρ - 1))) (Set.uIcc 0 h) := by
        intro τ hτ
        rw [Set.uIcc_of_le (by linarith)] at hτ
        exact (continuousAt_const.mul (continuousAt_ofReal_add_cpow_const (by linarith [hτ.1]) (ρ - 1))).continuousWithinAt
      exact hcont_t.intervalIntegrable
  have hF_cont : ContinuousOn F (Set.Icc (X / 8) (3 * X)) := by
    intro y hy
    refine (continuousAt_sum_finset Z_lo _ y fun ρ _ => ?_).continuousWithinAt
    exact continuousAt_const.mul (continuousAt_ofReal_cpow_const (by linarith [hy.1]) (ρ - 1))
  have hcs_tau : ∀ x ∈ Set.Icc (X / 8) (2 * X),
      ‖S_lo x‖ ^ 2 ≤ h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2 := by
    intro x hx
    rw [hftc x hx.1]
    have hcont_tau : ContinuousOn (fun τ : ℝ => F (x + τ)) (Set.Icc 0 h) :=
      hF_cont.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩)
    have hI1 : IntervalIntegrable (fun τ => ‖F (x + τ)‖) volume 0 h :=
      hcont_tau.norm.intervalIntegrable_of_Icc (by linarith)
    have hI2 : IntervalIntegrable (fun τ => ‖F (x + τ)‖ ^ 2) volume 0 h :=
      (hcont_tau.norm.pow 2).intervalIntegrable_of_Icc (by linarith)
    have hnorm_le : ‖∫ τ in (0 : ℝ)..h, F (x + τ)‖ ≤ ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hcs : (∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖) ^ 2 ≤ h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2 := by
      have hvar : 0 ≤ ∫ τ in (0 : ℝ)..h, (h * ‖F (x + τ)‖ - ∫ t in (0 : ℝ)..h, ‖F (x + t)‖) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      set I := ∫ t in (0 : ℝ)..h, ‖F (x + t)‖
      have hexp : ∀ τ, (h * ‖F (x + τ)‖ - I) ^ 2 =
          h ^ 2 * ‖F (x + τ)‖ ^ 2 - 2 * h * I * ‖F (x + τ)‖ + I ^ 2 := fun τ => by ring
      simp_rw [hexp] at hvar
      rw [intervalIntegral.integral_add ((hI2.const_mul _).sub (hI1.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub (hI2.const_mul _) (hI1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hvar
      nlinarith only [hvar, hh1]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  have hcont2 : ContinuousOn (fun p : ℝ × ℝ => ‖F (p.1 + p.2)‖ ^ 2) (Set.Icc (X / 8) (2 * X) ×ˢ Set.Icc 0 h) := by
    refine (hF_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2).continuousOn ?_).norm.pow 2
    rintro ⟨x, τ⟩ ⟨hx, hτ⟩; exact ⟨by linarith [hx.1, hτ.1], by linarith [hx.2, hτ.2]⟩
  have hint2 : IntegrableOn (fun p : ℝ × ℝ => ‖F (p.1 + p.2)‖ ^ 2) (Set.Ioc (X / 8) (2 * X) ×ˢ Set.Ioc 0 h) (volume.prod volume) :=
    (hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint_r : Integrable (Function.uncurry fun x τ => ‖F (x + τ)‖ ^ 2)
      ((volume.restrict (Set.Ioc (X / 8) (2 * X))).prod (volume.restrict (Set.Ioc 0 h))) := by
    rw [Measure.prod_restrict]; exact hint2
  have hFub :
      ∫ x in (X / 8)..(2 * X), (∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2) =
      ∫ τ in (0 : ℝ)..h, (∫ x in (X / 8)..(2 * X), ‖F (x + τ)‖ ^ 2) := by
    simp_rw [intervalIntegral.integral_of_le (show X / 8 ≤ 2 * X by linarith),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h by linarith)]
    exact MeasureTheory.integral_integral_swap hint_r
  have hF_L2 :
      ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 ≤
        500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2 := by
    have hlog_le : Real.log (X / 8) ≤ Real.log (3 * X) := Real.log_le_log (by linarith) (by linarith)
    have hsub_u :
        ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 =
        ∫ u in Real.log (X / 8)..Real.log (3 * X),
          ‖∑ ρ ∈ Z_lo, (mult ρ * mellin δ ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      have hF_exp_cont : ContinuousOn (fun y => ‖F y‖ ^ 2) (Real.exp '' Set.uIcc (Real.log (X / 8)) (Real.log (3 * X))) := by
        refine (hF_cont.mono ?_).norm.pow 2
        intro y hy
        rcases hy with ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le hlog_le] at hu
        exact ⟨by rw [← Real.exp_log (show 0 < X / 8 by linarith)]; exact Real.exp_le_exp.mpr hu.1,
               by rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hu.2⟩
      have hch := intervalIntegral.integral_comp_mul_deriv'
        (a := Real.log (X / 8)) (b := Real.log (3 * X))
        (f := Real.exp) (f' := Real.exp) (g := fun y => ‖F y‖ ^ 2)
        (fun u _ => Real.hasDerivAt_exp u)
        Real.continuous_exp.continuousOn hF_exp_cont
      rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at hch
      rw [← hch]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have heq_sum :
          F (Real.exp u) = ((Real.exp (-(u / 2)) : ℝ) : ℂ) *
            ∑ ρ ∈ Z_lo, (mult ρ * mellin δ ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
        dsimp only [F]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
        have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
        have hcp : ((Real.exp u : ℝ) : ℂ) ^ (ρ - 1) =
            ((Real.exp (-(u / 2)) : ℝ) : ℂ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
            ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; apply Complex.ext <;> simp [hre] <;> ring
        rw [hcp]; ring
      dsimp only [Function.comp_apply]
      rw [mul_comm, heq_sum, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul, show (2 : ℕ) * -(u / 2) = -u by push_cast; ring, ← mul_assoc,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hsub_u]
    have hlog_len : Real.log (3 * X) - Real.log (X / 8) ≤ 4 := by
      rw [← Real.log_div (by linarith) (by linarith), show 3 * X / (X / 8) = 24 by field_simp [hXpos.ne']; ring]
      exact log_24_le_4
    refine (gaussian_exp_sum_L2_bound Z_lo (fun ρ => mult ρ * mellin δ ρ) _ _ hlog_le hlog_len).trans ?_
    let K_lo := Z_lo.image (fun ρ => ⌊ρ.im⌋)
    have hcard_K : (K_lo.card : ℝ) ≤ 3 * (X / h) := by
      have hsub_K : K_lo ⊆ Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋ := by
        intro k hk
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hk
        have h1 : -(X / h) ≤ ρ.im ∧ ρ.im ≤ X / h := abs_le.mp (Finset.mem_filter.mp hρ).2
        refine Finset.mem_Icc.mpr ⟨?_, Int.floor_le_floor h1.2⟩
        have hlt := Int.lt_floor_add_one (X / h)
        exact Int.le_floor.mpr (by push_cast; linarith)
      have hle_c : K_lo.card ≤ (Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋).card := Finset.card_le_card hsub_K
      have hXh100 : (100 : ℝ) ≤ X / h := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hfl_pos : (0 : ℤ) ≤ ⌊X / h⌋ := Int.floor_nonneg.mpr (by positivity)
      have hcard_icc : ((Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋).card : ℝ) = 2 * ((⌊X / h⌋ : ℤ) : ℝ) + 2 := by
        rw [Int.card_Icc]
        have hZeq : (((⌊X / h⌋ + 1 - (-⌊X / h⌋ - 1)).toNat : ℕ) : ℤ) = 2 * ⌊X / h⌋ + 2 := by
          rw [Int.toNat_of_nonneg (by omega)]; omega
        have hReq : (((⌊X / h⌋ + 1 - (-⌊X / h⌋ - 1)).toNat : ℕ) : ℝ) = ((2 * ⌊X / h⌋ + 2 : ℤ) : ℝ) := by
          exact_mod_cast hZeq
        rw [hReq]; push_cast; ring
      have hfl_le : ((⌊X / h⌋ : ℤ) : ℝ) ≤ X / h := Int.floor_le _
      have hcast : (K_lo.card : ℝ) ≤ ((Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋).card : ℝ) := by exact_mod_cast hle_c
      linarith only [hcast, hcard_icc, hfl_le, hXh100]
    have hbin_bd : ∀ k ∈ K_lo,
        (∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ‖) ≤
          2 * (zetaLowZeroConst + 40) * Real.log X := by
      intro k hk
      obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.mp hk
      have hρ₀_im : |ρ₀.im| ≤ X / h := (Finset.mem_filter.mp hρ₀).2
      have hterm : ∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), ‖mult ρ * mellin δ ρ‖ ≤
          2 * ((∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [norm_mul, Complex.norm_natCast]
        have h2 := hmellin_le2 ρ (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
        nlinarith only [h2, Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χ.LFunction ρ)]
      have hcnt : ((∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
          zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) := by
        refine primitive_unit_zero_count_all χ hχ ((⌊ρ₀.im⌋ : ℝ) + 1 / 2) _ fun z hz => ?_
        have hzf := Finset.mem_filter.mp hz
        have hzZ := (hZ z).mp (Finset.mem_filter.mp hzf.1).1
        have hre : z.re = 1 / 2 := hGRH q χ z hzZ.1 hzZ.2.1 hzZ.2.2.2
        have h1 : ((⌊ρ₀.im⌋ : ℤ) : ℝ) ≤ z.im := by rw [← hzf.2]; exact Int.floor_le _
        have h2 : z.im < ((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 := by rw [← hzf.2]; exact Int.lt_floor_add_one _
        exact ⟨hre, abs_le.mpr ⟨by linarith, by linarith⟩, hzZ.2.2.2⟩
      have harg : 96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3) ≤ X ^ 4 := by
        have hk_abs : |((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| ≤ X + 2 := by
          have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ₀.im ∧ ρ₀.im < (⌊ρ₀.im⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
          have h3 := abs_le.mp (hρ₀_im.trans (div_le_self hXpos.le hh1))
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        have hX2 : X ^ 2 ≤ X ^ 3 := by nlinarith only [hX]
        have hX3 : 100 * X ^ 2 ≤ X ^ 4 := by nlinarith only [hX, hX2]
        nlinarith only [hk_abs, hqnn, hqX, hX, hX3]
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      have hlog_arg : Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) ≤ 4 * Real.log X := by
        calc _ ≤ Real.log (X ^ 4) := Real.log_le_log (by positivity) harg
          _ = 4 * Real.log X := by rw [Real.log_pow]; norm_num
      have hz0 := zetaLowZeroConst_nonneg
      nlinarith only [hterm, hcnt, hlog_arg, hlogX_ge4, hz0]
    have hsum_K : ∑ k ∈ K_lo, (∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ‖) ^ 2 ≤
        (3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 := by
      calc ∑ k ∈ K_lo, (∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ‖) ^ 2
          ≤ ∑ _k ∈ K_lo, (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 :=
            Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hbin_bd k hk) 2
        _ = (K_lo.card : ℝ) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_K (sq_nonneg _)
    have hz0 := zetaLowZeroConst_nonneg
    have hXh_nn : 0 ≤ X / h := div_nonneg hXpos.le (by linarith)
    have hlog_sq : 0 ≤ (Real.log X) ^ 2 := sq_nonneg _
    have hmul : 500 * ((3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2) ≤
        500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2 := by
      have hcoef : 500 * 3 * (2 * (zetaLowZeroConst + 40)) ^ 2 ≤ 500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 := by
        nlinarith only [hz0]
      have hr1 : 500 * ((3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2) =
          (500 * 3 * (2 * (zetaLowZeroConst + 40)) ^ 2) * ((X / h) * (Real.log X) ^ 2) := by ring
      have hr2 : 500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2 =
          (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2) * ((X / h) * (Real.log X) ^ 2) := by ring
      rw [hr1, hr2]
      exact mul_le_mul_of_nonneg_right hcoef (mul_nonneg hXh_nn hlog_sq)
    exact (mul_le_mul_of_nonneg_left hsum_K (by norm_num)).trans hmul
  have hS_lo_cont : ContinuousOn (fun x => ‖S_lo x‖ ^ 2) (Set.Icc (X / 8) (2 * X)) := by
    refine (ContinuousOn.norm ?_).pow 2
    intro x hx
    refine (continuousAt_sum_finset Z_lo _ x fun ρ _ => ?_).continuousWithinAt
    exact continuousAt_const.mul ((ContinuousAt.sub
      (continuousAt_ofReal_add_right_cpow_const (by linarith [hx.1]) ρ)
      (continuousAt_ofReal_cpow_const (by linarith [hx.1]) ρ)).mul continuousAt_const |>.div_const _)
  have hinner_intg : IntervalIntegrable (fun x => h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2) volume (X / 8) (2 * X) := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h by linarith)]
    exact hint_r.integral_prod_left
  have houter_intg : IntervalIntegrable (fun τ => ∫ x in (X / 8)..(2 * X), ‖F (x + τ)‖ ^ 2) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show X / 8 ≤ 2 * X by linarith)]
    exact hint_r.integral_prod_right
  calc ∫ x in (X / 8)..(2 * X), ‖S_lo x‖ ^ 2
      ≤ ∫ x in (X / 8)..(2 * X), h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) (hS_lo_cont.intervalIntegrable_of_Icc (by linarith)) hinner_intg hcs_tau
    _ = h * ∫ τ in (0 : ℝ)..h, ∫ x in (X / 8)..(2 * X), ‖F (x + τ)‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, hFub]
    _ ≤ h * ∫ _τ in (0 : ℝ)..h, ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        refine intervalIntegral.integral_mono_on (by linarith) houter_intg intervalIntegrable_const fun τ hτ => ?_
        rw [intervalIntegral.integral_comp_add_right (fun y => ‖F y‖ ^ 2) τ]
        exact intervalIntegral.integral_mono_interval (by linarith [hτ.1]) (by linarith [hτ.2, hhX])
          (by linarith [hτ.2, hhX]) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          ((hF_cont.norm.pow 2).intervalIntegrable_of_Icc (by linarith))
    _ = h ^ 2 * ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    _ ≤ h ^ 2 * (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2) :=
        mul_le_mul_of_nonneg_left hF_L2 (sq_nonneg _)
    _ = 500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * h * X * (Real.log X) ^ 2 := by
        field_simp [show h ≠ 0 by linarith]

/-- High-frequency zero mean-square bound (`X / h < |Im ρ| ≤ X^4`). -/
private lemma selberg_high_zero_L2 (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {X h δ : ℝ} (hX : 1000 ≤ X) (hqX : (q : ℝ) ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X / 100)
    (hδpos : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ X ^ 4 ∧ χ.LFunction s = 0) :
    let Z_hi := Z.filter (fun ρ => X / h < |ρ.im|)
    let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
    ∫ y in (X / 8)..(3 * X), ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2 ≤
      500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 := by
  intro Z_hi mult
  classical
  have hXpos : 0 < X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ X by linarith)]
  have hmellin_le2 : ∀ ρ ∈ Z, ‖mellin δ ρ‖ ≤ 2 := by
    intro ρ hρ
    have hρZ := (hZ ρ).mp hρ
    have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
    have hne : ρ ≠ 0 := fun h' => by simp [h'] at hρZ
    refine (norm_mellin_le_exp hδpos hne).trans ?_
    rw [hre, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  let G (y : ℝ) : ℂ := ∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * ((y : ℂ) ^ ρ)
  have hG_eq : ∀ y : ℝ, (∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)) = G y := by
    intro y; refine Finset.sum_congr rfl fun ρ _ => by ring
  simp_rw [hG_eq]
  have hG_cont : ContinuousOn G (Set.Icc (X / 8) (3 * X)) := by
    intro y hy
    refine (continuousAt_sum_finset Z_hi _ y fun ρ _ => ?_).continuousWithinAt
    exact continuousAt_const.mul (continuousAt_ofReal_cpow_const (by linarith [hy.1]) ρ)
  have hlog_le : Real.log (X / 8) ≤ Real.log (3 * X) := Real.log_le_log (by linarith) (by linarith)
  have hsub_u :
      ∫ y in (X / 8)..(3 * X), ‖G y‖ ^ 2 ≤
      (3 * X) ^ 2 * ∫ u in Real.log (X / 8)..Real.log (3 * X),
        ‖∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have hG_exp_cont : ContinuousOn (fun y => ‖G y‖ ^ 2) (Real.exp '' Set.uIcc (Real.log (X / 8)) (Real.log (3 * X))) := by
      refine (hG_cont.mono ?_).norm.pow 2
      intro y hy
      rcases hy with ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le hlog_le] at hu
      exact ⟨by rw [← Real.exp_log (show 0 < X / 8 by linarith)]; exact Real.exp_le_exp.mpr hu.1,
             by rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hu.2⟩
    have hch := intervalIntegral.integral_comp_mul_deriv'
      (a := Real.log (X / 8)) (b := Real.log (3 * X))
      (f := Real.exp) (f' := Real.exp) (g := fun y => ‖G y‖ ^ 2)
      (fun u _ => Real.hasDerivAt_exp u)
      Real.continuous_exp.continuousOn hG_exp_cont
    rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at hch
    rw [← hch, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlog_le ?_ ?_ fun u hu => ?_
    · have hcG : ContinuousOn (fun t => ‖G (Real.exp t)‖ ^ 2) (Set.Icc (Real.log (X / 8)) (Real.log (3 * X))) :=
        (hG_cont.comp Real.continuous_exp.continuousOn (fun t ht =>
          ⟨by rw [← Real.exp_log (show 0 < X / 8 by linarith)]; exact Real.exp_le_exp.mpr ht.1,
           by rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr ht.2⟩)).norm.pow 2
      exact (hcG.mul Real.continuous_exp.continuousOn).intervalIntegrable_of_Icc hlog_le
    · exact ((by fun_prop : Continuous fun u : ℝ =>
        (3 * X) ^ 2 * ‖∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2).intervalIntegrable _ _)
    · have hG_exp :
          G (Real.exp u) = ((Real.exp (u / 2) : ℝ) : ℂ) *
            ∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
        dsimp only [G]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
        have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
        have hcp : ((Real.exp u : ℝ) : ℂ) ^ ρ =
            ((Real.exp (u / 2) : ℝ) : ℂ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
            ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; apply Complex.ext <;> simp [hre] <;> ring
        rw [hcp]; ring
      dsimp only [Function.comp_apply]
      rw [mul_comm, hG_exp, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by push_cast; ring, ← mul_assoc]
      have heu : Real.exp u ≤ 3 * X := by
        rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hu.2
      exact mul_le_mul_of_nonneg_right (by nlinarith only [heu, Real.exp_pos u]) (sq_nonneg _)
  have hlog_len : Real.log (3 * X) - Real.log (X / 8) ≤ 4 := by
    rw [← Real.log_div (by linarith) (by linarith), show 3 * X / (X / 8) = 24 by field_simp [hXpos.ne']; ring]
    exact log_24_le_4
  let K_hi := Z_hi.image (fun ρ => ⌊ρ.im⌋)
  have hXh100 : (100 : ℝ) ≤ X / h := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hbin_hi : ∀ k ∈ K_hi,
      (∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ / ρ‖) ≤
        (2 * (zetaLowZeroConst + 60) * Real.log X) / (k.natAbs : ℝ) ∧
      ⌊X / h⌋₊ - 1 ≤ k.natAbs := by
    intro k hk
    obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.mp hk
    have hρ₀f := Finset.mem_filter.mp hρ₀
    have hρ₀Z := (hZ ρ₀).mp hρ₀f.1
    have hXh_lt : X / h < |ρ₀.im| := hρ₀f.2
    have hk_ge : ⌊X / h⌋₊ - 1 ≤ (⌊ρ₀.im⌋).natAbs := by
      have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ₀.im ∧ ρ₀.im < (⌊ρ₀.im⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have h2 : X / h - 1 < |(⌊ρ₀.im⌋ : ℝ)| := by
        rcases le_or_gt 0 ρ₀.im with hp | hn
        · rw [abs_of_nonneg hp] at hXh_lt
          rw [abs_of_nonneg (show 0 ≤ (⌊ρ₀.im⌋ : ℝ) by linarith)]; linarith
        · rw [abs_of_neg hn] at hXh_lt
          rw [abs_of_nonpos (show (⌊ρ₀.im⌋ : ℝ) ≤ 0 by linarith)]; linarith
      have h3 : |(⌊ρ₀.im⌋ : ℝ)| = ((⌊ρ₀.im⌋).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h4 : (⌊X / h⌋₊ : ℝ) ≤ X / h := Nat.floor_le (by positivity)
      by_contra hlt
      have hnat : (⌊ρ₀.im⌋).natAbs + 1 ≤ ⌊X / h⌋₊ - 1 := by omega
      have hfl1 : 1 ≤ ⌊X / h⌋₊ := Nat.le_floor (by linarith)
      have hsub_cast : ((⌊X / h⌋₊ - 1 : ℕ) : ℝ) = (⌊X / h⌋₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hfl1, Nat.cast_one]
      have hcast : ((⌊ρ₀.im⌋).natAbs : ℝ) + 1 ≤ ((⌊X / h⌋₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [h2, h3, h4, hsub_cast, hcast]
    refine ⟨?_, hk_ge⟩
    have hk_pos : (2 : ℝ) ≤ ((⌊ρ₀.im⌋).natAbs : ℝ) := by
      have hfl100 : 100 ≤ ⌊X / h⌋₊ := Nat.le_floor hXh100
      exact_mod_cast (show 2 ≤ (⌊ρ₀.im⌋).natAbs by omega)
    have hsum_bd :
        ∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), ‖mult ρ * mellin δ ρ / ρ‖ ≤
        (2 / (((⌊ρ₀.im⌋).natAbs : ℝ) - 1)) *
          ((∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hρf := Finset.mem_filter.mp hρ
      have hρZ := (Finset.mem_filter.mp hρf.1).1
      rw [norm_div, norm_mul, Complex.norm_natCast]
      have h2 := hmellin_le2 ρ hρZ
      have hρ_im_ge : ((⌊ρ₀.im⌋).natAbs : ℝ) - 1 ≤ ‖ρ‖ := by
        have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ.im ∧ ρ.im < (⌊ρ₀.im⌋ : ℝ) + 1 := by
          rw [← hρf.2]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
        have h3 : |(⌊ρ₀.im⌋ : ℝ)| = ((⌊ρ₀.im⌋).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have h4 : ((⌊ρ₀.im⌋).natAbs : ℝ) - 1 ≤ |ρ.im| := by
          rw [← h3]
          rcases le_or_gt 0 (⌊ρ₀.im⌋ : ℝ) with hp | hn
          · rw [abs_of_nonneg hp, abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg hn]; linarith [neg_le_abs ρ.im]
        exact h4.trans (Complex.abs_im_le_norm ρ)
      have hden_pos : 0 < ((⌊ρ₀.im⌋).natAbs : ℝ) - 1 := by linarith
      calc (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖mellin δ ρ‖ / ‖ρ‖
          ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) * 2 / (((⌊ρ₀.im⌋).natAbs : ℝ) - 1) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hden_pos hρ_im_ge
        _ = _ := by ring
    have hcnt : ((∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
        zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) := by
      refine primitive_unit_zero_count_all χ hχ ((⌊ρ₀.im⌋ : ℝ) + 1 / 2) _ fun z hz => ?_
      have hzf := Finset.mem_filter.mp hz
      have hzZ := (hZ z).mp (Finset.mem_filter.mp hzf.1).1
      have hre : z.re = 1 / 2 := hGRH q χ z hzZ.1 hzZ.2.1 hzZ.2.2.2
      have h1 : ((⌊ρ₀.im⌋ : ℤ) : ℝ) ≤ z.im := by rw [← hzf.2]; exact Int.floor_le _
      have h2 : z.im < ((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 := by rw [← hzf.2]; exact Int.lt_floor_add_one _
      exact ⟨hre, abs_le.mpr ⟨by linarith, by linarith⟩, hzZ.2.2.2⟩
    have harg : 96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3) ≤ X ^ 6 := by
      have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ₀.im ∧ ρ₀.im < (⌊ρ₀.im⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have h3 := abs_le.mp hρ₀Z.2.2.1
      have hk_abs : |((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| ≤ X ^ 4 + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hX2 : 1000 * X ≤ X ^ 2 := by nlinarith only [hX]
      have hX4 : 1 ≤ X ^ 4 := by
        have hXsq : 1 ≤ X ^ 2 := by nlinarith only [hX]
        nlinarith only [hXsq]
      have h100 : 96 * X * (X ^ 4 + 5) ≤ X ^ 6 := by
        have hX6 : X ^ 6 = X ^ 2 * X ^ 4 := by ring
        rw [hX6]; nlinarith only [hX, hX2, hX4]
      nlinarith only [hk_abs, hqnn, hqX, h100, hX4]
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlog_arg : Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) ≤ 6 * Real.log X := by
      calc _ ≤ Real.log (X ^ 6) := Real.log_le_log (by positivity) harg
        _ = 6 * Real.log X := by rw [Real.log_pow]; norm_num
    have h2over : 2 / (((⌊ρ₀.im⌋).natAbs : ℝ) - 1) ≤ 4 / ((⌊ρ₀.im⌋).natAbs : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hcnt_le : ((∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
        (zetaLowZeroConst + 60) / 2 * Real.log X := by
      have hz0 := zetaLowZeroConst_nonneg
      nlinarith only [hcnt, hlog_arg, hlogX_ge4, hz0]
    calc _ ≤ (4 / ((⌊ρ₀.im⌋).natAbs : ℝ)) * ((zetaLowZeroConst + 60) / 2 * Real.log X) :=
          hsum_bd.trans (mul_le_mul h2over hcnt_le (Nat.cast_nonneg _) (by positivity))
      _ = (2 * (zetaLowZeroConst + 60) * Real.log X) / ((⌊ρ₀.im⌋).natAbs : ℝ) := by ring
  let m₀ := ⌊X / h⌋₊ - 1
  have hm₀_ge : 50 ≤ m₀ := by have : 100 ≤ ⌊X / h⌋₊ := Nat.le_floor hXh100; dsimp [m₀]; omega
  let M_hi := K_hi.sup Int.natAbs + 1
  have hinv_sq_sum : ∑ k ∈ K_hi, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2) ≤ 4 * (h / X) := by
    let Kp := K_hi.filter (fun k => 0 ≤ k)
    let Km := K_hi.filter (fun k => k < 0)
    have hdisj : Disjoint Kp Km := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : K_hi = Kp ∪ Km := by
      ext k; simp only [Kp, Km, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk; rcases le_or_gt 0 k with h | h
        · exact Or.inl ⟨hk, h⟩
        · exact Or.inr ⟨hk, h⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hpart : ∀ S : Finset ℤ, (S = Kp ∨ S = Km) →
        ∑ k ∈ S, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2) ≤ ∑ m ∈ Finset.Icc m₀ M_hi, (1 : ℝ) / ((m : ℝ) ^ 2) := by
      intro S hS
      calc ∑ k ∈ S, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2)
          = ∑ m ∈ S.image Int.natAbs, (1 : ℝ) / ((m : ℝ) ^ 2) := by
            symm
            refine Finset.sum_image fun a ha b hb hab => ?_
            rcases hS with rfl | rfl
            · have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
            · have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
        _ ≤ ∑ m ∈ Finset.Icc m₀ M_hi, (1 : ℝ) / ((m : ℝ) ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
            have hkK : k ∈ K_hi := by rcases hS with rfl | rfl <;> exact (Finset.mem_filter.mp hk).1
            exact Finset.mem_Icc.mpr ⟨(hbin_hi k hkK).2, (Finset.le_sup (f := Int.natAbs) hkK).trans (Nat.le_succ _)⟩
    have htele := telescoping_inv_sq_sum m₀ M_hi (by omega)
    have hm₀_bd : 1 / ((m₀ : ℝ) - 1) ≤ 2 * (h / X) := by
      have hfl_gt : X / h - 1 < (⌊X / h⌋₊ : ℝ) := Nat.sub_one_lt_floor (X / h)
      have hfl1 : 1 ≤ ⌊X / h⌋₊ := Nat.le_floor (by linarith)
      have hm₀_cast : (m₀ : ℝ) = (⌊X / h⌋₊ : ℝ) - 1 := by dsimp [m₀]; rw [Nat.cast_sub hfl1, Nat.cast_one]
      have hhalf : X / (2 * h) ≤ (m₀ : ℝ) - 1 := by
        have h3 : (3 : ℝ) ≤ X / (2 * h) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith only [hfl_gt, hm₀_cast, h3, show X / (2 * h) = X / h - X / (2 * h) by ring]
      rw [div_le_iff₀ (by linarith only [hhalf, show 0 < X / (2 * h) by positivity])]
      calc (1 : ℝ) = (2 * (h / X)) * (X / (2 * h)) := by field_simp [hXpos.ne', show h ≠ 0 by linarith]
        _ ≤ (2 * (h / X)) * ((m₀ : ℝ) - 1) := mul_le_mul_of_nonneg_left hhalf (by positivity)
    rw [hunion, Finset.sum_union hdisj]
    linarith only [hpart Kp (Or.inl rfl), hpart Km (Or.inr rfl), htele, hm₀_bd]
  have htail_sum :
      ∑ k ∈ K_hi, (∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ / ρ‖) ^ 2 ≤
        4 * (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * (h / X) := by
    calc ∑ k ∈ K_hi, (∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ / ρ‖) ^ 2
        ≤ ∑ k ∈ K_hi, ((2 * (zetaLowZeroConst + 60) * Real.log X) / (k.natAbs : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun k hk =>
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hbin_hi k hk).1 2
      _ = (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * ∑ k ∈ K_hi, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * (4 * (h / X)) :=
          mul_le_mul_of_nonneg_left hinv_sq_sum (sq_nonneg _)
      _ = _ := by ring
  calc ∫ y in (X / 8)..(3 * X), ‖G y‖ ^ 2
      ≤ (3 * X) ^ 2 * (500 * (4 * (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * (h / X))) :=
        hsub_u.trans (mul_le_mul_of_nonneg_left
          ((gaussian_exp_sum_L2_bound Z_hi (fun ρ => mult ρ * mellin δ ρ / ρ) _ _ hlog_le hlog_len).trans
            (mul_le_mul_of_nonneg_left htail_sum (by norm_num))) (sq_nonneg _))
    _ = 500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 := by
        field_simp [hXpos.ne']; ring

/-- Pointwise explicit-formula decomposition for `S_sharp x - 1_{q=1} h` on `x ∈ [X/8, 2X]`. -/
private lemma selberg_pointwise_decomp (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {X h x : ℝ} (hX : 1000 ≤ X) (hqX : (q : ℝ) ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X / 100)
    (hx : x ∈ Set.Icc (X / 8) (2 * X))
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ X ^ 4 ∧ χ.LFunction s = 0) :
    let δ : ℝ := 1 / (100 * X)
    let Z_lo := Z.filter (fun ρ => |ρ.im| ≤ X / h)
    let Z_hi := Z.filter (fun ρ => X / h < |ρ.im|)
    let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
    let S_sharp : ℂ := ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
      if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    let S_lo : ℂ := ∑ ρ ∈ Z_lo, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)
    let S_hi1 : ℂ := ∑ ρ ∈ Z_hi, mult ρ * (((x + h : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ)
    let S_hi2 : ℂ := ∑ ρ ∈ Z_hi, mult ρ * ((x : ℂ) ^ ρ * mellin δ ρ / ρ)
    ‖S_sharp - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
      4 * (120 * Real.log X) ^ 2 + 4 * ‖S_lo‖ ^ 2 + 4 * ‖S_hi1‖ ^ 2 + 4 * ‖S_hi2‖ ^ 2 := by
  intro δ Z_lo Z_hi mult S_sharp S_lo S_hi1 S_hi2
  classical
  have hXpos : 0 < X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ X by linarith)]
  have hlogX_pos : 0 < Real.log X := by linarith
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hT2 : 2 ≤ X ^ 4 := by
    have hX2 : 2 ≤ X ^ 2 := by nlinarith only [hX]
    nlinarith only [hX2]
  have hx4 : 4 ≤ x := by linarith [hx.1]
  have hxh : x + h ≤ 3 * X := by linarith [hx.2]
  have hhx : h ≤ x := by linarith [hx.1]
  obtain ⟨Z', hZ', hexp⟩ := smoothed_diff_explicit_formula hGRH χ hχ hx4 (by linarith) hhx hδpos hδ4 hT2
  have hZ_eq : Z' = Z := by ext s; rw [hZ', hZ]
  rw [hZ_eq] at hexp
  have hsharp := norm_mangoldtSum_diff_sub_sharp_le χ (by linarith) hx4 (by linarith) hxh rfl
  have hZ_split :
      (∑ ρ ∈ Z, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) =
      S_lo + S_hi1 - S_hi2 := by
    have hnot : Z_hi = Z.filter (fun ρ => ¬ |ρ.im| ≤ X / h) := by ext ρ; simp [Z_hi, not_le]
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun ρ => |ρ.im| ≤ X / h), ← hnot]
    dsimp only [S_lo, S_hi1, S_hi2]
    rw [add_sub_assoc]; congr 1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hm1_err : ‖(if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)‖ ≤ 1 := by
    split_ifs
    · rw [show (h : ℂ) * mellin δ 1 - (h : ℂ) = (h : ℂ) * (mellin δ 1 - 1) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc h * ‖mellin δ 1 - 1‖ ≤ h * (2 * δ) := mul_le_mul_of_nonneg_left (norm_mellin_one_sub_one_le hδpos hδ4) (by linarith)
        _ ≤ 1 := by dsimp [δ]; field_simp [hXpos.ne']; linarith
    · simp
  have herr_scalar :
      6 * Real.log (4 * X) + 1 +
        (5 * (Real.log (x + h) + δ - 1 / 8) +
         (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
           (8 * (Real.log ((q : ℝ) * X ^ 4) + 6) / (X ^ 4) ^ 2)) ≤ 120 * Real.log X := by
    have hlog4 : Real.log (4 * X) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) hXpos.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ X by linarith)]
    have hlogxh : Real.log (x + h) ≤ 2 * Real.log X := (Real.log_le_log (by linarith) (by linarith)).trans hlog4
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlogqT : Real.log ((q : ℝ) * X ^ 4) ≤ 5 * Real.log X := by
      have hqT : (q : ℝ) * X ^ 4 ≤ X ^ 5 := by rw [show X ^ 5 = X * X ^ 4 by ring]; exact mul_le_mul_of_nonneg_right hqX (by positivity)
      calc Real.log ((q : ℝ) * X ^ 4) ≤ Real.log (X ^ 5) := Real.log_le_log (by positivity) hqT
        _ = 5 * Real.log X := by rw [Real.log_pow]; norm_num
    have hexpd : Real.exp (δ / 2) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
    have hsqxh : Real.sqrt (x + h) ≤ 2 * Real.sqrt X := by
      calc Real.sqrt (x + h) ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt X := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have htail :
        (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
          (8 * (Real.log ((q : ℝ) * X ^ 4) + 6) / (X ^ 4) ^ 2) ≤ 10 * Real.log X := by
      have hnum1 : 8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2 ≤ 320000 * X ^ 2 * Real.sqrt X := by
        dsimp [δ]
        rw [div_pow, one_pow, div_div_eq_mul_div, div_one, mul_pow]
        have h1 : 8 * Real.sqrt (x + h) * Real.exp (δ / 2) ≤ 32 * Real.sqrt X := by
          nlinarith only [hsqxh, hexpd, Real.sqrt_nonneg X, Real.exp_pos (δ / 2)]
        have h2 : (100 : ℝ) ^ 2 = 10000 := by norm_num
        nlinarith only [h1, h2, sq_nonneg X, Real.sqrt_nonneg X]
      have hnum2 : 8 * (Real.log ((q : ℝ) * X ^ 4) + 6) / (X ^ 4) ^ 2 ≤ 80 * Real.log X / X ^ 8 := by
        rw [← pow_mul]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hlogqT_nn : 0 ≤ Real.log ((q : ℝ) * X ^ 4) := Real.log_nonneg (by nlinarith only [hq1, hT2])
      have hprod := mul_le_mul hnum1 hnum2 (div_nonneg (by linarith) (by positivity)) (by positivity)
      have hX5 : 320000 * 80 * Real.sqrt X ≤ 10 * X ^ 6 := by
        have hsqX : Real.sqrt X ≤ X := by nlinarith only [Real.sq_sqrt hXpos.le, hX]
        have hX2 : 1000 * X ≤ X ^ 2 := by nlinarith only [hX]
        have hX3 : 1000 * X ^ 2 ≤ X ^ 3 := by nlinarith only [hX, sq_nonneg X]
        have hX6 : X ^ 6 = X ^ 3 * X ^ 3 := by ring
        rw [hX6]
        nlinarith only [hsqX, hX, hX2, hX3]
      calc _ ≤ (320000 * X ^ 2 * Real.sqrt X) * (80 * Real.log X / X ^ 8) := hprod
        _ = (320000 * 80 * Real.sqrt X) / X ^ 6 * Real.log X := by field_simp [hXpos.ne']
        _ ≤ 10 * Real.log X := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hX5) hlogX_pos.le
    linarith only [hlog4, hlogxh, htail, hδ4, hlogX_ge4]
  have htri : ‖S_sharp - (if q = 1 then (h : ℂ) else 0)‖ ≤ 120 * Real.log X + ‖S_lo‖ + ‖S_hi1‖ + ‖S_hi2‖ := by
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    have hid :
        S_sharp - (if q = 1 then (h : ℂ) else 0) =
        -(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)) -
        S_lo - S_hi1 + S_hi2 := by ring
    rw [hid]
    have h1 := norm_add_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)) -
        S_lo - S_hi1) S_hi2
    have h2 := norm_sub_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)) - S_lo) S_hi1
    have h3 := norm_sub_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0))) S_lo
    have h4 := norm_add_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))))
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0))
    have h5 := norm_add_le
      (-(mangoldtSum χ H - S_sharp))
      (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2)))
    rw [norm_neg] at h5
    rw [hZ_split] at hexp
    linarith only [h1, h2, h3, h4, h5, hsharp, hexp, hm1_err, herr_scalar]
  have h4sq : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := fun a b c d => by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
                    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (h4sq _ _ _ _)

private lemma intervalIntegrable_S_sharp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X h : ℝ} (hh : 0 ≤ h) :
    let S_sharp (x : ℝ) : ℂ :=
      ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
          (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    IntervalIntegrable (fun x => ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2) volume (X / 8) (2 * X) := by
  intro S_sharp
  have hmeas : Measurable S_sharp := Finset.measurable_sum _ fun n _ =>
    Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
  have hbdd : ∀ x : ℝ,
      ‖‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2‖ ≤
        ((∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ArithmeticFunction.vonMangoldt n) + h) ^ 2 := by
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    apply add_le_add
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
      · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
    · split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg hh]
      · rw [norm_zero]; exact hh
  exact (intervalIntegrable_const (c := ((∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ArithmeticFunction.vonMangoldt n) + h) ^ 2)).mono_fun'
    ((hmeas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall hbdd)

private lemma continuousOn_zero_hi_sum (Z : Finset ℂ) (c : ℂ → ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun y : ℝ => ‖∑ ρ ∈ Z, c ρ * ((y : ℂ) ^ ρ)‖ ^ 2) (Set.Icc a b) := by
  refine (ContinuousOn.norm ?_).pow 2
  intro y hy
  refine (continuousAt_sum_finset Z _ y fun ρ _ => ?_).continuousWithinAt
  exact continuousAt_const.mul (continuousAt_ofReal_cpow_const (by linarith [hy.1]) ρ)

/-- Selberg's GRH short-interval mean-square estimate for EVERY primitive Dirichlet character `χ (mod q)` (`q ≥ 1`). -/
theorem selberg_primitive_mean_square (hGRH : GRHProp) :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (X h : ℝ), 1000 ≤ X → (q : ℝ) ≤ X → 1 ≤ h → h ≤ X / 100 →
      let S_sharp (x : ℝ) : ℂ :=
        ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
            (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
      ∫ x in (X / 8)..(2 * X), ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
        C_S * h * X * (Real.log X) ^ 2 := by
  have hz0_pos : 0 < zetaLowZeroConst + 100 := by linarith [zetaLowZeroConst_nonneg]
  refine ⟨10 ^ 8 * (zetaLowZeroConst + 100) ^ 2, by positivity, ?_⟩
  intro q _ χ hχ X h hX hqX hh1 hhX S_sharp
  classical
  have hXpos : 0 < X := by linarith
  set δ : ℝ := 1 / (100 * X)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨Z, hZ⟩ := exists_nontrivial_character_zero_finset χ (X ^ 4)
  let Z_lo := Z.filter (fun ρ => |ρ.im| ≤ X / h)
  let Z_hi := Z.filter (fun ρ => X / h < |ρ.im|)
  let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
  let c_z (ρ : ℂ) : ℂ := mult ρ * mellin δ ρ / ρ
  let S_lo (x : ℝ) : ℂ := ∑ ρ ∈ Z_lo, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)
  let S_hi1 (x : ℝ) : ℂ := ∑ ρ ∈ Z_hi, mult ρ * (((x + h : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ)
  let S_hi2 (x : ℝ) : ℂ := ∑ ρ ∈ Z_hi, mult ρ * ((x : ℂ) ^ ρ * mellin δ ρ / ρ)
  have hpt_err : ∀ x ∈ Set.Icc (X / 8) (2 * X),
      ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
        4 * (120 * Real.log X) ^ 2 + 4 * ‖S_lo x‖ ^ 2 + 4 * ‖S_hi1 x‖ ^ 2 + 4 * ‖S_hi2 x‖ ^ 2 :=
    fun x hx => selberg_pointwise_decomp hGRH χ hχ hX hqX hh1 hhX hx Z hZ
  have hS_lo_int := selberg_low_zero_L2 hGRH χ hχ hX hqX hh1 hhX hδpos hδ4 Z hZ
  have hS_hi_L2 := selberg_high_zero_L2 hGRH χ hχ hX hqX hh1 hhX hδpos hδ4 Z hZ
  have hG_eq : (fun y : ℝ => ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2) =
      (fun y : ℝ => ‖∑ ρ ∈ Z_hi, c_z ρ * ((y : ℂ) ^ ρ)‖ ^ 2) := by
    ext y; apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    exact Finset.sum_congr rfl fun ρ _ => by dsimp only [c_z]; ring
  have hG_cont : ContinuousOn (fun y : ℝ => ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2) (Set.Icc (X / 8) (3 * X)) := by
    rw [hG_eq]; exact continuousOn_zero_hi_sum Z_hi c_z (by linarith)
  have hS_hi1_int : ∫ x in (X / 8)..(2 * X), ‖S_hi1 x‖ ^ 2 ≤
      500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 := by
    have hcomp : ∫ x in (X / 8)..(2 * X), ‖S_hi1 x‖ ^ 2 =
        ∫ y in (X / 8 + h)..(2 * X + h), ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2 :=
      intervalIntegral.integral_comp_add_right (fun y => ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2) h
    rw [hcomp]
    exact (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hG_cont.intervalIntegrable_of_Icc (by linarith))).trans hS_hi_L2
  have hS_hi2_int : ∫ x in (X / 8)..(2 * X), ‖S_hi2 x‖ ^ 2 ≤
      500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 :=
    (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hG_cont.intervalIntegrable_of_Icc (by linarith))).trans hS_hi_L2
  have hS_sharp_int : IntervalIntegrable (fun x => ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2) volume (X / 8) (2 * X) :=
    intervalIntegrable_S_sharp χ (by linarith)
  have hS_lo_intg : IntervalIntegrable (fun x => ‖S_lo x‖ ^ 2) volume (X / 8) (2 * X) := by
    have hEq : (fun x : ℝ => ‖S_lo x‖ ^ 2) =
        (fun x : ℝ => ‖∑ ρ ∈ Z_lo, c_z ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ))‖ ^ 2) := by
      ext x; apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
      exact Finset.sum_congr rfl fun ρ _ => by dsimp only [c_z]; ring
    rw [hEq]
    exact (continuousOn_zero_diff_sum Z_lo c_z (by linarith) (by linarith)).intervalIntegrable_of_Icc (by linarith)
  have hS_hi1_intg : IntervalIntegrable (fun x => ‖S_hi1 x‖ ^ 2) volume (X / 8) (2 * X) :=
    (hG_cont.comp (by fun_prop : Continuous fun x : ℝ => x + h).continuousOn
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hhX]⟩)).intervalIntegrable_of_Icc (by linarith)
  have hS_hi2_intg : IntervalIntegrable (fun x => ‖S_hi2 x‖ ^ 2) volume (X / 8) (2 * X) :=
    (hG_cont.mono (fun x (hx : x ∈ Set.Icc (X / 8) (2 * X)) => ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable_of_Icc (by linarith)
  have hmono := intervalIntegral.integral_mono_on (by linarith : X / 8 ≤ 2 * X) hS_sharp_int
    (((intervalIntegrable_const.add (hS_lo_intg.const_mul 4)).add (hS_hi1_intg.const_mul 4)).add (hS_hi2_intg.const_mul 4))
    hpt_err
  rw [intervalIntegral.integral_add ((intervalIntegrable_const.add (hS_lo_intg.const_mul 4)).add (hS_hi1_intg.const_mul 4)) (hS_hi2_intg.const_mul 4),
    intervalIntegral.integral_add (intervalIntegrable_const.add (hS_lo_intg.const_mul 4)) (hS_hi1_intg.const_mul 4),
    intervalIntegral.integral_add intervalIntegrable_const (hS_lo_intg.const_mul 4),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hconst_term : (2 * X - X / 8) * (4 * (120 * Real.log X) ^ 2) ≤ 200000 * h * X * (Real.log X) ^ 2 := by
    have h1 : (2 * X - X / 8) * (4 * (120 * Real.log X) ^ 2) = 108000 * X * (Real.log X) ^ 2 := by ring
    have hnn : 0 ≤ X * (Real.log X) ^ 2 := by positivity
    rw [h1]
    nlinarith only [hh1, hnn]
  have hz0 := zetaLowZeroConst_nonneg
  have hfinal_c :
      200000 + 4 * (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2) +
      8 * (500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2) ≤
      10 ^ 8 * (zetaLowZeroConst + 100) ^ 2 := by nlinarith only [hz0]
  have hsum_all :
      ∫ x in (X / 8)..(2 * X), ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
      (200000 + 4 * (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2) +
        8 * (500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2)) * (h * X * (Real.log X) ^ 2) := by
    linarith only [hmono, hconst_term, hS_lo_int, hS_hi1_int, hS_hi2_int]
  exact (hsum_all.trans (mul_le_mul_of_nonneg_right hfinal_c (by positivity))).trans_eq (by ring)

end SingleN2sSelberg
end
end SphMS

namespace SphMS
/-!
Tent weight, Fejer smoothing kernel, Farey dissection of [0, 1],
singular-series lower bound for arbitrary even modulus q and even target n,
arc-tail bounds, and exact O(log X) L^1 major-arc energy bound.
-/

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

/-- Additive character `e(t) = exp(2 π i t)`. -/
def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_periodic (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma continuous_e : Continuous e := by unfold e; fun_prop

lemma integral_e_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, e ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [e_zero]
  · rw [if_neg hk]
    have hne : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkR
    let c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (e ((k : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) t :=
        ((hasDerivAt_id t).ofReal_comp).const_mul c
      have h2 := (h1.cexp).div_const c
      convert h2 using 1
      unfold e; dsimp only [c]; field_simp [hne]; congr 1; push_cast; ring
    have hcont : Continuous (fun t : ℝ => e ((k : ℝ) * t)) :=
      continuous_e.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      rw [mul_one]; simpa [c, e] using e_int k
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1, sub_self]

lemma norm_one_sub_e (θ : ℝ) : ‖1 - e θ‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have h1 : 1 - e θ = e (θ / 2) * (e (-(θ / 2)) - e (θ / 2)) := by
    rw [mul_sub, ← e_add, ← e_add, add_neg_cancel, e_zero, add_halves]
  have h2 : e (-(θ / 2)) - e (θ / 2) = -2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) := by
    unfold e
    have ha : (((2 * Real.pi * -(θ / 2) : ℝ) : ℂ) * Complex.I) = (((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hb : (((2 * Real.pi * (θ / 2) : ℝ) : ℂ) * Complex.I) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin, Complex.ofReal_cos]
    ring
  rw [h1, h2, norm_mul, norm_e, one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Tent bump supported on `[1/5, 4/5]`, peaking at `1` when `t = 1/2`. -/
def tentW (t : ℝ) : ℝ := max 0 (1 - (10 / 3 : ℝ) * |t - 1 / 2|)

lemma tentW_nonneg (t : ℝ) : 0 ≤ tentW t := le_max_left _ _

lemma tentW_le_one (t : ℝ) : tentW t ≤ 1 := by
  unfold tentW; apply max_le zero_le_one
  have : 0 ≤ (10 / 3 : ℝ) * |t - 1 / 2| := by positivity
  linarith

lemma tentW_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 5) : tentW t = 0 := by
  unfold tentW; apply max_eq_left
  have : (3 / 10 : ℝ) ≤ |t - 1 / 2| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  linarith

lemma tentW_eq_zero_of_ge {t : ℝ} (ht : 4 / 5 ≤ t) : tentW t = 0 := by
  unfold tentW; apply max_eq_left
  have : (3 / 10 : ℝ) ≤ |t - 1 / 2| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith

lemma tentW_lipschitz (t₁ t₂ : ℝ) : |tentW t₁ - tentW t₂| ≤ (10 / 3 : ℝ) * |t₁ - t₂| := by
  unfold tentW
  have hmax_sub : ∀ x y : ℝ, |max (0 : ℝ) x - max 0 y| ≤ |x - y| := by
    intro x y
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  refine (hmax_sub _ _).trans ?_
  have h2 : (1 - (10 / 3 : ℝ) * |t₁ - 1 / 2|) - (1 - (10 / 3 : ℝ) * |t₂ - 1 / 2|) =
      (10 / 3 : ℝ) * (|t₂ - 1 / 2| - |t₁ - 1 / 2|) := by ring
  rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 3)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h3 := abs_abs_sub_abs_le_abs_sub (t₂ - 1 / 2) (t₁ - 1 / 2)
  simpa [abs_sub_comm] using h3

/-- Piecewise-constant derivative of `tentW`. -/
def tentWDeriv (u : ℝ) : ℝ :=
  if 1 / 5 < u ∧ u < 1 / 2 then 10 / 3
  else if 1 / 2 < u ∧ u < 4 / 5 then -(10 / 3)
  else 0

lemma tentW_sub_eq_integral (a b : ℝ) :
    tentW b - tentW a = ∫ u in a..b, tentWDeriv u := by
  have hint_all : ∀ x y : ℝ, IntervalIntegrable tentWDeriv volume x y := by
    intro x y
    have hmeas : Measurable tentWDeriv := by
      unfold tentWDeriv
      have hs1 : MeasurableSet {u : ℝ | 1 / 5 < u ∧ u < 1 / 2} := measurableSet_Ioo
      have hs2 : MeasurableSet {u : ℝ | 1 / 2 < u ∧ u < 4 / 5} := measurableSet_Ioo
      exact Measurable.ite hs1 measurable_const (Measurable.ite hs2 measurable_const measurable_const)
    refine (intervalIntegrable_const (c := (10 / 3 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    change ‖tentWDeriv u‖ ≤ 10 / 3
    unfold tentWDeriv; split_ifs <;> norm_num
  have hF : ∀ t : ℝ, tentW t = ∫ u in (0 : ℝ)..t, tentWDeriv u := by
    intro t
    have h0_15 : ∀ x : ℝ, x ≤ 1 / 5 → ∫ u in (0 : ℝ)..x, tentWDeriv u = 0 := by
      intro x hx
      have hcongr : ∀ u ∈ Set.uIoc 0 x, tentWDeriv u = 0 := by
        intro u hu
        have hu' : u ≤ 1 / 5 := by
          rcases le_or_gt 0 x with h | h
          · rw [Set.uIoc_of_le h] at hu; linarith [hu.2]
          · rw [Set.uIoc_of_ge h.le] at hu; linarith [hu.2]
        unfold tentWDeriv
        split_ifs with h1 h2
        · linarith [h1.1]
        · linarith [h2.1]
        · rfl
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => hcongr u hu),
        intervalIntegral.integral_zero]
    have h15_12 : ∀ x : ℝ, 1 / 5 ≤ x → x ≤ 1 / 2 →
        ∫ u in (1 / 5 : ℝ)..x, tentWDeriv u = (10 / 3 : ℝ) * (x - 1 / 5) := by
      intro x hx1 hx2
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (1 / 5 : ℝ) x → tentWDeriv u = 10 / 3 := by
        have hne : ∀ᵐ u ∂volume, u ≠ x := by rw [ae_iff]; simp
        filter_upwards [hne] with u hux hu
        rw [Set.uIoc_of_le hx1] at hu
        have hlt : u < 1 / 2 := lt_of_lt_of_le (lt_of_le_of_ne hu.2 hux) hx2
        unfold tentWDeriv; rw [if_pos ⟨hu.1, hlt⟩]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring
    have h12_45 : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 4 / 5 →
        ∫ u in (1 / 2 : ℝ)..x, tentWDeriv u = -(10 / 3 : ℝ) * (x - 1 / 2) := by
      intro x hx1 hx2
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (1 / 2 : ℝ) x → tentWDeriv u = -(10 / 3) := by
        have hne : ∀ᵐ u ∂volume, u ≠ x := by rw [ae_iff]; simp
        filter_upwards [hne] with u hux hu
        rw [Set.uIoc_of_le hx1] at hu
        have hlt : u < 4 / 5 := lt_of_lt_of_le (lt_of_le_of_ne hu.2 hux) hx2
        have hnot1 : ¬ (1 / 5 < u ∧ u < 1 / 2) := fun h => by linarith [hu.1, h.2]
        unfold tentWDeriv; rw [if_neg hnot1, if_pos ⟨hu.1, hlt⟩]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring
    have h45_hi : ∀ x : ℝ, 4 / 5 ≤ x → ∫ u in (4 / 5 : ℝ)..x, tentWDeriv u = 0 := by
      intro x hx
      have hcongr : ∀ u ∈ Set.uIoc (4 / 5 : ℝ) x, tentWDeriv u = 0 := by
        intro u hu
        rw [Set.uIoc_of_le hx] at hu
        unfold tentWDeriv
        split_ifs with h1 h2
        · linarith [hu.1, h1.2]
        · linarith [hu.1, h2.2]
        · rfl
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => hcongr u hu),
        intervalIntegral.integral_zero]
    rcases le_or_gt t (1 / 5) with ht1 | ht1
    · rw [tentW_eq_zero_of_le ht1, h0_15 t ht1]
    · rcases le_or_gt t (1 / 2) with ht2 | ht2
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 5)) (hint_all (1 / 5) t),
          h0_15 (1 / 5) le_rfl, zero_add, h15_12 t ht1.le ht2]
        unfold tentW; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
      · rcases le_or_gt t (4 / 5) with ht3 | ht3
        · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 2)) (hint_all (1 / 2) t),
            ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 5)) (hint_all (1 / 5) (1 / 2)),
            h0_15 (1 / 5) le_rfl, zero_add, h15_12 (1 / 2) (by norm_num) le_rfl, h12_45 t ht2.le ht3]
          unfold tentW; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
        · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (4 / 5)) (hint_all (4 / 5) t),
            ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 2)) (hint_all (1 / 2) (4 / 5)),
            ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 5)) (hint_all (1 / 5) (1 / 2)),
            h0_15 (1 / 5) le_rfl, zero_add, h15_12 (1 / 2) (by norm_num) le_rfl,
            h12_45 (4 / 5) (by norm_num) le_rfl, h45_hi t ht3.le, tentW_eq_zero_of_ge ht3.le]
          ring
  rw [hF b, hF a]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint_all 0 a) (hint_all a b)
  linarith

/-- Discrete convolution lower bound for `tentW` on `[0.499 X, 1.001 X]`. -/
lemma tentW_conv_lower {X n : ℕ} (hX : 2000 ≤ X)
    (hlo : (499 / 1000 : ℝ) * (X : ℝ) ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ (1001 / 1000 : ℝ) * (X : ℝ)) :
    (1 / 10000 : ℝ) * (X : ℝ) ≤
      ∑ n₁ ∈ Finset.Icc 1 X,
        if n₁ ≤ n then tentW ((n₁ : ℝ) / (X : ℝ)) * tentW (((n - n₁ : ℕ) : ℝ) / (X : ℝ)) else 0 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let lo : ℕ := n / 2 - X / 200
  let hi : ℕ := n / 2 + X / 200
  have hX200 : 10 ≤ X / 200 := by omega
  have hn_lo : 998 ≤ n := by
    have : (998 : ℝ) ≤ (n : ℝ) := by
      have : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    exact_mod_cast this
  have hlo_ge : 1 ≤ lo := by
    have : X / 5 ≤ n / 2 := by
      have h1 : (499 / 1000 : ℝ) * (X : ℝ) ≤ (n : ℝ) := hlo
      have h2 : 2 * X ≤ 5 * n := by
        have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
        exact_mod_cast this
      omega
    dsimp [lo]; omega
  have hhi_leX : hi ≤ X := by
    have h1 : (n : ℝ) ≤ (1001 / 1000 : ℝ) * (X : ℝ) := hhi
    have h2 : 1000 * n ≤ 1001 * X := by
      have : (1000 * n : ℝ) ≤ (1001 * X : ℝ) := by linarith
      exact_mod_cast this
    dsimp [hi]; omega
  have hhi_len : hi ≤ n := by
    have h1 : 2 * X ≤ 5 * n := by
      have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
      exact_mod_cast this
    dsimp [hi]; omega
  have hsub : Finset.Icc lo hi ⊆ Finset.Icc 1 X := by
    intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm : ∀ m ∈ Finset.Icc lo hi,
      (1 / 64 : ℝ) ≤
        if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0 := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    rw [if_pos (by omega : m ≤ n)]
    have hhalf_lo : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hhalf_hi : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := by omega
      have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hX200_le : ((X / 200 : ℕ) : ℝ) ≤ (X : ℝ) / 200 := by
      have : 200 * (X / 200) ≤ X := by omega
      have : 200 * ((X / 200 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      linarith
    have hm_lo : (24 / 100 : ℝ) * (X : ℝ) ≤ (m : ℝ) := by
      have h1 : ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) ≤ (m : ℝ) := by
        have : n / 2 - X / 200 ≤ m := hm1
        have hle : X / 200 ≤ n / 2 := by
          have : 2 * X ≤ 5 * n := by
            have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
            exact_mod_cast this
          omega
        have hcast : ((n / 2 - X / 200 : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) := Nat.cast_sub hle
        rw [← hcast]; exact_mod_cast this
      have hX2000 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hm_hi : (m : ℝ) ≤ (52 / 100 : ℝ) * (X : ℝ) := by
      have h1 : (m : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + ((X / 200 : ℕ) : ℝ) := by exact_mod_cast hm2
      linarith
    have hm2_lo : (24 / 100 : ℝ) * (X : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ n)]
      have h1 : (m : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + ((X / 200 : ℕ) : ℝ) := by exact_mod_cast hm2
      linarith
    have hm2_hi : ((n - m : ℕ) : ℝ) ≤ (52 / 100 : ℝ) * (X : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ n)]
      have h1 : ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) ≤ (m : ℝ) := by
        have hle : X / 200 ≤ n / 2 := by
          have : 2 * X ≤ 5 * n := by
            have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
            exact_mod_cast this
          omega
        have hcast : ((n / 2 - X / 200 : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) := Nat.cast_sub hle
        rw [← hcast]; exact_mod_cast hm1
      have hX2000 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hw1 : (1 / 8 : ℝ) ≤ tentW ((m : ℝ) / (X : ℝ)) := by
      unfold tentW; refine le_trans ?_ (le_max_right _ _)
      have h1 := (le_div_iff₀ hXpos).mpr hm_lo
      have h2 := (div_le_iff₀ hXpos).mpr hm_hi
      have habs : |(m : ℝ) / (X : ℝ) - 1 / 2| ≤ 26 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hw2 : (1 / 8 : ℝ) ≤ tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) := by
      unfold tentW; refine le_trans ?_ (le_max_right _ _)
      have h1 := (le_div_iff₀ hXpos).mpr hm2_lo
      have h2 := (div_le_iff₀ hXpos).mpr hm2_hi
      have habs : |((n - m : ℕ) : ℝ) / (X : ℝ) - 1 / 2| ≤ 26 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    nlinarith
  have hcard : (1 / 125 : ℝ) * (X : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
    rw [Nat.card_Icc]
    have hX200_ge : (X : ℝ) / 200 - 1 ≤ ((X / 200 : ℕ) : ℝ) := by
      have : X < 200 * (X / 200 + 1) := by omega
      have : (X : ℝ) < 200 * (((X / 200 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hdiff : 2 * (X / 200) + 1 ≤ hi + 1 - lo := by
      have hle : X / 200 ≤ n / 2 := by
        have : 2 * X ≤ 5 * n := by
          have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
          exact_mod_cast this
        omega
      dsimp [lo, hi]; omega
    have hcast : (2 * ((X / 200 : ℕ) : ℝ) + 1) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hdiff
    have hX2000 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  calc (1 / 10000 : ℝ) * (X : ℝ)
      ≤ ((1 / 125 : ℝ) * (X : ℝ)) * (1 / 64 : ℝ) := by linarith
    _ ≤ ((Finset.Icc lo hi).card : ℝ) * (1 / 64 : ℝ) :=
        mul_le_mul_of_nonneg_right hcard (by norm_num)
    _ = ∑ _m ∈ Finset.Icc lo hi, (1 / 64 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.Icc lo hi,
          if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 X,
          if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => ?_
        split_ifs
        · exact mul_nonneg (tentW_nonneg _) (tentW_nonneg _)
        · exact le_rfl

/-- Tent exponential sum `vSum X θ = ∑_{1 ≤ n ≤ X} tentW(n/X) e(n θ)`. -/
def vSum (X : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, (tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * θ)

lemma continuous_vSum (X : ℕ) : Continuous (vSum X) := by
  unfold vSum e; fun_prop

lemma norm_vSum_le_X (X : ℕ) (θ : ℝ) : ‖vSum X θ‖ ≤ (X : ℝ) := by
  unfold vSum
  calc ‖∑ n ∈ Finset.Icc 1 X, (tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * θ)‖
      ≤ ∑ n ∈ Finset.Icc 1 X, ‖(tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (tentW_nonneg _)]
        exact tentW_le_one _
    _ = (X : ℝ) := by simp

private lemma tentW_second_diff_sum_le {X : ℕ} (hX : 100 ≤ X) :
    let w (n : ℕ) : ℝ := tentW ((n : ℝ) / (X : ℝ))
    let d (n : ℕ) : ℝ := if n = 0 then 0 else w n - w (n - 1)
    ∑ n ∈ Finset.Icc 2 (X + 2), |d n - d (n - 1)| ≤ 40 / (X : ℝ) := by
  intro w d
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hd_val : ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) / (X : ℝ) ≤ 1 / 5 → d n = 0) ∧
       (1 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) ∧ (n : ℝ) / (X : ℝ) ≤ 1 / 2 → d n = 10 / (3 * (X : ℝ))) ∧
       (1 / 2 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) ∧ (n : ℝ) / (X : ℝ) ≤ 4 / 5 → d n = -(10 / (3 * (X : ℝ)))) ∧
       (4 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) → d n = 0) ∧
       |d n| ≤ 10 / (3 * (X : ℝ))) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
    have hstep_le : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ (n : ℝ) / (X : ℝ) :=
      div_le_div_of_nonneg_right (by rw [hcast]; linarith) hXpos.le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hle
      dsimp [d, w]; rw [if_neg hn0, tentW_eq_zero_of_le hle, tentW_eq_zero_of_le (hstep_le.trans hle), sub_self]
    · rintro ⟨h1, h2⟩
      dsimp [d, w]; rw [if_neg hn0]
      unfold tentW
      have ha1 : (n : ℝ) / (X : ℝ) - 1 / 2 ≤ 0 := by linarith
      have ha2 : ((n - 1 : ℕ) : ℝ) / (X : ℝ) - 1 / 2 ≤ 0 := by linarith
      rw [abs_of_nonpos ha1, abs_of_nonpos ha2, max_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hcast]; field_simp [hXpos.ne']; ring
    · rintro ⟨h1, h2⟩
      dsimp [d, w]; rw [if_neg hn0]
      unfold tentW
      have ha1 : 0 ≤ (n : ℝ) / (X : ℝ) - 1 / 2 := by linarith
      have ha2 : 0 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) - 1 / 2 := by linarith
      rw [abs_of_nonneg ha1, abs_of_nonneg ha2, max_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hcast]; field_simp [hXpos.ne']; ring
    · intro hge
      dsimp [d, w]; rw [if_neg hn0, tentW_eq_zero_of_ge hge, tentW_eq_zero_of_ge (hge.trans hstep_le), sub_self]
    · dsimp [d, w]; rw [if_neg hn0]
      have hlip := tentW_lipschitz ((n : ℝ) / (X : ℝ)) (((n - 1 : ℕ) : ℝ) / (X : ℝ))
      rw [hcast, ← sub_div, show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_of_pos (div_pos one_pos hXpos)] at hlip
      rw [hcast]
      exact hlip.trans_eq (by ring)
  set k1 : ℕ := ⌊(X : ℝ) / 5⌋₊
  set k2 : ℕ := ⌊(X : ℝ) / 2⌋₊
  set k3 : ℕ := ⌊4 * (X : ℝ) / 5⌋₊
  let bad : Finset ℕ := {k1 + 1, k1 + 2, k2 + 1, k2 + 2, k3 + 1, k3 + 2}
  have hzero_off : ∀ n ∈ Finset.Icc 2 (X + 2), n ∉ bad → d n - d (n - 1) = 0 := by
    intro n hn hnbad
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have h1 : n ≠ k1 + 1 ∧ n ≠ k1 + 2 := by
      constructor <;> intro he <;> apply hnbad <;> simp [bad, he]
    have h2 : n ≠ k2 + 1 ∧ n ≠ k2 + 2 := by
      constructor <;> intro he <;> apply hnbad <;> simp [bad, he]
    have h3 : n ≠ k3 + 1 ∧ n ≠ k3 + 2 := by
      constructor <;> intro he <;> apply hnbad <;> simp [bad, he]
    have hfl : ∀ (y : ℝ) (k : ℕ), 0 ≤ y → k = ⌊y⌋₊ → (n ≤ k → (n : ℝ) ≤ y) ∧ (k + 3 ≤ n → y ≤ ((n - 2 : ℕ) : ℝ)) := by
      intro y k hy hk
      subst hk
      refine ⟨fun hle => (Nat.cast_le.mpr hle).trans (Nat.floor_le hy), fun hge => ?_⟩
      have hlt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have hcast : (⌊y⌋₊ : ℝ) + 1 ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show ⌊y⌋₊ + 1 ≤ n - 2 by omega)
      linarith only [hlt, hcast]
    have hc1 := hfl ((X : ℝ) / 5) k1 (by positivity) rfl
    have hc2 := hfl ((X : ℝ) / 2) k2 (by positivity) rfl
    have hc3 := hfl (4 * (X : ℝ) / 5) k3 (by positivity) rfl
    have hdn := hd_val n (by omega)
    have hdn1 := hd_val (n - 1) (by omega)
    have hn_sub : n - 1 - 1 = n - 2 := by omega
    have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hnm2 : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show n - 2 ≤ n - 1 by omega)
    have hstep3 : ∀ a b : ℕ, ¬ b ≤ a → b ≠ a + 1 → b ≠ a + 2 → a + 3 ≤ b := by intros; omega
    by_cases ha : n ≤ k1
    · have hle : (n : ℝ) / (X : ℝ) ≤ 1 / 5 := (div_le_iff₀ hXpos).mpr (by linarith only [hc1.1 ha])
      have hle1 : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 1 / 5 := (div_le_div_of_nonneg_right hnm1 hXpos.le).trans hle
      rw [hdn.1 hle, hdn1.1 hle1, sub_self]
    · have ha' : k1 + 3 ≤ n := hstep3 k1 n ha h1.1 h1.2
      have hge1 : 1 / 5 ≤ ((n - 2 : ℕ) : ℝ) / (X : ℝ) := (le_div_iff₀ hXpos).mpr (by linarith only [hc1.2 ha'])
      have hge1' : 1 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := hge1.trans (div_le_div_of_nonneg_right hnm2 hXpos.le)
      by_cases hb : n ≤ k2
      · have hle2 : (n : ℝ) / (X : ℝ) ≤ 1 / 2 := (div_le_iff₀ hXpos).mpr (by linarith only [hc2.1 hb])
        have hle2' : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 1 / 2 := (div_le_div_of_nonneg_right hnm1 hXpos.le).trans hle2
        rw [hdn.2.1 ⟨hge1', hle2⟩, hdn1.2.1 ⟨by rw [hn_sub]; exact hge1, hle2'⟩, sub_self]
      · have hb' : k2 + 3 ≤ n := hstep3 k2 n hb h2.1 h2.2
        have hge2 : 1 / 2 ≤ ((n - 2 : ℕ) : ℝ) / (X : ℝ) := (le_div_iff₀ hXpos).mpr (by linarith only [hc2.2 hb'])
        have hge2' : 1 / 2 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := hge2.trans (div_le_div_of_nonneg_right hnm2 hXpos.le)
        by_cases hc : n ≤ k3
        · have hle3 : (n : ℝ) / (X : ℝ) ≤ 4 / 5 := (div_le_iff₀ hXpos).mpr (by linarith only [hc3.1 hc])
          have hle3' : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 4 / 5 := (div_le_div_of_nonneg_right hnm1 hXpos.le).trans hle3
          rw [hdn.2.2.1 ⟨hge2', hle3⟩, hdn1.2.2.1 ⟨by rw [hn_sub]; exact hge2, hle3'⟩, sub_self]
        · have hc' : k3 + 3 ≤ n := hstep3 k3 n hc h3.1 h3.2
          have hge3 : 4 / 5 ≤ ((n - 2 : ℕ) : ℝ) / (X : ℝ) := (le_div_iff₀ hXpos).mpr (by linarith only [hc3.2 hc'])
          have hge3' : 4 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := hge3.trans (div_le_div_of_nonneg_right hnm2 hXpos.le)
          rw [hdn.2.2.2.1 hge3', hdn1.2.2.2.1 (by rw [hn_sub]; exact hge3), sub_self]
  have hbad_card : (bad.card : ℝ) ≤ 6 := by
    have : bad.card ≤ 6 := by
      dsimp [bad]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))))))
    exact_mod_cast this
  calc ∑ n ∈ Finset.Icc 2 (X + 2), |d n - d (n - 1)|
      = ∑ n ∈ (Finset.Icc 2 (X + 2)).filter (· ∈ bad), |d n - d (n - 1)| := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnf => ?_
          have hnb : n ∉ bad := fun hb => hnf (Finset.mem_filter.mpr ⟨hn, hb⟩)
          rw [hzero_off n hn hnb, abs_zero]
    _ ≤ ∑ _n ∈ (Finset.Icc 2 (X + 2)).filter (· ∈ bad), (20 / (3 * (X : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have h1 := (hd_val n (by omega)).2.2.2.2
          have h2 := (hd_val (n - 1) (by omega)).2.2.2.2
          exact (abs_sub (d n) (d (n - 1))).trans ((add_le_add h1 h2).trans_eq (by ring))
    _ = (((Finset.Icc 2 (X + 2)).filter (· ∈ bad)).card : ℝ) * (20 / (3 * (X : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (bad.card : ℝ) * (20 / (3 * (X : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
    _ ≤ 6 * (20 / (3 * (X : ℝ))) := mul_le_mul_of_nonneg_right hbad_card (by positivity)
    _ = 40 / (X : ℝ) := by ring

/-- Twice Abel summation bound: `‖vSum X θ‖ ≤ 10 / (X * |sin(π θ)|^2)`. -/
lemma norm_vSum_le_inv_sin_sq {X : ℕ} (hX : 100 ≤ X) {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ‖vSum X θ‖ ≤ 10 / ((X : ℝ) * |Real.sin (Real.pi * θ)| ^ 2) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let w (n : ℕ) : ℝ := tentW ((n : ℝ) / (X : ℝ))
  have hw0 : w 0 = 0 := by
    dsimp [w]; rw [Nat.cast_zero, zero_div]; exact tentW_eq_zero_of_le (by norm_num)
  have hw1 : w 1 = 0 := by
    dsimp [w]; refine tentW_eq_zero_of_le ?_
    have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    rw [Nat.cast_one, div_le_iff₀ hXpos]; linarith
  have hwX : w X = 0 := by
    dsimp [w]; rw [div_self hXpos.ne']; exact tentW_eq_zero_of_ge (by norm_num)
  have hwX1 : w (X + 1) = 0 := by
    dsimp [w]; exact tentW_eq_zero_of_ge (by rw [le_div_iff₀ hXpos]; push_cast; linarith)
  have hdiff1 : (1 - e θ) * vSum X θ =
      ∑ n ∈ Finset.Icc 1 (X + 1), ((w n - w (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
    unfold vSum
    have hshift :
        e θ * ∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n + 1) (fun n hn => ?_) (fun a _ b _ h => by omega)
        (fun m hm => ⟨m - 1, ?_, by have := (Finset.mem_Icc.mp hm).1; omega⟩) (fun n _ => ?_)
      · rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [add_mul, one_mul, e_add]; ring
    have h1 : ∑ n ∈ Finset.Icc 1 (X + 1), (w n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ) := by
      rw [Finset.sum_Icc_succ_top (by omega), hwX1, Complex.ofReal_zero, zero_mul, add_zero]
    have h2 : ∑ n ∈ Finset.Icc 1 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ) := by
      have hsplit : Finset.Icc 1 (X + 1) = insert 1 (Finset.Icc 2 (X + 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, hw0, Complex.ofReal_zero, zero_mul, zero_add]
    calc (1 - e θ) * ∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ)
        = (∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ)) -
          e θ * (∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ)) := by ring
      _ = (∑ n ∈ Finset.Icc 1 (X + 1), (w n : ℂ) * e ((n : ℝ) * θ)) -
          (∑ n ∈ Finset.Icc 1 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ)) := by rw [h1, hshift, h2]
      _ = ∑ n ∈ Finset.Icc 1 (X + 1), ((w n - w (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring
  let d (n : ℕ) : ℝ := if n = 0 then 0 else w n - w (n - 1)
  have hd1 : d 1 = 0 := by dsimp [d]; simp [hw1, hw0]
  have hdX2 : d (X + 2) = 0 := by
    have hwX2 : w (X + 2) = 0 := by
      dsimp [w]; exact tentW_eq_zero_of_ge (by rw [le_div_iff₀ hXpos]; push_cast; linarith)
    dsimp [d]; simp [hwX1, hwX2]
  have hdiff2 : (1 - e θ) ^ 2 * vSum X θ =
      ∑ n ∈ Finset.Icc 2 (X + 2), ((d n - d (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
    have hd_eq : ∀ n ∈ Finset.Icc 1 (X + 1), ((w n - w (n - 1) : ℝ) : ℂ) = (d n : ℂ) := by
      intro n hn; have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      dsimp [d]; rw [if_neg hn0]
    have hstep : (1 - e θ) * vSum X θ = ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) := by
      rw [hdiff1]; exact Finset.sum_congr rfl fun n hn => by rw [hd_eq n hn]
    have hshift :
        e θ * ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 2), (d (n - 1) : ℂ) * e ((n : ℝ) * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n + 1) (fun n hn => ?_) (fun a _ b _ h => by omega)
        (fun m hm => ⟨m - 1, ?_, by have := (Finset.mem_Icc.mp hm).1; omega⟩) (fun n _ => ?_)
      · rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [add_mul, one_mul, e_add]; ring
    have h1 : ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 2), (d n : ℂ) * e ((n : ℝ) * θ) := by
      have hs1 : Finset.Icc 1 (X + 1) = insert 1 (Finset.Icc 2 (X + 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hL : ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) =
          ∑ n ∈ Finset.Icc 2 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) := by
        rw [hs1, Finset.sum_insert (by simp), hd1, Complex.ofReal_zero, zero_mul, zero_add]
      have hR : ∑ n ∈ Finset.Icc 2 (X + 2), (d n : ℂ) * e ((n : ℝ) * θ) =
          ∑ n ∈ Finset.Icc 2 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) := by
        rw [Finset.sum_Icc_succ_top (by omega), hdX2, Complex.ofReal_zero, zero_mul, add_zero]
      rw [hL, hR]
    calc (1 - e θ) ^ 2 * vSum X θ
        = (1 - e θ) * ((1 - e θ) * vSum X θ) := by ring
      _ = (∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ)) -
          e θ * (∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ)) := by rw [hstep]; ring
      _ = (∑ n ∈ Finset.Icc 2 (X + 2), (d n : ℂ) * e ((n : ℝ) * θ)) -
          (∑ n ∈ Finset.Icc 2 (X + 2), (d (n - 1) : ℂ) * e ((n : ℝ) * θ)) := by rw [hshift, h1]
      _ = _ := by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring
  have hsum_bd : ‖(1 - e θ) ^ 2 * vSum X θ‖ ≤ 40 / (X : ℝ) := by
    rw [hdiff2]
    calc ‖∑ n ∈ Finset.Icc 2 (X + 2), ((d n - d (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ)‖
        ≤ ∑ n ∈ Finset.Icc 2 (X + 2), |d n - d (n - 1)| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 40 / (X : ℝ) := tentW_second_diff_sum_le hX
  rw [norm_mul, norm_pow, norm_one_sub_e, mul_pow] at hsum_bd
  have hsin_pos : 0 < |Real.sin (Real.pi * θ)| ^ 2 := sq_pos_of_pos (abs_pos.mpr hsin)
  rw [le_div_iff₀ (by positivity)]
  have hmul := (le_div_iff₀ hXpos).mp hsum_bd
  nlinarith only [hmul]

private lemma intervalIntegrable_sum_finset_tk {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset_tk {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset_tk s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

/-- Parseval identity for `vSum`: `∫_0^1 ‖vSum X θ‖^2 dθ ≤ X`. -/
lemma integral_vSum_sq_le (X : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖vSum X θ‖ ^ 2 ≤ (X : ℝ) := by
  have hceq :
      (((∫ θ in (0 : ℝ)..1, ‖vSum X θ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ θ : ℝ, ((‖vSum X θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
          ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ) := by
      intro θ
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      unfold vSum
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← e_neg]
      have hex : e ((n₁ : ℝ) * θ) * e (-((n₂ : ℝ) * θ)) =
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ) := by
        rw [← e_add]; congr 1; push_cast; ring
      calc (tentW ((n₁ : ℝ) / (X : ℝ)) : ℂ) * e ((n₁ : ℝ) * θ) *
            ((tentW ((n₂ : ℝ) / (X : ℝ)) : ℂ) * e (-((n₂ : ℝ) * θ)))
          = ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
              (e ((n₁ : ℝ) * θ) * e (-((n₂ : ℝ) * θ))) := by rw [Complex.ofReal_mul]; ring
        _ = _ := by rw [hex]
    simp_rw [hpt]
    have hint1 : ∀ n₁ ∈ Finset.Icc 1 X, IntervalIntegrable
        (fun θ : ℝ => ∑ n₂ ∈ Finset.Icc 1 X,
          ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)) volume 0 1 := fun n₁ _ =>
      (by unfold e; fun_prop : Continuous fun θ : ℝ => ∑ n₂ ∈ Finset.Icc 1 X,
        ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset_tk _ _ 0 1 hint1]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hint2 : ∀ n₂ ∈ Finset.Icc 1 X, IntervalIntegrable
        (fun θ : ℝ => ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)) volume 0 1 := fun n₂ _ =>
      (by unfold e; fun_prop : Continuous fun θ : ℝ =>
        ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset_tk _ _ 0 1 hint2]
    simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
    rw [Finset.sum_eq_single n₁]
    · simp [sq]
    · intro n₂ _ hne; rw [if_neg (by omega), mul_zero]
    · intro hnot; exact absurd hn₁ hnot
  have hreal := congrArg Complex.re hceq
  simp only [Complex.ofReal_re, Complex.re_sum] at hreal
  rw [hreal]
  calc ∑ n ∈ Finset.Icc 1 X, tentW ((n : ℝ) / (X : ℝ)) ^ 2
      ≤ ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have := tentW_le_one ((n : ℝ) / (X : ℝ))
        have := tentW_nonneg ((n : ℝ) / (X : ℝ))
        nlinarith
    _ = (X : ℝ) := by simp

/-- Fejer kernel in frequency space: `phiHat H η = max 0 (2 H (1 - 2 H |η|))`. -/
def phiHat (H : ℕ) (η : ℝ) : ℝ := max 0 (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * |η|))

lemma phiHat_nonneg (H : ℕ) (η : ℝ) : 0 ≤ phiHat H η := le_max_left _ _

lemma phiHat_le (H : ℕ) (η : ℝ) : phiHat H η ≤ 2 * (H : ℝ) := by
  unfold phiHat; apply max_le (by positivity)
  have : 0 ≤ 2 * (H : ℝ) * |η| := by positivity
  nlinarith

lemma phiHat_continuous (H : ℕ) : Continuous (phiHat H) := by unfold phiHat; fun_prop

lemma integral_phiHat {H : ℕ} (hH : 1 ≤ H) :
    ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η = 1 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hneg_eq : (-1 : ℝ) / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
  have hcongr : ∀ η ∈ Set.Icc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))),
      phiHat H η = 2 * (H : ℝ) * (1 - 2 * (H : ℝ) * |η|) := by
    intro η hη
    unfold phiHat; apply max_eq_right
    have habs : |η| ≤ 1 / (2 * (H : ℝ)) := abs_le.mpr ⟨by linarith [hη.1, hneg_eq], hη.2⟩
    have hmul : 2 * (H : ℝ) * |η| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left habs (show (0 : ℝ) ≤ 2 * (H : ℝ) by positivity)
      rwa [mul_one_div_cancel (by positivity)] at this
    nlinarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((phiHat_continuous H).intervalIntegrable (-1 / (2 * (H : ℝ))) 0)
    ((phiHat_continuous H).intervalIntegrable 0 (1 / (2 * (H : ℝ))))).symm
  rw [hsplit]
  have hL : ∫ η in (-1 / (2 * (H : ℝ)))..(0 : ℝ), phiHat H η = 1 / 2 := by
    have hneg_le : -1 / (2 * (H : ℝ)) ≤ 0 := by
      have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
      linarith [hneg_eq]
    have heq : ∀ η ∈ Set.uIcc (-1 / (2 * (H : ℝ))) 0, phiHat H η = 2 * (H : ℝ) * (1 + 2 * (H : ℝ) * η) := by
      intro η hη
      rw [Set.uIcc_of_le hneg_le] at hη
      rw [hcongr η ⟨hη.1, by linarith [hη.2, show (0 : ℝ) < 1 / (2 * (H : ℝ)) by positivity]⟩,
        abs_of_nonpos hη.2]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ η ∈ Set.uIcc (-1 / (2 * (H : ℝ))) 0,
        HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x + 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) * (1 + 2 * (H : ℝ) * η)) η := by
      intro η _
      have h1 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x) (2 * (H : ℝ) * 1) η := (hasDerivAt_id η).const_mul _
      have h2 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) ^ 2 * (2 * η ^ 1)) η :=
        by simpa using (hasDerivAt_pow 2 η).const_mul (2 * (H : ℝ) ^ 2)
      convert h1.add h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun η : ℝ => 2 * (H : ℝ) * (1 + 2 * (H : ℝ) * η)).intervalIntegrable _ _)]
    field_simp [hHpos.ne']; ring
  have hR : ∫ η in (0 : ℝ)..(1 / (2 * (H : ℝ))), phiHat H η = 1 / 2 := by
    have heq : ∀ η ∈ Set.uIcc 0 (1 / (2 * (H : ℝ))), phiHat H η = 2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η) := by
      intro η hη
      rw [Set.uIcc_of_le (by positivity)] at hη
      rw [hcongr η ⟨by linarith [hη.1, hneg_eq, show (0 : ℝ) < 1 / (2 * (H : ℝ)) by positivity], hη.2⟩,
        abs_of_nonneg hη.1]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ η ∈ Set.uIcc 0 (1 / (2 * (H : ℝ))),
        HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x - 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) η := by
      intro η _
      have h1 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x) (2 * (H : ℝ) * 1) η := (hasDerivAt_id η).const_mul _
      have h2 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) ^ 2 * (2 * η ^ 1)) η :=
        by simpa using (hasDerivAt_pow 2 η).const_mul (2 * (H : ℝ) ^ 2)
      convert h1.sub h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun η : ℝ => 2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)).intervalIntegrable _ _)]
    field_simp [hHpos.ne']; ring
  linarith

/-- Physical-side Fejer weight `phiPhys H k = ∫_{-1/(2H)}^{1/(2H)} phiHat H η * e(k η) dη`. -/
def phiPhys (H : ℕ) (k : ℤ) : ℝ :=
  ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η)

lemma phiPhys_eq_complex {H : ℕ} (hH : 1 ≤ H) (k : ℤ) :
    (phiPhys H k : ℂ) =
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), ((phiHat H η : ℝ) : ℂ) * e ((k : ℝ) * η) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hodd : ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
      phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η) = 0 := by
    have hneg_eq : (-1 : ℝ) / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
    rw [hneg_eq]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun η => phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η))
      (a := -(1 / (2 * (H : ℝ)))) (b := 1 / (2 * (H : ℝ)))
    have hneg_fn : ∀ η, phiHat H (-η) * Real.sin (2 * Real.pi * (k : ℝ) * -η) =
        -(phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η)) := by
      intro η; unfold phiHat; rw [abs_neg, mul_neg, Real.sin_neg]; ring
    simp_rw [hneg_fn, intervalIntegral.integral_neg, neg_neg] at hcomp
    linarith
  have hexp : ∀ η : ℝ, ((phiHat H η : ℝ) : ℂ) * e ((k : ℝ) * η) =
      ((phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ) +
      ((phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ) * Complex.I := by
    intro η; unfold e
    rw [show (((2 * Real.pi * ((k : ℝ) * η) : ℝ) : ℂ) * Complex.I) = ((2 * Real.pi * (k : ℝ) * η : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]; ring
  simp_rw [hexp]
  have hc1 : Continuous (fun η : ℝ => ((phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((phiHat_continuous H).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hc2 : Continuous (fun η : ℝ => ((phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp ((phiHat_continuous H).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul continuous_const
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    hodd, Complex.ofReal_zero, zero_mul, add_zero]
  rfl

/-- Lower bound `phiPhys H k ≥ 1/3` for all `|k| ≤ H` (elementary cosine bound on `[-1/(2H), 1/(2H)]`). -/
lemma phiPhys_ge_on_H {H : ℕ} (hH : 1 ≤ H) {k : ℤ} (hk1 : -(H : ℤ) ≤ k) (hk2 : k ≤ (H : ℤ)) :
    (1 / 3 : ℝ) ≤ phiPhys H k := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hk_abs : |(k : ℝ)| ≤ (H : ℝ) := abs_le.mpr ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
  -- On |η| ≤ 1/(4H), |2π k η| ≤ π/2 so cos(2π k η) ≥ 0; in fact on |η| ≤ 1/(6H), |2π k η| ≤ π/3 so cos ≥ 1/2!
  -- Wait: on 1/(4H) ≤ |η| ≤ 1/(2H), 2π k η ∈ [π/2, π] so cos can be negative!
  -- So compute phiPhys H k EXACTLY as (sin(π k / (2 H)) / (π k / (2 H)))^2 ≥ (2 / π)^2 > 1/3!
  by_cases hk0 : k = 0
  · subst hk0; unfold phiPhys; simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    rw [integral_phiHat hH]; norm_num
  · have hα_ne : Real.pi * (k : ℝ) / (2 * (H : ℝ)) ≠ 0 := by
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hkR) (by positivity)
    set α : ℝ := Real.pi * (k : ℝ) / (2 * (H : ℝ))
    have hphi_eq : phiPhys H k = (Real.sin α / α) ^ 2 := by
      -- Integrate by parts on [0, 1/(2H)] and use evenness!
      have heven : phiPhys H k =
          2 * ∫ η in (0 : ℝ)..(1 / (2 * (H : ℝ))),
            (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) * Real.cos (2 * Real.pi * (k : ℝ) * η) := by
        unfold phiPhys
        have hfc : Continuous (fun η : ℝ => phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η)) :=
          (phiHat_continuous H).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hfc.intervalIntegrable (-1 / (2 * (H : ℝ))) 0)
          (hfc.intervalIntegrable 0 (1 / (2 * (H : ℝ))))).symm
        rw [hsplit]
        have hL_eq : ∫ η in (-1 / (2 * (H : ℝ)))..(0 : ℝ), phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) =
            ∫ η in (0 : ℝ)..(1 / (2 * (H : ℝ))), phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) := by
          have hcomp := intervalIntegral.integral_comp_neg
            (f := fun η => phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η))
            (a := 0) (b := 1 / (2 * (H : ℝ)))
          have hfn : ∀ η, phiHat H (-η) * Real.cos (2 * Real.pi * (k : ℝ) * -η) =
              phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) := by
            intro η; unfold phiHat; rw [abs_neg, mul_neg, Real.cos_neg]
          simp_rw [hfn, neg_zero] at hcomp
          rw [neg_div]; exact hcomp.symm
        rw [hL_eq, ← two_mul]
        congr 1
        refine intervalIntegral.integral_congr fun η hη => ?_
        rw [Set.uIcc_of_le (by positivity)] at hη
        unfold phiHat; rw [abs_of_nonneg hη.1, max_eq_right]
        have : 2 * (H : ℝ) * η ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hη.2 (show (0 : ℝ) ≤ 2 * (H : ℝ) by positivity)
          rwa [mul_one_div_cancel (by positivity)] at this
        nlinarith
      rw [heven]
      set ω : ℝ := 2 * Real.pi * (k : ℝ)
      have hω_ne : ω ≠ 0 := by
        have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
        exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkR
      have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) (1 / (2 * (H : ℝ))),
          HasDerivAt (fun x : ℝ =>
            2 * (H : ℝ) * ((1 - 2 * (H : ℝ) * x) * Real.sin (ω * x) / ω -
              2 * (H : ℝ) * Real.cos (ω * x) / ω ^ 2))
            ((2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) * Real.cos (ω * η)) η := by
        intro η _
        have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * (H : ℝ) * x) (0 - 2 * (H : ℝ) * 1) η :=
          (hasDerivAt_const η (1 : ℝ)).sub ((hasDerivAt_id η).const_mul (2 * (H : ℝ)))
        have h2 : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * η) * (ω * 1)) η :=
          HasDerivAt.sin ((hasDerivAt_id η).const_mul ω)
        have h3 : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * η) * (ω * 1)) η :=
          HasDerivAt.cos ((hasDerivAt_id η).const_mul ω)
        have h4 := (((h1.mul h2).div_const ω).sub ((h3.const_mul (2 * (H : ℝ))).div_const (ω ^ 2))).const_mul (2 * (H : ℝ))
        convert h4 using 1
        field_simp [hω_ne]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun η : ℝ =>
        (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) * Real.cos (ω * η)).intervalIntegrable _ _)]
      have h1_sub : 1 - 2 * (H : ℝ) * (1 / (2 * (H : ℝ))) = 0 := by field_simp [hHpos.ne']; ring
      have hω_top : ω * (1 / (2 * (H : ℝ))) = 2 * α := by dsimp [ω, α]; field_simp [hHpos.ne']
      rw [h1_sub, hω_top]
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, zero_mul, zero_div, zero_sub]
      rw [Real.cos_two_mul']
      have hω_eq : ω = 4 * (H : ℝ) * α := by dsimp [ω, α]; field_simp [hHpos.ne']; ring
      rw [hω_eq]
      field_simp [hHpos.ne', hα_ne]
      nlinarith [Real.sin_sq_add_cos_sq α]
    rw [hphi_eq]
    have hα_abs : |α| ≤ Real.pi / 2 := by
      dsimp [α]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 * (H : ℝ) by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hsinc : 2 / Real.pi ≤ |Real.sin α / α| := by
      rw [abs_div, show |Real.sin α| = Real.sin |α| by
        rcases le_or_gt 0 α with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos, abs_of_nonneg h ▸ hα_abs]))]
        · have hnn : 0 ≤ Real.sin (-α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, abs_of_neg h ▸ hα_abs])
          rw [Real.sin_neg] at hnn
          rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]]
      have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
      rw [div_le_div_iff₀ Real.pi_pos hα_pos]
      have hconc := Real.mul_le_sin (x := |α|) hα_pos.le hα_abs
      have hmul := mul_le_mul_of_nonneg_right hconc Real.pi_pos.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ Real.pi_ne_zero] at hmul
      exact hmul
    have hsq : (2 / Real.pi) ^ 2 ≤ (Real.sin α / α) ^ 2 := by
      rw [← sq_abs (Real.sin α / α)]
      exact pow_le_pow_left₀ (by positivity) hsinc 2
    have h4pi : (1 / 3 : ℝ) ≤ (2 / Real.pi) ^ 2 := by
      have hpi : Real.pi ≤ 3.2 := by linarith [Real.pi_lt_d2]
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
      nlinarith [Real.pi_pos]
    exact h4pi.trans hsq


end SingleN2sMain
end
end SphMS
