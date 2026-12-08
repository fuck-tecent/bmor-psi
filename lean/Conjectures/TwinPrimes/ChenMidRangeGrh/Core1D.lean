import Conjectures.TwinPrimes.ChenMidRangeGrh.Core1C

section
namespace BuchstabSwitchingK2.FiniteSlabs
open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open BuchstabSwitchingK2.SmoothExplicitFormula
open scoped BigOperators
noncomputable section
theorem smoothedPsiChar_ordQuad_eq_vertical_integral {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) {x : ℝ} (hx : 0 < x) :
    smoothedPsiChar ordQuadKernel x χ =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction χ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction χ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  have hsum := sum_Icc_eq_vertical_integral_LSeries_ordQuad ((fun n : ℕ => χ n) * (fun n : ℕ => (Λ n : ℂ)))
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simp; norm_num)) hx
  have hlhs : smoothedPsiChar ordQuadKernel x χ =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), ((fun n : ℕ => χ n) * (fun n : ℕ => (Λ n : ℂ))) n * (ordQuadKernel ((n : ℝ) / x) : ℂ) := by
    unfold smoothedPsiChar
    refine Finset.sum_congr rfl fun n _ => by simp [Pi.mul_apply]; ring
  rw [hlhs, hsum]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) (integral_congr_ae (Eventually.of_forall fun y => ?_))
  dsimp only
  have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
  rw [LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hre]
lemma gammaR_add_two_k2 {s : ℂ} (hs : s ≠ 0) :
    Complex.Gammaℝ (s + 2) = (s / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ s := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1 : -(s + 2) / 2 = -s / 2 + (-1 : ℂ) := by ring
  have h2 : (s + 2) / 2 = s / 2 + 1 := by ring
  have hs2_ne : s / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  rw [h1, Complex.cpow_add _ _ hpi_ne, Complex.cpow_neg_one, h2, Complex.Gamma_add_one (s / 2) hs2_ne]
  field_simp [hpi_ne]
lemma Gammaℝ_eq_mul_add_two {s : ℂ} (hs : s ≠ 0) :
    Complex.Gammaℝ s = (2 * (Real.pi : ℂ) / s) * Complex.Gammaℝ (s + 2) := by
  have h := gammaR_add_two_k2 hs
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [h]; field_simp [hs, hpi_ne]
lemma Gammaℝ_ne_zero_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    Complex.Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_eq_mul_add_two hs0]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hs0)
    (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
private lemma analyticAt_Gammaℝ_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    AnalyticAt ℂ Complex.Gammaℝ s := by
  have hopen : IsOpen ({w : ℂ | -2 < w.re} ∩ {w : ℂ | w ≠ 0}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : Complex.Gammaℝ =ᶠ[𝓝 s] fun w => (2 * (Real.pi : ℂ) / w) * Complex.Gammaℝ (w + 2) := by
    filter_upwards [hopen.mem_nhds ⟨hs, hs0⟩] with w ⟨_, hw0⟩
    exact Gammaℝ_eq_mul_add_two hw0
  have han2 : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) s :=
    (analyticAt_Gammaℝ (by simp; linarith)).comp (analyticAt_id.add analyticAt_const)
  exact ((analyticAt_const.div analyticAt_id hs0).mul han2).congr hev.symm
private lemma logDeriv_Gammaℝ_eq_add_two_sub {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    deriv Complex.Gammaℝ s / Complex.Gammaℝ s =
      deriv Complex.Gammaℝ (s + 2) / Complex.Gammaℝ (s + 2) - 1 / s := by
  have hopen : IsOpen ({w : ℂ | -2 < w.re} ∩ {w : ℂ | w ≠ 0}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : Complex.Gammaℝ =ᶠ[𝓝 s] fun w => (2 * (Real.pi : ℂ) / w) * Complex.Gammaℝ (w + 2) := by
    filter_upwards [hopen.mem_nhds ⟨hs, hs0⟩] with w ⟨_, hw0⟩
    exact Gammaℝ_eq_mul_add_two hw0
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1_ne : 2 * (Real.pi : ℂ) / s ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hs0
  have h2_ne : Complex.Gammaℝ (s + 2) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hd1 : HasDerivAt (fun w : ℂ => 2 * (Real.pi : ℂ) / w) (-(2 * (Real.pi : ℂ)) / s ^ 2) s := by
    have h := (hasDerivAt_inv hs0).const_mul (2 * (Real.pi : ℂ))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => by ring) |>.congr_deriv ?_
    ring
  have hd2_base : DifferentiableAt ℂ Complex.Gammaℝ (s + 2) :=
    (analyticAt_Gammaℝ (by simp; linarith)).differentiableAt
  have hd2 : HasDerivAt (fun w : ℂ => Complex.Gammaℝ (w + 2)) (deriv Complex.Gammaℝ (s + 2)) s := by
    simpa [Function.comp_def] using hd2_base.hasDerivAt.comp s ((hasDerivAt_id s).add_const (2 : ℂ))
  change logDeriv Complex.Gammaℝ s = _
  have hld : logDeriv Complex.Gammaℝ s =
      logDeriv (fun w : ℂ => (2 * (Real.pi : ℂ) / w) * Complex.Gammaℝ (w + 2)) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s h1_ne h2_ne hd1.differentiableAt hd2.differentiableAt,
    logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv]
  field_simp [hs0, hpi_ne, h2_ne]
  ring
private lemma gammaFactor_ne_zero_of_re_ge_neg_half {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : -1 / 2 ≤ s.re) (hs0 : s ≠ 0) :
    DirichletCharacter.gammaFactor ψ s ≠ 0 := by
  rcases ψ.even_or_odd with hev | hodd
  · rw [hev.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hs0
  · rw [hodd.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
private lemma analyticAt_gammaFactor_of_re_ge_neg_half {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : -1 / 2 ≤ s.re) (hs0 : s ≠ 0) :
    AnalyticAt ℂ (DirichletCharacter.gammaFactor ψ) s := by
  rcases ψ.even_or_odd with hev | hodd
  · rw [show DirichletCharacter.gammaFactor ψ = Complex.Gammaℝ from funext hev.gammaFactor_def]
    exact analyticAt_Gammaℝ_of_re_gt_neg_two (by linarith) hs0
  · rw [show DirichletCharacter.gammaFactor ψ = fun w => Complex.Gammaℝ (w + 1) from funext hodd.gammaFactor_def]
    exact (analyticAt_Gammaℝ (by simp; linarith)).comp (analyticAt_id.add analyticAt_const)
private lemma norm_logDeriv_gammaFactor_neg_quarter_le {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : -1 / 4 ≤ s.re) (hs_le : s.re ≤ 1 / 4) (hs0 : s ≠ 0) :
    ‖deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s‖ ≤
      6 + 1 / ‖s‖ + (5 / 2 : ℝ) * Real.log (5 + |s.im|) := by
  rcases ψ.even_or_odd with hev | hodd
  · rw [show DirichletCharacter.gammaFactor ψ = Complex.Gammaℝ from funext hev.gammaFactor_def,
      logDeriv_Gammaℝ_eq_add_two_sub (by linarith) hs0]
    have h2 := norm_logDeriv_Gammaℝ_le_log (s := s + 2) (by simp; linarith)
    have hns : 2 + ‖s + 2‖ ≤ 5 + |s.im| := by
      have hre : |(s + 2).re| ≤ 9 / 4 := by
        simp only [add_re, Complex.re_ofNat]; rw [abs_le]; constructor <;> linarith
      have him : |(s + 2).im| = |s.im| := by simp
      have hnorm := Complex.norm_le_abs_re_add_abs_im (s + 2)
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_sub_le (deriv Complex.Gammaℝ (s + 2) / Complex.Gammaℝ (s + 2)) ((1 : ℂ) / s)
    have hinv : ‖(1 : ℂ) / s‖ = 1 / ‖s‖ := by rw [norm_div, norm_one]
    rw [hinv] at htri
    linarith
  · rw [show DirichletCharacter.gammaFactor ψ = fun w => Complex.Gammaℝ (w + 1) from funext hodd.gammaFactor_def]
    have hd_GR : DifferentiableAt ℂ Complex.Gammaℝ (s + 1) :=
      (analyticAt_Gammaℝ (by simp; linarith)).differentiableAt
    have hcomp : deriv (fun w : ℂ => Complex.Gammaℝ (w + 1)) s = deriv Complex.Gammaℝ (s + 1) := by
      simpa [Function.comp_def] using (hd_GR.hasDerivAt.comp s ((hasDerivAt_id s).add_const (1 : ℂ))).deriv
    rw [hcomp]
    have h1 := norm_logDeriv_Gammaℝ_le_log (s := s + 1) (by simp; linarith)
    have hns : 2 + ‖s + 1‖ ≤ 5 + |s.im| := by
      have hre : |(s + 1).re| ≤ 5 / 4 := by
        simp only [add_re, one_re]; rw [abs_le]; constructor <;> linarith
      have him : |(s + 1).im| = |s.im| := by simp
      have hnorm := Complex.norm_le_abs_re_add_abs_im (s + 1)
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have hinv_nn : 0 ≤ 1 / ‖s‖ := by positivity
    linarith
private lemma completedLFunction_logDeriv_eq_of_re_ge_neg_half {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) {s : ℂ} (hs : -1 / 2 ≤ s.re) (hs0 : s ≠ 0)
    (hL_ne : DirichletCharacter.LFunction ψ s ≠ 0) :
    deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
      deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s := by
  have hf1 : f ≠ 1 := by
    intro h1; subst h1; exact hψ (Subsingleton.elim _ _)
  have hopen : IsOpen ({w : ℂ | -1 < w.re} ∩ {w : ℂ | w ≠ 0}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 s]
      fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w := by
    filter_upwards [hopen.mem_nhds ⟨show -1 < s.re by linarith, hs0⟩] with w ⟨hw, hw0⟩
    have hw' : -1 < w.re := hw
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hf1)
    have hg : DirichletCharacter.gammaFactor ψ w ≠ 0 := by
      rcases ψ.even_or_odd with hev' | hodd'
      · rw [hev'.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hw0
      · rw [hodd'.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    exact ((eq_div_iff hg).mp h1).symm
  have hd_L : DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) s :=
    DirichletCharacter.differentiable_LFunction hψ s
  have hd_g : DifferentiableAt ℂ (DirichletCharacter.gammaFactor ψ) s :=
    (analyticAt_gammaFactor_of_re_ge_neg_half ψ hs hs0).differentiableAt
  have hg_ne := gammaFactor_ne_zero_of_re_ge_neg_half ψ hs hs0
  change logDeriv (DirichletCharacter.completedLFunction ψ) s = _
  have hld : logDeriv (DirichletCharacter.completedLFunction ψ) s =
      logDeriv (fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s hL_ne hg_ne hd_L hd_g, logDeriv_apply, logDeriv_apply]
private lemma tsum_vonMangoldt_div_five_quarters_le :
    ∑' n : ℕ, (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) ≤ 72 := by
  have hdom_summ : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (5 / 4 : ℂ)) (by simp; norm_num)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 8 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - (n : ℝ) ^ (-(1 / 8 : ℝ))) := by
    intro n hn
    set a : ℝ := ((n - 1 : ℕ) : ℝ)
    set b : ℝ := (n : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; exact_mod_cast (show 0 < n - 1 by omega)
    have hab : a < b := by dsimp [a, b]; exact_mod_cast (show n - 1 < n by omega)
    have hba : b - a = 1 := by
      have : n = (n - 1) + 1 := by omega
      have hR : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      dsimp [a, b]; linarith
    let f : ℝ → ℝ := fun t => -8 * t ^ (-(1 / 8 : ℝ))
    have hcont : ContinuousOn f (Set.Icc a b) :=
      (continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp only [id]; linarith [ht.1])).const_mul (-8)
    have hder : ∀ t ∈ Set.Ioo a b, HasDerivAt f (t ^ (-(9 / 8 : ℝ))) t := fun t ht => by
      have ht_pos : 0 < t := lt_trans ha_pos ht.1
      have h1 : HasDerivAt (fun u : ℝ => u ^ (-(1 / 8 : ℝ))) (-(1 / 8 : ℝ) * t ^ (-(1 / 8 : ℝ) - 1)) t := by
        simpa using (hasDerivAt_id t).rpow_const (p := -(1 / 8 : ℝ)) (Or.inl ht_pos.ne')
      refine (h1.const_mul (-8)).congr_deriv ?_
      have hexp : -(1 / 8 : ℝ) - 1 = -(9 / 8 : ℝ) := by norm_num
      rw [hexp]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-(9 / 8 : ℝ))) hab hcont hder
    have hfb : (f b - f a) / (b - a) = 8 * (a ^ (-(1 / 8 : ℝ)) - b ^ (-(1 / 8 : ℝ))) := by
      rw [hba, div_one]; dsimp [f]; ring
    rw [hfb] at hslope
    rw [← hslope]
    exact Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by norm_num)
  refine hdom_summ.tsum_le_of_sum_range_le fun N => ?_
  have hterm : ∀ n : ℕ, 1 ≤ n →
      (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) ≤ 8 * (n : ℝ) ^ (-(9 / 8 : ℝ)) := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) ^ (1 / 8 : ℝ) by positivity)
      rw [Real.log_rpow hn_pos] at h1; linarith
    have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans hlog
    calc (Λ n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)
        ≤ (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) ^ (5 / 4 : ℝ) :=
          div_le_div_of_nonneg_right hΛ (by positivity)
      _ = 8 * ((n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) := by ring
      _ = 8 * (n : ℝ) ^ (-(9 / 8 : ℝ)) := by
          rw [← Real.rpow_sub hn_pos, show (1 / 8 : ℝ) - 5 / 4 = -(9 / 8 : ℝ) by norm_num]
  by_cases hN2 : N ≤ 2
  · have hsub : Finset.range N ⊆ {0, 1} := by
      intro n hn; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hn ⊢; omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) hsub
      fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h01 : ∑ n ∈ ({0, 1} : Finset ℕ), (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) = 0 := by
      simp [ArithmeticFunction.vonMangoldt_apply_one]
    linarith
  · push Not at hN2
    let M : ℕ := N - 2
    have hN_eq : N = 2 + M := by omega
    have hsplit : ∑ n ∈ Finset.range N, (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) =
        ∑ k ∈ Finset.range M, (Λ (k + 2) : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) := by
      rw [hN_eq, Finset.sum_range_add]
      have h01 : ∑ x ∈ Finset.range 2, (Λ x : ℝ) / ((x : ℝ) ^ (5 / 4 : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [ArithmeticFunction.vonMangoldt_apply_one]
      rw [h01, zero_add]
      refine Finset.sum_congr rfl fun k _ => by ring_nf
    rw [hsplit]
    have htel : ∑ k ∈ Finset.range M,
          (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) ≤ 1 := by
      have h := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) M
      simp only [zero_add, Nat.cast_one, Real.one_rpow] at h
      have hnn : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
      have heq : ∑ k ∈ Finset.range M,
            (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) =
          ∑ k ∈ Finset.range M,
            (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - (((k + 1) + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) :=
        Finset.sum_congr rfl fun k _ => by ring_nf
      rw [heq, h]; linarith
    calc ∑ k ∈ Finset.range M, (Λ (k + 2) : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ))
        ≤ ∑ k ∈ Finset.range M, 8 * (((k + 2 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) :=
          Finset.sum_le_sum fun k _ => hterm (k + 2) (by omega)
      _ ≤ ∑ k ∈ Finset.range M, 64 * (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h := hstep (k + 2) (by omega)
          have hk1 : k + 2 - 1 = k + 1 := by omega
          rw [hk1] at h
          linarith
      _ = 64 * ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) := by
          rw [Finset.mul_sum]
      _ ≤ 64 * 1 := mul_le_mul_of_nonneg_left htel (by norm_num)
      _ ≤ 72 := by norm_num
theorem norm_logDeriv_LFunction_five_quarters_le {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) {s : ℂ} (hs : 5 / 4 ≤ s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ 72 := by
  have hs1 : 1 < s.re := by linarith
  have hL := LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hs1
  rw [← norm_neg, ← hL]
  unfold LSeries
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => χ n) * (fun n : ℕ => (Λ n : ℂ))) s n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (5 / 4 : ℂ)) (by simp; norm_num)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hpt : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => χ n) * (fun n : ℕ => (Λ n : ℂ))) s n‖ ≤ (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos]
      have h1 := mul_le_of_le_one_left (ArithmeticFunction.vonMangoldt_nonneg (n := n)) (χ.norm_le_one n)
      have h2 := Real.rpow_le_rpow_of_exponent_le hn1 hs
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
        (div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) h2)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hpt hsum_dom).trans tsum_vonMangoldt_div_five_quarters_le)
theorem norm_logDeriv_LFunction_neg_quarter_le {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) (y : ℝ) :
    DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I) ≠ 0 ∧
    ‖deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      Real.log (f : ℝ) + 90 + 5 * Real.log (5 + |y|) := by
  set s : ℂ := (-1 / 4 : ℂ) + (y : ℂ) * I
  have hs_re : s.re = -1 / 4 := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hs_ne0 : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; rw [hs_re] at this; norm_num at this
  have hcomp_ne : DirichletCharacter.completedLFunction ψ s ≠ 0 := fun h0 => by
    have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp h0).1
    linarith
  have hf1 : f ≠ 1 := fun h1 => hψ (by subst h1; exact Subsingleton.elim _ _)
  have hg_ne : DirichletCharacter.gammaFactor ψ s ≠ 0 :=
    gammaFactor_ne_zero_of_re_ge_neg_half ψ (by linarith) hs_ne0
  have hL_ne : DirichletCharacter.LFunction ψ s ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1)]
    exact div_ne_zero hcomp_ne hg_ne
  refine ⟨hL_ne, ?_⟩
  have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hcomp_ne
  have hld_s := completedLFunction_logDeriv_eq_of_re_ge_neg_half ψ hψ (by linarith) hs_ne0 hL_ne
  have h1s_re : (1 - s).re = 5 / 4 := by simp [s]; norm_num
  have h1s_im : (1 - s).im = -y := by simp [s]
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hL_1s_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by linarith)
  have hld_1s := completedLFunction_logDeriv_eq_right' ψ⁻¹ hψinv (by linarith) hL_1s_ne
  have hsolve : deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
      -((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s) +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s) := by
    linear_combination -hfe - hld_s - hld_1s
  rw [hsolve, norm_neg]
  have h1 := norm_logDeriv_LFunction_five_quarters_le ψ⁻¹ (s := 1 - s) (by linarith)
  have h2 := norm_logDeriv_gammaFactor_le_log ψ⁻¹ (s := 1 - s) (by linarith)
  have hns_1s : 2 + ‖1 - s‖ ≤ 5 + |y| := by
    have hnorm := Complex.norm_le_abs_re_add_abs_im (1 - s)
    rw [h1s_re, h1s_im, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at hnorm
    linarith
  have hlog2 := Real.log_le_log (by positivity) hns_1s
  have h3 := norm_logDeriv_gammaFactor_neg_quarter_le ψ (s := s) (by linarith) (by linarith) hs_ne0
  rw [hs_im] at h3
  have hs_norm_ge : 1 / 4 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    rw [hs_re, abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)] at this; linarith
  have hinv_s : 1 / ‖s‖ ≤ 4 := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hs_ne0)]; linarith
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hnorm_logf : ‖(Real.log (f : ℝ) : ℂ)‖ = Real.log (f : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
  have ht1 := norm_add_le
    ((Real.log (f : ℝ) : ℂ) +
      deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s) +
      deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    (deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s)
  have ht2 := norm_add_le
    ((Real.log (f : ℝ) : ℂ) +
      deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s))
    (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
  have ht3 := norm_add_le (Real.log (f : ℝ) : ℂ)
    (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s))
  linarith
private lemma integral_rpow_neg_three_halves_Icc_le_two {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in (1 : ℝ)..T, y ^ (-(3 / 2 : ℝ)) ≤ 2 := by
  have hder : ∀ y ∈ Set.uIcc (1 : ℝ) T,
      HasDerivAt (fun t : ℝ => -2 * t ^ (-(1 / 2 : ℝ))) (y ^ (-(3 / 2 : ℝ))) y := fun y hy => by
    rw [Set.uIcc_of_le hT] at hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * y ^ (-(1 / 2 : ℝ) - 1)) y := by
      simpa using (hasDerivAt_id y).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hy_pos.ne')
    refine (h1.const_mul (-2)).congr_deriv ?_
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hcont : ContinuousOn (fun y : ℝ => y ^ (-(3 / 2 : ℝ))) (Set.uIcc 1 T) :=
    continuousOn_id.rpow_const fun y hy => Or.inl (by
      rw [Set.uIcc_of_le hT] at hy; dsimp only [id]; linarith [hy.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  simp only [Real.one_rpow]
  have hnn : 0 ≤ T ^ (-(1 / 2 : ℝ)) := by positivity
  linarith
private lemma integral_log_add_five_div_one_add_sq_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in -T..T, Real.log (5 + |y|) / (1 + y ^ 2) ≤ 20 := by
  have hlog_pt : ∀ y : ℝ, Real.log (5 + |y|) ≤ 2 + 2 * Real.sqrt |y| := fun y => by
    have h5 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      linarith
    have h1 : 5 + |y| ≤ 5 * (1 + |y|) := by linarith [abs_nonneg y]
    have h2 : Real.log (5 + |y|) ≤ Real.log 5 + Real.log (1 + |y|) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log (1 + |y|) ≤ 2 * Real.sqrt |y| := by
      have hsq_pos : 0 < Real.sqrt (1 + |y|) := Real.sqrt_pos.mpr (by positivity)
      have hsq : Real.log (1 + |y|) = 2 * Real.log (Real.sqrt (1 + |y|)) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have hle1 := Real.log_le_sub_one_of_pos hsq_pos
      have hle2 : Real.sqrt (1 + |y|) ≤ 1 + Real.sqrt |y| := by
        have hsq_le : Real.sqrt (1 + |y|) ^ 2 ≤ (1 + Real.sqrt |y|) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith [Real.sq_sqrt (abs_nonneg y), Real.sqrt_nonneg |y|]
        exact le_of_sq_le_sq hsq_le (by positivity)
      linarith
    linarith
  have hden_ne : ∀ y : ℝ, (1 : ℝ) + y ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => (1 : ℝ) + y ^ 2) := continuous_const.add (continuous_pow 2)
  have hcont_lhs : Continuous (fun y : ℝ => Real.log (5 + |y|) / (1 + y ^ 2)) :=
    (Continuous.log (f := fun y : ℝ => 5 + |y|) (continuous_const.add continuous_abs)
      (fun y => by positivity)).div hcont_den hden_ne
  have hcont_rhs : Continuous (fun y : ℝ => (2 + 2 * Real.sqrt |y|) / (1 + y ^ 2)) :=
    (continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs))).div
      hcont_den hden_ne
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun y _ =>
      div_le_div_of_nonneg_right (hlog_pt y) (by positivity)
  have hcont1 : Continuous (fun y : ℝ => (2 : ℝ) / (1 + y ^ 2)) := continuous_const.div hcont_den hden_ne
  have hcont2 : Continuous (fun y : ℝ => 2 * Real.sqrt |y| / (1 + y ^ 2)) :=
    (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)).div hcont_den hden_ne
  have hsplit_add : ∫ y : ℝ in -T..T, (2 + 2 * Real.sqrt |y|) / (1 + y ^ 2) =
      (∫ y : ℝ in -T..T, (2 : ℝ) / (1 + y ^ 2)) + ∫ y : ℝ in -T..T, 2 * Real.sqrt |y| / (1 + y ^ 2) := by
    rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have hint1 : ∫ y : ℝ in -T..T, (2 : ℝ) / (1 + y ^ 2) ≤ 2 * Real.pi := by
    have h := integral_inv_sq_add_le_pi_div (R := 1) (by norm_num) 0 T
    simp only [one_pow, sub_zero, div_one] at h
    have hmul : ∫ y : ℝ in -T..T, (2 : ℝ) / (1 + y ^ 2) = 2 * ∫ y : ℝ in -T..T, 1 / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    linarith
  have hint2 : ∫ y : ℝ in -T..T, 2 * Real.sqrt |y| / (1 + y ^ 2) ≤ 12 := by
    have hpos_int : ∫ y : ℝ in (0 : ℝ)..T, Real.sqrt y / (1 + y ^ 2) ≤ 3 := by
      have hcont_p : Continuous (fun y : ℝ => Real.sqrt y / (1 + y ^ 2)) :=
        Real.continuous_sqrt.div hcont_den hden_ne
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_p.intervalIntegrable 0 1) (hcont_p.intervalIntegrable 1 T)]
      have h01 : ∫ y : ℝ in (0 : ℝ)..1, Real.sqrt y / (1 + y ^ 2) ≤ 1 := by
        have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
          (hcont_p.intervalIntegrable 0 1) intervalIntegrable_const fun y hy => by
            have hsq : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy.2
            exact (div_le_one (by positivity : 0 < 1 + y ^ 2)).mpr (by nlinarith [sq_nonneg y])
        simpa using h
      have h1T : ∫ y : ℝ in (1 : ℝ)..T, Real.sqrt y / (1 + y ^ 2) ≤ 2 := by
        have hrp := integral_rpow_neg_three_halves_Icc_le_two hT
        have hcont_r : ContinuousOn (fun y : ℝ => y ^ (-(3 / 2 : ℝ))) (Set.uIcc 1 T) :=
          continuousOn_id.rpow_const fun y hy => Or.inl (by
            rw [Set.uIcc_of_le hT] at hy; dsimp only [id]; linarith [hy.1])
        have h := intervalIntegral.integral_mono_on (μ := volume) hT
          (hcont_p.intervalIntegrable 1 T) hcont_r.intervalIntegrable fun y hy => by
            have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
            have hrw : Real.sqrt y / y ^ 2 = y ^ (-(3 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, show y ^ 2 = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hy_pos]
              congr 1; norm_num
            rw [← hrw]
            exact div_le_div_of_nonneg_left (Real.sqrt_nonneg y) (by positivity) (by linarith)
        linarith
      linarith
    have hsplit_sym : ∫ y : ℝ in -T..T, 2 * Real.sqrt |y| / (1 + y ^ 2) =
        (∫ y : ℝ in -T..(0 : ℝ), 2 * Real.sqrt |y| / (1 + y ^ 2)) +
        ∫ y : ℝ in (0 : ℝ)..T, 2 * Real.sqrt |y| / (1 + y ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont2.intervalIntegrable (-T) 0) (hcont2.intervalIntegrable 0 T)).symm
    have hneg_eq : ∫ y : ℝ in -T..(0 : ℝ), 2 * Real.sqrt |y| / (1 + y ^ 2) =
        ∫ y : ℝ in (0 : ℝ)..T, 2 * Real.sqrt |y| / (1 + y ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
        (fun y : ℝ => 2 * Real.sqrt |y| / (1 + y ^ 2))
      simpa [abs_neg, neg_sq] using h.symm
    have hpos_eq : ∫ y : ℝ in (0 : ℝ)..T, 2 * Real.sqrt |y| / (1 + y ^ 2) =
        2 * ∫ y : ℝ in (0 : ℝ)..T, Real.sqrt y / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [abs_of_nonneg hy.1]; ring
    rw [hsplit_sym, hneg_eq, hpos_eq]; linarith
  have hpi : Real.pi < 4 := Real.pi_lt_four
  linarith
private lemma left_edge_bound_ordQuad_LFunction {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {x T' : ℝ} (hx : 0 < x) (hT' : 1 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
        (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      (Real.log (f : ℝ) + 70) * x ^ (-(1 / 4 : ℝ)) := by
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (-(1 / 4 : ℝ)) *
          ((Real.log (f : ℝ) + 90) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := fun y _ => by
    rw [norm_mul, norm_neg, norm_ordQuadWeight hx]
    have hre : ((-1 / 4 : ℂ) + (y : ℂ) * I).re = -(1 / 4 : ℝ) := by simp; norm_num
    have him : ((-1 / 4 : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre]
    have hld := (norm_logDeriv_LFunction_neg_quarter_le ψ hprim hψ hPrimLine y).2
    have hm := norm_ordMellinQuad_le_of_re_ge (s := (-1 / 4 : ℂ) + (y : ℂ) * I) (by simp)
    rw [him] at hm
    have hmul := mul_le_mul hld hm (norm_nonneg _)
      (by have : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
          have : 0 ≤ Real.log (5 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
          linarith)
    calc ‖deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          (‖ordMellinQuad ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (-(1 / 4 : ℝ)))
        = (‖deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          ‖ordMellinQuad ((-1 / 4 : ℂ) + (y : ℂ) * I)‖) * x ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ ((Real.log (f : ℝ) + 90 + 5 * Real.log (5 + |y|)) * (1 / (1 + y ^ 2))) * x ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = x ^ (-(1 / 4 : ℝ)) *
          ((Real.log (f : ℝ) + 90) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := by ring
  have hden_ne : ∀ y : ℝ, (1 : ℝ) + y ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => (1 : ℝ) + y ^ 2) := continuous_const.add (continuous_pow 2)
  have hcont_rhs1 : Continuous (fun y : ℝ => (Real.log (f : ℝ) + 90) / (1 + y ^ 2)) :=
    continuous_const.div hcont_den hden_ne
  have hcont_rhs2 : Continuous (fun y : ℝ => 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) :=
    continuous_const.mul ((Continuous.log (f := fun y : ℝ => 5 + |y|)
      (continuous_const.add continuous_abs) (fun y => by positivity)).div hcont_den hden_ne)
  have hcont_lhs : Continuous (fun y : ℝ =>
      (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (-1 / 4 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hL : Continuous (fun y : ℝ => DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      (DirichletCharacter.differentiable_LFunction hψ).continuous.comp hs
    have hdL : Continuous (fun y : ℝ => deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      ((DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn.comp_continuous
        hs (fun _ => Set.mem_univ _)
    have hw : Continuous (fun y : ℝ => ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (differentiableAt_ordQuadWeight hx (by simp; norm_num)).continuousAt.comp hs.continuousAt
    exact ((hdL.div hL fun y => (norm_logDeriv_LFunction_neg_quarter_le ψ hprim hψ hPrimLine y).1).neg).mul hw
  have hint_le : ‖∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y : ℝ in -T'..T', x ^ (-(1 / 4 : ℝ)) *
        ((Real.log (f : ℝ) + 90) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T' ≤ T')).trans ?_
    exact intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T' ≤ T')
      (hcont_lhs.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hcont_rhs1.add hcont_rhs2)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont_rhs1.intervalIntegrable _ _) (hcont_rhs2.intervalIntegrable _ _)] at hint_le
  have h1 : ∫ y : ℝ in -T'..T', (Real.log (f : ℝ) + 90) / (1 + y ^ 2) ≤ (Real.log (f : ℝ) + 90) * Real.pi := by
    have h := integral_inv_sq_add_le_pi_div (R := 1) (by norm_num) 0 T'
    simp only [one_pow, sub_zero, div_one] at h
    have heq : ∫ y : ℝ in -T'..T', (Real.log (f : ℝ) + 90) / (1 + y ^ 2) =
        (Real.log (f : ℝ) + 90) * ∫ y : ℝ in -T'..T', 1 / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [heq]
    have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
    exact mul_le_mul_of_nonneg_left h (by linarith)
  have h2 : ∫ y : ℝ in -T'..T', 5 * (Real.log (5 + |y|) / (1 + y ^ 2)) ≤ 100 := by
    rw [intervalIntegral.integral_const_mul]
    linarith [integral_log_add_five_div_one_add_sq_le hT']
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have h100_div : (100 : ℝ) / (2 * Real.pi) ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (x ^ (-(1 / 4 : ℝ)) * ((Real.log (f : ℝ) + 90) * Real.pi + 100)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
    _ = ((Real.log (f : ℝ) + 90) / 2 + 100 / (2 * Real.pi)) * x ^ (-(1 / 4 : ℝ)) := by
        field_simp [Real.pi_pos.ne']
    _ ≤ (Real.log (f : ℝ) + 70) * x ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
lemma horizontal_LFunction_neg_quarter_bound {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s hs0 hs1 hz => hPrimLine f ψ hprim s hs0 hs1 hz
  obtain ⟨T', hT1, hT2, hhor⟩ := exists_good_shift_height_LFunction ψ hψ hLine (T := (M : ℝ)) (by exact_mod_cast hM)
  refine ⟨T', hT1, hT2, fun xr yr hxr1 hxr2 hyr => ?_⟩
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hlogM_ge1 : 1 ≤ Real.log (680 * ((M : ℝ) + 3)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  by_cases hxr_ge : 1 / 4 ≤ xr
  · obtain ⟨hne, hbd⟩ := hhor xr yr hxr_ge hxr2 hyr
    refine ⟨hne, hbd.trans ?_⟩
    nlinarith [sq_nonneg (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)))]
  · push Not at hxr_ge
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos (by linarith)
      · rw [abs_neg]; exact abs_of_pos (by linarith)
    have hz_ne0 : z ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hf1 : f ≠ 1 := fun h1 => hψ (by subst h1; exact Subsingleton.elim _ _)
    have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ

    set w : ℂ := ((1 - xr : ℝ) : ℂ) + (yr : ℂ) * I
    have hw_conj : starRingEnd ℂ (1 - z) = w := by apply Complex.ext <;> simp [z, w]
    have hw_info := hhor (1 - xr) yr (by linarith) (by linarith) hyr
    have hL_1z_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - z) ≠ 0 := by
      rw [LFunction_inv_eq_conj ψ hψ (1 - z), hw_conj]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hw_info.1
    have hcomp_1z_ne : DirichletCharacter.completedLFunction ψ⁻¹ (1 - z) ≠ 0 := by
      intro h0
      have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - z) (Or.inr hf1)
      rw [h0, zero_div] at h1; exact hL_1z_ne h1
    have hcomp_z_ne : DirichletCharacter.completedLFunction ψ z ≠ 0 := by
      have hfe := hprim.completedLFunction_one_sub (1 - z)
      rw [show (1 : ℂ) - (1 - z) = z by ring] at hfe
      rw [hfe]
      have hfpow_ne : (f : ℂ) ^ ((1 - z) - 1 / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]; exact fun h => (Nat.cast_ne_zero.mpr (NeZero.ne f)) h.1
      have hrne : DirichletCharacter.rootNumber ψ ≠ 0 := by
        have hcomp2 : DirichletCharacter.completedLFunction ψ 2 ≠ 0 := fun h0 => by
          have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine 2).mp h0).1; norm_num at this
        have hfe2 := hprim.completedLFunction_one_sub (-1 : ℂ)
        rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe2
        intro hr0; rw [hr0, mul_zero, zero_mul] at hfe2; exact hcomp2 hfe2
      exact mul_ne_zero (mul_ne_zero hfpow_ne hrne) hcomp_1z_ne
    have hg_z_ne : DirichletCharacter.gammaFactor ψ z ≠ 0 :=
      gammaFactor_ne_zero_of_re_ge_neg_half ψ (by simp [z]; linarith) hz_ne0
    have hL_z_ne : DirichletCharacter.LFunction ψ z ≠ 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ z (Or.inr hf1)]
      exact div_ne_zero hcomp_z_ne hg_z_ne
    refine ⟨hL_z_ne, ?_⟩
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hcomp_z_ne
    have hld_z := completedLFunction_logDeriv_eq_of_re_ge_neg_half ψ hψ (by simp [z]; linarith) hz_ne0 hL_z_ne
    have hld_1z := completedLFunction_logDeriv_eq_right' ψ⁻¹ hψinv (by simp [z]; linarith) hL_1z_ne
    have hsolve : deriv (DirichletCharacter.LFunction ψ) z / DirichletCharacter.LFunction ψ z =
        -((Real.log (f : ℝ) : ℂ) +
          deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z) +
          deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - z) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - z) +
          deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z) := by
      linear_combination -hfe - hld_z - hld_1z
    rw [hsolve, norm_neg]
    have h1 : ‖deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z)‖ ≤
        3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
      rw [logDeriv_LFunction_inv_eq_conj ψ hψ (1 - z), Complex.norm_conj, hw_conj]
      exact hw_info.2
    have h2 := norm_logDeriv_gammaFactor_le_log ψ⁻¹ (s := 1 - z) (by simp [z]; linarith)
    have h3 := norm_logDeriv_gammaFactor_neg_quarter_le ψ (s := z) (by simp [z]; linarith) (by simp [z]; linarith) hz_ne0
    have hns_1z : 2 + ‖1 - z‖ ≤ 680 * ((M : ℝ) + 3) := by
      have hn := Complex.norm_le_abs_re_add_abs_im (1 - z)
      have hr : |(1 - z).re| ≤ 5 / 4 := by simp [z]; rw [abs_le]; constructor <;> linarith
      have hi : |(1 - z).im| = T' := by simp [z, hyr_abs]
      linarith
    have hns_z : 5 + |z.im| ≤ 680 * ((M : ℝ) + 3) := by simp [z, hyr_abs]; linarith
    have hz_norm_ge2 : 2 ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z; simp [z, hyr_abs] at this; linarith
    have hinv_z : 1 / ‖z‖ ≤ 1 := by
      rw [div_le_one (norm_pos_iff.mpr hz_ne0)]; linarith
    have hlog2 := Real.log_le_log (by positivity) hns_1z
    have hlog3 := Real.log_le_log (by positivity) hns_z
    have hnorm_logf : ‖(Real.log (f : ℝ) : ℂ)‖ = Real.log (f : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
    set Lg : ℝ := Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))
    have hL1 : 1 ≤ Lg := by dsimp [Lg]; linarith
    have hL_le_sq : Lg ≤ Lg ^ 2 := by nlinarith
    have h1_le_sq : 1 ≤ Lg ^ 2 := by nlinarith
    have ht1 := norm_add_le
      ((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - z) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - z))
      (deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z)
    have ht2 := norm_add_le
      ((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z))
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - z) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - z))
    have ht3 := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z))
    linarith
private lemma horiz_diff_bound_ordQuad (g : ℂ → ℂ) (C : ℝ) {x T' : ℝ} {M : ℕ}
    (hx : 0 < x) (hM : 2 ≤ M) (hTM1 : (M : ℝ) ≤ T') (hC : 0 ≤ C)
    (hbd : ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      ‖g ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ C * (M : ℝ)) :
    ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) *
          ordQuadWeight x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (T' : ℂ) * I)) *
          ordQuadWeight x ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((7 / 4 : ℝ) * C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hnorm_fac : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hsingle : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (yr : ℂ) * I)) *
          ordQuadWeight x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        (7 / 4 : ℝ) * (C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / (M : ℝ)) := fun yr hyr => by
    have hyr_sq : (M : ℝ) ^ 2 ≤ 1 + yr ^ 2 := by
      rcases hyr with rfl | rfl <;> nlinarith
    have hpt : ∀ xr ∈ Set.uIoc (-1 / 4 : ℝ) (3 / 2),
        ‖(-g ((xr : ℂ) + (yr : ℂ) * I)) * ordQuadWeight x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / (M : ℝ) := fun xr hxr => by
      rw [Set.uIoc_of_le (by norm_num)] at hxr
      rw [norm_mul, norm_neg, norm_ordQuadWeight hx]
      have hre : ((xr : ℂ) + (yr : ℂ) * I).re = xr := by simp
      have him : ((xr : ℂ) + (yr : ℂ) * I).im = yr := by simp
      rw [hre]
      have hg := hbd xr yr hxr.1.le hxr.2 hyr
      have hm : ‖ordMellinQuad ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ 1 / (M : ℝ) ^ 2 := by
        have hm1 := norm_ordMellinQuad_le_of_re_ge (s := (xr : ℂ) + (yr : ℂ) * I) (by rw [hre]; linarith [hxr.1])
        rw [him] at hm1
        exact hm1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hyr_sq)
      have hx_le : x ^ xr ≤ max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) := by
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 hxr.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith [hxr.1])).trans (le_max_left _ _)
      have hprod : ‖ordMellinQuad ((xr : ℂ) + (yr : ℂ) * I)‖ * x ^ xr ≤
          (1 / (M : ℝ) ^ 2) * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) :=
        mul_le_mul hm hx_le (by positivity) (by positivity)
      calc ‖g ((xr : ℂ) + (yr : ℂ) * I)‖ * (‖ordMellinQuad ((xr : ℂ) + (yr : ℂ) * I)‖ * x ^ xr)
          ≤ (C * (M : ℝ)) * ((1 / (M : ℝ) ^ 2) * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ))) :=
            mul_le_mul hg hprod (by positivity) (by positivity)
        _ = C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / (M : ℝ) := by
            field_simp [hM_pos.ne']
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |(3 / 2 : ℝ) - (-1 / 4)| = 7 / 4 by norm_num] at h
    exact h.trans_eq (by ring)
  rw [norm_mul, hnorm_fac]
  have htri := norm_sub_le
    (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) *
      ordQuadWeight x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I))
    (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (T' : ℂ) * I)) *
      ordQuadWeight x ((xr : ℂ) + (T' : ℂ) * I))
  have h1 := hsingle (-T') (Or.inr rfl)
  have h2 := hsingle T' (Or.inl rfl)
  calc (1 / (2 * Real.pi)) * ‖_‖
      ≤ (1 / (2 * Real.pi)) * (2 * ((7 / 4 : ℝ) * (C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / (M : ℝ)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((7 / 4 : ℝ) * C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ) := by ring
lemma ordQuad_LFunction_pole_at_zero_even {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    (heven : ψ (-1) = 1) {x : ℝ} (hx : 0 < x) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) *
          ordQuadWeight x s = (-(1 / 2 : ℂ)) / (s - 0) + g s := by
  have hf1 : f ≠ 1 := fun h1 => hψ (by subst h1; exact Subsingleton.elim _ _)
  let H : ℂ → ℂ := fun w => DirichletCharacter.completedLFunction ψ w / (2 * (Real.pi : ℂ) * Complex.Gammaℝ (w + 2))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hG2_ne : Complex.Gammaℝ ((0 : ℂ) + 2) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
  have hH_an : AnalyticAt ℂ H 0 := by
    have hcomp_an : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ) 0 :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ 0 (Set.mem_univ 0)
    have hG_an : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) 0 :=
      (analyticAt_Gammaℝ (by simp)).comp (analyticAt_id.add analyticAt_const)
    exact hcomp_an.div (analyticAt_const.mul hG_an) (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hG2_ne)
  have hH0_ne : H 0 ≠ 0 := by
    dsimp [H]
    have hcomp0_ne : DirichletCharacter.completedLFunction ψ 0 ≠ 0 := fun h0 => by
      have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine 0).mp h0).1; simp at this
    exact div_ne_zero hcomp0_ne (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hG2_ne)
  have heven' : ψ.Even := heven
  have hld_L : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      deriv (DirichletCharacter.LFunction ψ) w / DirichletCharacter.LFunction ψ w =
        (1 : ℂ) / (w - 0) + deriv H w / H w := by
    have hopen_an : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ H w ∧ H w ≠ 0 :=
      (hH_an.eventually_analyticAt).and (hH_an.continuousAt.eventually_ne hH0_ne)
    have hopen_L : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        DirichletCharacter.LFunction ψ =ᶠ[𝓝 w] fun u : ℂ => u * H u := by
      have hU1 : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hU : IsOpen ({w : ℂ | -1 < w.re} ∩ {w : ℂ | w ≠ 0}) := hU1.inter isOpen_ne
      filter_upwards [nhdsWithin_le_nhds (hU1.mem_nhds (show -1 < (0 : ℂ).re by simp)),
        self_mem_nhdsWithin] with w hw hw0
      filter_upwards [hU.mem_nhds ⟨hw, hw0⟩] with u ⟨hu, hu0⟩
      have hu' : -1 < u.re := hu
      have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ u (Or.inr hf1)
      have hg : DirichletCharacter.gammaFactor ψ u = Complex.Gammaℝ u := heven'.gammaFactor_def u
      rw [h1, hg, Gammaℝ_eq_mul_add_two hu0]
      dsimp [H]
      have hGu : Complex.Gammaℝ (u + 2) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
      field_simp [hu0, hpi_ne, hGu]
    filter_upwards [nhdsWithin_le_nhds hopen_an, hopen_L, self_mem_nhdsWithin] with w ⟨hHan, hHne⟩ hloc hw0
    have hw0' : w ≠ 0 := hw0
    change logDeriv (DirichletCharacter.LFunction ψ) w = _
    have heq_ld : logDeriv (DirichletCharacter.LFunction ψ) w = logDeriv (fun u : ℂ => u * H u) w := by
      simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
    rw [heq_ld, logDeriv_fun_mul (f := fun u : ℂ => u) (g := H) w hw0' hHne differentiableAt_id hHan.differentiableAt]
    simp [logDeriv_apply]
  have hg0_an : AnalyticAt ℂ (fun w => deriv H w / H w) 0 := hH_an.deriv.div hH_an hH0_ne
  have hW_an : AnalyticAt ℂ (ordQuadWeight x) 0 := analyticAt_ordQuadWeight hx (by simp)
  obtain ⟨G, hG_an, hG_ev⟩ := neg_mul_eq_residue_div_add_analytic hg0_an hW_an hld_L
  refine ⟨G, hG_an, hG_ev.mono fun s hs => ?_⟩
  rw [ordQuadWeight_zero x, one_mul] at hs
  exact hs
private lemma tendsto_const_div_nat_zero' (C : ℝ) :
    Tendsto (fun M : ℕ => C / (M : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
theorem norm_smoothedPsiChar_ordQuad_le_zeroSum {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) ∧
      ‖smoothedPsiChar ordQuadKernel x ψ‖ ≤
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) *
          Real.sqrt x +
        (if ψ (-1) = 1 then (1 / 2 : ℝ) else 0) +
        (Real.log (f : ℝ) + 70) * x ^ (-(1 / 4 : ℝ)) + ε := by
  classical
  have hf1 : f ≠ 1 := fun h1 => hψ (by subst h1; exact Subsingleton.elim _ _)
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  let FL : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) * ordQuadWeight x s
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 :=
    fun M hM => horizontal_LFunction_neg_quarter_bound ψ hprim hψ hPrimLine hM
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hFL_int : Integrable (fun y : ℝ => FL ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have h1 := integrable_LSeries_ordQuadWeight ((fun n : ℕ => ψ n) * (fun n : ℕ => (Λ n : ℂ)))
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ (by simp; norm_num)) hx
    refine h1.congr (Eventually.of_forall fun y => ?_)
    have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    dsimp [FL]; rw [LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction ψ hre]
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -Tseq M..Tseq M, FL ((3 / 2 : ℂ) + (y : ℂ) * I)‖)
      atTop (𝓝 ‖smoothedPsiChar ordQuadKernel x ψ‖) := by
    have hv := smoothedPsiChar_ordQuad_eq_vertical_integral ψ hx
    have ht := ((intervalIntegral_tendsto_integral hFL_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).norm
    rwa [← hv] at ht
  set C_hor : ℝ := 3050 * (Real.log (f : ℝ) + 16) ^ 2
  let errSeq : ℕ → ℝ := fun M =>
    ((7 / 4 : ℝ) * C_hor * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ)
  have htend_err : Tendsto errSeq atTop (𝓝 0) := by
    dsimp [errSeq]; exact tendsto_const_div_nat_zero' _
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htend_V1) (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htend_err) (ε / 2) (by linarith)
  set M : ℕ := max 2 (max M₁ M₂)
  have hM : 2 ≤ M := le_max_left _ _
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_ge2 : 2 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  have hV1_close : ‖smoothedPsiChar ordQuadKernel x ψ‖ ≤
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((3 / 2 : ℂ) + (y : ℂ) * I)‖ + ε / 2 := by
    have h := hM₁ M (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have herr_small : errSeq M ≤ ε / 2 := by
    have h := hM₂ M (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [errSeq, C_hor]; positivity)] at h
    exact h.le

  let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := fun n ρ hb hz => by
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ DirichletCharacter.LFunction ψ ρ = 0)
  have hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 := fun ρ hρ => by
    have h := (Finset.mem_filter.mp hρ).2; exact ⟨h.1, h.2.2.2⟩
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (-1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 0 ∧
        DirichletCharacter.LFunction ψ ρ = 0) := fun ρ => by
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      have hne0 : ρ ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
      exact ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1, hne0, h.2.2.2⟩
    · rintro ⟨hre1, _, him1, him2, hne0, hz⟩
      have hre_pos : 0 < ρ.re := by
        by_contra hnp
        have hcomp_ne : DirichletCharacter.completedLFunction ψ ρ ≠ 0 := fun h0 => by
          have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp h0).1; linarith
        have hg_ne := gammaFactor_ne_zero_of_re_ge_neg_half ψ (by linarith) hne0
        have hL_ne : DirichletCharacter.LFunction ψ ρ ≠ 0 := by
          rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ ρ (Or.inr hf1)]
          exact div_ne_zero hcomp_ne hg_ne
        exact hL_ne hz
      have hre_lt1 : ρ.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp hge1) hz
      have hhalf : ρ.re = 1 / 2 := hPrimLine f ψ hprim ρ hre_pos hre_lt1 hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩, hhalf, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          have hgtZ : -(M : ℤ) - 2 < Int.floor ρ.im := by exact_mod_cast this
          omega
        · have : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
          have hltZ : Int.floor ρ.im < (M : ℤ) + 1 := by exact_mod_cast this
          omega
      · refine hZ_strip_mem (Int.floor ρ.im) ρ ?_ hz
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have hre_sub : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -(3 / 2 : ℝ) := by
          simp [hhalf]; norm_num
        have him_sub : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp only [sub_im, add_im, Complex.im_ofNat, zero_add, mul_im, ofReal_re, I_im, mul_one,
            ofReal_im, I_re, mul_zero, add_zero]
          have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
          rw [abs_le]; constructor <;> linarith
        have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre_sub]
          have : ((ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            nlinarith [abs_le.mp him_sub]
          nlinarith
        exact le_of_sq_le_sq hsq (by norm_num)
  have h0_notS : (0 : ℂ) ∉ S_zeros := fun h => ((hS_iff 0).mp h).2.2.2.2.1 rfl
  let S_poles : Finset ℂ := if ψ (-1) = 1 then insert 0 S_zeros else S_zeros
  let res : ℂ → ℂ := fun p =>
    if p = 0 then -(1 / 2 : ℂ)
    else -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * ordQuadWeight x p)
  have hrect_ne0 : ∀ s ∈ (Set.Icc (-1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      DirichletCharacter.LFunction ψ s ≠ 0 := by
    rintro s ⟨hsR, hsP⟩ h0
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
    · have hq := (norm_logDeriv_LFunction_neg_quarter_le ψ hprim hψ hPrimLine s.im).1
      have hs14 : ((-1 / 4 : ℂ) + (s.im : ℂ) * I) = s := by
        apply Complex.ext <;> simp [← hxeq1]
      rw [hs14] at hq; exact hq h0
    · rcases eq_or_lt_of_le hx2' with hxeq2 | hxlt2
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by linarith) h0
      · rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
        · have hh := (hTM_hor s.re (-T') hx1' hx2' (Or.inr rfl)).1
          have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by apply Complex.ext <;> simp [← hyeq1]
          rw [hs_bot] at hh; exact hh h0
        · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
          · have hh := (hTM_hor s.re T' hx1' hx2' (Or.inl rfl)).1
            have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by apply Complex.ext <;> simp [hyeq2]
            rw [hs_top] at hh; exact hh h0
          · by_cases hs0 : s = 0
            · subst hs0
              rcases ψ.even_or_odd with hev | hodd
              · have hev' : ψ (-1) = 1 := hev
                exact hsP (by simp [S_poles, hev'])
              · have hcomp0 : DirichletCharacter.completedLFunction ψ 0 ≠ 0 := fun hc => by
                  have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine 0).mp hc).1; simp at this
                have hg0 : DirichletCharacter.gammaFactor ψ 0 ≠ 0 := by
                  rw [hodd.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
                have hL0 : DirichletCharacter.LFunction ψ 0 ≠ 0 := by
                  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ 0 (Or.inr hf1)]
                  exact div_ne_zero hcomp0 hg0
                exact hL0 h0
            · have hsZ : s ∈ S_zeros := (hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, hs0, h0⟩
              exact hsP (by dsimp [S_poles]; split_ifs <;> simp [hsZ])
  have hFL_diff : DifferentiableOn ℂ FL
      ((Set.Icc (-1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := fun s hs => by
    have hne0 := hrect_ne0 s hs
    have hs_re : -1 < s.re := by
      have hmem := hs.1; rw [mem_reProdIm, Set.mem_Icc] at hmem; linarith [hmem.1.1]
    have hanL : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) s :=
      (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ s (Set.mem_univ s)
    exact (((hanL.deriv.differentiableAt.fun_div hanL.differentiableAt hne0).fun_neg).fun_mul
      (differentiableAt_ordQuadWeight hx hs_re)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FL s = res p / (s - p) + g s := fun p hp => by
    by_cases hp0 : p = 0
    · subst hp0
      have hev : ψ (-1) = 1 := by
        by_contra hne
        simp only [S_poles, hne, ↓reduceIte] at hp
        exact h0_notS hp
      obtain ⟨g, hg, hgev⟩ := ordQuad_LFunction_pole_at_zero_even ψ hprim hψ hPrimLine hev hx
      refine ⟨g, hg, hgev.mono fun s hs => ?_⟩
      simpa [FL, res] using hs
    · have hpZ : p ∈ S_zeros := by
        dsimp [S_poles] at hp; split_ifs at hp
        · exact (Finset.mem_insert.mp hp).resolve_left hp0
        · exact hp
      have hp_re : -1 < p.re := by linarith [(hS_crit p hpZ).1]
      have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) Set.univ :=
        (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := fun hev => by
        have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (Set.mem_univ p) hev (Set.mem_univ 2)
        have hL2 : DirichletCharacter.LFunction ψ 2 ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num)
        exact hL2 hzero2
      obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p (hanL p (Set.mem_univ p)) hnot_zero
      obtain ⟨G, hG, hev⟩ := neg_mul_eq_residue_div_add_analytic hg₀ (analyticAt_ordQuadWeight hx hp_re)
        (hld.mono fun _ hs => hs.2)
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      simpa [FL, res, hp0] using hs
  have hres_eq := residue_rectangle_simple_poles FL (-1 / 4) (3 / 2) (-T') T' S_poles res
    (by norm_num) (by linarith)
    (fun p hp => by
      dsimp [S_poles] at hp; split_ifs at hp
      · rcases Finset.mem_insert.mp hp with rfl | hpZ
        · exact ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
        · rcases (hS_iff p).mp hpZ with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩
      · rcases (hS_iff p).mp hp with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hFL_diff hpoles
  have hshift := contour_vertical_shift_identity (-1 / 4) (3 / 2) (-T') T' FL
    (∑ p ∈ S_poles, res p) hres_eq
  have hR_bound : ‖∑ p ∈ S_poles, res p‖ ≤
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) *
        Real.sqrt x + (if ψ (-1) = 1 then (1 / 2 : ℝ) else 0) := by
    have hsumZ : ‖∑ ρ ∈ S_zeros, res ρ‖ ≤
        (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) *
          Real.sqrt x := by
      calc ‖∑ ρ ∈ S_zeros, res ρ‖
          ≤ ∑ ρ ∈ S_zeros, ‖res ρ‖ := norm_sum_le _ _
        _ = (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) *
              Real.sqrt x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ hρ => ?_
            have hne0 : ρ ≠ 0 := ((hS_iff ρ).mp hρ).2.2.2.2.1
            dsimp [res]; simp only [hne0, ↓reduceIte]
            rw [norm_neg, norm_mul, Complex.norm_natCast, norm_ordQuadWeight hx, norm_ordMellinQuad_eq,
              (hS_crit ρ hρ).1, ← Real.sqrt_eq_rpow]
            ring
    dsimp [S_poles]
    split_ifs with hev
    · rw [Finset.sum_insert h0_notS]
      have h0_norm : ‖res 0‖ = 1 / 2 := by simp [res]
      have htri := norm_add_le (res 0) (∑ ρ ∈ S_zeros, res ρ)
      linarith
    · linarith
  have hV0_bound := left_edge_bound_ordQuad_LFunction ψ hprim hψ hPrimLine hx (by linarith : 1 ≤ T')
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    have hsq_le : (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 ≤
        (Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ) := by
      have h680 : Real.log 680 ≤ 8 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h8 := pow_le_pow_left₀ (by norm_num) h1 8
        rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * 1 = 8 by norm_num] at h8
        have : (680 : ℝ) ≤ (27 / 10 : ℝ) ^ (8 : ℕ) := by norm_num
        linarith
      have hM3 : Real.log ((M : ℝ) + 3) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < ((M : ℝ) + 3) ^ (1 / 4 : ℝ) by positivity)
        rw [Real.log_rpow (by positivity)] at h1
        have h2 : ((M : ℝ) + 3) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
          have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
            have : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            rw [this]
          exact (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans_eq h16
        linarith
      have hMq1 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
      have hL : Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) ≤
          (Real.log (f : ℝ) + 16) * (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        have : Real.log (f : ℝ) ≤ Real.log (f : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) :=
          le_mul_of_one_le_right hlogf_nn hMq1
        nlinarith
      have hlog_nn : 0 ≤ Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) := add_nonneg hlogf_nn (Real.log_nonneg (by linarith))
      have hsq1 := pow_le_pow_left₀ hlog_nn hL 2
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hsq1
      have hhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      exact hsq1.trans (mul_le_mul_of_nonneg_left hhalf (sq_nonneg _))
    dsimp [FL, errSeq, C_hor]
    refine horiz_diff_bound_ordQuad
      (fun s => deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)
      (3050 * (Real.log (f : ℝ) + 16) ^ 2) hx hM hTM1 (by positivity) fun xr yr hx1' hx2' hyr => ?_
    exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans
      (by calc 3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
            ≤ 3050 * ((Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ)) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
          _ = (3050 * (Real.log (f : ℝ) + 16) ^ 2) * (M : ℝ) := by ring)
  have hneg14_cast : (((-1 / 4 : ℝ) : ℂ)) = (-1 / 4 : ℂ) := by norm_num
  have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hneg14_cast, h32_cast] at hshift
  refine ⟨S_zeros, hS_crit, ?_⟩
  rw [hshift] at hV1_close
  have htri1 := norm_add_le
    ((∑ p ∈ S_poles, res p) +
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((-1 / 4 : ℂ) + (y : ℂ) * I))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I))))
  have htri2 := norm_add_le (∑ p ∈ S_poles, res p)
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((-1 / 4 : ℂ) + (y : ℂ) * I))
  dsimp [FL] at htri1 htri2 hV1_close hH_tot
  linarith
end
end BuchstabSwitchingK2.FiniteSlabs
end
namespace WeightedChenRows
open Finset ChenSections UpperBranchProof UpperBranchWeights UpperSupportProof UpperMassProof
open scoped Classical
noncomputable section
variable {ι : Type*}
def ap (A : Finset ι) (w : ι → ℝ) (f : ι → ℕ) (d : ℕ) : ℝ :=
  ∑ i ∈ A, if d ∣ f i then w i else 0
def sift (A : Finset ι) (w : ι → ℝ) (f : ι → ℕ) (z : ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ A.filter (fun i => q ∣ f i), w i *
    (if ∀ p ∈ eligiblePrimes 2 z, ¬p ∣ f i then 1 else 0)
def err (A : Finset ι) (w : ι → ℝ) (f : ι → ℕ) (W : ℝ) (d : ℕ) : ℝ :=
  |ap A w f d - W / d.totient|
theorem expand (A : Finset ι) (w : ι → ℝ) (f : ι → ℕ) (q : ℕ) (R : DivisorRow)
    (hc : ∀ d ∈ R.divisors, q.Coprime d) :
    (∑ i ∈ A.filter (fun i => q ∣ f i), w i * R.value (f i)) =
      ∑ d ∈ R.divisors, R.coefficient d * ap A w f (q*d) := by
  classical
  unfold DivisorRow.value divisorWeight
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  unfold ap
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have e : q*d ∣ f i ↔ q ∣ f i ∧ d ∣ f i :=
    ⟨fun h => ⟨(dvd_mul_right q d).trans h, (dvd_mul_left d q).trans h⟩,
     fun h => (hc d hd).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases a : q ∣ f i <;> by_cases b : d ∣ f i <;> simp [a,b,e,mul_comm]
def rowForm (q : ℕ) (R : DivisorRow) (g : ℕ → ℝ) : ℝ :=
  ∑ d ∈ R.divisors, R.coefficient d * g (q*d)
def signedForm (Q : Finset ℕ) (L : DivisorRow) (U : ℕ → DivisorRow) (g : ℕ → ℝ) : ℝ :=
  rowForm 1 L g - (∑ q ∈ Q, rowForm q (U q) g)/2
theorem expand_signed (A : Finset ι) (w : ι → ℝ) (f : ι → ℕ) (W : ℝ)
    (q : ℕ) (R : DivisorRow) (hc : ∀ d ∈ R.divisors, q.Coprime d) :
    (∑ i ∈ A.filter (fun i => q ∣ f i), w i * R.value (f i)) =
      W / q.totient * R.mass + rowForm q R (fun m => ap A w f m - W / m.totient) := by
  rw [expand A w f q R hc]
  unfold DivisorRow.mass rowForm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  dsimp only
  rw [density_column q d (hc d hd)]
  ring
theorem ordinary_signed (A : Finset ι) (w : ι → ℝ) (f : ι → ℕ) (W z : ℝ)
    (Q : Finset ℕ) (L : DivisorRow) (U : ℕ → DivisorRow)
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (hl : ∀ i ∈ A, L.value (f i) ≤ (if ∀ p ∈ eligiblePrimes 2 z, ¬p ∣ f i then 1 else 0))
    (hu : ∀ q ∈ Q, ∀ i ∈ A, q ∣ f i →
      (if ∀ p ∈ eligiblePrimes 2 z, ¬p ∣ f i then 1 else 0) ≤ (U q).value (f i))
    (hc : ∀ q ∈ Q, ∀ d ∈ (U q).divisors, q.Coprime d) :
    W * L.mass - (∑ q ∈ Q, W / q.totient * (U q).mass)/2 +
      signedForm Q L U (fun m => ap A w f m - W / m.totient) ≤
      sift A w f z 1 - (∑ q ∈ Q, sift A w f z q)/2 := by
  classical
  have hL := expand_signed A w f W 1 L (fun d _ => Nat.coprime_one_left d)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at hL
  have hlow : (∑ i ∈ A.filter (fun i => 1 ∣ f i), w i * L.value (f i)) ≤ sift A w f z 1 :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hl i (Finset.mem_filter.mp hi).1) (hw i (Finset.mem_filter.mp hi).1)
  rw [hL] at hlow
  have hup (q : ℕ) (hq : q ∈ Q) : sift A w f z q ≤
      W / q.totient * (U q).mass + rowForm q (U q) (fun m => ap A w f m - W / m.totient) := by
    rw [← expand_signed A w f W q (U q) (hc q hq)]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hu q hq i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
        (hw i (Finset.mem_filter.mp hi).1)
  have hsum := Finset.sum_le_sum hup
  rw [Finset.sum_add_distrib] at hsum
  unfold signedForm
  linarith only [hlow,hsum]
theorem rowForm_collect (q : ℕ) (R : DivisorRow) (M : Finset ℕ) (g : ℕ → ℝ)
    (hM : ∀ d ∈ R.divisors, q*d ∈ M) :
    rowForm q R g = ∑ m ∈ M, rowForm q R (fun n => if n = m then 1 else 0) * g m := by
  classical
  unfold rowForm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  symm
  rw [Finset.sum_eq_single (q*d)]
  · simp
  · intro m hm hne
    simp [Ne.symm hne]
  · exact fun h => False.elim (h (hM d hd))
theorem signedForm_collect (Q M : Finset ℕ) (L : DivisorRow) (U : ℕ → DivisorRow) (g : ℕ → ℝ)
    (hL : ∀ d ∈ L.divisors, d ∈ M) (hU : ∀ q ∈ Q, ∀ d ∈ (U q).divisors, q*d ∈ M) :
    signedForm Q L U g =
      ∑ m ∈ M, signedForm Q L U (fun n => if n = m then 1 else 0) * g m := by
  classical
  unfold signedForm
  rw [rowForm_collect 1 L M g (by simpa using hL)]
  have h := Finset.sum_congr (s₁ := Q) rfl (fun q hq => rowForm_collect q (U q) M g (hU q hq))
  rw [h, Finset.sum_comm (s := Q) (t := M), Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [sub_mul, div_mul_eq_mul_div, Finset.sum_mul]
namespace Folded
open DirichletCharacter ChenSections.PrimitiveCharacters ChenSections.TailConductor
def kernel {d : ℕ} (χ : DirichletCharacter ℂ d) (p : ℕ) : ℝ :=
  (star (χ (-2 : ZMod d)) * χ (p : ZMod d)).re
def column (A : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℝ :=
  ∑ p ∈ A, w p * kernel χ p
theorem kernel_bound {d : ℕ} (χ : DirichletCharacter ℂ d) (p : ℕ) :
    |kernel χ p| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (χ.norm_le_one _)
theorem all_conductors {d : ℕ} [NeZero d] (v : DirichletCharacter ℂ d → ℝ) :
    ∑ χ, v χ = ∑ r ∈ d.divisors, ∑ ξ ∈ primitiveFamily r, v (induce r d ξ) := by
  classical
  have fiber {r : ℕ} (hr : r ∣ d) :
      (primitiveFamily r).image (induce r d) = univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = r) := by
    ext χ
    constructor
    · intro h
      obtain ⟨ξ,hξ,rfl⟩ := mem_image.mp h
      have hp : ξ.IsPrimitive := (mem_filter.mp hξ).2
      exact mem_filter.mpr ⟨mem_univ _, by simpa [induce,hr,conductor_changeLevel] using (show ξ.conductor = r from hp)⟩
    · intro h
      have e := (mem_filter.mp h).2
      subst r
      refine mem_image.mpr ⟨χ.primitiveCharacter, mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩, ?_⟩
      simp [induce, χ.conductor_dvd_level, changeLevel_primitiveCharacter]
  calc
    _ = ∑ χ, ∑ r ∈ d.divisors, if χ.conductor = r then v χ else 0 := by
      apply sum_congr rfl
      intro χ _
      simp [Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne d⟩]
    _ = ∑ r ∈ d.divisors, ∑ χ, if χ.conductor = r then v χ else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      have hrd := Nat.dvd_of_mem_divisors hr
      rw [← sum_filter, ← fiber hrd, Finset.sum_image]
      intro χ _ ψ _ e
      apply changeLevel_injective hrd
      simpa [induce,hrd] using e
theorem weighted_projector (A : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} [NeZero d] (ho : Odd d) :
    ∑ χ : DirichletCharacter ℂ d, column A w χ =
      (d.totient : ℝ) * ap A w (fun p => p+2) d := by
  classical
  have hc : Nat.Coprime 2 d := (Nat.coprime_two_right.mpr ho).symm
  have hu : IsUnit (-2 : ZMod d) := by
    simpa using ((ZMod.isUnit_iff_coprime 2 d).mpr hc).neg
  have hk (p : ℕ) : (∑ χ : DirichletCharacter ℂ d, kernel χ p) =
      if d ∣ p+2 then (d.totient : ℝ) else 0 := by
    have hv (χ : DirichletCharacter ℂ d) : star (χ (-2 : ZMod d)) = χ (-2 : ZMod d)⁻¹ := by
      obtain ⟨u,hu'⟩ := hu
      rw [← hu', ← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    have he : (-2 : ZMod d) = (p : ZMod d) ↔ d ∣ p+2 := by
      have h := ZMod.intCast_eq_intCast_iff_dvd_sub (-2) (p : ℤ) d
      have ht : (-2 : ZMod d) = (p : ZMod d) ↔ (d : ℤ) ∣ ((p+2 : ℕ) : ℤ) := by simpa using h
      exact ht.trans Int.natCast_dvd_natCast
    simp only [kernel,hv,← Complex.re_sum,sum_char_inv_mul_char_eq ℂ hu, he]
    split_ifs <;> simp
  simp only [column, sum_comm (s := (univ : Finset (DirichletCharacter ℂ d))) (t := A), ← Finset.mul_sum, hk]
  unfold ap
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  split_ifs <;> ring
theorem lift_kernel {r d p : ℕ} (hr : r ∣ d) (ho : Odd d) (hp : p.Coprime d)
    (ξ : DirichletCharacter ℂ r) : kernel (induce r d ξ) p = kernel ξ p := by
  have h2 : Nat.Coprime 2 d := (Nat.coprime_two_right.mpr ho).symm
  have ha := changeLevel_eq_cast_of_dvd' ξ hr h2.isCoprime.neg_left
  have hb := changeLevel_eq_cast_of_dvd' ξ hr hp.isCoprime
  norm_num only [Int.cast_neg,Int.cast_natCast, Nat.cast_ofNat, Int.reduceNeg, Int.cast_ofNat] at ha hb
  simp only [kernel,induce,dite_eq_left hr,ha,hb]
def deleted (A : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ A, if p.Coprime d then 0 else |w p|
theorem lift_error (A : Finset ℕ) (w : ℕ → ℝ) {r d : ℕ} (hr : r ∣ d) (ho : Odd d)
    (ξ : DirichletCharacter ℂ r) :
    |column A w (induce r d ξ) - column A w ξ| ≤ deleted A w d := by
  unfold column deleted
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  by_cases hp : p.Coprime d
  · rw [lift_kernel hr ho hp, sub_self, abs_zero, ite_eq_left hp]
  · have hn : (induce r d ξ) (p : ZMod d) = 0 :=
      MulChar.map_nonunit _ (fun hu => hp ((ZMod.isUnit_iff_coprime p d).mp hu))
    have hk : kernel (induce r d ξ) p = 0 := by simp [kernel, hn]
    rw [hk, mul_zero, zero_sub, abs_neg, abs_mul, ite_eq_right hp]
    exact mul_le_of_le_one_right (abs_nonneg _) (kernel_bound ξ p)
def primSum (A : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ ξ ∈ primitiveFamily r, column A w ξ
theorem local_fold (A : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} [NeZero d] (ho : Odd d) :
    |(d.totient : ℝ) * ap A w (fun p => p+2) d -
        ∑ r ∈ d.divisors, primSum A w r| ≤ d.totient * deleted A w d := by
  have hcard : ((univ : Finset (DirichletCharacter ℂ d)).card : ℝ) = d.totient := by
    exact_mod_cast (show (univ : Finset (DirichletCharacter ℂ d)).card = d.totient by
      rw [card_univ, ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity])
  have hcount := all_conductors (d := d) (fun _ => deleted A w d)
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hcount
  rw [← weighted_projector A w ho, all_conductors, hcount]
  unfold primSum
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro r hr
  rw [← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ξ _ =>
    lift_error A w (Nat.dvd_of_mem_divisors hr) ho ξ)
def signedCoeff (D : Finset ℕ) (a : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ D, if r ∈ d.divisors then a d / d.totient else 0
theorem signedCoeff_mark (D : Finset ℕ) (a : ℕ → ℝ) {m s r : ℕ} (hm : 0 < m)
    (hs : s ∣ m) (hr : r.Coprime m) (hc : ∀ d ∈ D, m.Coprime d) :
    signedCoeff (D.image (fun d => m*d)) (fun v => a (v/m)) (s*r) =
      signedCoeff D a r / m.totient := by
  classical
  unfold signedCoeff
  rw [sum_image (fun i _ j _ e => Nat.eq_of_mul_eq_mul_left hm e),sum_div]
  apply sum_congr rfl
  intro d hd
  have he : s*r ∣ m*d ↔ r ∣ d := ⟨fun h =>
    hr.dvd_of_dvd_mul_left ((dvd_mul_left r s).trans h),fun h => Nat.mul_dvd_mul hs h⟩
  have he' : s*r ∈ (m*d).divisors ↔ r ∈ d.divisors := by
    simp [Nat.mem_divisors,he,hm.ne']
  dsimp only
  rw [Nat.mul_div_cancel_left d hm, Nat.totient_mul (hc d hd),Nat.cast_mul]
  by_cases h : r ∈ d.divisors
  · rw [ite_eq_left (he'.mpr h),ite_eq_left h]
    rw [div_div, mul_comm (d.totient:ℝ)]
  · simp [h,he']
theorem regroup (D : Finset ℕ) (a f : ℕ → ℝ) :
    (∑ d ∈ D, a d / d.totient * ∑ r ∈ d.divisors, f r) =
      ∑ r ∈ D.biUnion Nat.divisors, signedCoeff D a r * f r := by
  classical
  let R := D.biUnion Nat.divisors
  have extend (d : ℕ) (hd : d ∈ D) :
      (∑ r ∈ d.divisors, a d / d.totient * f r) =
        ∑ r ∈ R, (if r ∈ d.divisors then a d / d.totient else 0) * f r := by
    have hsub : d.divisors ⊆ R := fun r hr => mem_biUnion.mpr ⟨d,hd,hr⟩
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext r
    simp only [mem_filter]
    exact ⟨fun hr => ⟨hsub hr,hr⟩, fun h => h.2⟩
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl extend, sum_comm]
  apply sum_congr rfl
  intro r _
  rw [signedCoeff, sum_mul]
theorem signed_error (A D : Finset ℕ) (w a : ℕ → ℝ) (ho : ∀ d ∈ D, Odd d) :
    |(∑ d ∈ D, a d * ap A w (fun p => p+2) d) -
      ∑ r ∈ D.biUnion Nat.divisors, signedCoeff D a r * primSum A w r| ≤
      ∑ d ∈ D, |a d| * deleted A w d := by
  rw [← regroup, ← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  have hodd := ho d hd
  have hdpos : 0 < d := by obtain ⟨k,hk⟩ := hodd; omega
  let : NeZero d := ⟨hdpos.ne'⟩
  have hphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hdpos
  have h := local_fold A w (ho d hd)
  have he : a d * ap A w (fun p => p+2) d - a d / d.totient * (∑ r ∈ d.divisors, primSum A w r) =
      a d / d.totient * ((d.totient : ℝ) * ap A w (fun p => p+2) d - ∑ r ∈ d.divisors, primSum A w r) := by
    field_simp
  rw [he, abs_mul]
  calc
    _ ≤ |a d / d.totient| * (d.totient * deleted A w d) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by rw [abs_div, abs_of_pos hphi]; field_simp
theorem centered_error (A D : Finset ℕ) (w a : ℕ → ℝ) (W : ℝ) (ho : ∀ d ∈ D, Odd d) :
    |∑ d ∈ D, a d * (ap A w (fun p => p+2) d - W / d.totient)| ≤
      (∑ r ∈ D.biUnion Nat.divisors, |signedCoeff D a r| *
        |primSum A w r - (if r = 1 then W else 0)|) +
      ∑ d ∈ D, |a d| * deleted A w d := by
  classical
  let C := signedCoeff D a
  let R := D.biUnion Nat.divisors
  have hm : (∑ d ∈ D, a d * (W / d.totient)) =
      ∑ r ∈ R, C r * (if r = 1 then W else 0) := by
    rw [show (∑ r ∈ R, C r * (if r = 1 then W else 0)) = _ from
      (regroup D a (fun r => if r = 1 then W else 0)).symm]
    apply sum_congr rfl
    intro d hd
    have h := ho d hd
    have hn : d ≠ 0 := by obtain ⟨k,hk⟩ := h; omega
    rw [Finset.sum_ite_eq', ite_eq_left (Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩)]
    ring
  have h := signed_error A D w a ho
  change |_ - ∑ r ∈ R, C r * primSum A w r| ≤ _ at h
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hm]
  have ht := abs_sub_le (∑ d ∈ D, a d * ap A w (fun p => p+2) d)
    (∑ r ∈ R, C r * primSum A w r) (∑ r ∈ R, C r * (if r = 1 then W else 0))
  have hb : |(∑ r ∈ R, C r * primSum A w r) - ∑ r ∈ R, C r * (if r = 1 then W else 0)| ≤
      ∑ r ∈ R, |C r| * |primSum A w r - (if r = 1 then W else 0)| := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub, ← abs_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  exact ht.trans ((add_le_add h hb).trans_eq (add_comm _ _))
theorem primSum_one (A : Finset ℕ) (w : ℕ → ℝ) : primSum A w 1 = ∑ p ∈ A, w p := by
  have h := weighted_projector A w (d := 1) (by decide)
  rw [all_conductors] at h
  have he : ∀ ξ : DirichletCharacter ℂ 1, induce 1 1 ξ = ξ := fun ξ => Subsingleton.elim _ _
  simpa [primSum, he, ap] using h
end Folded
end
end WeightedChenRows
noncomputable section
open Real Finset MeasureTheory
open Conjectures.Goldbach.GmUnsmoothPsiApAux
namespace TwinMidQuadratic
def factor (x : ℝ) (d : ℕ) : ℝ :=
  (log x)^2 / (8*Real.pi) + log (d:ℝ)*log x / (2*Real.pi) + (3/4:ℝ)*log x + (1/2:ℝ)*log (d:ℝ)
def coeff (d a n : ℕ) : ℝ := if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n else 0
theorem prefix_eq (d a : ℕ) (t : ℝ) :
    ∑ n ∈ Icc 0 ⌊t⌋₊, coeff d a n = psiAP t d a := by
  unfold psiAP
  rw [Finset.sum_filter]
  change ∑ n ∈ Icc 0 ⌊t⌋₊, coeff d a n = ∑ n ∈ Icc 1 ⌊t⌋₊, coeff d a n
  symm
  apply Finset.sum_subset (fun n hn => by simp only [mem_Icc] at hn ⊢; omega)
  intro n hn h
  have hz : n = 0 := by simp only [mem_Icc] at hn h; omega
  simp [hz, coeff]
theorem factor_ge {x : ℝ} {d : ℕ} (hx : (4:ℝ)*10^20 ≤ x) (hd : 3 ≤ d) : 50 ≤ factor x d := by
  have hlarge : (2:ℝ)^60 ≤ x := (by norm_num : (2:ℝ)^60 ≤ 4*10^20).trans hx
  have hl := Real.log_le_log (by positivity) hlarge
  rw [Real.log_pow] at hl
  norm_num at hl
  have hl40 : 40 ≤ log x := by linarith [Real.log_two_gt_d9]
  have hd0 : 0 ≤ log (d:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hpi : (log x)^2 / 32 ≤ (log x)^2 / (8*Real.pi) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [Real.pi_lt_four])
  have hlog_nonneg : 0 ≤ log x := by linarith
  have hprod : 0 ≤ log (d:ℝ)* log x / (2 * Real.pi) := by positivity
  unfold factor
  nlinarith [sq_nonneg (log x-40)]
theorem prefix_bound (h : GRHHyp) {x t : ℝ} {d a : ℕ} (hx : (4:ℝ)*10^20 ≤ x)
    (ht : 0 ≤ t) (htx : t ≤ x) (hd : 3 ≤ d) (ha : Nat.Coprime a d) :
    |psiAP t d a - t / (d.totient:ℝ)| ≤ sqrt t * factor x d := by
  have hφ : (1:ℝ) ≤ (d.totient:ℝ) := by exact_mod_cast (totient_ge_two_of_three_le hd).trans' (by norm_num)
  have hdlog : 0 ≤ log (d:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  by_cases h100 : 100 ≤ t
  · have hl := Real.log_le_log (by linarith : 0 < t) htx
    have htlog : 0 ≤ log t := Real.log_nonneg (by linarith)
    have hb := Conjectures.Goldbach.GmUnsmoothPsiAp h t d a h100 hd ha
    change |psiAP t d a - t / (d.totient:ℝ)| ≤ sqrt t * factor t d at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    unfold factor
    gcongr
  · have hlog100 : log (100:ℝ) ≤ 5 := by
      have hz : log (100:ℝ) ≤ log (128:ℝ) := Real.log_le_log (by norm_num) (by norm_num)
      rw [show (128:ℝ)=2^7 by norm_num, Real.log_pow] at hz
      norm_num at hz
      linarith [Real.log_two_lt_d9]
    have hψ : psiAP t d a ≤ 5*t := by
      unfold psiAP
      calc
        _ ≤ ∑ n ∈ (Icc 1 ⌊t⌋₊).filter (fun n => Nat.ModEq d n a), (5:ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          apply ArithmeticFunction.vonMangoldt_le_log.trans
          apply le_trans _ hlog100
          apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
          exact ((Nat.cast_le.mpr hn2).trans (Nat.floor_le ht)).trans (by linarith)
        _ ≤ 5*t := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hc := Finset.card_filter_le (Icc 1 ⌊t⌋₊) (fun n => Nat.ModEq d n a)
          rw [Nat.card_Icc] at hc
          have hcn : ((Icc 1 ⌊t⌋₊).filter (fun n => Nat.ModEq d n a)).card ≤ ⌊t⌋₊ := by omega
          have hcr := (Nat.cast_le.mpr hcn : (_:ℝ) ≤ _).trans (Nat.floor_le ht)
          linarith
    have hs : sqrt t ≤ 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have he : 5*t ≤ sqrt t * factor x d := by
      calc
        5*t = sqrt t * (5*sqrt t) := by nlinarith [Real.sq_sqrt ht]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [factor_ge hx hd]) (sqrt_nonneg t)
    have hv : 0 ≤ t / (d.totient:ℝ) := by positivity
    have hvu : t / (d.totient:ℝ) ≤ t := div_le_self ht hφ
    exact abs_le.mpr ⟨by linarith [psiAP_nonneg t d a], by linarith⟩
def prim (t : ℝ) := ((2/3:ℝ)*t - (4/5:ℝ)*t^2)*sqrt t
theorem signed_moment {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, (1-2*t)*sqrt t) = prim b - prim a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
  · unfold prim
    fun_prop
  · intro t ht
    have hp : 0 < t := ha.trans_lt ht.1
    have hs := Real.hasDerivAt_sqrt hp.ne'
    have hd := ((((hasDerivAt_id t).const_mul (2/3:ℝ)).sub
      (((hasDerivAt_id t).pow 2).const_mul (4/5:ℝ))).mul hs)
    convert hd using 1
    · rfl
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq, mul_one, pow_one, Nat.cast_ofNat, Nat.reduceSub]
    field_simp [(sqrt_pos.mpr hp).ne']
    rw [Real.sq_sqrt hp.le]
    ring
  · exact (by fun_prop : Continuous (fun t : ℝ => (1-2*t)*sqrt t)).intervalIntegrable _ _
theorem absolute_moment :
    (∫ t in (0:ℝ)..1, |1-2*t| *sqrt t) ≤ 0.322 := by
  let f (t : ℝ) := |1-2*t| *sqrt t
  have hc : Continuous f := by unfold f; fun_prop
  have hL : (∫ t in (0:ℝ)..(1/2), f t) = prim (1/2) - prim 0 := by
    rw [← signed_moment (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1/2)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1/2)] at ht
    simp [f, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1-2*t)]
  have hR : (∫ t in (1/2:ℝ)..1, f t) = -(prim 1 - prim (1/2)) := by
    rw [← signed_moment (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1),
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ)≤1)] at ht
    simp [f, abs_of_nonpos (by linarith [ht.1] : 1-2*t ≤ 0)]
    ring
  change (∫ t in (0:ℝ)..1, f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1), hL, hR]
  have hs : sqrt (1/2:ℝ) ≤ 0.7072 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  norm_num [prim] at *
  linarith
def weightedAP (x : ℝ) (d a : ℕ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, ((n:ℝ)/x*(1-(n:ℝ)/x)) * coeff d a n
def slope (x t : ℝ) : ℝ := (1-2*(t/x))/x
theorem slope_integral {x : ℝ} (hx : 0 < x) (v : ℝ) :
    (∫ t in (0:ℝ)..x, slope x t * (t / v)) = -x/(6*v) := by
  let F (t : ℝ) := (t^2/(2*x)-2*t^3/(3*x^2))/v
  have hder (t : ℝ) : HasDerivAt F (slope x t * (t / v)) t := by
    have h := (((((hasDerivAt_id t).pow 2).div_const (2*x)).sub
      ((((hasDerivAt_id t).pow 3).const_mul 2).div_const (3*x^2))).div_const v)
    convert h using 1
    · rfl
    simp [slope]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (by exact (by unfold slope; fun_prop : Continuous (fun t => slope x t * (t/v))).intervalIntegrable _ _)]
  simp [F]
  field_simp [hx.ne']
  ring
theorem weighted_identity {x : ℝ} (hx : 0 < x) (d a : ℕ) :
    weightedAP x d a - x/(6*(d.totient:ℝ)) =
    -(∫ t in (0:ℝ)..x, slope x t * (psiAP t d a - t / (d.totient:ℝ))) := by
  let w (t : ℝ) := (t/x)*(1-t/x)
  have hd (t : ℝ) : HasDerivAt w (slope x t) t := by
    have hh := ((hasDerivAt_id t).div_const x).mul ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).div_const x))
    convert hh using 1
    · rfl
    simp [slope]
    ring
  have hab := sum_mul_eq_sub_integral_mul (coeff d a) (f := w) hx.le
    (fun t _ => (hd t).differentiableAt) (by
      have hid : deriv w = slope x := funext (fun t => (hd t).deriv)
      rw [hid]
      exact (by unfold slope; fun_prop : Continuous (slope x)).continuousOn.integrableOn_Icc)
  change weightedAP x d a = _ at hab
  have hw : w x = 0 := by simp [w,hx.ne']
  simp only [hw,zero_mul,zero_sub, (hd _).deriv, prefix_eq] at hab
  rw [← intervalIntegral.integral_of_le hx.le] at hab
  have hI : IntervalIntegrable (fun t => slope x t * psiAP t d a) volume 0 x := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx.le).mpr
    simpa only [prefix_eq] using (integrableOn_mul_sum_Icc (coeff d a) (m:=0) (b:=x) le_rfl
      (by exact (by unfold slope; fun_prop : Continuous (slope x)).continuousOn.integrableOn_Icc))
  have hJ : IntervalIntegrable (fun t : ℝ => slope x t * (t/(d.totient:ℝ))) volume 0 x :=
    (by unfold slope; fun_prop : Continuous _).intervalIntegrable _ _
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hI hJ, slope_integral hx, hab]
  ring
theorem quadratic_grh (h : GRHHyp) {x : ℝ} {d a : ℕ}
    (hx : (4:ℝ)*10^20 ≤ x) (hd : 3 ≤ d) (ha : Nat.Coprime a d) :
    |weightedAP x d a - x/(6*(d.totient:ℝ))| ≤ 0.322 * rhsBound x d := by
  have hx0 : 0 < x := by linarith
  have hB : 0 ≤ rhsBound x d := by
    change 0 ≤ sqrt x * factor x d
    exact mul_nonneg (sqrt_nonneg _) (by linarith [factor_ge hx hd])
  have hI : IntervalIntegrable (fun t => slope x t * psiAP t d a) volume 0 x := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx0.le).mpr
    simpa only [prefix_eq] using (integrableOn_mul_sum_Icc (coeff d a) (m:=0) (b:=x) le_rfl
      (by exact (by unfold slope; fun_prop : Continuous (slope x)).continuousOn.integrableOn_Icc))
  have hJ : IntervalIntegrable (fun t : ℝ => slope x t * (t/(d.totient:ℝ))) volume 0 x :=
    (by unfold slope; fun_prop : Continuous _).intervalIntegrable _ _
  let g (u : ℝ) := |1-2*u| * sqrt u
  have hc : Continuous g := by unfold g; fun_prop
  have hcmp (t : ℝ) (ht : t ∈ Set.Icc 0 x) :
      |slope x t * (psiAP t d a - t / (d.totient:ℝ))| ≤ (g (t/x) / x) * rhsBound x d := by
    rw [abs_mul]
    calc
      _ ≤ |slope x t| * (sqrt t * factor x d) :=
        mul_le_mul_of_nonneg_left (prefix_bound h hx ht.1 ht.2 hd ha) (abs_nonneg _)
      _ = _ := by
        simp only [slope,abs_div,abs_of_pos hx0,g,Real.sqrt_div ht.1]
        change |1-2*(t/x)| / x * (sqrt t * factor x d) =
          |1-2*(t/x)| * (sqrt t/sqrt x) / x * (sqrt x * factor x d)
        field_simp [(sqrt_pos.mpr hx0).ne']
  rw [weighted_identity hx0, abs_neg]
  apply (intervalIntegral.abs_integral_le_integral_abs hx0.le).trans
  calc
    _ ≤ ∫ t in (0:ℝ)..x, (g (t/x)/x)*rhsBound x d := by
      apply intervalIntegral.integral_mono_on hx0.le _ _ hcmp
      · simpa only [mul_sub] using (hI.sub hJ).abs
      · exact (by fun_prop : Continuous _).intervalIntegrable _ _
    _ = (∫ t in (0:ℝ)..1, g t) * rhsBound x d := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_div g hx0.ne', zero_div, div_self hx0.ne', smul_eq_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right absolute_moment hB
def weightedPrimeAP (x : ℝ) (d a : ℕ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime ∧ Nat.ModEq d n a then (n:ℝ)/x*(1-(n:ℝ)/x)*log n else 0
theorem prime_power_loss {x : ℝ} (hx : 2 ≤ x) (d a : ℕ) :
    0 ≤ weightedAP x d a - weightedPrimeAP x d a ∧
    weightedAP x d a - weightedPrimeAP x d a ≤
      (log 4 * sqrt x + 2 * x^(1/3:ℝ) * log x)/4 := by
  let P (n : ℕ) := if n.Prime then log (n:ℝ) else 0
  let W (n : ℕ) := (n:ℝ)/x * (1-(n:ℝ)/x)
  let T (n : ℕ) := if n.Prime ∧ Nat.ModEq d n a then W n * log n else 0
  have hdiff (n : ℕ) (hn : n ∈ Icc 0 ⌊x⌋₊) :
      0 ≤ W n * coeff d a n - T n ∧ W n * coeff d a n - T n ≤
      (1/4:ℝ) * (ArithmeticFunction.vonMangoldt n - P n) := by
    have hx0 : 0 < x := by linarith
    have ht : (n:ℝ)/x ≤ 1 := (div_le_one hx0).mpr ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hx0.le))
    have hw : 0 ≤ W n := mul_nonneg (by positivity) (sub_nonneg.mpr ht)
    have hwl : W n ≤ 1/4 := by dsimp [W]; nlinarith [sq_nonneg ((n:ℝ)/x-1/2)]
    by_cases hprime : n.Prime
    · by_cases heq : Nat.ModEq d n a <;> simp [T, P, coeff, hprime, heq, ArithmeticFunction.vonMangoldt_apply_prime hprime]
    · by_cases heq : Nat.ModEq d n a
      · simp only [T,P,coeff,hprime,false_and,ite_false,heq,ite_true,sub_zero]
        exact ⟨mul_nonneg hw ArithmeticFunction.vonMangoldt_nonneg,
          mul_le_mul_of_nonneg_right hwl ArithmeticFunction.vonMangoldt_nonneg⟩
      · simp [T,P,coeff,hprime,heq,ArithmeticFunction.vonMangoldt_nonneg]
  have hP : (∑ n ∈ Icc 0 ⌊x⌋₊, P n) = Chebyshev.theta x := by
    rw [← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev, Finset.sum_filter]
    symm
    apply Finset.sum_subset (fun n hn => by simp only [mem_Icc] at hn ⊢; omega)
    intro n hn h
    have hz : n = 0 := by simp only [mem_Icc] at hn h; omega
    simp [hz]
  change 0 ≤ (∑ n ∈ Icc 0 ⌊x⌋₊, W n * coeff d a n) - (∑ n ∈ Icc 0 ⌊x⌋₊, T n) ∧ _
  change _ ∧ (∑ n ∈ Icc 0 ⌊x⌋₊, W n * coeff d a n) - (∑ n ∈ Icc 0 ⌊x⌋₊, T n) ≤ _
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg (fun n hn => (hdiff n hn).1), ?_⟩
  calc
    _ ≤ ∑ n ∈ Icc 0 ⌊x⌋₊, (1/4:ℝ) * (ArithmeticFunction.vonMangoldt n - P n) :=
      Finset.sum_le_sum fun n hn => (hdiff n hn).2
    _ = (Chebyshev.psi x - Chebyshev.theta x)/4 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Chebyshev.psi_eq_sum_Icc, hP]
      ring
    _ ≤ _ := by linarith [(Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hx).2]
theorem quadratic_prime_grh (h : GRHHyp) {x : ℝ} {d a : ℕ}
    (hx : (4:ℝ)*10^20 ≤ x) (hd : 3 ≤ d) (ha : Nat.Coprime a d) :
    x/(6*(d.totient:ℝ)) - 0.322 * rhsBound x d -
      (log 4 * sqrt x + 2 * x^(1/3:ℝ) * log x)/4 ≤ weightedPrimeAP x d a ∧
    weightedPrimeAP x d a ≤ x/(6*(d.totient:ℝ)) + 0.322 * rhsBound x d := by
  have hp := prime_power_loss (by linarith : 2 ≤ x) d a
  have hm := abs_le.mp (quadratic_grh h hx hd ha)
  constructor <;> linarith [hm.1,hm.2,hp.1,hp.2]
end TwinMidQuadratic
end
namespace ChenMidRange
open Finset Real
abbrev GRH := Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp
noncomputable def counted (x : ℕ) : Finset ℕ := by
  classical
  exact (range (x + 1)).filter fun p =>
    p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2
noncomputable def sifted (x z : ℕ) : Finset ℕ := by
  classical
  exact (range (x + 1)).filter fun p =>
    p.Prime ∧ 2 < p ∧ ∀ q ∈ (p + 2).primeFactors, z < q
def mediumCount (y n : ℕ) : ℕ := (n.primeFactors.filter (· ≤ y)).card
theorem length_le_three {n z y : ℕ} (hn : 0 < n) (hs : Squarefree n)
    (hrough : ∀ q ∈ n.primeFactors, z < q) (hm : mediumCount y n ≤ 1)
    (hcap : n < (z + 1) * (y + 1) ^ 3) : n.primeFactorsList.length ≤ 3 := by
  classical
  have hprod := Nat.prod_primeFactorsList hn.ne'
  have hsort := (Nat.primeFactorsList_sorted n).pairwise
  have hnodup := hs.nodup_primeFactorsList
  match he : n.primeFactorsList with
  | [] | [_] | [_, _] | [_, _, _] => simp
  | a :: b :: c :: d :: rest =>
    rw [he] at hsort hnodup hprod
    have ham : a ∈ n.primeFactors := by
      rw [← Nat.toFinset_factors, he]
      simp
    have hbm : b ∈ n.primeFactors := by
      rw [← Nat.toFinset_factors, he]
      simp
    have hab := (List.pairwise_cons.mp hsort).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
    have hbd := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 d (by simp)
    have hby : y < b := by
      by_contra! hb
      have ht : 1 < (n.primeFactors.filter (· ≤ y)).card :=
        Finset.one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ham, hab.trans hb⟩,
          b, mem_filter.mpr ⟨hbm, hb⟩, fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])⟩
      exact (not_lt_of_ge hm) ht
    have hbound : (z + 1) * ((y + 1) * ((y + 1) * (y + 1))) ≤ a * (b * (c * d)) :=
      Nat.mul_le_mul (hrough a ham) (Nat.mul_le_mul hby
        (Nat.mul_le_mul (hby.trans_le hbc) (hby.trans_le hbd)))
    have hdvd : a * (b * (c * d)) ∣ n := ⟨rest.prod, by simpa [mul_assoc] using hprod.symm⟩
    have hcontra : (z + 1) * (y + 1) ^ 3 ≤ n := by
      simpa only [pow_succ, pow_zero, one_mul, Nat.mul_assoc] using
        hbound.trans (Nat.le_of_dvd hn hdvd)
    exact False.elim ((not_le_of_gt hcap) hcontra)
noncomputable def switchedWeight (y n : ℕ) (w : ℝ) : ℝ := by
  classical
  exact if Squarefree n ∧ n.primeFactorsList.length = 3 then
    if mediumCount y n = 0 then w else if mediumCount y n = 1 then w / 2 else 0
  else 0
noncomputable def ordinaryWeight (y n : ℕ) (w : ℝ) : ℝ := by
  classical
  exact (1 - (mediumCount y n : ℝ) / 2) * w - (if Squarefree n then 0 else w)
theorem charging {x z y : ℕ} (hcap : x + 2 < (z + 1) * (y + 1) ^ 3)
    (w : ℕ → ℝ) (hw : ∀ p ∈ range (x + 1), 0 ≤ w p) :
    (∑ p ∈ sifted x z, ordinaryWeight y (p + 2) (w p)) -
      (∑ p ∈ sifted x z, switchedWeight y (p + 2) (w p)) ≤
        ∑ p ∈ counted x, w p := by
  classical
  let S := sifted x z
  have member {p : ℕ} (hp : p ∈ S) :
      p ∈ range (x + 1) ∧ p.Prime ∧ 2 < p ∧ ∀ q ∈ (p + 2).primeFactors, z < q :=
    by simpa only [S, sifted, Finset.mem_filter] using hp
  let good (p : ℕ) := Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2
  have pointwise (p : ℕ) (hp : p ∈ S) :
      ordinaryWeight y (p + 2) (w p) - switchedWeight y (p + 2) (w p) ≤
        if good p then w p else 0 := by
    obtain ⟨hr, _, _, hrough⟩ := member hp
    have wp := hw p hr
    have hwp := mul_nonneg (Nat.cast_nonneg (α := ℝ) (mediumCount y (p + 2))) wp
    have hpx := Finset.mem_range.mp hr
    by_cases hsq : Squarefree (p + 2)
    · by_cases hl : (p + 2).primeFactorsList.length ≤ 2
      · have hne : (p + 2).primeFactorsList.length ≠ 3 := by omega
        simp [ordinaryWeight, switchedWeight, good, hsq, hl, hne]
        linarith
      · have hg : ¬ good p := fun h => hl h.2
        by_cases hm : mediumCount y (p + 2) ≤ 1
        · have hlen := length_le_three (by omega : 0 < p + 2) hsq hrough hm
              (show p + 2 < (z + 1) * (y + 1) ^ 3 by omega)
          have he : (p + 2).primeFactorsList.length = 3 := by omega
          rcases (show mediumCount y (p + 2) = 0 ∨ mediumCount y (p + 2) = 1 by omega) with h | h <;>
            simp [ordinaryWeight, switchedWeight, hsq, he, h, hg]
          linarith
        · have hn : (2 : ℝ) ≤ mediumCount y (p + 2) := by exact_mod_cast (show 2 ≤ mediumCount y (p + 2) by omega)
          have h₀ : mediumCount y (p + 2) ≠ 0 := by omega
          have h₁ : mediumCount y (p + 2) ≠ 1 := by omega
          simp [ordinaryWeight, switchedWeight, hg, hsq, h₀, h₁]
          nlinarith [mul_le_mul_of_nonneg_right hn wp]
    · simp [ordinaryWeight, switchedWeight, good, hsq]
      linarith
  calc
    _ = ∑ p ∈ S, (ordinaryWeight y (p + 2) (w p) - switchedWeight y (p + 2) (w p)) :=
      by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ p ∈ S, (if good p then w p else 0) := Finset.sum_le_sum pointwise
    _ = ∑ p ∈ S.filter good, w p := (Finset.sum_filter ..).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp, hg⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(member hp).1, (member hp).2.1, hg⟩
      · intro p hp _
        exact hw p (Finset.mem_filter.mp hp).1
noncomputable def weight (x p : ℕ) : ℝ :=
  ((p : ℝ) / x) * (1 - (p : ℝ) / x) * Real.log p
theorem weight_bounds {x p : ℕ} (hx : 0 < x) (hp : p ≤ x) :
    0 ≤ weight x p ∧ weight x p ≤ Real.log x / 4 := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have ha : 0 ≤ (p : ℝ) / x := by positivity
  have hb : (p : ℝ) / x ≤ 1 := (div_le_one hx').mpr (by exact_mod_cast hp)
  by_cases hp₀ : p = 0
  · simp [weight, hp₀]
    positivity
  · have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp₀
    have hlog := Real.log_le_log hp' (show (p : ℝ) ≤ x by exact_mod_cast hp)
    have hu : (p : ℝ) / x * (1 - (p : ℝ) / x) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((p : ℝ) / x - 1 / 2)]
    exact ⟨mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) (Real.log_natCast_nonneg _),
      (mul_le_mul_of_nonneg_right hu (Real.log_natCast_nonneg _)).trans (by linarith)⟩
noncomputable def oddPrimeSupport (x : ℕ) : Finset ℕ :=
  (range (x+1)).filter fun p => p.Prime ∧ 2 < p
namespace OrdinaryRows
open ChenSections UpperSupportProof
def medium (z y : ℕ) := (Finset.Ioc z y).filter Nat.Prime
private theorem agrees {p z : ℕ} (hp : p.Prime) (ho : 2 < p) :
    (∀ q ∈ eligiblePrimes 2 (↑(z+1 : ℕ) : ℝ), ¬q ∣ p+2) ↔
    ∀ q ∈ (p+2).primeFactors, z < q := by
  have htwo : ¬2 ∣ p+2 := by
    have hh : ¬2 ∣ p := fun h =>
      (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega)
    omega
  constructor
  · intro h q hq
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hq
    by_contra! hle
    have hnd : ¬q ∣ 2 := by
      intro hf
      have hq2 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hf
      exact htwo (hq2 ▸ hd)
    exact h q (mem_eligible.mpr ⟨⟨hpr, by exact_mod_cast (show q < z+1 by omega)⟩,hnd⟩) hd
  · intro h q hq hd
    obtain ⟨⟨hpr,hle⟩,_⟩ := mem_eligible.mp hq
    have hle' : q < z+1 := by exact_mod_cast hle
    have := h q (Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩)
    omega
theorem sift_eq (x z q : ℕ) (w : ℕ → ℝ) :
    WeightedChenRows.sift (oddPrimeSupport x) w (fun p => p+2) (↑(z+1 : ℕ)) q =
      ∑ p ∈ sifted x z, if q ∣ p+2 then w p else 0 := by
  classical
  simp only [WeightedChenRows.sift,oddPrimeSupport,sifted,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime ∧ 2 < p
  · simp only [agrees (z := z) hp.1 hp.2]
    by_cases h : ∀ r ∈ (p+2).primeFactors, z < r <;>
      by_cases hd : q ∣ p+2 <;> simp_all
  · simp only [ite_eq_right hp]
    by_cases h : p.Prime <;> simp_all
theorem ordinary_decomposition (x z y : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ sifted x z, ordinaryWeight y (p+2) (w p)) =
      WeightedChenRows.sift (oddPrimeSupport x) w (fun p => p+2) (↑(z+1 : ℕ)) 1 -
      (∑ q ∈ medium z y, WeightedChenRows.sift (oddPrimeSupport x) w (fun p => p+2) (↑(z+1 : ℕ)) q)/2 -
      ∑ p ∈ sifted x z, if Squarefree (p+2) then 0 else w p := by
  classical
  simp_rw [sift_eq]
  simp only [one_dvd,ite_true]
  have hmarked : (∑ q ∈ medium z y, ∑ p ∈ sifted x z, if q ∣ p+2 then w p else 0) =
      ∑ p ∈ sifted x z, (mediumCount y (p+2):ℝ) * w p := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    have hmem : p ∈ range (x+1) ∧ p.Prime ∧ 2 < p ∧ ∀ r ∈ (p+2).primeFactors, z < r := by
      simpa only [sifted,Finset.mem_filter] using hp
    have rough := hmem.2.2.2
    have he : (medium z y).filter (fun q => q ∣ p+2) = (p+2).primeFactors.filter (· ≤ y) := by
      ext q
      simp only [medium,Finset.mem_filter,Finset.mem_Ioc,Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨⟨_,hqy⟩,hpr⟩,hd⟩
        exact ⟨⟨hpr,hd,by omega⟩,hqy⟩
      · rintro ⟨⟨hpr,hd,hne⟩,hqy⟩
        exact ⟨⟨⟨rough q (Nat.mem_primeFactors.mpr ⟨hpr,hd,hne⟩),hqy⟩,hpr⟩,hd⟩
    rw [← Finset.sum_filter, he]
    simp [mediumCount,nsmul_eq_mul]
  rw [hmarked, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by unfold ordinaryWeight; ring
private theorem square_ap_odd_multipliers {x q : ℕ} (hx : 0 < x) (hq : 0 < q) :
    WeightedChenRows.ap (oddPrimeSupport x) (weight x) (fun p => p+2) (q^2) ≤
      (((x:ℝ)+2) / (2*(q:ℝ)^2) + 1) * (Real.log x / 4) := by
  classical
  let A := (oddPrimeSupport x).filter fun p => q^2 ∣ p+2
  have memA {p : ℕ} (hp : p ∈ A) :
      p ≤ x ∧ q^2 ∣ p+2 ∧ Odd ((p+2)/q^2) := by
    obtain ⟨hp',hd⟩ := mem_filter.mp hp
    obtain ⟨hr,hprime,hp2⟩ := mem_filter.mp hp'
    have hpx := mem_range.mp hr
    have hpodd := hprime.odd_of_ne_two (by omega)
    have hm : Odd (p+2) := by
      obtain ⟨a,ha⟩ := hpodd
      exact ⟨a+1, by omega⟩
    rw [← Nat.div_mul_cancel hd] at hm
    exact ⟨by omega, hd, (Nat.odd_mul.mp hm).1⟩
  have hcard : A.card ≤ (x+2)/q^2/2+1 := by
    calc
      _ ≤ (range ((x+2)/q^2/2+1)).card := by
        apply Finset.card_le_card_of_injOn (fun p => (p+2)/q^2/2)
        · intro p hp
          have hd : (p+2)/q^2 ≤ (x+2)/q^2 := Nat.div_le_div_right (by have := (memA hp).1; omega)
          exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hd))
        · intro p hp r hr he
          change (p+2)/q^2/2 = (r+2)/q^2/2 at he
          have heq : (p+2)/q^2 = (r+2)/q^2 := by
            obtain ⟨a,ha⟩ := (memA hp).2.2
            obtain ⟨b,hb⟩ := (memA hr).2.2
            omega
          have hm := congrArg (fun k : ℕ => k*q^2) heq
          change (p+2)/q^2*q^2 = (r+2)/q^2*q^2 at hm
          rw [Nat.div_mul_cancel (memA hp).2.1,Nat.div_mul_cancel (memA hr).2.1] at hm
          omega
      _ = _ := card_range _
  have hf : (↑((x+2)/q^2/2 : ℕ) : ℝ) ≤ ((x:ℝ)+2)/(2*(q:ℝ)^2) := by
    rw [Nat.div_div_eq_div_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    have hm := Nat.div_mul_le_self (x+2) (q^2*2)
    rw [mul_comm (2:ℝ)]
    exact_mod_cast hm
  have hs : (A.card:ℝ) ≤ ((x:ℝ)+2)/(2*(q:ℝ)^2)+1 :=
    (show (A.card:ℝ) ≤ ↑((x+2)/q^2/2 : ℕ) + (1:ℝ) by exact_mod_cast hcard).trans (by linarith only [hf])
  calc
    _ = ∑ p ∈ A, weight x p := (Finset.sum_filter ..).symm
    _ ≤ ∑ _p ∈ A, Real.log x / 4 :=
      Finset.sum_le_sum fun _ hp => (weight_bounds hx (memA hp).1).2
    _ = (A.card:ℝ) * (Real.log x / 4) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
private theorem odd_square_reciprocals (a : ℝ) (ha : 2 < a) (n : ℕ) :
    (∑ j ∈ range n, 1/(a+2*(j:ℝ))^2) ≤
      (1/(a-2) - 1/(a+2*(n:ℝ)-2))/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let t := a+2*(n:ℝ)
    have ht : 2 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have ht0 : 0 < t := by linarith
    have hstep : 1/t^2 ≤ (1/(t-2)-1/t)/2 := by
      field_simp [show 0 < t-2 by linarith, ht0]
      nlinarith
    rw [sum_range_succ, Nat.cast_succ]
    have he : a+2*((n:ℝ)+1)-2 = t := by dsimp [t]; ring
    rw [he]
    change _ ≤ (1/(a-2)-1/t)/2
    change (∑ j ∈ range n, 1/(a+2*(j:ℝ))^2) ≤ (1/(a-2)-1/(t-2))/2 at ih
    change (∑ j ∈ range n, 1/(a+2*(j:ℝ))^2) + 1/t^2 ≤ _
    linarith only [ih,hstep]
private theorem square_ap_parity_tail {x R : ℕ} (hx : 0 < x) (hR : 2 ≤ R) :
    let k := 2*((R+1)/2)+1
    (∑ j ∈ range ((x+2).sqrt+1), WeightedChenRows.ap (oddPrimeSupport x)
      (weight x) (fun p => p+2) ((k+2*j)^2)) ≤
      (((x:ℝ)+2)/(4*((R:ℝ)-1)) + Real.sqrt ((x:ℝ)+2) + 1)*(Real.log x/4) := by
  classical
  dsimp only
  let k := 2*((R+1)/2)+1
  let N := (x+2).sqrt+1
  have hk : R+1 ≤ k := by dsimp [k]; omega
  have hkr : (R:ℝ)+1 ≤ k := by exact_mod_cast hk
  have hrr : 2 ≤ (R:ℝ) := by exact_mod_cast hR
  have hkp : 2 < (k:ℝ) := by linarith
  have hlast : 0 ≤ 1/((k:ℝ)+2*(N:ℝ)-2) := by
    apply one_div_nonneg.mpr
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hrec := odd_square_reciprocals (k:ℝ) hkp N
  have hinv : 1/((k:ℝ)-2) ≤ 1/((R:ℝ)-1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hsum : (∑ j ∈ range N, 1/((k:ℝ)+2*(j:ℝ))^2) ≤ 1/(2*((R:ℝ)-1)) := by
    rw [show 1/(2*((R:ℝ)-1)) = (1/((R:ℝ)-1))/2 by simp only [div_eq_mul_inv,mul_inv_rev]; ring]
    linarith only [hrec,hlast,hinv]
  have hsize : (N:ℝ) ≤ Real.sqrt ((x:ℝ)+2) + 1 := by
    have hsq : ((↑((x+2).sqrt):ℝ))^2 ≤ (x:ℝ)+2 := by
      exact_mod_cast (show (x+2).sqrt^2 ≤ x+2 by simpa [pow_two] using Nat.sqrt_le (x+2))
    have := Real.le_sqrt_of_sq_le hsq
    simpa [N] using add_le_add_right this 1
  let A := ((x:ℝ)+2)/2
  have hh := mul_le_mul_of_nonneg_left hsum (by dsimp [A]; positivity : 0 ≤ A)
  have hmain : A*(1/(2*((R:ℝ)-1))) = ((x:ℝ)+2)/(4*((R:ℝ)-1)) := by
    dsimp [A]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hmain] at hh
  calc
    _ ≤ ∑ j ∈ range N, (A*(1/((k:ℝ)+2*(j:ℝ))^2)+1)*(Real.log x/4) := by
      apply Finset.sum_le_sum
      intro j _
      have hb := square_ap_odd_multipliers (x:=x) (q:=k+2*j) hx (by omega)
      push_cast at hb
      convert hb using 1
      dsimp [A]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = (A*(∑ j ∈ range N, 1/((k:ℝ)+2*(j:ℝ))^2)+(N:ℝ))*(Real.log x/4) := by
      rw [← sum_mul, sum_add_distrib, ← mul_sum]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hh,hsize]) (by positivity)
set_option maxHeartbeats 1000000 in
theorem square_loss_split_sifted_parity {x z R : ℕ} (hx : 0 < x) (hR : 2 ≤ R) :
    (∑ p ∈ sifted x z, if Squarefree (p+2) then 0 else weight x p) ≤
      (∑ q ∈ medium z R, WeightedChenRows.sift (oddPrimeSupport x) (weight x)
        (fun p => p+2) (↑(z+1:ℕ)) (q^2)) + (((x:ℝ)+2)/(4*((R:ℝ)-1)) + Real.sqrt ((x:ℝ)+2) + 1)*(Real.log x/4) := by
  classical
  let C (p q : ℕ) := if q^2 ∣ p+2 then weight x p else 0
  let S (p : ℕ) := ∑ q ∈ medium z R, C p q
  let k := 2*((R+1)/2)+1
  let T (p : ℕ) := ∑ j ∈ Finset.range ((x+2).sqrt+1), C p (k+2*j)
  have nn (p : ℕ) (hp : p ∈ oddPrimeSupport x) (q : ℕ) : 0 ≤ C p q := by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact ite_nonneg ((weight_bounds hx (by omega : p ≤ x)).1) le_rfl
  have member {p : ℕ} (hp : p ∈ sifted x z) : p ∈ range (x+1) ∧ p.Prime ∧
      2 < p ∧ ∀ q ∈ (p+2).primeFactors, z < q := by
    simpa only [sifted, Finset.mem_filter] using hp
  have hsub : sifted x z ⊆ oddPrimeSupport x := by
    intro p hp
    obtain ⟨hi, hpr, h2, _⟩ := member hp
    exact Finset.mem_filter.mpr ⟨hi,hpr,h2⟩
  have sn (p : ℕ) (hp : p ∈ oddPrimeSupport x) : 0 ≤ S p :=
    Finset.sum_nonneg fun q _ => nn p hp q
  have tn (p : ℕ) (hp : p ∈ oddPrimeSupport x) : 0 ≤ T p :=
    Finset.sum_nonneg fun j _ => nn p hp (k+2*j)
  have hpoint (p : ℕ) (hp : p ∈ sifted x z) :
      (if Squarefree (p+2) then 0 else weight x p) ≤ S p + T p := by
    have hA := hsub hp
    by_cases hs : Squarefree (p+2)
    · simpa only [ite_eq_left hs] using add_nonneg (sn p hA) (tn p hA)
    rw [ite_eq_right hs]
    obtain ⟨q,hpr,hd⟩ : ∃ q : ℕ, q.Prime ∧ q*q ∣ p+2 := by
      by_contra! h
      exact hs (Nat.squarefree_iff_prime_squarefree.mpr h)
    have hd1 := (dvd_mul_right q q).trans hd
    have hC : C p q = weight x p := ite_eq_left (by simpa [pow_two] using hd)
    obtain ⟨hi,_,_,hr⟩ := member hp
    have hzq := hr q (Nat.mem_primeFactors.mpr ⟨hpr,hd1,by omega⟩)
    by_cases hqr : q ≤ R
    · have hq : q ∈ medium z R := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzq,hqr⟩, hpr⟩
      have hle : C p q ≤ S p := Finset.single_le_sum (fun q _ => nn p hA q) hq
      linarith only [hC,hle,tn p hA]
    · have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
      have hidx : k+2*((q-k)/2) = q := by dsimp [k]; omega
      have hmax := Nat.le_of_dvd (by omega : 0 < p+2) hd
      have hpx := Finset.mem_range.mp hi
      have hsq : q ≤ (x+2).sqrt := Nat.le_sqrt.mpr (by omega)
      have hj : (q-k)/2 ∈ Finset.range ((x+2).sqrt+1) := Finset.mem_range.mpr (by omega)
      have hle : C p (k+2*((q-k)/2)) ≤ T p :=
        Finset.single_le_sum (fun j _ => nn p hA (k+2*j)) hj
      rw [hidx,hC] at hle
      linarith only [hle,sn p hA]
  calc
    _ ≤ ∑ p ∈ sifted x z, (S p + T p) := Finset.sum_le_sum hpoint
    _ = (∑ q ∈ medium z R, WeightedChenRows.sift (oddPrimeSupport x) (weight x)
          (fun p => p+2) (↑(z+1:ℕ)) (q^2)) + ∑ p ∈ sifted x z, T p := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp_rw [sift_eq]
      exact Finset.sum_comm
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ∑ p ∈ oddPrimeSupport x, T p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => tn p hp)
        _ = ∑ j ∈ Finset.range ((x+2).sqrt+1), WeightedChenRows.ap (oddPrimeSupport x) (weight x)
            (fun p => p+2) ((k+2*j)^2) := Finset.sum_comm
        _ ≤ _ := square_ap_parity_tail hx hR
end OrdinaryRows
end ChenMidRange
