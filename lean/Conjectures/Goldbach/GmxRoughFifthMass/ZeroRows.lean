import Main
import Conjectures.Goldbach.AlpogeLiuChenDirectPrimitiveCharacterExplicitBound

/-! Critical zero estimates for an arbitrary transform with Poisson majorant.
Adapted from the platform proof in AlpogeLiuChenDirectPrimitiveCharacterExplicitBound/
ZeroRowAssembly (order comparisons, support reduction and digamma bounds).
The majorant constant is now free, so these lemmas apply at log N ≥ 13. -/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Zeros
open Complex Real DirichletCharacter Filter MeasureTheory Set Finset
open AlcDirectNumeric AlcDirectBridge GoldbachR581

theorem onLine : PrimitiveZeroLineProp :=
  fun m _ χ z _ hz0 hz1 hz => LFunction_eq_zero_re m χ z hz0 hz1 hz

private lemma dirichletOrder_eq_natOrder_strip {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {z : ℂ} (hz : z.re < 1) :
    dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hz
    linarith
  have ha : AnalyticAt ℂ χ.LFunction z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hopen : IsOpen {w : ℂ | w ≠ 1} := isOpen_compl_singleton
    filter_upwards [hopen.mem_nhds hz1] with w hw
    exact χ.differentiableAt_LFunction w (Or.inl hw)
  have hm : meromorphicOrderAt χ.LFunction z ≠ ⊤ := by
    rw [← dirichletOrder_spec χ z]
    exact WithTop.coe_ne_top
  rw [ha.meromorphicOrderAt_eq] at hm
  have hne : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec χ z, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hne]
  simp

private lemma analyticOrderNatAt_LFunction_eq_completed {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) {z : ℂ} (hz0 : 0 < z.re) :
    analyticOrderNatAt χ.LFunction z = (analyticOrderAt χ.completedLFunction z).toNat := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : χ.completedLFunction =ᶠ[nhds z] fun w => χ.gammaFactor w * χ.LFunction w := by
    filter_upwards [hopen.mem_nhds hz0] with w hw
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hw
      linarith
    have hgnz : χ.gammaFactor w ≠ 0 := GBLinnikMajorAnalyticCompletedZeros.Primitive.gamma_nonzero χ hw
    rw [χ.LFunction_eq_completed_div_gammaFactor w (Or.inl hw0), mul_div_cancel₀ _ hgnz]
  have hg_an : AnalyticAt ℂ χ.gammaFactor z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hopen.mem_nhds hz0] with w hw
    exact GBLinnikWeilRightDecomp.gamma_differentiable χ hw
  have hg_nz : χ.gammaFactor z ≠ 0 := GBLinnikMajorAnalyticCompletedZeros.Primitive.gamma_nonzero χ hz0
  have hL_an : AnalyticAt ℂ χ.LFunction z :=
    (χ.differentiable_LFunction hχ).analyticAt z
  have hord : analyticOrderAt χ.completedLFunction z = analyticOrderAt χ.LFunction z := by
    rw [analyticOrderAt_congr heq, analyticOrderAt_fun_mul hg_an hL_an,
      hg_an.analyticOrderAt_eq_zero.mpr hg_nz, zero_add]
  simp [analyticOrderNatAt, hord]

private lemma analyticOrderNatAt_zeta_eq_xi {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    analyticOrderNatAt riemannZeta z = analyticOrderNatAt riemannXi z := by
  have hopen : IsOpen ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < 1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  let fac : ℂ → ℂ := fun w => w * (w - 1) / 2 * Gammaℝ w
  have heq : riemannXi =ᶠ[nhds z] fun w => fac w * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hz0, hz1⟩] with w hw
    have hw0 : w ≠ 0 := by rintro rfl; exact absurd hw.1 (by norm_num)
    have hw1 : w ≠ 1 := by rintro rfl; exact absurd hw.2 (by norm_num)
    have hgnz : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos hw.1
    rw [riemannXi_eq_mul_completedRiemannZeta hw0 hw1,
      riemannZeta_def_of_ne_zero hw0]
    dsimp only [fac]
    field_simp [hgnz]
  have hfac_an : AnalyticAt ℂ fac z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hopen.mem_nhds ⟨hz0, hz1⟩] with w hw
    have hG : DifferentiableAt ℂ Gammaℝ w := by
      have h1 := GBLinnikWeilRightDecomp.gamma_differentiable (1 : DirichletCharacter ℂ 1) hw.1
      have hev : (1 : DirichletCharacter ℂ 1).Even := map_one _
      have heqf : (1 : DirichletCharacter ℂ 1).gammaFactor = Gammaℝ :=
        funext hev.gammaFactor_def
      rwa [heqf] at h1
    exact ((((differentiableAt_id).mul (differentiableAt_id.sub_const 1)).div_const 2)).mul hG
  have hfac_nz : fac z ≠ 0 := by
    have hz0' : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz0; linarith
    have hz1' : z - 1 ≠ 0 := by
      intro h
      have : z = 1 := sub_eq_zero.mp h
      rw [this, Complex.one_re] at hz1
      linarith
    have hgnz : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos hz0
    dsimp only [fac]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hz0' hz1') two_ne_zero) hgnz
  have hZ_an : AnalyticAt ℂ riemannZeta z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hopen.mem_nhds ⟨hz0, hz1⟩] with w hw
    exact differentiableAt_riemannZeta (by rintro rfl; exact absurd hw.2 (by norm_num))
  have hord : analyticOrderAt riemannXi z = analyticOrderAt riemannZeta z := by
    rw [analyticOrderAt_congr heq, analyticOrderAt_fun_mul hfac_an hZ_an,
      hfac_an.analyticOrderAt_eq_zero.mpr hfac_nz, zero_add]
  simp [analyticOrderNatAt, hord]

private lemma re_digamma_half_s0_le (a : ℝ) (ha0 : 0 ≤ a) :
    (deriv Complex.Gamma (((s0val + a) / 2 : ℝ) : ℂ) /
      Complex.Gamma (((s0val + a) / 2 : ℝ) : ℂ)).re ≤
      Real.log ((s0val + a) / 2) := by
  have hx1 : (1 : ℝ) < (s0val + a) / 2 := by linarith [s0val_gt]
  have hx0 : (0 : ℝ) < (s0val + a) / 2 := by linarith
  have h1 := SchoenfeldRH.P4.digamma_ofReal_eq hx0
  rw [Complex.digamma_def, logDeriv_apply] at h1
  rw [h1, Complex.ofReal_re]
  exact (SchoenfeldRH.P4.bounds hx1).2

theorem nonprincipal {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (h : ℝ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hcrit : ∀ {z : ℂ}, z.re = 1 / 2 →
      ‖laplaceTransform h z‖ ≤ A / (Bval^2 + z.im^2)) :
    ‖∑' z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform h) z‖ ≤
      (A/Bval) * (Real.log (m : ℝ) / 2 - 1/50) := by
  have hPZL := onLine
  have hm3 : 3 ≤ m := three_le_of_isPrimitive_ne_one hprim hne
  have hGRH := grh_of_primitiveZeroLine hPZL
  have hHad := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH m hm3 χ hprim Bval 0 Bval_pos
  dsimp only at hHad
  rcases hHad with ⟨_, _, hZsum, hZeq⟩
  let pt : ℝ → ℂ := fun γ => ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I
  let M : ℝ → ℕ := fun γ => (analyticOrderAt χ.completedLFunction (pt γ)).toNat
  let Z : ℝ → ℝ := fun γ => (M γ : ℝ) * Bval / (Bval ^ 2 + (0 - γ) ^ 2)
  have hpt_inj : Function.Injective pt := by
    intro x y hxy
    have him := congrArg Complex.im hxy
    simpa [pt] using him
  have hsupp : ∀ z : ℂ, z ∉ Set.range pt →
      dirichletCriticalZeroTerm χ (laplaceTransform h) z = 0 := by
    intro z hz
    unfold dirichletCriticalZeroTerm
    split_ifs with hs
    · have hord := dirichletOrder_eq_natOrder_strip χ hs.2
      by_cases hL0 : χ.LFunction z = 0
      · have hre : z.re = 1 / 2 := hPZL m χ z hprim hs.1 hs.2 hL0
        exfalso
        apply hz
        refine ⟨z.im, ?_⟩
        apply Complex.ext <;> simp [pt, hre]
      · have han : AnalyticAt ℂ χ.LFunction z :=
          (χ.differentiable_LFunction hne).analyticAt z
        have h0 : analyticOrderNatAt χ.LFunction z = 0 := by
          simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr hL0]
        simp [hord, h0]
    · rfl
  have htsum_eq : ∑' z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform h) z =
      ∑' γ : ℝ, dirichletCriticalZeroTerm χ (laplaceTransform h) (pt γ) := by
    have hsub : Function.support (fun z : ℂ => dirichletCriticalZeroTerm χ (laplaceTransform h) z) ⊆
        Set.range pt := fun z hz => by
      by_contra hnot
      exact hz (hsupp z hnot)
    exact (hpt_inj.tsum_eq hsub).symm
  rw [htsum_eq]
  have hBpos : 0 < Bval := Bval_pos
  let Kcoeff : ℝ := A / Bval
  have hKpos : 0 ≤ Kcoeff := by dsimp only [Kcoeff]; positivity
  have hterm_le : ∀ γ : ℝ,
      ‖dirichletCriticalZeroTerm χ (laplaceTransform h) (pt γ)‖ ≤ Kcoeff * Z γ := by
    intro γ
    have hre : (pt γ).re = 1 / 2 := by simp [pt]
    have him : (pt γ).im = γ := by simp [pt]
    have hmem : (pt γ).re ∈ Set.Ioo (0 : ℝ) 1 := by rw [hre]; norm_num
    unfold dirichletCriticalZeroTerm
    rw [ite_eq_left hmem, dirichletOrder_eq_natOrder_strip χ hmem.2,
      analyticOrderNatAt_LFunction_eq_completed χ hne hmem.1]
    simp only [Int.cast_natCast, norm_mul, Complex.norm_natCast]
    have hlap := hcrit hre
    rw [him] at hlap
    have hZ_rw : Kcoeff * Z γ = (M γ : ℝ) * (A / (Bval^2 + γ^2)) := by
      dsimp only [Kcoeff,Z]
      rw [zero_sub,neg_sq]
      field_simp
    rw [hZ_rw]
    exact mul_le_mul_of_nonneg_left hlap (Nat.cast_nonneg _)
  have hZsum' : Summable Z := by
    convert hZsum using 1
    funext γ
    simp only [Z, M, pt, add_zero]
  have hnorm_sum : Summable (fun γ : ℝ => ‖dirichletCriticalZeroTerm χ (laplaceTransform h) (pt γ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hZsum'.mul_left Kcoeff)
  have hsum_le : ‖∑' γ : ℝ, dirichletCriticalZeroTerm χ (laplaceTransform h) (pt γ)‖ ≤
      Kcoeff * (∑' γ : ℝ, Z γ) := by
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    rw [← tsum_mul_left]
    exact hnorm_sum.tsum_le_tsum hterm_le (hZsum'.mul_left Kcoeff)
  have hZ_eq' : ∑' γ : ℝ, Z γ =
      (deriv χ.LFunction (s0val : ℂ) / χ.LFunction (s0val : ℂ)).re +
        Real.log ((m : ℝ) / Real.pi) / 2 +
        (deriv Complex.Gamma (((s0val : ℂ) + (if χ (-1 : ZMod m) = 1 then (0 : ℂ) else 1)) / 2) /
          Complex.Gamma (((s0val : ℂ) + (if χ (-1 : ZMod m) = 1 then (0 : ℂ) else 1)) / 2)).re / 2 := by
    have hpt_s : ((1 / 2 + Bval : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = (s0val : ℂ) := by
      simp only [s0val, Complex.ofReal_zero, zero_mul, add_zero]
    have hZ_fun : Z = fun γ : ℝ =>
        ((analyticOrderAt χ.completedLFunction (((1 / 2 + 0 : ℝ) : ℂ) + (γ : ℂ) * I)).toNat : ℝ) *
          Bval / (Bval ^ 2 + (0 - γ) ^ 2) := by
      funext γ
      simp only [Z, M, pt, add_zero]
    rw [hZ_fun, hZeq, hpt_s]
  have hdigamma :
      (deriv Complex.Gamma (((s0val : ℂ) + (if χ (-1 : ZMod m) = 1 then (0 : ℂ) else 1)) / 2) /
        Complex.Gamma (((s0val : ℂ) + (if χ (-1 : ZMod m) = 1 then (0 : ℂ) else 1)) / 2)).re ≤
        Real.log ((s0val + 1) / 2) := by
    split_ifs
    · have h0 : (((s0val : ℂ) + 0) / 2) = (((s0val + 0) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h0]
      refine (re_digamma_half_s0_le 0 le_rfl).trans ?_
      exact Real.log_le_log (by linarith [s0val_gt]) (by linarith)
    · have h1 : (((s0val : ℂ) + 1) / 2) = (((s0val + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1]
      exact re_digamma_half_s0_le 1 (by norm_num)
  have hLre := re_logDeriv_LFunction_le_s0val χ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_div : Real.log ((m : ℝ) / Real.pi) = Real.log (m : ℝ) - Real.log Real.pi :=
    Real.log_div hm_pos.ne' Real.pi_ne_zero
  have hZ_upper : ∑' γ : ℝ, Z γ ≤ Real.log (m : ℝ) / 2 - 1 / 50 := by
    rw [hZ_eq', hlog_div]
    linarith [nonprincipal_const_slack]
  exact hsum_le.trans (mul_le_mul_of_nonneg_left hZ_upper hKpos)

private lemma re_LSeries_vonMangoldt_nonneg_at_s0 :
    0 ≤ (LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (s0val : ℂ)).re := by
  have hs0 : (1 : ℝ) < (s0val : ℂ).re := by simp; linarith [s0val_gt]
  have hsum : Summable (fun n : ℕ =>
      LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) (s0val : ℂ) n) := by
    have := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (s0val : ℂ)) hs0
    exact this
  rw [LSeries, Complex.re_tsum hsum]
  apply tsum_nonneg
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn]
    have hcpow : ((n : ℂ) ^ (s0val : ℂ)) = (((n : ℝ) ^ s0val : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast n, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem principal (h : ℝ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hcrit : ∀ {z : ℂ}, z.re = 1 / 2 →
      ‖laplaceTransform h z‖ ≤ A / (Bval^2 + z.im^2)) :
    ‖∑' z : ℂ, dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (laplaceTransform h) z‖ ≤
      (A/Bval) * (41/100) := by
  have hPZL := onLine
  have hRH : RiemannHypothesis := rh_of_primitiveZeroLine hPZL
  have hPois := SchoenfeldRH.hasSum_poisson hRH Bval_pos
  have hBpos : 0 < Bval := Bval_pos
  let Kcoeff : ℝ := A / Bval
  have hKpos : 0 ≤ Kcoeff := by dsimp only [Kcoeff]; positivity
  let Z : {ρ : ℂ // riemannXi ρ = 0} → ℝ := fun ρ =>
    (analyticOrderNatAt riemannXi ρ : ℝ) * (Bval / (Bval ^ 2 + (ρ : ℂ).im ^ 2))
  have hsupp : ∀ z : ℂ, z ∉ Set.range (Subtype.val : {ρ : ℂ // riemannXi ρ = 0} → ℂ) →
      dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (laplaceTransform h) z = 0 := by
    intro z hz
    unfold dirichletCriticalZeroTerm
    split_ifs with hs
    · have hord := dirichletOrder_eq_natOrder_strip (1 : DirichletCharacter ℂ 1) hs.2
      rw [DirichletCharacter.LFunction_modOne_eq, analyticOrderNatAt_zeta_eq_xi hs.1 hs.2] at hord
      have hxi_nz : riemannXi z ≠ 0 := by
        intro h0
        exact hz ⟨⟨z, h0⟩, rfl⟩
      have han : AnalyticAt ℂ riemannXi z :=
        differentiable_riemannXi.analyticAt z
      have h0 : analyticOrderNatAt riemannXi z = 0 := by
        simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr hxi_nz]
      simp [hord, h0]
    · rfl
  have htsum_eq :
      ∑' z : ℂ, dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (laplaceTransform h) z =
      ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (laplaceTransform h) (ρ : ℂ) := by
    have hsub : Function.support
        (fun z : ℂ => dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (laplaceTransform h) z) ⊆
        Set.range (Subtype.val : {ρ : ℂ // riemannXi ρ = 0} → ℂ) := fun z hz => by
      by_contra hnot
      exact hz (hsupp z hnot)
    exact (Subtype.val_injective.tsum_eq hsub).symm
  rw [htsum_eq]
  have hterm_le : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      ‖dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (laplaceTransform h) (ρ : ℂ)‖ ≤
        Kcoeff * Z ρ := by
    intro ρ
    have hre : (ρ : ℂ).re = 1 / 2 := SchoenfeldRH.riemannXi_zero_re_of_RH hRH ρ.property
    have hmem : (ρ : ℂ).re ∈ Set.Ioo (0 : ℝ) 1 := by rw [hre]; norm_num
    unfold dirichletCriticalZeroTerm
    rw [ite_eq_left hmem, dirichletOrder_eq_natOrder_strip (1 : DirichletCharacter ℂ 1) hmem.2,
      DirichletCharacter.LFunction_modOne_eq, analyticOrderNatAt_zeta_eq_xi hmem.1 hmem.2]
    simp only [Int.cast_natCast, norm_mul, Complex.norm_natCast]
    have hlap := hcrit hre
    have hZ_rw : Kcoeff * Z ρ =
        (analyticOrderNatAt riemannXi ρ : ℝ) * (A / (Bval^2 + (ρ:ℂ).im^2)) := by
      dsimp only [Kcoeff,Z]
      field_simp
    rw [hZ_rw]
    exact mul_le_mul_of_nonneg_left hlap (Nat.cast_nonneg _)
  have hnorm_sum : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      ‖dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (laplaceTransform h) (ρ : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hPois.summable.mul_left Kcoeff)
  have hsum_le :
      ‖∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (laplaceTransform h) (ρ : ℂ)‖ ≤
      Kcoeff * (deriv riemannXi ((Bval + 1 / 2 : ℝ) : ℂ) /
        riemannXi ((Bval + 1 / 2 : ℝ) : ℂ)).re := by
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    calc
      (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          ‖dirichletCriticalZeroTerm (1 : DirichletCharacter ℂ 1) (laplaceTransform h) (ρ : ℂ)‖)
          ≤ ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, Kcoeff * Z ρ :=
        hnorm_sum.tsum_le_tsum hterm_le (hPois.summable.mul_left Kcoeff)
      _ = Kcoeff * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, Z ρ := tsum_mul_left
      _ = Kcoeff * (deriv riemannXi ((Bval + 1 / 2 : ℝ) : ℂ) /
            riemannXi ((Bval + 1 / 2 : ℝ) : ℂ)).re := by
        rw [hPois.tsum_eq]
  have hs0_eq : ((Bval + 1 / 2 : ℝ) : ℂ) = (s0val : ℂ) := by
    unfold s0val; push_cast; ring
  rw [hs0_eq] at hsum_le
  have hs0_gt1 : (1 : ℝ) < (s0val : ℂ).re := by simp; linarith [s0val_gt]
  have hkey := SchoenfeldRH.logDeriv_riemannZeta_eq hs0_gt1
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0_gt1
  have hLnn : 0 ≤ (LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (s0val : ℂ)).re :=
    re_LSeries_vonMangoldt_nonneg_at_s0
  have hdig : (Complex.digamma ((s0val : ℂ) / 2)).re ≤ Real.log (s0val / 2) := by
    have h0 : (s0val : ℂ) / 2 = (((s0val + 0) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.digamma_def, logDeriv_apply, h0]
    simpa using re_digamma_half_s0_le 0 le_rfl
  have hxi_eq : deriv riemannXi (s0val : ℂ) / riemannXi (s0val : ℂ) =
      -LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (s0val : ℂ) +
        1 / (s0val : ℂ) + 1 / ((s0val : ℂ) - 1) - (Real.log Real.pi : ℂ) / 2 +
        Complex.digamma ((s0val : ℂ) / 2) / 2 := by
    linear_combination (-1 : ℂ) * hkey + hL
  have hxi_re : (deriv riemannXi (s0val : ℂ) / riemannXi (s0val : ℂ)).re ≤
      1 / s0val + 1 / (s0val - 1) - Real.log Real.pi / 2 + Real.log (s0val / 2) / 2 := by
    rw [hxi_eq]
    have h1 : (1 / (s0val : ℂ)).re = 1 / s0val := by rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have h2 : (1 / ((s0val : ℂ) - 1)).re = 1 / (s0val - 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    have h3 : (((Real.log Real.pi : ℂ) / 2)).re = Real.log Real.pi / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div, Complex.ofReal_re]
    have h4 : (Complex.digamma ((s0val : ℂ) / 2) / 2).re = (Complex.digamma ((s0val : ℂ) / 2)).re / 2 := by
      rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, h1, h2, h3, h4]
    linarith
  have hxi_nn : 0 ≤ (deriv riemannXi (s0val : ℂ) / riemannXi (s0val : ℂ)).re := by
    rw [← hs0_eq, ← hPois.tsum_eq]
    exact tsum_nonneg (fun ρ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg hBpos.le (by positivity)))
  have hnum :
      1 / s0val + 1 / (s0val - 1) - Real.log Real.pi / 2 + Real.log (s0val / 2) / 2 ≤
      41/100 := by
    have hinside := hxi_nn.trans hxi_re
    linarith only [principal_zero_row_coeff,
      mul_le_mul_of_nonneg_right three_div_five_Bval_ge hinside]
  exact hsum_le.trans (mul_le_mul_of_nonneg_left (hxi_re.trans hnum) hKpos)

end Conjectures.Goldbach.GmxRoughFifthMass.Zeros
