import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression_P02
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds_P02

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction

open BuchstabSwitchingK2.SmoothExplicitFormula

open scoped BigOperators

noncomputable section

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
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by lia)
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

private lemma ordQuad_LFunction_pole_at_zero_even {f : ℕ} [NeZero f]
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
    have h1 := integrable_LSeries_ordQuadWeight ((fun n : ℕ => (ψ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ)))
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
          lia
        · have : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
          have hltZ : Int.floor ρ.im < (M : ℤ) + 1 := by exact_mod_cast this
          lia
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

theorem abs_smoothedPsiAll_ordQuad_sub_sixth_le_zeroSum
    (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) ∧
      |smoothedPsiAll ordQuadKernel x - x / 6| ≤
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) *
          Real.sqrt x + 70 * x ^ (-(1 / 4 : ℝ)) + ε := by
  classical
  let FZ : ℂ → ℂ := fun s => (-(deriv riemannZeta s / riemannZeta s)) * ordQuadWeight x s
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 :=
    fun M hM => horizontal_zeta_neg_quarter_bound hRH hM
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hFZ_int : Integrable (fun y : ℝ => FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have h1 := integrable_LSeries_ordQuadWeight ((fun n : ℕ => (Λ n : ℂ)))
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; norm_num)) hx
    refine h1.congr (Eventually.of_forall fun y => ?_)
    have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    dsimp [FZ]; rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div]
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -Tseq M..Tseq M, FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        ((x / 6 : ℝ) : ℂ)‖)
      atTop (𝓝 |smoothedPsiAll ordQuadKernel x - x / 6|) := by
    have hv := smoothedPsiAll_ordQuad_eq_vertical_integral hx
    have ht := (((intervalIntegral_tendsto_integral hFZ_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).sub_const ((x / 6 : ℝ) : ℂ)).norm
    rw [← hv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
    exact ht
  set C_hor : ℝ := 3050 * 676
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
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hV1_close : |smoothedPsiAll ordQuadKernel x - x / 6| ≤
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        ((x / 6 : ℝ) : ℂ)‖ + ε / 2 := by
    have h := hM₁ M (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have herr_small : errSeq M ≤ ε / 2 := by
    have h := hM₂ M (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [errSeq, C_hor]; positivity)] at h
    exact h.le
  let stripSpec := fun n : ℤ => local_expansion_zeta_at_height ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      ρ ≠ 1 → riemannZeta ρ = 0 → ρ ∈ Z_strip n := fun n ρ hb hne1 hz => by
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hne1, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ riemannZeta ρ = 0)
  have hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
    have h := (Finset.mem_filter.mp hρ).2; exact ⟨h.1, h.2.2.2⟩
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (-1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) := fun ρ => by
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      have hne1 : ρ ≠ 1 := fun h1 => by rw [h1] at h; norm_num at h
      exact ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1, hne1, h.2.2.2⟩
    · rintro ⟨hre1, _, him1, him2, hne1, hz⟩
      have hnot_triv : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hhalf : ρ.re = 1 / 2 := hRH ρ hz hnot_triv hne1
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩, hhalf, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          have hgtZ : -(M : ℤ) - 2 < Int.floor ρ.im := by exact_mod_cast this
          lia
        · have : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
          have hltZ : Int.floor ρ.im < (M : ℤ) + 1 := by exact_mod_cast this
          lia
      · refine hZ_strip_mem (Int.floor ρ.im) ρ ?_ hne1 hz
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
  have h1_notS : (1 : ℂ) ∉ S_zeros := fun h => ((hS_iff 1).mp h).2.2.2.2.1 rfl
  let S_poles : Finset ℂ := insert (1 : ℂ) S_zeros
  let res : ℂ → ℂ := fun p =>
    if p = 1 then ((x / 6 : ℝ) : ℂ)
    else -((analyticOrderNatAt riemannZeta p : ℂ) * ordQuadWeight x p)
  have hrect_regular : ∀ s ∈ (Set.Icc (-1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      s ≠ 1 ∧ riemannZeta s ≠ 0 := by
    rintro s ⟨hsR, hsP⟩
    have hs1 : s ≠ 1 := fun h1 => hsP (by rw [h1]; exact Finset.mem_insert_self 1 S_zeros)
    refine ⟨hs1, fun h0 => ?_⟩
    have hsZ : s ∉ S_zeros := fun hz => hsP (Finset.mem_insert_of_mem hz)
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
    · have hq := (norm_logDeriv_zeta_neg_quarter_le hRH s.im).1
      have hs14 : ((-1 / 4 : ℂ) + (s.im : ℂ) * I) = s := by
        apply Complex.ext <;> simp [← hxeq1]
      rw [hs14] at hq; exact hq h0
    · rcases eq_or_lt_of_le hx2' with hxeq2 | hxlt2
      · exact riemannZeta_ne_zero_of_one_lt_re (by linarith) h0
      · rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
        · have hh := (hTM_hor s.re (-T') hx1' hx2' (Or.inr rfl)).1
          have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by apply Complex.ext <;> simp [← hyeq1]
          rw [hs_bot] at hh; exact hh h0
        · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
          · have hh := (hTM_hor s.re T' hx1' hx2' (Or.inl rfl)).1
            have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by apply Complex.ext <;> simp [hyeq2]
            rw [hs_top] at hh; exact hh h0
          · exact hsZ ((hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, hs1, h0⟩)
  have hFZ_diff : DifferentiableOn ℂ FZ
      ((Set.Icc (-1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := fun s hs => by
    rcases hrect_regular s hs with ⟨hs1, hne0⟩
    have hs_re : -1 < s.re := by
      have hmem := hs.1; rw [mem_reProdIm, Set.mem_Icc] at hmem; linarith [hmem.1.1]
    have hanz : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
    exact (((hanz.deriv.differentiableAt.fun_div hanz.differentiableAt hne0).fun_neg).fun_mul
      (differentiableAt_ordQuadWeight hx hs_re)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FZ s = res p / (s - p) + g s := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hpZ
    · obtain ⟨g₁, hg₁, hpole1⟩ := neg_logDeriv_riemannZeta_near_one
      obtain ⟨G, hG, hev⟩ := pos_mul_eq_residue_div_add_analytic hg₁
        (analyticAt_ordQuadWeight hx (by simp)) hpole1
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      dsimp [FZ, res]; simp only [↓reduceIte]
      rw [one_mul, ordQuadWeight_one] at hs; exact hs
    · rcases (hS_iff p).mp hpZ with ⟨hp_re14, _, _, _, hp_ne1, _⟩
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, riemannZeta z = 0 := fun hev => by
        have hev1 : riemannZeta₁ =ᶠ[𝓝 p] 0 := by
          filter_upwards [hev, isOpen_ne.mem_nhds hp_ne1] with z hz hz1
          have h1 := riemannZeta_eq_inv_sub_mul hz1
          rw [hz, eq_comm, mul_eq_zero] at h1
          exact h1.resolve_left (inv_ne_zero (sub_ne_zero.mpr hz1))
        have han1 : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
          differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
        have h01 := han1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          convex_univ.isPreconnected (Set.mem_univ p) hev1 (Set.mem_univ (1 : ℂ))
        rw [riemannZeta₁_one, Pi.zero_apply] at h01
        exact one_ne_zero h01
      obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p
        (analyticOn_riemannZeta p hp_ne1) hnot_zero
      obtain ⟨G, hG, hev⟩ := neg_mul_eq_residue_div_add_analytic hg₀
        (analyticAt_ordQuadWeight hx (by linarith)) (hld.mono fun _ hs => hs.2)
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      simpa [FZ, res, hp_ne1] using hs
  have hres_eq := residue_rectangle_simple_poles FZ (-1 / 4) (3 / 2) (-T') T' S_poles res
    (by norm_num) (by linarith [show (2 : ℝ) ≤ T' by exact le_trans (by exact_mod_cast hM) hTM1])
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hpZ
      · exact ⟨by norm_num, by norm_num, by simp; linarith [show (2 : ℝ) ≤ T' by exact le_trans (by exact_mod_cast hM) hTM1],
          by simp; linarith [show (2 : ℝ) ≤ T' by exact le_trans (by exact_mod_cast hM) hTM1]⟩
      · rcases (hS_iff p).mp hpZ with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hFZ_diff hpoles
  have hshift := contour_vertical_shift_identity (-1 / 4) (3 / 2) (-T') T' FZ
    (∑ p ∈ S_poles, res p) hres_eq
  have hres_split : ∑ p ∈ S_poles, res p =
      ((x / 6 : ℝ) : ℂ) + ∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ) := by
    dsimp [S_poles]; rw [Finset.sum_insert h1_notS]
    congr 1
    · simp [res]
    · refine Finset.sum_congr rfl fun ρ hρ => by simp [res, ((hS_iff ρ).mp hρ).2.2.2.2.1]
  have hR_bound : ‖∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ)‖ ≤
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt x := by
    calc ‖∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ)‖
        ≤ ∑ ρ ∈ S_zeros, ‖-((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ)‖ := norm_sum_le _ _
      _ = (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [norm_neg, norm_mul, Complex.norm_natCast, norm_ordQuadWeight hx, norm_ordMellinQuad_eq,
            (hS_crit ρ hρ).1, ← Real.sqrt_eq_rpow]; ring
  have hT'_ge1 : 1 ≤ T' := by linarith [show (2 : ℝ) ≤ T' by exact le_trans (by exact_mod_cast hM) hTM1]
  have hV0_bound := left_edge_bound_ordQuad_zeta hRH hx hT'_ge1
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    have hsq_le : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 ≤ 676 * (M : ℝ) := by
      have h1440 : Real.log 1440 ≤ 10 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 := pow_le_pow_left₀ (by norm_num) h1 10
        rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at h10
        have : (1440 : ℝ) ≤ (5 / 2 : ℝ) ^ (10 : ℕ) := by norm_num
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
      have hL : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 26 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; linarith
      have hlog_nn : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) := Real.log_nonneg (by nlinarith)
      have hsq1 := pow_le_pow_left₀ hlog_nn hL 2
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hsq1
      have hhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      nlinarith
    dsimp [FZ, errSeq, C_hor]
    refine horiz_diff_bound_ordQuad (fun s => deriv riemannZeta s / riemannZeta s) (3050 * 676)
      hx hM hTM1 (by norm_num) fun xr yr hx1' hx2' hyr => ?_
    exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans (by linarith)
  have hneg14_cast : (((-1 / 4 : ℝ) : ℂ)) = (-1 / 4 : ℂ) := by norm_num
  have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hneg14_cast, h32_cast] at hshift
  have hshift_sub :
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) - ((x / 6 : ℝ) : ℂ) =
        (∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ)) +
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((-1 / 4 : ℂ) + (y : ℂ) * I)) +
        (I / (2 * (Real.pi : ℂ))) *
          ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
           (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))) := by
    rw [hshift, hres_split]; ring
  refine ⟨S_zeros, hS_crit, ?_⟩
  rw [hshift_sub] at hV1_close
  have htri1 := norm_add_le
    ((∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ)) +
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((-1 / 4 : ℂ) + (y : ℂ) * I))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))))
  have htri2 := norm_add_le
    (∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((-1 / 4 : ℂ) + (y : ℂ) * I))
  dsimp [FZ] at htri1 htri2 hV1_close hH_tot
  linarith

def ordCesaroWeight (x : ℝ) (s : ℂ) : ℂ :=
  mellinCesaro s * (x : ℂ) ^ s

private lemma norm_ordCesaroWeight {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖ordCesaroWeight x s‖ = ‖mellinCesaro s‖ * x ^ s.re := by
  unfold ordCesaroWeight
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]

private lemma ordCesaroWeight_one (x : ℝ) : ordCesaroWeight x 1 = ((x / 2 : ℝ) : ℂ) := by
  unfold ordCesaroWeight mellinCesaro
  rw [Complex.cpow_one]; push_cast; ring

private lemma differentiableAt_ordCesaroWeight {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (ordCesaroWeight x) s := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const (1 : ℂ))
  have hmel : DifferentiableAt ℂ mellinCesaro s :=
    (differentiableAt_const (1 : ℂ)).div hden (mul_ne_zero hs0 hs1)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact hmel.mul hpow

private lemma analyticAt_ordCesaroWeight {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (ordCesaroWeight x) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (ordCesaroWeight x) {z : ℂ | 0 < z.re} := fun z hz =>
    (differentiableAt_ordCesaroWeight hx hz).differentiableWithinAt
  exact hdiff.analyticOnNhd hopen s hs

private lemma integrable_LSeries_ordCesaroWeight (a : ℕ → ℂ)
    (hsum : LSeriesSummable a (3 / 2 : ℂ)) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ => LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) *
      ordCesaroWeight x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
  have hhs : Continuous (fun y : ℝ => (3 / 2 : ℂ) + (y : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hmel_cont : Continuous (fun y : ℝ => mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have h1 : Continuous (fun y : ℝ => ((3 / 2 : ℂ) + (y : ℂ) * I) + 1) := hhs.add continuous_const
    simp_rw [mellinCesaro, one_div]
    exact (hhs.mul h1).inv₀ fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp))
        (Complex.ne_zero_of_re_pos (by simp; norm_num))
  have hvi : Integrable (fun y : ℝ => ‖mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I)‖) := by
    refine integrable_inv_one_add_sq.mono' hmel_cont.norm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), inv_eq_one_div]
    unfold mellinCesaro
    rw [norm_div, norm_one, norm_mul]
    have h1sq : (9 / 4 : ℝ) + y ^ 2 ≤ ‖(3 / 2 : ℂ) + (y : ℂ) * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have h2sq : (25 / 4 : ℝ) + y ^ 2 ≤ ‖((3 / 2 : ℂ) + (y : ℂ) * I) + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hprod_sq : (1 + y ^ 2) ^ 2 ≤ (‖(3 / 2 : ℂ) + (y : ℂ) * I‖ * ‖((3 / 2 : ℂ) + (y : ℂ) * I) + 1‖) ^ 2 := by
      rw [mul_pow]; nlinarith [mul_le_mul h1sq h2sq (by positivity) (sq_nonneg _), sq_nonneg y]
    have hprod : 1 + y ^ 2 ≤ ‖(3 / 2 : ℂ) + (y : ℂ) * I‖ * ‖((3 / 2 : ℂ) + (y : ℂ) * I) + 1‖ :=
      le_of_sq_le_sq hprod_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hprod
  have hcont_w : Continuous (fun y : ℝ => ordCesaroWeight x ((3 / 2 : ℂ) + (y : ℂ) * I)) :=
    hmel_cont.mul (hhs.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hcont_L : Continuous (fun y : ℝ => LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    unfold LSeries
    refine continuous_tsum (fun n => ?_) hsum_norm (fun n y => ?_)
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div (hhs.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl hn0
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  refine (hvi.const_mul ((∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * x ^ (3 / 2 : ℝ))).mono'
    (hcont_L.mul hcont_w).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_ordCesaroWeight hx]
  have hL_bd : ‖LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ ∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
    unfold LSeries
    have hsumm_y : Summable (fun n : ℕ => ‖LSeries.term a ((3 / 2 : ℂ) + (y : ℂ) * I) n‖) := by
      refine hsum_norm.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
    refine (norm_tsum_le_tsum_norm hsumm_y).trans_eq ?_
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  have hre : ((3 / 2 : ℂ) + (y : ℂ) * I).re = 3 / 2 := by simp
  rw [hre]
  calc ‖LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * (‖mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * x ^ (3 / 2 : ℝ))
      ≤ (∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * (‖mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL_bd (by positivity)
    _ = (∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * x ^ (3 / 2 : ℝ) *
          ‖mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I)‖ := by ring

private lemma norm_mellinCesaro_quarter_le_16_div_5 (y : ℝ) :
    ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 16 / 5 := by
  unfold mellinCesaro
  rw [norm_div, norm_one, norm_mul]
  have h1 : 1 / 4 ≤ ‖(1 / 4 : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.re_le_norm ((1 / 4 : ℂ) + (y : ℂ) * I); simpa using this
  have h2 : 5 / 4 ≤ ‖((1 / 4 : ℂ) + (y : ℂ) * I) + 1‖ := by
    have := Complex.re_le_norm (((1 / 4 : ℂ) + (y : ℂ) * I) + 1); simp at this; linarith
  have hprod : 5 / 16 ≤ ‖(1 / 4 : ℂ) + (y : ℂ) * I‖ * ‖((1 / 4 : ℂ) + (y : ℂ) * I) + 1‖ := by nlinarith
  exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hprod).trans (by norm_num)

private lemma norm_mellinCesaro_quarter_le_inv_sq {y : ℝ} (hy : 1 ≤ |y|) :
    ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 1 / y ^ 2 := by
  unfold mellinCesaro
  rw [norm_div, norm_one, norm_mul]
  have h1 : |y| ≤ ‖(1 / 4 : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm ((1 / 4 : ℂ) + (y : ℂ) * I); simpa using this
  have h2 : |y| ≤ ‖((1 / 4 : ℂ) + (y : ℂ) * I) + 1‖ := by
    have := Complex.abs_im_le_norm (((1 / 4 : ℂ) + (y : ℂ) * I) + 1); simpa using this
  have hprod : y ^ 2 ≤ ‖(1 / 4 : ℂ) + (y : ℂ) * I‖ * ‖((1 / 4 : ℂ) + (y : ℂ) * I) + 1‖ := by
    have hsq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg y]
  exact div_le_div_of_nonneg_left zero_le_one (by nlinarith [sq_abs y]) hprod

private lemma continuous_norm_mellinCesaro_quarter :
    Continuous (fun y : ℝ => ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) := by
  unfold mellinCesaro
  have hs : Continuous (fun y : ℝ => (1 / 4 : ℂ) + (y : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact (continuous_const.div (hs.mul (hs.add continuous_const)) fun y =>
    mul_ne_zero (Complex.ne_zero_of_re_pos (by simp))
      (Complex.ne_zero_of_re_pos (by simp; norm_num))).norm

private lemma norm_mellinCesaro_quarter_neg (y : ℝ) :
    ‖mellinCesaro ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * I)‖ =
      ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ := by
  have hc : (1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * I = starRingEnd ℂ ((1 / 4 : ℂ) + (y : ℂ) * I) := by
    apply Complex.ext <;> simp
  unfold mellinCesaro
  rw [hc]
  have hmap : 1 / (starRingEnd ℂ ((1 / 4 : ℂ) + (y : ℂ) * I) * (starRingEnd ℂ ((1 / 4 : ℂ) + (y : ℂ) * I) + 1)) =
      starRingEnd ℂ (1 / (((1 / 4 : ℂ) + (y : ℂ) * I) * (((1 / 4 : ℂ) + (y : ℂ) * I) + 1))) := by
    simp [map_mul, map_add]
  rw [hmap, Complex.norm_conj]

private lemma integral_inv_sq_Icc_le_one {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in (1 : ℝ)..T, (1 : ℝ) / y ^ 2 ≤ 1 := by
  have hder : ∀ y ∈ Set.uIcc (1 : ℝ) T, HasDerivAt (fun t : ℝ => -(1 : ℝ) / t) ((1 : ℝ) / y ^ 2) y := by
    intro y hy
    rw [Set.uIcc_of_le hT] at hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have h := (hasDerivAt_inv hy0).neg
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [div_eq_mul_inv]) |>.congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun y : ℝ => (1 : ℝ) / y ^ 2) (Set.uIcc 1 T) :=
    continuousOn_const.div (continuousOn_pow 2) fun y hy => by
      rw [Set.uIcc_of_le hT] at hy; exact pow_ne_zero 2 (ne_of_gt (by linarith [hy.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  have hT_pos : 0 < T := by linarith
  have h1T : 0 < 1 / T := by positivity
  rw [neg_div, neg_div, div_one]; linarith

theorem integral_norm_mellinCesaro_quarter_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in -T..T, ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 9 := by
  have hc := continuous_norm_mellinCesaro_quarter
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-T) (-1)) (hc.intervalIntegrable (-1) T),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 1) (hc.intervalIntegrable 1 T)]
  have hmid : ∫ y : ℝ in (-1 : ℝ)..1, ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 32 / 5 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (hc.intervalIntegrable (-1) 1) intervalIntegrable_const fun y _ => norm_mellinCesaro_quarter_le_16_div_5 y
    norm_num at h; exact h
  have hright : ∫ y : ℝ in (1 : ℝ)..T, ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 1 := by
    have hcont_r : ContinuousOn (fun y : ℝ => (1 : ℝ) / y ^ 2) (Set.uIcc 1 T) :=
      continuousOn_const.div (continuousOn_pow 2) fun y hy => by
        rw [Set.uIcc_of_le hT] at hy; exact pow_ne_zero 2 (ne_of_gt (by linarith [hy.1]))
    have h := intervalIntegral.integral_mono_on (μ := volume) hT
      (hc.intervalIntegrable 1 T) hcont_r.intervalIntegrable fun y hy =>
        norm_mellinCesaro_quarter_le_inv_sq (by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1)
    exact h.trans (integral_inv_sq_Icc_le_one hT)
  have hleft : ∫ y : ℝ in -T..(-1 : ℝ), ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 1 := by
    have hchg := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := T)
      (fun y : ℝ => ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)
    simp_rw [norm_mellinCesaro_quarter_neg] at hchg
    rw [← hchg]; exact hright
  linarith

theorem integral_log_mul_norm_mellinCesaro_quarter_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in -T..T, Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 26 := by
  have hc : Continuous (fun y : ℝ => Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) :=
    (Continuous.log (f := fun y : ℝ => 5 + |y|) (continuous_const.add continuous_abs)
      (fun y => by positivity)).mul continuous_norm_mellinCesaro_quarter
  have hlog6 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-T) (-1)) (hc.intervalIntegrable (-1) T),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 1) (hc.intervalIntegrable 1 T)]
  have hmid : ∫ y : ℝ in (-1 : ℝ)..1, Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 64 / 5 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (hc.intervalIntegrable (-1) 1) intervalIntegrable_const fun y hy => by
        have habs : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
        have hlg : Real.log (5 + |y|) ≤ 2 := (Real.log_le_log (by positivity) (by linarith)).trans hlog6
        exact mul_le_mul hlg (norm_mellinCesaro_quarter_le_16_div_5 y) (norm_nonneg _) (by norm_num)
    norm_num at h; exact h
  have hright : ∫ y : ℝ in (1 : ℝ)..T, Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 6 := by
    have hcont1 : ContinuousOn (fun y : ℝ => (2 : ℝ) * ((1 : ℝ) / y ^ 2)) (Set.uIcc 1 T) :=
      continuousOn_const.mul (continuousOn_const.div (continuousOn_pow 2) fun y hy => by
        rw [Set.uIcc_of_le hT] at hy; exact pow_ne_zero 2 (ne_of_gt (by linarith [hy.1])))
    have hcont2 : ContinuousOn (fun y : ℝ => (2 : ℝ) * y ^ (-(3 / 2 : ℝ))) (Set.uIcc 1 T) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun y hy => Or.inl (by
        rw [Set.uIcc_of_le hT] at hy; dsimp only [id]; linarith [hy.1]))
    have hcont12 : ContinuousOn (fun y : ℝ => (2 : ℝ) * ((1 : ℝ) / y ^ 2) + (2 : ℝ) * y ^ (-(3 / 2 : ℝ))) (Set.uIcc 1 T) :=
      hcont1.add hcont2
    have h := intervalIntegral.integral_mono_on (μ := volume) hT (hc.intervalIntegrable 1 T)
      hcont12.intervalIntegrable fun y hy => by
        have hy_pos : 0 < y := by linarith [hy.1]
        rw [abs_of_pos hy_pos]
        have h5y : 5 + y ≤ 6 * y := by linarith [hy.1]
        have hlg1 : Real.log (5 + y) ≤ Real.log 6 + Real.log y := by
          rw [← Real.log_mul (by norm_num) hy_pos.ne']; exact Real.log_le_log (by positivity) h5y
        have hlg2 : Real.log y ≤ 2 * y ^ (1 / 2 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (show 0 < y ^ (1 / 2 : ℝ) by positivity)
          rw [Real.log_rpow hy_pos] at h1; linarith
        have hlg : Real.log (5 + y) ≤ 2 + 2 * y ^ (1 / 2 : ℝ) := by linarith
        have hm := norm_mellinCesaro_quarter_le_inv_sq (by rw [abs_of_pos hy_pos]; exact hy.1)
        have hrw : y ^ (1 / 2 : ℝ) / y ^ 2 = y ^ (-(3 / 2 : ℝ)) := by
          rw [show y ^ 2 = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hy_pos]; congr 1; norm_num
        calc Real.log (5 + y) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖
            ≤ (2 + 2 * y ^ (1 / 2 : ℝ)) * (1 / y ^ 2) :=
              mul_le_mul hlg hm (norm_nonneg _) (by positivity)
          _ = 2 * (1 / y ^ 2) + 2 * (y ^ (1 / 2 : ℝ) / y ^ 2) := by ring
          _ = 2 * (1 / y ^ 2) + 2 * y ^ (-(3 / 2 : ℝ)) := by rw [hrw]
    rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    have h1 := integral_inv_sq_Icc_le_one hT
    have h2 := integral_rpow_neg_three_halves_Icc_le_two hT
    linarith
  have hleft : ∫ y : ℝ in -T..(-1 : ℝ), Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 6 := by
    have hchg := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := T)
      (fun y : ℝ => Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)
    simp_rw [abs_neg, norm_mellinCesaro_quarter_neg] at hchg
    rw [← hchg]; exact hright
  linarith

private lemma left_edge_bound_LFunction_cesaro_sharp {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {x T' : ℝ} (hx : 0 < x) (hT' : 1 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
        (-(deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      (6 * Real.log (f : ℝ) + 450) * x ^ (1 / 4 : ℝ) := by
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hne_q : ∀ y : ℝ, DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I) ≠ 0 := fun y h0 => by
    have := hPrimLine f ψ hprim ((1 / 4 : ℂ) + (y : ℂ) * I) (by simp) (by simp; norm_num) h0
    simp at this
  have hcont_lhs : Continuous (fun y : ℝ =>
      (-(deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (1 / 4 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hL : Continuous (fun y : ℝ => DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      (DirichletCharacter.differentiable_LFunction hψ).continuous.comp hs
    have hdL : Continuous (fun y : ℝ => deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      ((DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn.comp_continuous
        hs (fun _ => Set.mem_univ _)
    have hw : Continuous (fun y : ℝ => ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (differentiableAt_ordCesaroWeight hx (by simp)).continuousAt.comp hs.continuousAt
    exact ((hdL.div hL hne_q).neg).mul hw
  have hcont1 : Continuous (fun y : ℝ =>
      ((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) :=
    continuous_const.mul continuous_norm_mellinCesaro_quarter
  have hcont2 : Continuous (fun y : ℝ =>
      23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) :=
    continuous_const.mul ((Continuous.log (f := fun y : ℝ => 5 + |y|)
      (continuous_const.add continuous_abs) (fun y => by positivity)).mul continuous_norm_mellinCesaro_quarter)
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (1 / 4 : ℝ) *
          (((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
            23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := fun y _ => by
    rw [norm_mul, norm_neg, norm_ordCesaroWeight hx]
    have hre : ((1 / 4 : ℂ) + (y : ℂ) * I).re = 1 / 4 := by simp
    rw [hre]
    have hld := norm_logDeriv_LFunction_quarter_sharp ψ hprim hψ hPrimLine y
    calc ‖deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          (‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (1 / 4 : ℝ))
        ≤ ((7 / 2 : ℝ) * Real.log (f : ℝ) + 220 + 23 * Real.log (5 + |y|)) *
          (‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hld (by positivity)
      _ = x ^ (1 / 4 : ℝ) *
          (((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
            23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := by ring
  have hint_le : ‖∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y : ℝ in -T'..T', x ^ (1 / 4 : ℝ) *
        (((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
          23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T' ≤ T')).trans ?_
    exact intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T' ≤ T')
      (hcont_lhs.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hcont1.add hcont2)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
  have h1 := integral_norm_mellinCesaro_quarter_le hT'
  have h2 := integral_log_mul_norm_mellinCesaro_quarter_le hT'
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hsum_le : ((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) *
      (∫ y : ℝ in -T'..T', ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) +
      23 * (∫ y : ℝ in -T'..T', Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) ≤
      ((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * 9 + 23 * 26 := by
    have ha := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ (7 / 2 : ℝ) * Real.log (f : ℝ) + 220)
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hdiv6 : (((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * 9 + 23 * 26) / (2 * Real.pi) ≤
      6 * Real.log (f : ℝ) + 450 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (x ^ (1 / 4 : ℝ) * (((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * 9 + 23 * 26)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))) (by positivity)
    _ = ((((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * 9 + 23 * 26) / (2 * Real.pi)) * x ^ (1 / 4 : ℝ) := by ring
    _ ≤ (6 * Real.log (f : ℝ) + 450) * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hdiv6 (by positivity)

private lemma left_edge_bound_zeta_cesaro_sharp
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x T' : ℝ} (hx : 0 < x) (hT' : 1 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
        (-(deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      480 * x ^ (1 / 4 : ℝ) := by
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hne_q : ∀ y : ℝ, riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) ≠ 0 := fun y h0 => by
    have hnt : ¬ ∃ n : ℕ, (1 / 4 : ℂ) + (y : ℂ) * I = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩; have := congrArg Complex.re hn; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne1 : (1 / 4 : ℂ) + (y : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this
    have := hRH _ h0 hnt hne1; simp at this
  have hcont_lhs : Continuous (fun y : ℝ =>
      (-(deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (1 / 4 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hZ : Continuous (fun y : ℝ => riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (analyticOn_riemannZeta _ (fun h => by have := congrArg Complex.re h; simp at this)).continuousAt.comp
          hs.continuousAt
    have hdZ : Continuous (fun y : ℝ => deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (analyticOn_riemannZeta _ (fun h => by have := congrArg Complex.re h; simp at this)).deriv.continuousAt.comp
          hs.continuousAt
    have hw : Continuous (fun y : ℝ => ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (differentiableAt_ordCesaroWeight hx (by simp)).continuousAt.comp hs.continuousAt
    exact ((hdZ.div hZ hne_q).neg).mul hw
  have hcont1 : Continuous (fun y : ℝ => (250 : ℝ) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) :=
    continuous_const.mul continuous_norm_mellinCesaro_quarter
  have hcont2 : Continuous (fun y : ℝ =>
      23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) :=
    continuous_const.mul ((Continuous.log (f := fun y : ℝ => 5 + |y|)
      (continuous_const.add continuous_abs) (fun y => by positivity)).mul continuous_norm_mellinCesaro_quarter)
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (1 / 4 : ℝ) *
          ((250 : ℝ) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
            23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := fun y _ => by
    rw [norm_mul, norm_neg, norm_ordCesaroWeight hx]
    have hre : ((1 / 4 : ℂ) + (y : ℂ) * I).re = 1 / 4 := by simp
    rw [hre]
    have hld := norm_logDeriv_zeta_quarter_sharp hRH y
    calc ‖deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          (‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (1 / 4 : ℝ))
        ≤ (250 + 23 * Real.log (5 + |y|)) *
          (‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hld (by positivity)
      _ = x ^ (1 / 4 : ℝ) *
          ((250 : ℝ) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
            23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := by ring
  have hint_le : ‖∫ y : ℝ in -T'..T',
      (-(deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y : ℝ in -T'..T', x ^ (1 / 4 : ℝ) *
        ((250 : ℝ) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
          23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T' ≤ T')).trans ?_
    exact intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T' ≤ T')
      (hcont_lhs.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hcont1.add hcont2)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
  have h1 := integral_norm_mellinCesaro_quarter_le hT'
  have h2 := integral_log_mul_norm_mellinCesaro_quarter_le hT'
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hdiv6 : ((250 : ℝ) * 9 + 23 * 26) / (2 * Real.pi) ≤ 480 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (x ^ (1 / 4 : ℝ) * (250 * 9 + 23 * 26)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
    _ = (((250 : ℝ) * 9 + 23 * 26) / (2 * Real.pi)) * x ^ (1 / 4 : ℝ) := by ring
    _ ≤ 480 * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hdiv6 (by positivity)

private lemma horiz_diff_bound_cesaro_local (g : ℂ → ℂ) (C : ℝ) {x T' : ℝ} {M : ℕ}
    (hx : 0 < x) (hM : 2 ≤ M) (hTM1 : (M : ℝ) ≤ T') (hC : 0 ≤ C)
    (hbd : ∀ xr yr : ℝ, 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      ‖g ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ C * (M : ℝ)) :
    ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) *
          ordCesaroWeight x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (T' : ℂ) * I)) *
          ordCesaroWeight x ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((5 / 4 : ℝ) * C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by lia)
  have hnorm_fac : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hsingle : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (yr : ℂ) * I)) *
          ordCesaroWeight x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        (5 / 4 : ℝ) * (C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / (M : ℝ)) := fun yr hyr => by
    have hyr_abs : (M : ℝ) ≤ |yr| := by
      rcases hyr with rfl | rfl
      · exact hTM1.trans (le_abs_self _)
      · rw [abs_neg]; exact hTM1.trans (le_abs_self _)
    have hpt : ∀ xr ∈ Set.uIoc (1 / 4 : ℝ) (3 / 2),
        ‖(-g ((xr : ℂ) + (yr : ℂ) * I)) * ordCesaroWeight x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / (M : ℝ) := fun xr hxr => by
      rw [Set.uIoc_of_le (by norm_num)] at hxr
      rw [norm_mul, norm_neg, norm_ordCesaroWeight hx]
      have hre : ((xr : ℂ) + (yr : ℂ) * I).re = xr := by simp
      rw [hre]
      have hg := hbd xr yr hxr.1.le hxr.2 hyr
      have hm : ‖mellinCesaro ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ 1 / (M : ℝ) ^ 2 := by
        unfold mellinCesaro
        rw [norm_div, norm_one, norm_mul]
        have h1 : (M : ℝ) ≤ ‖(xr : ℂ) + (yr : ℂ) * I‖ :=
          hyr_abs.trans (by simpa using Complex.abs_im_le_norm ((xr : ℂ) + (yr : ℂ) * I))
        have h2 : (M : ℝ) ≤ ‖((xr : ℂ) + (yr : ℂ) * I) + 1‖ :=
          hyr_abs.trans (by simpa using Complex.abs_im_le_norm (((xr : ℂ) + (yr : ℂ) * I) + 1))
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have hx_le : x ^ xr ≤ max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) := by
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 hxr.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hxr.1.le).trans (le_max_left _ _)
      have hprod : ‖mellinCesaro ((xr : ℂ) + (yr : ℂ) * I)‖ * x ^ xr ≤
          (1 / (M : ℝ) ^ 2) * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) :=
        mul_le_mul hm hx_le (by positivity) (by positivity)
      calc ‖g ((xr : ℂ) + (yr : ℂ) * I)‖ * (‖mellinCesaro ((xr : ℂ) + (yr : ℂ) * I)‖ * x ^ xr)
          ≤ (C * (M : ℝ)) * ((1 / (M : ℝ) ^ 2) * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ))) :=
            mul_le_mul hg hprod (by positivity) (by positivity)
        _ = C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / (M : ℝ) := by field_simp [hM_pos.ne']
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |(3 / 2 : ℝ) - 1 / 4| = 5 / 4 by norm_num] at h
    exact h.trans_eq (by ring)
  rw [norm_mul, hnorm_fac]
  have htri := norm_sub_le
    (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) *
      ordCesaroWeight x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I))
    (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (T' : ℂ) * I)) *
      ordCesaroWeight x ((xr : ℂ) + (T' : ℂ) * I))
  have h1 := hsingle (-T') (Or.inr rfl)
  have h2 := hsingle T' (Or.inl rfl)
  calc (1 / (2 * Real.pi)) * ‖_‖
      ≤ (1 / (2 * Real.pi)) * (2 * ((5 / 4 : ℝ) * (C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / (M : ℝ)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((5 / 4 : ℝ) * C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ) := by ring

theorem norm_smoothedPsiChar_cesaro_le_zeroSum {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) ∧
      ‖smoothedPsiChar cesaroKernel x ψ‖ ≤
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) *
          Real.sqrt x + (6 * Real.log (f : ℝ) + 450) * x ^ (1 / 4 : ℝ) + ε := by
  classical
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s hs0 hs1 hz => hPrimLine f ψ hprim s hs0 hs1 hz
  let FL : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) * ordCesaroWeight x s
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 :=
    fun M hM => exists_good_shift_height_LFunction ψ hψ hLine (by exact_mod_cast hM)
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
    have h1 := integrable_LSeries_ordCesaroWeight ((fun n : ℕ => (ψ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ)))
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ (by simp; norm_num)) hx
    refine h1.congr (Eventually.of_forall fun y => ?_)
    have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    dsimp [FL]; rw [LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction ψ hre]
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -Tseq M..Tseq M, FL ((3 / 2 : ℂ) + (y : ℂ) * I)‖)
      atTop (𝓝 ‖smoothedPsiChar cesaroKernel x ψ‖) := by
    have hv := smoothedPsiChar_cesaro_eq_vertical_integral ψ hx
    have heq_int : ∫ y : ℝ, FL ((3 / 2 : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall fun y => by dsimp [FL, ordCesaroWeight]; ring)
    have ht := ((intervalIntegral_tendsto_integral hFL_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).norm
    rwa [heq_int, ← hv] at ht
  set C_hor : ℝ := 3000 * (Real.log (f : ℝ) + 16) ^ 2
  let errSeq : ℕ → ℝ := fun M =>
    ((5 / 4 : ℝ) * C_hor * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ)
  have htend_err : Tendsto errSeq atTop (𝓝 0) := by
    dsimp [errSeq]; exact tendsto_const_div_nat_zero' _
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htend_V1) (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htend_err) (ε / 2) (by linarith)
  set M : ℕ := max 2 (max M₁ M₂)
  have hM : 2 ≤ M := le_max_left _ _
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_ge2 : 2 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  have hV1_close : ‖smoothedPsiChar cesaroKernel x ψ‖ ≤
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
      (1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ DirichletCharacter.LFunction ψ ρ = 0) := fun ρ => by
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      exact ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1, h.2.2.2⟩
    · rintro ⟨hre1, _, him1, him2, hz⟩
      have hre_lt1 : ρ.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp hge1) hz
      have hhalf : ρ.re = 1 / 2 := hLine ρ (by linarith) hre_lt1 hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩, hhalf, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          have hgtZ : -(M : ℤ) - 2 < Int.floor ρ.im := by exact_mod_cast this
          lia
        · have : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
          have hltZ : Int.floor ρ.im < (M : ℤ) + 1 := by exact_mod_cast this
          lia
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
  let res : ℂ → ℂ := fun p => -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * ordCesaroWeight x p)
  have hrect_ne0 : ∀ s ∈ (Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ),
      DirichletCharacter.LFunction ψ s ≠ 0 := by
    rintro s ⟨hsR, hsS⟩ h0
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
    · have := hLine s (by linarith) (by linarith) h0; linarith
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
          · exact hsS ((hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, h0⟩)
  have hFL_diff : DifferentiableOn ℂ FL
      ((Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ)) := fun s hs => by
    have hne0 := hrect_ne0 s hs
    have hs_re : 0 < s.re := by
      have hmem := hs.1; rw [mem_reProdIm, Set.mem_Icc] at hmem; linarith [hmem.1.1]
    have hanL : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) s :=
      (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ s (Set.mem_univ s)
    exact (((hanL.deriv.differentiableAt.fun_div hanL.differentiableAt hne0).fun_neg).fun_mul
      (differentiableAt_ordCesaroWeight hx hs_re)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_zeros, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FL s = res p / (s - p) + g s := fun p hp => by
    have hp_re : 0 < p.re := by linarith [(hS_crit p hp).1]
    have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) Set.univ :=
      (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
    have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := fun hev => by
      have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ p) hev (Set.mem_univ 2)
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num) hzero2
    obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p (hanL p (Set.mem_univ p)) hnot_zero
    exact neg_mul_eq_residue_div_add_analytic hg₀ (analyticAt_ordCesaroWeight hx hp_re)
      (hld.mono fun _ hs => hs.2)
  have hres_eq := residue_rectangle_simple_poles FL (1 / 4) (3 / 2) (-T') T' S_zeros res
    (by norm_num) (by linarith)
    (fun p hp => by rcases (hS_iff p).mp hp with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hFL_diff hpoles
  have hshift := contour_vertical_shift_identity (1 / 4) (3 / 2) (-T') T' FL
    (∑ p ∈ S_zeros, res p) hres_eq
  have hR_bound : ‖∑ p ∈ S_zeros, res p‖ ≤
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) *
        Real.sqrt x := by
    calc ‖∑ p ∈ S_zeros, res p‖
        ≤ ∑ p ∈ S_zeros, ‖res p‖ := norm_sum_le _ _
      _ = (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) *
            Real.sqrt x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          dsimp [res]
          rw [norm_neg, norm_mul, Complex.norm_natCast, norm_ordCesaroWeight hx,
            (hS_crit ρ hρ).1, ← Real.sqrt_eq_rpow, mellinCesaro, norm_div, norm_one]
          ring
  have hV0_bound := left_edge_bound_LFunction_cesaro_sharp ψ hprim hψ hPrimLine hx (by linarith : 1 ≤ T')
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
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
    refine horiz_diff_bound_cesaro_local
      (fun s => deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)
      (3000 * (Real.log (f : ℝ) + 16) ^ 2) hx hM hTM1 (by positivity) fun xr yr hx1' hx2' hyr => ?_
    exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans
      (by calc 3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
            ≤ 3000 * ((Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ)) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
          _ = (3000 * (Real.log (f : ℝ) + 16) ^ 2) * (M : ℝ) := by ring)
  have h14_cast : (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) := by norm_num
  have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [h14_cast, h32_cast] at hshift
  refine ⟨S_zeros, hS_crit, ?_⟩
  rw [hshift] at hV1_close
  have htri1 := norm_add_le
    ((∑ p ∈ S_zeros, res p) +
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((1 / 4 : ℂ) + (y : ℂ) * I))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I))))
  have htri2 := norm_add_le (∑ p ∈ S_zeros, res p)
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((1 / 4 : ℂ) + (y : ℂ) * I))
  dsimp [FL] at htri1 htri2 hV1_close hH_tot
  linarith

theorem abs_smoothedPsiAll_cesaro_sub_half_le_zeroSum
    (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) ∧
      |smoothedPsiAll cesaroKernel x - x / 2| ≤
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖) *
          Real.sqrt x + 480 * x ^ (1 / 4 : ℝ) + ε := by
  classical
  let FZ : ℂ → ℂ := fun s => (-(deriv riemannZeta s / riemannZeta s)) * ordCesaroWeight x s
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3000 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 :=
    fun M hM => exists_good_shift_height_zeta hRH (by exact_mod_cast hM)
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hFZ_int : Integrable (fun y : ℝ => FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have h1 := integrable_LSeries_ordCesaroWeight ((fun n : ℕ => (Λ n : ℂ)))
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; norm_num)) hx
    refine h1.congr (Eventually.of_forall fun y => ?_)
    have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    dsimp [FZ]; rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div]
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -Tseq M..Tseq M, FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        ((x / 2 : ℝ) : ℂ)‖)
      atTop (𝓝 |smoothedPsiAll cesaroKernel x - x / 2|) := by
    have hv := smoothedPsiAll_cesaro_eq_vertical_integral hx
    have heq_int : ∫ y : ℝ, FZ ((3 / 2 : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ, (-(deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall fun y => by dsimp [FZ, ordCesaroWeight]; ring)
    have ht := (((intervalIntegral_tendsto_integral hFZ_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).sub_const ((x / 2 : ℝ) : ℂ)).norm
    rw [heq_int, ← hv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
    exact ht
  set C_hor : ℝ := 3000 * 676
  let errSeq : ℕ → ℝ := fun M =>
    ((5 / 4 : ℝ) * C_hor * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ)
  have htend_err : Tendsto errSeq atTop (𝓝 0) := by
    dsimp [errSeq]; exact tendsto_const_div_nat_zero' _
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htend_V1) (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htend_err) (ε / 2) (by linarith)
  set M : ℕ := max 2 (max M₁ M₂)
  have hM : 2 ≤ M := le_max_left _ _
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3000 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_ge2 : 2 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  have hV1_close : |smoothedPsiAll cesaroKernel x - x / 2| ≤
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        ((x / 2 : ℝ) : ℂ)‖ + ε / 2 := by
    have h := hM₁ M (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have herr_small : errSeq M ≤ ε / 2 := by
    have h := hM₂ M (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [errSeq, C_hor]; positivity)] at h
    exact h.le
  let stripSpec := fun n : ℤ => local_expansion_zeta_at_height ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      ρ ≠ 1 → riemannZeta ρ = 0 → ρ ∈ Z_strip n := fun n ρ hb hne1 hz => by
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hne1, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ riemannZeta ρ = 0)
  have hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
    have h := (Finset.mem_filter.mp hρ).2; exact ⟨h.1, h.2.2.2⟩
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) := fun ρ => by
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      have hne1 : ρ ≠ 1 := fun h1 => by rw [h1] at h; norm_num at h
      exact ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1, hne1, h.2.2.2⟩
    · rintro ⟨hre1, _, him1, him2, hne1, hz⟩
      have hnot_triv : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hhalf : ρ.re = 1 / 2 := hRH ρ hz hnot_triv hne1
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩, hhalf, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          have hgtZ : -(M : ℤ) - 2 < Int.floor ρ.im := by exact_mod_cast this
          lia
        · have : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
          have hltZ : Int.floor ρ.im < (M : ℤ) + 1 := by exact_mod_cast this
          lia
      · refine hZ_strip_mem (Int.floor ρ.im) ρ ?_ hne1 hz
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
  have h1_notS : (1 : ℂ) ∉ S_zeros := fun h => ((hS_iff 1).mp h).2.2.2.2.1 rfl
  let S_poles : Finset ℂ := insert (1 : ℂ) S_zeros
  let res : ℂ → ℂ := fun p =>
    if p = 1 then ((x / 2 : ℝ) : ℂ)
    else -((analyticOrderNatAt riemannZeta p : ℂ) * ordCesaroWeight x p)
  have hrect_regular : ∀ s ∈ (Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      s ≠ 1 ∧ riemannZeta s ≠ 0 := by
    rintro s ⟨hsR, hsP⟩
    have hs1 : s ≠ 1 := fun h1 => hsP (by rw [h1]; exact Finset.mem_insert_self 1 S_zeros)
    refine ⟨hs1, fun h0 => ?_⟩
    have hsZ : s ∉ S_zeros := fun hz => hsP (Finset.mem_insert_of_mem hz)
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
    · have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩; have := congrArg Complex.re hn; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      have := hRH s h0 hnt hs1; linarith
    · rcases eq_or_lt_of_le hx2' with hxeq2 | hxlt2
      · exact riemannZeta_ne_zero_of_one_lt_re (by linarith) h0
      · rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
        · have hh := (hTM_hor s.re (-T') hx1' hx2' (Or.inr rfl)).1
          have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by apply Complex.ext <;> simp [← hyeq1]
          rw [hs_bot] at hh; exact hh h0
        · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
          · have hh := (hTM_hor s.re T' hx1' hx2' (Or.inl rfl)).1
            have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by apply Complex.ext <;> simp [hyeq2]
            rw [hs_top] at hh; exact hh h0
          · exact hsZ ((hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, hs1, h0⟩)
  have hFZ_diff : DifferentiableOn ℂ FZ
      ((Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := fun s hs => by
    rcases hrect_regular s hs with ⟨hs1, hne0⟩
    have hs_re : 0 < s.re := by
      have hmem := hs.1; rw [mem_reProdIm, Set.mem_Icc] at hmem; linarith [hmem.1.1]
    have hanz : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
    exact (((hanz.deriv.differentiableAt.fun_div hanz.differentiableAt hne0).fun_neg).fun_mul
      (differentiableAt_ordCesaroWeight hx hs_re)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FZ s = res p / (s - p) + g s := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hpZ
    · obtain ⟨g₁, hg₁, hpole1⟩ := neg_logDeriv_riemannZeta_near_one
      obtain ⟨G, hG, hev⟩ := pos_mul_eq_residue_div_add_analytic hg₁
        (analyticAt_ordCesaroWeight hx (by simp)) hpole1
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      dsimp [FZ, res]; simp only [↓reduceIte]
      rw [one_mul, ordCesaroWeight_one] at hs; exact hs
    · rcases (hS_iff p).mp hpZ with ⟨hp_re14, _, _, _, hp_ne1, _⟩
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, riemannZeta z = 0 := fun hev => by
        have hev1 : riemannZeta₁ =ᶠ[𝓝 p] 0 := by
          filter_upwards [hev, isOpen_ne.mem_nhds hp_ne1] with z hz hz1
          have h1 := riemannZeta_eq_inv_sub_mul hz1
          rw [hz, eq_comm, mul_eq_zero] at h1
          exact h1.resolve_left (inv_ne_zero (sub_ne_zero.mpr hz1))
        have han1 : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
          differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
        have h01 := han1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          convex_univ.isPreconnected (Set.mem_univ p) hev1 (Set.mem_univ (1 : ℂ))
        rw [riemannZeta₁_one, Pi.zero_apply] at h01
        exact one_ne_zero h01
      obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p
        (analyticOn_riemannZeta p hp_ne1) hnot_zero
      obtain ⟨G, hG, hev⟩ := neg_mul_eq_residue_div_add_analytic hg₀
        (analyticAt_ordCesaroWeight hx (by linarith)) (hld.mono fun _ hs => hs.2)
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      simpa [FZ, res, hp_ne1] using hs
  have hres_eq := residue_rectangle_simple_poles FZ (1 / 4) (3 / 2) (-T') T' S_poles res
    (by norm_num) (by linarith)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hpZ
      · exact ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
      · rcases (hS_iff p).mp hpZ with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hFZ_diff hpoles
  have hshift := contour_vertical_shift_identity (1 / 4) (3 / 2) (-T') T' FZ
    (∑ p ∈ S_poles, res p) hres_eq
  have hres_split : ∑ p ∈ S_poles, res p =
      ((x / 2 : ℝ) : ℂ) + ∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ) := by
    dsimp [S_poles]; rw [Finset.sum_insert h1_notS]
    congr 1
    · simp [res]
    · refine Finset.sum_congr rfl fun ρ hρ => by simp [res, ((hS_iff ρ).mp hρ).2.2.2.2.1]
  have hR_bound : ‖∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ)‖ ≤
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt x := by
    calc ‖∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ)‖
        ≤ ∑ ρ ∈ S_zeros, ‖-((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ)‖ := norm_sum_le _ _
      _ = (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [norm_neg, norm_mul, Complex.norm_natCast, norm_ordCesaroWeight hx,
            (hS_crit ρ hρ).1, ← Real.sqrt_eq_rpow, mellinCesaro, norm_div, norm_one]; ring
  have hV0_bound := left_edge_bound_zeta_cesaro_sharp hRH hx (by linarith : 1 ≤ T')
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    have hsq_le : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 ≤ 676 * (M : ℝ) := by
      have h1440 : Real.log 1440 ≤ 10 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 := pow_le_pow_left₀ (by norm_num) h1 10
        rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at h10
        have : (1440 : ℝ) ≤ (5 / 2 : ℝ) ^ (10 : ℕ) := by norm_num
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
      have hL : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 26 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; linarith
      have hlog_nn : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) := Real.log_nonneg (by nlinarith)
      have hsq1 := pow_le_pow_left₀ hlog_nn hL 2
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hsq1
      have hhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      nlinarith
    dsimp [FZ, errSeq, C_hor]
    refine horiz_diff_bound_cesaro_local (fun s => deriv riemannZeta s / riemannZeta s) (3000 * 676)
      hx hM hTM1 (by norm_num) fun xr yr hx1' hx2' hyr => ?_
    exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans (by linarith)
  have h14_cast : (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) := by norm_num
  have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [h14_cast, h32_cast] at hshift
  have hshift_sub :
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) - ((x / 2 : ℝ) : ℂ) =
        (∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ)) +
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I)) +
        (I / (2 * (Real.pi : ℂ))) *
          ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
           (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))) := by
    rw [hshift, hres_split]; ring
  refine ⟨S_zeros, hS_crit, ?_⟩
  rw [hshift_sub] at hV1_close
  have htri1 := norm_add_le
    ((∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ)) +
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))))
  have htri2 := norm_add_le
    (∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I))
  dsimp [FZ] at htri1 htri2 hV1_close hH_tot
  linarith

section

open scoped Classical

def smoothedPsiCharCoprime (Φ : ℝ → ℝ) (x : ℝ) (K : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x),
    if Nat.Coprime n K then χ (n : ZMod d) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ) else 0

def smoothedPsiAPCoprime (Φ : ℝ → ℝ) (x : ℝ) (K d r : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x),
    if Nat.Coprime n K ∧ n % d = r % d then Λ n * Φ ((n : ℝ) / x) else 0

theorem smoothedPsiAPCoprime_one_eq_range_dvd (Φ : ℝ → ℝ) (hΦ1 : Φ 1 = 0) (N d : ℕ) :
    smoothedPsiAPCoprime Φ (N : ℝ) 1 d N =
      ∑ n ∈ (Finset.range N).filter (fun n => d ∣ N - n), Λ n * Φ ((n : ℝ) / (N : ℝ)) := by
  unfold smoothedPsiAPCoprime
  rw [Nat.floor_natCast]
  have hdvd_iff : ∀ n : ℕ, n ≤ N → (n % d = N % d ↔ d ∣ N - n) := fun n hn => by
    constructor
    · intro hmod
      have hle_div : n / d ≤ N / d := Nat.div_le_div_right hn
      refine ⟨N / d - n / d, ?_⟩
      have h1 := Nat.div_add_mod N d
      have h2 := Nat.div_add_mod n d
      have hmul : d * (N / d - n / d) = d * (N / d) - d * (n / d) := Nat.mul_sub_left_distrib d _ _
      lia
    · rintro ⟨k, hk⟩
      have hN : N = n + d * k := by lia
      rw [hN, Nat.add_mul_mod_self_left]
  rw [Finset.sum_filter]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hN_not : N ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; lia
    have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
    have h0_not : 0 ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; lia
    rw [hIcc, Finset.sum_insert hN_not, hrange, Finset.sum_insert h0_not]
    have hN_term : (if Nat.Coprime N 1 ∧ N % d = N % d then Λ N * Φ ((N : ℝ) / (N : ℝ)) else 0) = 0 := by
      have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN0)
      simp [hdiv, hΦ1]
    have h0_term : (if d ∣ N - 0 then Λ 0 * Φ (((0 : ℕ) : ℝ) / (N : ℝ)) else 0) = 0 := by
      simp
    rw [hN_term, h0_term, zero_add, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_le : n ≤ N := by have := (Finset.mem_Icc.mp hn).2; lia
    by_cases hd : d ∣ N - n
    · have hm : n % d = N % d := (hdvd_iff n hn_le).mpr hd
      simp [hd, hm]
    · have hm : ¬ n % d = N % d := fun h => hd ((hdvd_iff n hn_le).mp h)
      simp [hd, hm]

lemma norm_char_inv_eq_one_of_isUnit {d : ℕ} (χ : DirichletCharacter ℂ d)
    {u : ZMod d} (hu : IsUnit u) : ‖(χ u)⁻¹‖ = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hmul : χ u * χ v = 1 := by rw [← map_mul, hv, map_one]
  have h1 : ‖χ u‖ * ‖χ v‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  have hle1 : ‖χ u‖ ≤ 1 := χ.norm_le_one u
  have hle2 : ‖χ v‖ ≤ 1 := χ.norm_le_one v
  have heq : ‖χ u‖ = 1 := by nlinarith [norm_nonneg (χ u), norm_nonneg (χ v)]
  rw [norm_inv, heq, inv_one]

theorem smoothedPsiAPCoprime_eq_sum_characters {d : ℕ} [NeZero d] {r : ℕ}
    (hcop : Nat.Coprime r d) (Φ : ℝ → ℝ) (x : ℝ) (K : ℕ) :
    (smoothedPsiAPCoprime Φ x K d r : ℂ) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * smoothedPsiCharCoprime Φ x K χ := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  have hr_unit : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hcop
  have htot : ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * smoothedPsiCharCoprime Φ x K χ =
      (Nat.totient d : ℂ) * (smoothedPsiAPCoprime Φ x K d r : ℂ) := by
    unfold smoothedPsiCharCoprime
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ n ∈ Finset.Icc 1 (Nat.floor x),
        (∑ χ : DirichletCharacter ℂ d,
          (χ (r : ZMod d))⁻¹ *
            if Nat.Coprime n K then χ (n : ZMod d) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ) else 0) =
        (Nat.totient d : ℂ) *
          (if Nat.Coprime n K ∧ n % d = r % d then (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ) else 0) := fun n _ => by
      by_cases hK : Nat.Coprime n K
      · simp only [eq_true hK, ↓reduceIte, true_and]
        have hfactor : ∑ χ : DirichletCharacter ℂ d,
              (χ (r : ZMod d))⁻¹ * (χ (n : ZMod d) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ)) =
            (∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * χ (n : ZMod d)) *
              ((Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ _ => by ring
        rw [hfactor]
        have hinv_eq : ∀ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ = χ ((r : ZMod d)⁻¹) := fun χ => by
          have h1 : χ (r : ZMod d) * χ ((r : ZMod d)⁻¹) = 1 := by
            rw [← map_mul, ZMod.mul_inv_of_unit _ hr_unit, map_one]
          calc (χ (r : ZMod d))⁻¹
              = (χ (r : ZMod d))⁻¹ * (χ (r : ZMod d) * χ ((r : ZMod d)⁻¹)) := by rw [h1, mul_one]
            _ = ((χ (r : ZMod d))⁻¹ * χ (r : ZMod d)) * χ ((r : ZMod d)⁻¹) := by ring
            _ = χ ((r : ZMod d)⁻¹) := by rw [inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one h1), one_mul]
        simp_rw [hinv_eq]
        have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := d)
          (a := (r : ZMod d)) hr_unit (n : ZMod d)
        rw [horth]
        have hiff : (r : ZMod d) = (n : ZMod d) ↔ n % d = r % d := by
          rw [ZMod.natCast_eq_natCast_iff', eq_comm]
        by_cases hm : n % d = r % d
        · simp [hiff.mpr hm, hm]
        · simp [mt hiff.mp hm, hm]
      · simp only [hK, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    unfold smoothedPsiAPCoprime
    push_cast
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [htot, ← mul_assoc, one_div_mul_cancel hphi_ne, one_mul]

lemma smoothedPsiChar_primitive_one_eq_all {d : ℕ} [NeZero d] (Φ : ℝ → ℝ) (x : ℝ) :
    smoothedPsiChar Φ x (1 : DirichletCharacter ℂ d).primitiveCharacter =
      (smoothedPsiAll Φ x : ℂ) := by
  unfold smoothedPsiChar smoothedPsiAll
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc1 : (1 : DirichletCharacter ℂ d).conductor = 1 := DirichletCharacter.conductor_one
  have hval : (1 : DirichletCharacter ℂ d).primitiveCharacter (n : ZMod (1 : DirichletCharacter ℂ d).conductor) = 1 := by
    have hsub : Subsingleton (ZMod (1 : DirichletCharacter ℂ d).conductor) := hc1 ▸ inferInstance
    rw [Subsingleton.elim (n : ZMod (1 : DirichletCharacter ℂ d).conductor) 1, map_one]
  rw [hval, mul_one]

lemma sum_vonMangoldt_primePow_fixed_prime_le {x : ℝ} (hx1 : 1 ≤ x) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n.minFac = p ∧ IsPrimePow n), Λ n ≤
      Real.log x := by
  set Lmax : ℕ := Nat.log p (Nat.floor x)
  have hsub : (Finset.Icc 1 (Nat.floor x)).filter (fun n => n.minFac = p ∧ IsPrimePow n) ⊆
      (Finset.Icc 1 Lmax).image (fun k => p ^ k) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hmin, hpp⟩
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨q, k, hq, hk, hqk⟩
    have hq_eq : q = p := by
      have hmin_dvd : n.minFac ∣ q ^ k := hqk ▸ Nat.minFac_dvd n
      have hp_dvd_q : p ∣ q := hp.dvd_of_dvd_pow (hmin ▸ hmin_dvd)
      exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_q).symm
    rcases hq_eq with rfl
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, ?_⟩, hqk⟩
    have hpk_le : q ^ k ≤ Nat.floor x := hqk ▸ (Finset.mem_Icc.mp hnI).2
    exact Nat.le_log_of_pow_le hp.one_lt hpk_le
  have hle1 : ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n.minFac = p ∧ IsPrimePow n), Λ n ≤
      ∑ n ∈ (Finset.Icc 1 Lmax).image (fun k => p ^ k), Λ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hinj : Set.InjOn (fun k : ℕ => p ^ k) (Finset.Icc 1 Lmax : Set ℕ) := fun k₁ _ k₂ _ heq =>
    Nat.pow_right_injective hp.two_le heq
  rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq => hinj hk₁ hk₂ heq)] at hle1
  have hval : ∑ k ∈ Finset.Icc 1 Lmax, Λ (p ^ k) = (Lmax : ℝ) * Real.log (p : ℝ) := by
    have hconst : ∀ k ∈ Finset.Icc 1 Lmax, Λ (p ^ k) = Real.log (p : ℝ) := fun k hk => by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; lia
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk0, ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hval] at hle1
  have hpow_le : (p : ℝ) ^ Lmax ≤ x := by
    have hfl_pos : 0 < Nat.floor x := Nat.floor_pos.mpr hx1
    have h1 : p ^ Lmax ≤ Nat.floor x := Nat.pow_log_le_self p hfl_pos.ne'
    have h2 : (p : ℝ) ^ Lmax ≤ (Nat.floor x : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by linarith))
  have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog_le : (Lmax : ℝ) * Real.log (p : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (pow_pos hp_posR Lmax) hpow_le
    rwa [Real.log_pow] at h
  exact hle1.trans hlog_le

end

end

end BuchstabSwitchingK2.FiniteSlabs
