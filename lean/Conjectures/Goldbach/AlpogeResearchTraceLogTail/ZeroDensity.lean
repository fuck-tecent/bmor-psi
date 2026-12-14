import Mathlib
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.ThetaL
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.AlgebraCore
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.Algebra
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.DigammaBounds
import Conjectures.Goldbach.GrhProgressionError

/-!
# Sharp pointwise zero-density estimate and main-window / tail zero sums for `Lambda`
-/

noncomputable section

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate

namespace TraceLogTail

/-! ## Section 2: Sharp pointwise zero-density bound via rectangle contour integral -/

private lemma Lambda_analyticOrderAt_ne_top (w : ℂ) : analyticOrderAt Lambda w ≠ ⊤ := by
  intro htop
  have han : AnalyticOnNhd ℂ Lambda Set.univ := fun z _ => Lambda_differentiable.analyticAt z
  have h0 : Lambda 0 = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero han
      isPreconnected_univ (Set.mem_univ w) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ 0)
  exact Lambda_zero_ne_zero h0

/-- Conjugation preserves analytic order of `Lambda`. -/
lemma analyticOrderNatAt_Lambda_conj (ρ : ℂ) :
    analyticOrderNatAt Lambda (conj ρ) = analyticOrderNatAt Lambda ρ := by
  have hne := Lambda_analyticOrderAt_ne_top
  have hconj_an : ∀ {A : ℂ → ℂ} {w : ℂ}, AnalyticAt ℂ A w →
      AnalyticAt ℂ (fun z => conj (A (conj z))) (conj w) := by
    intro A w hA
    obtain ⟨r, hr, hAdiff⟩ := Metric.eventually_nhds_iff.mp
      (hA.eventually_analyticAt.mono fun _ hz => hz.differentiableAt)
    have hBdiff : DifferentiableOn ℂ (fun z => conj (A (conj z))) (Metric.ball (conj w) r) := by
      intro z hz
      have hcz : dist (conj z) w < r := by
        rw [Complex.dist_eq, show conj z - w = conj (z - conj w) by simp, Complex.norm_conj,
          ← Complex.dist_eq]
        exact Metric.mem_ball.mp hz
      have hAz : HasDerivAt A (deriv A (conj z)) (conj z) := (hAdiff hcz).hasDerivAt
      have hBz : HasDerivAt (fun t => conj (A (conj t))) (conj (deriv A (conj z))) z := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hslope := hasDerivAt_iff_tendsto_slope.mp hAz
        have hcont_c : Tendsto (fun t : ℂ => conj t) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact fun h => ht (by simpa using congrArg conj h)
        have hcomp := (Complex.continuous_conj.tendsto _).comp (hslope.comp hcont_c)
        refine hcomp.congr fun t => ?_
        simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, Complex.conj_conj]
      exact hBz.differentiableAt.differentiableWithinAt
    exact hBdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨A, hA, hA0, hfac⟩ := (Lambda_differentiable.analyticAt ρ).analyticOrderAt_ne_top.mp (hne ρ)
  let m := analyticOrderNatAt Lambda ρ
  let B : ℂ → ℂ := fun z => conj (A (conj z))
  have hB : AnalyticAt ℂ B (conj ρ) := hconj_an hA
  have hB0 : B (conj ρ) ≠ 0 := by
    simp only [B, Complex.conj_conj, ne_eq, map_eq_zero]; exact hA0
  have hfac_B : ∀ᶠ z in 𝓝 (conj ρ), Lambda z = (z - conj ρ) ^ m • B z := by
    have hcont : Tendsto (fun z : ℂ => conj z) (𝓝 (conj ρ)) (𝓝 ρ) := by
      simpa using Complex.continuous_conj.continuousAt (x := conj ρ) |>.tendsto
    filter_upwards [hcont.eventually hfac] with z hz
    have h1 := congrArg conj hz
    rw [← Lambda_conj, Complex.conj_conj] at h1
    simpa only [B, smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj] using h1
  have hord : analyticOrderAt Lambda (conj ρ) = (m : ℕ) :=
    (Lambda_differentiable.analyticAt (conj ρ)).analyticOrderAt_eq_natCast.mpr ⟨B, hB, hB0, hfac_B⟩
  rw [analyticOrderNatAt, hord]; rfl

/-- Exact algebraic rational-fraction identity for `P(w) = 1 + w^2 / H^2`. -/
private lemma quad_partial_fraction {w q u H : ℂ} (hH : H ≠ 0) (hwq : w ≠ q) (hwu : w ≠ u)
    (hqu : q ≠ u) :
    (1 + w ^ 2 / H ^ 2) / ((w - q) * (w - u)) =
      (1 / (q - u)) * ((1 + q ^ 2 / H ^ 2) / (w - q) - (1 + u ^ 2 / H ^ 2) / (w - u)) + 1 / H ^ 2 := by
  have h1 : w - q ≠ 0 := sub_ne_zero.mpr hwq
  have h2 : w - u ≠ 0 := sub_ne_zero.mpr hwu
  have h3 : q - u ≠ 0 := sub_ne_zero.mpr hqu
  field_simp [hH, h1, h2, h3]
  ring

/-- Residue-theorem identity on `[-R, R] × [-H, H]` for the sharp zero-density integrand. -/
private lemma zero_density_contour_re {τ R H : ℝ} {Z : Finset ℂ}
    (hR10 : 20 ≤ R) (hRu : 2 * (‖(3 / 2 : ℂ) + (τ : ℂ) * I‖ + 2) ≤ R)
    (hHR : R ≤ H) (_hHR1 : H ≤ R + 1)
    (hZ_eq : (Z : Set ℂ) = {ρ ∈ Metric.closedBall (2 : ℂ) (22 / 25 * (4 * R)) | Lambda ρ = 0})
    (hH_ne : ∀ ρ ∈ Z, |ρ.im| ≠ H)
    (hrect_in_ball : ∀ w ∈ Set.Icc (-R) R ×ℂ Set.Icc (-H) H,
      1 / 2 + w ∈ Metric.closedBall (2 : ℂ) (83 / 100 * (4 * R))) :
    let u : ℂ := 3 / 2 + (τ : ℂ) * I
    let S_H : Finset ℂ := Z.filter (fun ρ => |ρ.im| < H)
    let f : ℂ → ℂ := fun w => logDeriv (fun z => Lambda (1 / 2 + z)) w *
      (1 + w ^ 2 / (H : ℂ) ^ 2) * ((1 / 2 : ℂ) * ((w - u)⁻¹ - (w + u)⁻¹))
    ∃ resSum : ℂ,
      Goldbach.rectBoundaryIntegral f (-R) R (-H) H = (2 * (Real.pi : ℂ) * I) * resSum ∧
      resSum.re =
        (logDeriv Lambda (2 + (τ : ℂ) * I) * (1 + u ^ 2 / (H : ℂ) ^ 2)).re -
        ∑ ρ ∈ S_H, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
          (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) := by
  let u : ℂ := 3 / 2 + (τ : ℂ) * I
  let F : ℂ → ℂ := fun w => Lambda (1 / 2 + w)
  have hR_pos : 0 < R := by linarith only [hR10]
  have hH_pos : 0 < H := by linarith only [hR_pos, hHR]
  have hHC_ne : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH_pos.ne'
  have hF_diff : Differentiable ℂ F := fun w =>
    (Lambda_differentiable (1 / 2 + w)).comp w (differentiableAt_const _ |>.add differentiableAt_id)
  have hF_logDeriv (w : ℂ) : logDeriv F w = logDeriv Lambda (1 / 2 + w) := by
    have hd : HasDerivAt (fun z : ℂ => 1 / 2 + z) 1 w := by
      simpa using (hasDerivAt_id w).const_add (1 / 2 : ℂ)
    have hcomp := logDeriv_comp (Lambda_differentiable (1 / 2 + w)) hd.differentiableAt
    simpa [F, Function.comp_def, hd.deriv] using hcomp
  have hF_odd (w : ℂ) : logDeriv F (-w) = -logDeriv F w := by
    rw [hF_logDeriv, hF_logDeriv]
    have h1 : (1 / 2 : ℂ) + -w = 1 - (1 / 2 + w) := by ring
    rw [h1, logDeriv_Lambda_one_sub]
  have hF_order (w : ℂ) : analyticOrderNatAt F w = analyticOrderNatAt Lambda (1 / 2 + w) := by
    obtain ⟨A, hA, hA0, hfac⟩ := (Lambda_differentiable.analyticAt (1 / 2 + w)).analyticOrderAt_ne_top.mp
      (Lambda_analyticOrderAt_ne_top (1 / 2 + w))
    let m := analyticOrderNatAt Lambda (1 / 2 + w)
    have hshift : AnalyticAt ℂ (fun z : ℂ => 1 / 2 + z) w := analyticAt_const.add analyticAt_id
    have hA' : AnalyticAt ℂ (fun z => A (1 / 2 + z)) w := hA.comp hshift
    have hfac' : ∀ᶠ z in 𝓝 w, F z = (z - w) ^ m • A (1 / 2 + z) := by
      filter_upwards [hshift.continuousAt.tendsto.eventually hfac] with z hz
      simpa only [F, add_sub_add_left_eq_sub] using hz
    have hord : analyticOrderAt F w = (m : ℕ) :=
      (hF_diff.analyticAt w).analyticOrderAt_eq_natCast.mpr ⟨fun z => A (1 / 2 + z), hA', hA0, hfac'⟩
    rw [analyticOrderNatAt, hord]; rfl
  have hF_ne_top (w : ℂ) : analyticOrderAt F w ≠ ⊤ := by
    intro htop
    have hanF : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF_diff.analyticAt z
    have h0 : F (-1 / 2) = 0 :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hanF
        isPreconnected_univ (Set.mem_univ w) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ (-1 / 2))
    have h0' : Lambda (1 / 2 + (-1 / 2)) = 0 := h0
    rw [show (1 / 2 : ℂ) + (-1 / 2) = 0 by ring] at h0'
    exact Lambda_zero_ne_zero h0'
  have hball_sub : Metric.closedBall (2 : ℂ) (83 / 100 * (4 * R)) ⊆
      Metric.closedBall (2 : ℂ) (22 / 25 * (4 * R)) :=
    Metric.closedBall_subset_closedBall (by linarith only [hR_pos])
  let S_H : Finset ℂ := Z.filter (fun ρ => |ρ.im| < H)
  have hS_H_zero : ∀ ρ ∈ S_H, Lambda ρ = 0 := fun ρ hρ => by
    have hmem : ρ ∈ (Z : Set ℂ) := Finset.mem_coe.mpr (Finset.mem_filter.mp hρ).1
    rw [hZ_eq] at hmem; exact hmem.2
  have hS_H_conj : ∀ ρ ∈ S_H, conj ρ ∈ S_H := fun ρ hρ => by
    have h0 : Lambda ρ = 0 := hS_H_zero ρ hρ
    have h0c : Lambda (conj ρ) = 0 := by rw [Lambda_conj, h0, map_zero]
    have him_lt : |(conj ρ).im| < H := by simpa using (Finset.mem_filter.mp hρ).2
    have hre_half : (conj ρ).re = 1 / 2 := Lambda_zero_re h0c
    have hball : conj ρ ∈ Metric.closedBall (2 : ℂ) (22 / 25 * (4 * R)) := by
      have hw : conj ρ - 1 / 2 ∈ Set.Icc (-R) R ×ℂ Set.Icc (-H) H := by
        rw [Complex.mem_reProdIm]
        refine ⟨⟨by simp [hre_half]; linarith only [hR10], by simp [hre_half]; linarith only [hR10]⟩, ?_⟩
        have h1 := abs_lt.mp him_lt
        simp only [Complex.conj_im] at h1
        exact ⟨by simp; linarith only [h1.1], by simp; linarith only [h1.2]⟩
      simpa using hball_sub (hrect_in_ball (conj ρ - 1 / 2) hw)
    have hmemZ : conj ρ ∈ Z := by
      rw [← Finset.mem_coe, hZ_eq]; exact ⟨hball, h0c⟩
    exact Finset.mem_filter.mpr ⟨hmemZ, him_lt⟩
  let U : Set ℂ := Set.Icc (-R) R ×ℂ Set.Icc (-H) H
  let T₀ : Finset ℂ := S_H.image (fun ρ => ρ - 1 / 2)
  have hT₀_zeros : ∀ w ∈ U, F w = 0 → w ∈ T₀ := fun w hw hFw => by
    have hmemZ : 1 / 2 + w ∈ Z := by
      rw [← Finset.mem_coe, hZ_eq]; exact ⟨hball_sub (hrect_in_ball w hw), hFw⟩
    have him_le : |(1 / 2 + w).im| ≤ H := by
      have hwi := (Complex.mem_reProdIm.mp hw).2
      rw [Complex.add_im]; norm_num; exact abs_le.mpr ⟨hwi.1, hwi.2⟩
    have him_lt : |(1 / 2 + w).im| < H := lt_of_le_of_ne him_le (hH_ne _ hmemZ)
    refine Finset.mem_image.mpr ⟨1 / 2 + w, Finset.mem_filter.mpr ⟨hmemZ, him_lt⟩, by ring⟩
  have hT₀_sub : (T₀ : Set ℂ) ⊆ U := by
    intro q hq
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have hre : ρ.re = 1 / 2 := Lambda_zero_re (hS_H_zero ρ hρ)
    have him := abs_lt.mp (Finset.mem_filter.mp hρ).2
    rw [Complex.mem_reProdIm]
    exact ⟨⟨by simp [hre]; linarith only [hR10], by simp [hre]; linarith only [hR10]⟩,
      ⟨by simp; linarith only [him.1], by simp; linarith only [him.2]⟩⟩
  obtain ⟨G₀, hG₀_an, hG₀_eq⟩ := Goldbach.logDeriv_mul_exists_analytic_remainder
    (K := fun _ => (1 : ℂ)) T₀ hT₀_sub
    (fun w _ => hF_diff.analyticAt w) (fun _ _ => analyticAt_const) hT₀_zeros (fun q _ => hF_ne_top q)
  let P : ℂ → ℂ := fun w => 1 + w ^ 2 / (H : ℂ) ^ 2
  have hP_diff : Differentiable ℂ P := fun w =>
    (differentiableAt_const (1 : ℂ)).add ((differentiableAt_id.pow 2).div_const ((H : ℂ) ^ 2))
  have hP_an : AnalyticOnNhd ℂ P U := fun w _ => hP_diff.analyticAt w
  have hu_not_T₀ : u ∉ T₀ := fun h => by
    obtain ⟨ρ, hρ, heq⟩ := Finset.mem_image.mp h
    have hre := congrArg Complex.re heq
    rw [Complex.sub_re, Lambda_zero_re (hS_H_zero ρ hρ)] at hre
    simp [u] at hre; norm_num at hre
  have hnu_not_T₀ : -u ∉ T₀ := fun h => by
    obtain ⟨ρ, hρ, heq⟩ := Finset.mem_image.mp h
    have hre := congrArg Complex.re heq
    rw [Complex.sub_re, Lambda_zero_re (hS_H_zero ρ hρ)] at hre
    simp [u] at hre
  have hu_ne_nu : u ≠ -u := fun h => by
    have hre := congrArg Complex.re h; simp [u] at hre; norm_num at hre
  have hRu' : ‖u‖ + 2 ≤ R := by linarith only [show 2 * (‖u‖ + 2) ≤ R from hRu, norm_nonneg u]
  have hu_in_U : u ∈ U := by
    rw [Complex.mem_reProdIm]
    have hτ_le : |τ| ≤ ‖u‖ := by simpa [u] using Complex.abs_im_le_norm u
    have hτb := abs_le.mp hτ_le
    exact ⟨⟨by simp [u]; linarith only [hR10], by simp [u]; linarith only [hR10]⟩,
      ⟨by simp [u]; linarith only [hτb.1, hRu', hHR], by simp [u]; linarith only [hτb.2, hRu', hHR]⟩⟩
  have hnu_in_U : -u ∈ U := by
    rw [Complex.mem_reProdIm]
    have hτ_le : |τ| ≤ ‖u‖ := by simpa [u] using Complex.abs_im_le_norm u
    have hτb := abs_le.mp hτ_le
    exact ⟨⟨by simp [u]; linarith only [hR10], by simp [u]; linarith only [hR10]⟩,
      ⟨by simp [u]; linarith only [hτb.2, hRu', hHR], by simp [u]; linarith only [hτb.1, hRu', hHR]⟩⟩
  let T : Finset ℂ := insert u (insert (-u) T₀)
  have hT_int : ∀ p ∈ T, -R < p.re ∧ p.re < R ∧ -H < p.im ∧ p.im < H := by
    intro p hp
    have hτ_le : |τ| ≤ ‖u‖ := by simpa [u] using Complex.abs_im_le_norm u
    have hτb := abs_le.mp hτ_le
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ⟨by simp [u]; linarith only [hR10], by simp [u]; linarith only [hR10],
        by simp [u]; linarith only [hτb.1, hRu', hHR], by simp [u]; linarith only [hτb.2, hRu', hHR]⟩
    · rcases Finset.mem_insert.mp hp' with rfl | hp₀
      · exact ⟨by simp [u]; linarith only [hR10], by simp [u]; linarith only [hR10],
          by simp [u]; linarith only [hτb.2, hRu', hHR], by simp [u]; linarith only [hτb.1, hRu', hHR]⟩
      · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hp₀
        have hre := Lambda_zero_re (hS_H_zero ρ hρ)
        have him := abs_lt.mp (Finset.mem_filter.mp hρ).2
        exact ⟨by simp [hre]; linarith only [hR10], by simp [hre]; linarith only [hR10],
          by simp; linarith only [him.1], by simp; linarith only [him.2]⟩
  let f : ℂ → ℂ := fun w => logDeriv F w * P w * ((1 / 2 : ℂ) * ((w - u)⁻¹ - (w + u)⁻¹))
  let res : ℂ → ℂ := fun p =>
    if p = u then (1 / 2 : ℂ) * logDeriv F u * P u
    else if p = -u then (1 / 2 : ℂ) * logDeriv F u * P u
    else (analyticOrderNatAt F p : ℂ) * P p * ((1 / 2 : ℂ) * ((p - u)⁻¹ - (p + u)⁻¹))
  let J : ℂ → ℂ := fun w =>
    (1 / 2 : ℂ) * (dslope (fun z => G₀ z * P z) u w - dslope (fun z => G₀ z * P z) (-u) w)
  have hJ_an : AnalyticOnNhd ℂ J U := fun w hw => by
    have hGP : AnalyticOnNhd ℂ (fun z => G₀ z * P z) U := fun z hz => (hG₀_an z hz).mul (hP_an z hz)
    exact analyticAt_const.mul (((hGP w hw).dslope u).sub ((hGP w hw).dslope (-u)))
  have hdecomp : Set.EqOn f (fun w => J w + ∑ p ∈ T, res p / (w - p)) (U \ (T : Set ℂ)) := by
    intro w hw
    have hwU : w ∈ U := hw.1
    have hwT : w ∉ T := hw.2
    have hwu : w ≠ u := fun h => hwT (Finset.mem_insert.mpr (Or.inl h))
    have hwnu : w ≠ -u := fun h => hwT (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
    have hwT₀ : w ∉ T₀ := fun h => hwT (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hG₀w : logDeriv F w = G₀ w + ∑ q ∈ T₀, (analyticOrderNatAt F q : ℂ) / (w - q) := by
      have h := hG₀_eq ⟨hwU, hwT₀⟩; dsimp only at h; simpa only [mul_one] using h
    have hG₀u : logDeriv F u = G₀ u + ∑ q ∈ T₀, (analyticOrderNatAt F q : ℂ) / (u - q) := by
      have h := hG₀_eq ⟨hu_in_U, hu_not_T₀⟩; dsimp only at h; simpa only [mul_one] using h
    have hG₀nu : logDeriv F (-u) = G₀ (-u) + ∑ q ∈ T₀, (analyticOrderNatAt F q : ℂ) / (-u - q) := by
      have h := hG₀_eq ⟨hnu_in_U, hnu_not_T₀⟩; dsimp only at h; simpa only [mul_one] using h
    have hP_even : P (-u) = P u := by simp [P]
    have hres_sum : (∑ p ∈ T, res p / (w - p)) =
        ((1 / 2 : ℂ) * logDeriv F u * P u) / (w - u) +
        ((1 / 2 : ℂ) * logDeriv F u * P u) / (w - (-u)) +
        ∑ q ∈ T₀, ((analyticOrderNatAt F q : ℂ) * P q * ((1 / 2 : ℂ) * ((q - u)⁻¹ - (q + u)⁻¹))) / (w - q) := by
      have h1 : u ∉ insert (-u) T₀ := by simp [hu_ne_nu, hu_not_T₀]
      rw [Finset.sum_insert h1, Finset.sum_insert hnu_not_T₀]
      have hru : res u = (1 / 2 : ℂ) * logDeriv F u * P u := by simp [res]
      have hrnu : res (-u) = (1 / 2 : ℂ) * logDeriv F u * P u := by simp [res, hu_ne_nu.symm]
      have hrT₀ : ∀ q ∈ T₀, res q = (analyticOrderNatAt F q : ℂ) * P q * ((1 / 2 : ℂ) * ((q - u)⁻¹ - (q + u)⁻¹)) :=
        fun q hq => by
          have hqu : q ≠ u := fun h => hu_not_T₀ (h ▸ hq)
          have hqnu : q ≠ -u := fun h => hnu_not_T₀ (h ▸ hq)
          simp [res, hqu, hqnu]
      rw [hru, hrnu, Finset.sum_congr rfl fun q hq => by rw [hrT₀ q hq]]
      ring
    have hds_u : dslope (fun z => G₀ z * P z) u w = (G₀ w * P w - G₀ u * P u) / (w - u) := by
      apply (eq_div_iff (sub_ne_zero.mpr hwu)).mpr
      simpa only [smul_eq_mul, mul_comm] using sub_smul_dslope (fun z => G₀ z * P z) u w
    have hds_nu : dslope (fun z => G₀ z * P z) (-u) w = (G₀ w * P w - G₀ (-u) * P (-u)) / (w - (-u)) := by
      apply (eq_div_iff (sub_ne_zero.mpr hwnu)).mpr
      simpa only [smul_eq_mul, mul_comm] using sub_smul_dslope (fun z => G₀ z * P z) (-u) w
    have hterm_q (q : ℂ) (hq : q ∈ T₀) :
        ((analyticOrderNatAt F q : ℂ) / (w - q)) * P w * ((1 / 2 : ℂ) * ((w - u)⁻¹ - (w + u)⁻¹)) =
          (analyticOrderNatAt F q : ℂ) * P q * ((1 / 2 : ℂ) * ((q - u)⁻¹ - (q + u)⁻¹)) / (w - q) +
          ((1 / 2 : ℂ) * ((analyticOrderNatAt F q : ℂ) / (u - q)) * P u) / (w - u) -
          ((1 / 2 : ℂ) * ((analyticOrderNatAt F q : ℂ) / (-u - q)) * P (-u)) / (w - (-u)) := by
      have hwq : w ≠ q := fun h => hwT₀ (h ▸ hq)
      have hqu : q ≠ u := fun h => hu_not_T₀ (h ▸ hq)
      have hqnu : q ≠ -u := fun h => hnu_not_T₀ (h ▸ hq)
      have hpf1 := quad_partial_fraction (w := w) (q := q) (u := u) (H := (H : ℂ)) hHC_ne hwq hwu hqu
      have hpf2 := quad_partial_fraction (w := w) (q := q) (u := -u) (H := (H : ℂ)) hHC_ne hwq hwnu hqnu
      have hdiff : P w / ((w - q) * (w - u)) - P w / ((w - q) * (w - (-u))) =
          (1 / (q - u)) * (P q / (w - q) - P u / (w - u)) -
          (1 / (q - (-u))) * (P q / (w - q) - P (-u) / (w - (-u))) := by
        dsimp [P]; rw [hpf1, hpf2]; ring
      have hwu' : w - u ≠ 0 := sub_ne_zero.mpr hwu
      have hwnu' : w + u ≠ 0 := by simpa [sub_neg_eq_add] using sub_ne_zero.mpr hwnu
      have hwq' : w - q ≠ 0 := sub_ne_zero.mpr hwq
      have hqu' : q - u ≠ 0 := sub_ne_zero.mpr hqu
      have hqnu' : q + u ≠ 0 := by simpa [sub_neg_eq_add] using sub_ne_zero.mpr hqnu
      have hmain_alg : P w / (w - q) * ((w - u)⁻¹ - (w + u)⁻¹) =
          P q * ((q - u)⁻¹ - (q + u)⁻¹) / (w - q) +
          P u / ((u - q) * (w - u)) - P (-u) / ((-u - q) * (w - (-u))) := by
        have hlhs : P w / (w - q) * ((w - u)⁻¹ - (w + u)⁻¹) =
            P w / ((w - q) * (w - u)) - P w / ((w - q) * (w - (-u))) := by
          field_simp [hwq', hwu', hwnu']; ring
        rw [hlhs, hdiff]
        field_simp [hwq', hwu', hwnu', hqu', hqnu', sub_ne_zero.mpr hqu.symm, sub_ne_zero.mpr hqnu.symm]
        ring
      calc ((analyticOrderNatAt F q : ℂ) / (w - q)) * P w * ((1 / 2 : ℂ) * ((w - u)⁻¹ - (w + u)⁻¹))
          = (1 / 2 : ℂ) * (analyticOrderNatAt F q : ℂ) * (P w / (w - q) * ((w - u)⁻¹ - (w + u)⁻¹)) := by ring
        _ = (1 / 2 : ℂ) * (analyticOrderNatAt F q : ℂ) *
              (P q * ((q - u)⁻¹ - (q + u)⁻¹) / (w - q) +
                P u / ((u - q) * (w - u)) - P (-u) / ((-u - q) * (w - (-u)))) := by rw [hmain_alg]
        _ = _ := by
              have h1 : u - q ≠ 0 := sub_ne_zero.mpr hqu.symm
              have h2 : -u - q ≠ 0 := sub_ne_zero.mpr hqnu.symm
              have h3 : w - (-u) ≠ 0 := sub_ne_zero.mpr hwnu
              field_simp [hwq', hwu', h3, h1, h2]
    have hodd_u : logDeriv F (-u) = -logDeriv F u := hF_odd u
    dsimp only [f, J]
    rw [hG₀w, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_congr rfl hterm_q, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hres_sum, hds_u, hds_nu]
    have h1 : (∑ q ∈ T₀, ((1 / 2 : ℂ) * ((analyticOrderNatAt F q : ℂ) / (u - q)) * P u) / (w - u)) =
        ((1 / 2 : ℂ) * (logDeriv F u - G₀ u) * P u) / (w - u) := by
      rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      have : (∑ q ∈ T₀, (analyticOrderNatAt F q : ℂ) / (u - q)) = logDeriv F u - G₀ u := by
        linear_combination -hG₀u
      rw [this]
    have h2 : (∑ q ∈ T₀, ((1 / 2 : ℂ) * ((analyticOrderNatAt F q : ℂ) / (-u - q)) * P (-u)) / (w - (-u))) =
        ((1 / 2 : ℂ) * (-logDeriv F u - G₀ (-u)) * P (-u)) / (w - (-u)) := by
      rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      have : (∑ q ∈ T₀, (analyticOrderNatAt F q : ℂ) / (-u - q)) = -logDeriv F u - G₀ (-u) := by
        linear_combination -hG₀nu + hodd_u
      rw [this]
    rw [h1, h2, hP_even]
    have hwu' : w - u ≠ 0 := sub_ne_zero.mpr hwu
    have hwnu' : w + u ≠ 0 := by simpa [sub_neg_eq_add] using sub_ne_zero.mpr hwnu
    field_simp [hwu', hwnu']
    ring
  have hcontour : Goldbach.rectBoundaryIntegral f (-R) R (-H) H =
      (2 * (Real.pi : ℂ) * I) * ∑ p ∈ T, res p :=
    Goldbach.rectBoundaryIntegral_eq_sum_residues (by linarith only [hR_pos]) (by linarith only [hH_pos])
      f J T res hT_int hJ_an.continuousOn
      (fun z hz => (hJ_an z (Complex.mem_reProdIm.mpr
        ⟨Ioo_subset_Icc_self (Complex.mem_reProdIm.mp hz.1).1,
         Ioo_subset_Icc_self (Complex.mem_reProdIm.mp hz.1).2⟩)).differentiableAt)
      hdecomp
  have hsum_res_re : (∑ p ∈ T, res p).re =
      (logDeriv Lambda (2 + (τ : ℂ) * I) * P u).re -
      ∑ ρ ∈ S_H, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
        (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) := by
    have h1 : u ∉ insert (-u) T₀ := by simp [hu_ne_nu, hu_not_T₀]
    rw [Finset.sum_insert h1, Finset.sum_insert hnu_not_T₀]
    have hru : res u = (1 / 2 : ℂ) * logDeriv F u * P u := by simp [res]
    have hrnu : res (-u) = (1 / 2 : ℂ) * logDeriv F u * P u := by simp [res, hu_ne_nu.symm]
    have hFu : logDeriv F u = logDeriv Lambda (2 + (τ : ℂ) * I) := by
      rw [hF_logDeriv]; congr 1; dsimp [u]; ring
    have hT₀_sum : (∑ q ∈ T₀, res q) =
        ∑ ρ ∈ S_H, (analyticOrderNatAt Lambda ρ : ℂ) * P (ρ - 1 / 2) *
          ((1 / 2 : ℂ) * ((ρ - 1 / 2 - u)⁻¹ - (ρ - 1 / 2 + u)⁻¹)) := by
      rw [Finset.sum_image (fun a _ b _ h => by linear_combination h)]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hqu : ρ - 1 / 2 ≠ u := fun h => hu_not_T₀ (h ▸ Finset.mem_image_of_mem _ hρ)
      have hqnu : ρ - 1 / 2 ≠ -u := fun h => hnu_not_T₀ (h ▸ Finset.mem_image_of_mem _ hρ)
      simp only [res, ite_eq_right hqu, ite_eq_right hqnu, hF_order, add_sub_cancel]
    rw [hru, hrnu, hT₀_sum]
    have hfirst : ((1 / 2 : ℂ) * logDeriv F u * P u + (1 / 2 : ℂ) * logDeriv F u * P u) =
        logDeriv Lambda (2 + (τ : ℂ) * I) * P u := by rw [← hFu]; ring
    rw [← add_assoc, hfirst, Complex.add_re, Complex.re_sum]
    have hterm_re (ρ : ℂ) (hρ : ρ ∈ S_H) :
        ((analyticOrderNatAt Lambda ρ : ℂ) * P (ρ - 1 / 2) *
            ((1 / 2 : ℂ) * ((ρ - 1 / 2 - u)⁻¹ - (ρ - 1 / 2 + u)⁻¹))).re =
          -(1 / 2 : ℝ) * ((analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            ((3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) + (3 / 2) / ((3 / 2) ^ 2 + (τ + ρ.im) ^ 2))) := by
      have hre : ρ.re = 1 / 2 := Lambda_zero_re (hS_H_zero ρ hρ)
      have hρ_eq : ρ - 1 / 2 = (ρ.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre]
      have hP_real : P (ρ - 1 / 2) = ((1 - ρ.im ^ 2 / H ^ 2 : ℝ) : ℂ) := by
        dsimp [P]; rw [hρ_eq, mul_pow, Complex.I_sq]
        push_cast; ring
      have hinv1 : ((ρ - 1 / 2 - u)⁻¹).re = -(3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) := by
        rw [hρ_eq, Complex.inv_re, Complex.normSq_apply]
        simp [u]; ring_nf
      have hinv2 : ((ρ - 1 / 2 + u)⁻¹).re = (3 / 2) / ((3 / 2) ^ 2 + (τ + ρ.im) ^ 2) := by
        rw [hρ_eq, Complex.inv_re, Complex.normSq_apply]
        simp [u]; ring_nf
      have hreal_pref : ((analyticOrderNatAt Lambda ρ : ℂ) * P (ρ - 1 / 2)) =
          (((analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) : ℝ) : ℂ) := by
        rw [hP_real]; push_cast; rfl
      rw [hreal_pref, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hhalf : ((1 / 2 : ℂ) * ((ρ - 1 / 2 - u)⁻¹ - (ρ - 1 / 2 + u)⁻¹)).re =
          (1 / 2 : ℝ) * (((ρ - 1 / 2 - u)⁻¹).re - ((ρ - 1 / 2 + u)⁻¹).re) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
      rw [hhalf, hinv1, hinv2]; ring
    rw [Finset.sum_congr rfl hterm_re]
    have hconj_sum :
        (∑ ρ ∈ S_H, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            ((3 / 2) / ((3 / 2) ^ 2 + (τ + ρ.im) ^ 2))) =
        ∑ ρ ∈ S_H, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            ((3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) := by
      refine Finset.sum_bij (fun ρ _ => conj ρ) hS_H_conj
        (fun a _ b _ h => by simpa using congrArg conj h)
        (fun ρ hρ => ⟨conj ρ, hS_H_conj ρ hρ, Complex.conj_conj ρ⟩)
        (fun ρ _ => by
          rw [analyticOrderNatAt_Lambda_conj, Complex.conj_im, neg_sq, sub_neg_eq_add])
    have hsplit : (∑ ρ ∈ S_H, -(1 / 2 : ℝ) * ((analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            ((3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) + (3 / 2) / ((3 / 2) ^ 2 + (τ + ρ.im) ^ 2)))) =
        -(1 / 2 : ℝ) * ((∑ ρ ∈ S_H, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            ((3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))) +
          (∑ ρ ∈ S_H, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            ((3 / 2) / ((3 / 2) ^ 2 + (τ + ρ.im) ^ 2)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [hsplit, hconj_sum]
    have hdiv_eq : (∑ ρ ∈ S_H, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            ((3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))) =
        ∑ ρ ∈ S_H, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) := by
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [hdiv_eq]; ring
  exact ⟨∑ p ∈ T, res p, hcontour, hsum_res_re⟩

/-- Finite-rectangle bound used to prove `zero_density_pointwise`. -/
private lemma zero_density_rect_bound (τ : ℝ) (S : Finset ℂ) (hS : ∀ ρ ∈ S, Lambda ρ = 0) :
    ∃ R₀ C_err : ℝ, 20 ≤ R₀ ∧ 0 ≤ C_err ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ H : ℝ, R ≤ H ∧ H ≤ R + 1 ∧
        (∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) ≤
          ((logDeriv Lambda (2 + (τ : ℂ) * I)) * (1 + (3 / 2 + (τ : ℂ) * I) ^ 2 / (H : ℂ) ^ 2)).re +
            C_err * Real.log (4 * R + 2) / R := by
  let u : ℂ := 3 / 2 + (τ : ℂ) * I
  let F : ℂ → ℂ := fun w => Lambda (1 / 2 + w)
  have hF_logDeriv (w : ℂ) : logDeriv F w = logDeriv Lambda (1 / 2 + w) := by
    have hd : HasDerivAt (fun z : ℂ => 1 / 2 + z) 1 w := by
      simpa using (hasDerivAt_id w).const_add (1 / 2 : ℂ)
    have hcomp := logDeriv_comp (Lambda_differentiable (1 / 2 + w)) hd.differentiableAt
    simpa [F, Function.comp_def, hd.deriv] using hcomp
  obtain ⟨CΛ, hCΛ_pos, hCΛ⟩ := Lambda_growth
  have hΛ2_ne : Lambda 2 ≠ 0 := fun h => by
    have := Lambda_zero_re h; simp at this; norm_num at this
  have hΛ2_pos : 0 < ‖Lambda 2‖ := norm_pos_iff.mpr hΛ2_ne
  let M_S : ℝ := S.fold max 0 (fun ρ => |ρ.im|)
  have hM_S_nonneg : 0 ≤ M_S := by
    clear hS
    induction S using Finset.induction with
    | empty => simp [M_S]
    | insert a s ha ih =>
      simp only [M_S, Finset.fold_insert ha]
      exact le_max_of_le_right ih
  have hM_S_le : ∀ ρ ∈ S, |ρ.im| ≤ M_S := by
    clear hS hM_S_nonneg
    intro ρ hρ
    induction S using Finset.induction with
    | empty => exact absurd hρ (Finset.notMem_empty _)
    | insert a s ha ih =>
      simp only [M_S, Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hρ with rfl | hρs
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih hρs)
  let R₀ : ℝ := max 20 (max (2 * (‖u‖ + 2)) (M_S + 2))
  let K₁ : ℝ := Real.log (max 2 (CΛ / ‖Lambda 2‖)) + 8
  have hK₁_pos : 0 < K₁ := by
    have h1 : 0 ≤ Real.log (max 2 (CΛ / ‖Lambda 2‖)) :=
      Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    linarith only [h1]
  let C_logB : ℝ := K₁ / Real.log (12 / 11) + 130200 * K₁
  have hlog12_pos : 0 < Real.log (12 / 11 : ℝ) := Real.log_pos (by norm_num)
  have hC_logB_nn : 0 ≤ C_logB := by
    exact add_nonneg (div_nonneg hK₁_pos.le hlog12_pos.le) (mul_nonneg (by norm_num) hK₁_pos.le)
  refine ⟨R₀, (160 / Real.pi) * (‖u‖ + 1) * C_logB, le_max_left _ _, by positivity, fun R hR => ?_⟩
  · have hR10 : 20 ≤ R := (le_max_left _ _).trans hR
    have hR_pos : 0 < R := by linarith only [hR10]
    have hRu : 2 * (‖u‖ + 2) ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    have hRMS : M_S + 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    let B : ℝ := max 2 (CΛ / ‖Lambda 2‖) * Real.exp (8 * R * Real.log (4 * R + 2))
    have hB_ge2 : 2 ≤ B := by
      have h1 : (2 : ℝ) ≤ max 2 (CΛ / ‖Lambda 2‖) := le_max_left _ _
      have h2 : 1 ≤ Real.exp (8 * R * Real.log (4 * R + 2)) := by
        rw [Real.one_le_exp_iff]
        exact mul_nonneg (by linarith only [hR10]) (Real.log_nonneg (by linarith only [hR10]))
      nlinarith only [h1, h2]
    have hlogB_le : Real.log B ≤ K₁ * R * Real.log (4 * R + 2) := by
      have h1 : 0 < max 2 (CΛ / ‖Lambda 2‖) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hlog4 : 1 ≤ Real.log (4 * R + 2) := by
        have h4 : Real.exp 1 ≤ 4 * R + 2 := by linarith only [Real.exp_one_lt_d9, hR10]
        simpa using Real.log_le_log (Real.exp_pos 1) h4
      rw [Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp]
      dsimp [K₁]
      have hlog_m : 0 ≤ Real.log (max 2 (CΛ / ‖Lambda 2‖)) :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
      have hRlog : 1 ≤ R * Real.log (4 * R + 2) := by nlinarith only [hR10, hlog4]
      nlinarith only [hlog_m, hRlog]
    have hfB : ∀ w ∈ Metric.closedBall (2 : ℂ) (24 / 25 * (4 * R)), ‖Lambda w‖ ≤ B * ‖Lambda 2‖ := by
      intro w hw
      have hdist : ‖w - 2‖ ≤ 24 / 25 * (4 * R) := by
        simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hw
      have hw_norm : ‖w‖ ≤ 4 * R := by
        have h1 : ‖w‖ ≤ ‖w - 2‖ + ‖(2 : ℂ)‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - 2) 2
        have h2 : ‖(2 : ℂ)‖ = 2 := by simp
        linarith only [hdist, h1, h2, hR10]
      have hlogw_nn : 0 ≤ Real.log (‖w‖ + 2) := Real.log_nonneg (by linarith only [norm_nonneg w])
      have hlogw_le : Real.log (‖w‖ + 2) ≤ Real.log (4 * R + 2) :=
        Real.log_le_log (by linarith only [norm_nonneg w]) (by linarith only [hw_norm])
      have hexp_le : 2 * ‖w‖ * Real.log (‖w‖ + 2) ≤ 8 * R * Real.log (4 * R + 2) :=
        mul_le_mul (by linarith only [hw_norm]) hlogw_le hlogw_nn (by linarith only [hR_pos])
      calc ‖Lambda w‖
          ≤ CΛ * Real.exp (2 * ‖w‖ * Real.log (‖w‖ + 2)) := hCΛ w
        _ ≤ CΛ * Real.exp (8 * R * Real.log (4 * R + 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hCΛ_pos.le
        _ = (CΛ / ‖Lambda 2‖) * Real.exp (8 * R * Real.log (4 * R + 2)) * ‖Lambda 2‖ := by
            field_simp [hΛ2_pos.ne']
        _ ≤ max 2 (CΛ / ‖Lambda 2‖) * Real.exp (8 * R * Real.log (4 * R + 2)) * ‖Lambda 2‖ := by
            gcongr; exact le_max_right _ _
        _ = B * ‖Lambda 2‖ := rfl
    obtain ⟨Z, hZ_eq, hZ_sum, hZ_pf⟩ := GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk
      (f := Lambda) (c := (2 : ℂ)) (R := 4 * R) (B := B) (by linarith only [hR_pos])
      (fun w _ => Lambda_differentiable.analyticAt w) hΛ2_ne hB_ge2 hfB
    obtain ⟨H, hH_mem, hH_gap⟩ := Goldbach.exists_goodHeight Z (fun ρ => |ρ.im|) R
    have hHR : R ≤ H := hH_mem.1
    have hHR1 : H ≤ R + 1 := hH_mem.2
    have hH_pos : 0 < H := by linarith only [hR_pos, hHR]
    have hHC_ne : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH_pos.ne'
    have hH_ne : ∀ ρ ∈ Z, |ρ.im| ≠ H := fun ρ hρ heq => by
      have h := hH_gap ρ hρ
      rw [heq, sub_self, abs_zero] at h
      have hpos : (0 : ℝ) < 1 / (2 * (1 + (Z.card : ℝ))) := by positivity
      linarith only [h, hpos]
    have hrect_in_ball : ∀ w ∈ Set.Icc (-R) R ×ℂ Set.Icc (-H) H,
        1 / 2 + w ∈ Metric.closedBall (2 : ℂ) (83 / 100 * (4 * R)) := by
      intro w hw
      obtain ⟨hwr, hwi⟩ := Complex.mem_reProdIm.mp hw
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hre : |(1 / 2 + w - 2).re| ≤ R + 3 / 2 := by
        rw [Complex.sub_re, Complex.add_re]; norm_num
        rw [abs_le]; constructor <;> linarith only [hwr.1, hwr.2]
      have him : |(1 / 2 + w - 2).im| ≤ R + 1 := by
        rw [Complex.sub_im, Complex.add_im]; norm_num
        rw [abs_le]; constructor <;> linarith only [hwi.1, hwi.2, hHR1]
      calc ‖1 / 2 + w - 2‖
          ≤ |(1 / 2 + w - 2).re| + |(1 / 2 + w - 2).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (R + 3 / 2) + (R + 1) := add_le_add hre him
        _ ≤ 83 / 100 * (4 * R) := by linarith only [hR10]
    have hball_sub : Metric.closedBall (2 : ℂ) (83 / 100 * (4 * R)) ⊆
        Metric.closedBall (2 : ℂ) (22 / 25 * (4 * R)) :=
      Metric.closedBall_subset_closedBall (by linarith only [hR_pos])
    let S_H : Finset ℂ := Z.filter (fun ρ => |ρ.im| < H)
    let U : Set ℂ := Set.Icc (-R) R ×ℂ Set.Icc (-H) H
    let P : ℂ → ℂ := fun w => 1 + w ^ 2 / (H : ℂ) ^ 2
    let f : ℂ → ℂ := fun w => logDeriv F w * P w * ((1 / 2 : ℂ) * ((w - u)⁻¹ - (w + u)⁻¹))
    have hS_sub : S ⊆ S_H := fun ρ hρ => by
      have h0 : Lambda ρ = 0 := hS ρ hρ
      have him_lt : |ρ.im| < H := lt_of_le_of_lt (hM_S_le ρ hρ) (by linarith only [hRMS, hHR])
      have hre_half : ρ.re = 1 / 2 := Lambda_zero_re h0
      have hball : ρ ∈ Metric.closedBall (2 : ℂ) (22 / 25 * (4 * R)) := by
        have hw : ρ - 1 / 2 ∈ Set.Icc (-R) R ×ℂ Set.Icc (-H) H := by
          rw [Complex.mem_reProdIm]
          refine ⟨⟨by simp [hre_half]; linarith only [hR10], by simp [hre_half]; linarith only [hR10]⟩, ?_⟩
          have h1 := abs_lt.mp him_lt
          exact ⟨by simp; linarith only [h1.1], by simp; linarith only [h1.2]⟩
        simpa using hball_sub (hrect_in_ball (ρ - 1 / 2) hw)
      have hmemZ : ρ ∈ Z := by rw [← Finset.mem_coe, hZ_eq]; exact ⟨hball, h0⟩
      exact Finset.mem_filter.mpr ⟨hmemZ, him_lt⟩
    obtain ⟨resSum, hcontour, hsum_res_re⟩ := zero_density_contour_re hR10 hRu hHR hHR1 hZ_eq hH_ne hrect_in_ball
    -- Bound the boundary integral `‖Goldbach.rectBoundaryIntegral f (-R) R (-H) H‖`!
    have hkernel_bd (w : ℂ) (hw : R ≤ ‖w‖) :
        ‖(1 / 2 : ℂ) * ((w - u)⁻¹ - (w + u)⁻¹)‖ ≤ 4 * ‖u‖ / R ^ 2 := by
      have hwu_ge : R / 2 ≤ ‖w - u‖ := by
        have h1 : ‖w‖ - ‖u‖ ≤ ‖w - u‖ := norm_sub_norm_le w u
        linarith only [hw, hRu, h1]
      have hwp_ge : R / 2 ≤ ‖w + u‖ := by
        have h1 : ‖w‖ - ‖u‖ ≤ ‖w + u‖ := by simpa [norm_neg] using norm_sub_norm_le w (-u)
        linarith only [hw, hRu, h1]
      have hwu_ne : w - u ≠ 0 := norm_pos_iff.mp (by linarith only [hwu_ge, hR_pos])
      have hwp_ne : w + u ≠ 0 := norm_pos_iff.mp (by linarith only [hwp_ge, hR_pos])
      have hdiff : (1 / 2 : ℂ) * ((w - u)⁻¹ - (w + u)⁻¹) = u / ((w - u) * (w + u)) := by
        field_simp [hwu_ne, hwp_ne]; ring
      rw [hdiff, norm_div, norm_mul]
      have hden_ge : R ^ 2 / 4 ≤ ‖w - u‖ * ‖w + u‖ := by nlinarith only [hwu_ge, hwp_ge, hR_pos]
      calc ‖u‖ / (‖w - u‖ * ‖w + u‖)
          ≤ ‖u‖ / (R ^ 2 / 4) := div_le_div_of_nonneg_left (norm_nonneg u) (by positivity) hden_ge
        _ = 4 * ‖u‖ / R ^ 2 := by ring
    have hP_bd (w : ℂ) (hw : w ∈ U) : ‖P w‖ ≤ 4 := by
      obtain ⟨hwr, hwi⟩ := Complex.mem_reProdIm.mp hw
      have hre : |w.re| ≤ H := abs_le.mpr ⟨by linarith only [hwr.1, hHR], by linarith only [hwr.2, hHR]⟩
      have him : |w.im| ≤ H := abs_le.mpr ⟨hwi.1, hwi.2⟩
      have hw_sq : ‖w‖ ^ 2 ≤ 2 * H ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : w.re * w.re ≤ H ^ 2 := by nlinarith only [abs_le.mp hre]
        have h2 : w.im * w.im ≤ H ^ 2 := by nlinarith only [abs_le.mp him]
        linarith only [h1, h2]
      calc ‖P w‖ = ‖(1 : ℂ) + w ^ 2 / (H : ℂ) ^ 2‖ := rfl
        _ ≤ ‖(1 : ℂ)‖ + ‖w ^ 2 / (H : ℂ) ^ 2‖ := norm_add_le _ _
        _ = 1 + ‖w‖ ^ 2 / H ^ 2 := by
            rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH_pos]
        _ ≤ 1 + (2 * H ^ 2) / H ^ 2 := by
            exact add_le_add (le_refl 1) (div_le_div_of_nonneg_right hw_sq (sq_nonneg H))
        _ = 3 := by field_simp [hH_pos.ne']; ring
        _ ≤ 4 := by norm_num
    have hlog4_pos : 0 < Real.log (4 * R + 2) := Real.log_pos (by linarith only [hR10])
    have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith only [hB_ge2])
    have hf_edge_bd (w : ℂ) (hwU : w ∈ U) (hΛne : Lambda (1 / 2 + w) ≠ 0) (hwR : R ≤ ‖w‖)
        (hZ_div : ∀ ρ ∈ Z, ‖P w / (1 / 2 + w - ρ)‖ ≤ 4 / R) :
        ‖f w‖ ≤ 16 * ‖u‖ * C_logB * Real.log (4 * R + 2) / R ^ 2 := by
      have hpf := hZ_pf (1 / 2 + w) (hrect_in_ball w hwU) hΛne
      have hrem_eq : logDeriv F w * P w =
          (logDeriv Lambda (1 / 2 + w) - ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) / (1 / 2 + w - ρ)) * P w +
          ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) * (P w / (1 / 2 + w - ρ)) := by
        have hsum_eq : (∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) / (1 / 2 + w - ρ)) * P w =
            ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) * (P w / (1 / 2 + w - ρ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ _ => by ring
        rw [hF_logDeriv, sub_mul, hsum_eq, sub_add_cancel]
      have hlogB_div_R : Real.log B / R ≤ K₁ * Real.log (4 * R + 2) := by
        rw [div_le_iff₀ hR_pos]; linarith only [hlogB_le]
      have hrem1 : ‖(logDeriv Lambda (1 / 2 + w) -
          ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) / (1 / 2 + w - ρ)) * P w‖ ≤
          4 * (130200 * K₁) * Real.log (4 * R + 2) := by
        rw [norm_mul]
        have hpf_nn : 0 ≤ 130200 / (4 * R) * Real.log B :=
          mul_nonneg (div_nonneg (by norm_num) (by linarith only [hR_pos])) hlogB_nn
        calc ‖logDeriv Lambda (1 / 2 + w) - ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) / (1 / 2 + w - ρ)‖ * ‖P w‖
            ≤ (130200 / (4 * R) * Real.log B) * 4 := mul_le_mul hpf (hP_bd w hwU) (norm_nonneg _) hpf_nn
          _ = 130200 * (Real.log B / R) := by field_simp [hR_pos.ne']
          _ ≤ 130200 * (K₁ * Real.log (4 * R + 2)) := mul_le_mul_of_nonneg_left hlogB_div_R (by norm_num)
          _ ≤ 4 * (130200 * K₁) * Real.log (4 * R + 2) := by
              have hnonneg : 0 ≤ 130200 * K₁ * Real.log (4 * R + 2) :=
                mul_nonneg (mul_nonneg (by norm_num) hK₁_pos.le) hlog4_pos.le
              linarith only [hnonneg]
      have hrem2 : ‖∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) * (P w / (1 / 2 + w - ρ))‖ ≤
          4 * (K₁ / Real.log (12 / 11)) * Real.log (4 * R + 2) := by
        calc ‖∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) * (P w / (1 / 2 + w - ρ))‖
            ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt Lambda ρ : ℂ) * (P w / (1 / 2 + w - ρ))‖ := norm_sum_le _ _
          _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℝ) * (4 / R) := by
              refine Finset.sum_le_sum fun ρ hρ => ?_
              rw [norm_mul, Complex.norm_natCast]
              exact mul_le_mul_of_nonneg_left (hZ_div ρ hρ) (Nat.cast_nonneg _)
          _ = (∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℝ)) * (4 / R) := by rw [← Finset.sum_mul]
          _ ≤ (Real.log B / Real.log (12 / 11)) * (4 / R) :=
              mul_le_mul_of_nonneg_right hZ_sum (div_nonneg (by norm_num) hR_pos.le)
          _ = 4 * ((Real.log B / R) / Real.log (12 / 11)) := by ring
          _ ≤ 4 * ((K₁ * Real.log (4 * R + 2)) / Real.log (12 / 11)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogB_div_R hlog12_pos.le) (by norm_num)
          _ = 4 * (K₁ / Real.log (12 / 11)) * Real.log (4 * R + 2) := by ring
      have hLP : ‖logDeriv F w * P w‖ ≤ 4 * C_logB * Real.log (4 * R + 2) := by
        rw [hrem_eq]
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ 4 * (130200 * K₁) * Real.log (4 * R + 2) +
              4 * (K₁ / Real.log (12 / 11)) * Real.log (4 * R + 2) := add_le_add hrem1 hrem2
          _ = 4 * C_logB * Real.log (4 * R + 2) := by dsimp [C_logB]; ring
      dsimp only [f]
      rw [norm_mul]
      have hLP_nn : 0 ≤ 4 * C_logB * Real.log (4 * R + 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hC_logB_nn) hlog4_pos.le
      calc ‖logDeriv F w * P w‖ * ‖(1 / 2 : ℂ) * ((w - u)⁻¹ - (w + u)⁻¹)‖
          ≤ (4 * C_logB * Real.log (4 * R + 2)) * (4 * ‖u‖ / R ^ 2) :=
            mul_le_mul hLP (hkernel_bd w hwR) (norm_nonneg _) hLP_nn
        _ = 16 * ‖u‖ * C_logB * Real.log (4 * R + 2) / R ^ 2 := by ring
    let M_edge : ℝ := 16 * ‖u‖ * C_logB * Real.log (4 * R + 2) / R ^ 2
    have hM_edge_nonneg : 0 ≤ M_edge := by positivity
    -- Bound on the vertical edges `w = ±R + y * I` (`y ∈ [-H, H]`).
    have h_vert (s : ℝ) (hs : s = R ∨ s = -R) (y : ℝ) (hy : y ∈ Set.uIoc (-H) H) :
        ‖f ((s : ℂ) + (y : ℂ) * I)‖ ≤ M_edge := by
      have hy' : -H ≤ y ∧ y ≤ H := by
        rw [Set.uIoc_of_le (by linarith)] at hy; exact ⟨hy.1.le, hy.2⟩
      have hs_abs : |s| = R := by rcases hs with rfl | rfl <;> simp [abs_of_pos hR_pos]
      have hwU : (s : ℂ) + (y : ℂ) * I ∈ U := by
        rw [Complex.mem_reProdIm]
        exact ⟨⟨by simp; rcases hs with rfl | rfl <;> linarith, by simp; rcases hs with rfl | rfl <;> linarith⟩,
          ⟨by simp; exact hy'.1, by simp; exact hy'.2⟩⟩
      have hΛne : Lambda (1 / 2 + ((s : ℂ) + (y : ℂ) * I)) ≠ 0 := fun h0 => by
        have hre := Lambda_zero_re h0
        simp at hre
        rcases hs with rfl | rfl <;> linarith
      have hwR : R ≤ ‖(s : ℂ) + (y : ℂ) * I‖ := by
        calc R = |s| := hs_abs.symm
          _ = |((s : ℂ) + (y : ℂ) * I).re| := by simp
          _ ≤ ‖(s : ℂ) + (y : ℂ) * I‖ := Complex.abs_re_le_norm _
      refine hf_edge_bd _ hwU hΛne hwR fun ρ hρ => ?_
      have hρ0 : Lambda ρ = 0 := by
        have hmem : ρ ∈ (Z : Set ℂ) := Finset.mem_coe.mpr hρ
        rw [hZ_eq] at hmem; exact hmem.2
      have hρ_re : ρ.re = 1 / 2 := Lambda_zero_re hρ0
      have hden : R ≤ ‖1 / 2 + ((s : ℂ) + (y : ℂ) * I) - ρ‖ := by
        calc R = |s| := hs_abs.symm
          _ = |(1 / 2 + ((s : ℂ) + (y : ℂ) * I) - ρ).re| := by simp [hρ_re]
          _ ≤ ‖1 / 2 + ((s : ℂ) + (y : ℂ) * I) - ρ‖ := Complex.abs_re_le_norm _
      rw [norm_div]
      exact div_le_div₀ (by norm_num) (hP_bd _ hwU) hR_pos hden
    -- Bound on the horizontal edges `w = x + (±H) * I` (`x ∈ [-R, R]`).
    have h_horiz (s : ℝ) (hs : s = H ∨ s = -H) (x : ℝ) (hx : x ∈ Set.uIoc (-R) R) :
        ‖f ((x : ℂ) + (s : ℂ) * I)‖ ≤ M_edge := by
      have hx' : -R ≤ x ∧ x ≤ R := by
        rw [Set.uIoc_of_le (by linarith)] at hx; exact ⟨hx.1.le, hx.2⟩
      have hs_abs : |s| = H := by rcases hs with rfl | rfl <;> simp [abs_of_pos hH_pos]
      have hwU : (x : ℂ) + (s : ℂ) * I ∈ U := by
        rw [Complex.mem_reProdIm]
        exact ⟨⟨by simp; exact hx'.1, by simp; exact hx'.2⟩,
          ⟨by simp; rcases hs with rfl | rfl <;> linarith, by simp; rcases hs with rfl | rfl <;> linarith⟩⟩
      have hΛne : Lambda (1 / 2 + ((x : ℂ) + (s : ℂ) * I)) ≠ 0 := fun h0 => by
        have hmemZ : 1 / 2 + ((x : ℂ) + (s : ℂ) * I) ∈ Z := by
          rw [← Finset.mem_coe, hZ_eq]; exact ⟨hball_sub (hrect_in_ball _ hwU), h0⟩
        have him : |(1 / 2 + ((x : ℂ) + (s : ℂ) * I)).im| = H := by simp [hs_abs]
        exact hH_ne _ hmemZ him
      have hwR : R ≤ ‖(x : ℂ) + (s : ℂ) * I‖ := by
        calc R ≤ H := hHR
          _ = |s| := hs_abs.symm
          _ = |((x : ℂ) + (s : ℂ) * I).im| := by simp
          _ ≤ ‖(x : ℂ) + (s : ℂ) * I‖ := Complex.abs_im_le_norm _
      refine hf_edge_bd _ hwU hΛne hwR fun ρ hρ => ?_
      have hρ0 : Lambda ρ = 0 := by
        have hmem : ρ ∈ (Z : Set ℂ) := Finset.mem_coe.mpr hρ
        rw [hZ_eq] at hmem; exact hmem.2
      have hρ_re : ρ.re = 1 / 2 := Lambda_zero_re hρ0
      -- Exact cancellation of `|x|` in `P(x + s * I) / (1/2 + x + s * I - ρ)`!
      have hs_sq : (s : ℂ) ^ 2 = (H : ℂ) ^ 2 := by
        rcases hs with rfl | rfl <;> simp
      have hP_fac : P ((x : ℂ) + (s : ℂ) * I) = (x : ℂ) * ((x : ℂ) + 2 * (s : ℂ) * I) / (H : ℂ) ^ 2 := by
        dsimp [P]
        field_simp [hHC_ne]
        rw [← hs_sq]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hP_norm : ‖P ((x : ℂ) + (s : ℂ) * I)‖ ≤ 3 * |x| / H := by
        rw [hP_fac, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH_pos]
        have hx_le : |x| ≤ H := abs_le.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
        have hfac : ‖(x : ℂ) + 2 * (s : ℂ) * I‖ ≤ 3 * H := by
          calc ‖(x : ℂ) + 2 * (s : ℂ) * I‖
              ≤ ‖(x : ℂ)‖ + ‖2 * (s : ℂ) * I‖ := norm_add_le _ _
            _ = |x| + 2 * H := by
                simp [Complex.norm_real, Real.norm_eq_abs, hs_abs]
            _ ≤ 3 * H := by linarith
        calc |x| * ‖(x : ℂ) + 2 * (s : ℂ) * I‖ / H ^ 2
            ≤ |x| * (3 * H) / H ^ 2 := by gcongr
          _ = 3 * |x| / H := by field_simp [hH_pos.ne']
      by_cases hx0 : x = 0
      · have hP0 : P ((x : ℂ) + (s : ℂ) * I) = 0 := by rw [hP_fac, hx0]; simp
        rw [hP0, zero_div, norm_zero]; positivity
      · have hx_pos : 0 < |x| := abs_pos.mpr hx0
        have hden : |x| ≤ ‖1 / 2 + ((x : ℂ) + (s : ℂ) * I) - ρ‖ := by
          calc |x| = |(1 / 2 + ((x : ℂ) + (s : ℂ) * I) - ρ).re| := by simp [hρ_re]
            _ ≤ ‖1 / 2 + ((x : ℂ) + (s : ℂ) * I) - ρ‖ := Complex.abs_re_le_norm _
        rw [norm_div]
        calc ‖P ((x : ℂ) + (s : ℂ) * I)‖ / ‖1 / 2 + ((x : ℂ) + (s : ℂ) * I) - ρ‖
            ≤ (3 * |x| / H) / |x| := div_le_div₀ (by positivity) hP_norm hx_pos hden
          _ = 3 / H := by field_simp [hx_pos.ne']
          _ ≤ 4 / R := by
              calc 3 / H ≤ 3 / R := div_le_div_of_nonneg_left (by norm_num) hR_pos hHR
                _ ≤ 4 / R := div_le_div_of_nonneg_right (by norm_num) hR_pos.le
    -- Combine the 4 edge bounds into a bound on `‖Goldbach.rectBoundaryIntegral f (-R) R (-H) H‖`.
    have hrect_norm : ‖Goldbach.rectBoundaryIntegral f (-R) R (-H) H‖ ≤
        160 * ‖u‖ * C_logB * Real.log (4 * R + 2) / R := by
      unfold Goldbach.rectBoundaryIntegral
      have hlenR : |R - -R| = 2 * R := by
        rw [sub_neg_eq_add, abs_of_pos (by linarith only [hR_pos])]; ring
      have hlenH : |H - -H| = 2 * H := by
        rw [sub_neg_eq_add, abs_of_pos (by linarith only [hH_pos])]; ring
      have hb1 : ‖∫ x : ℝ in (-R)..R, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)‖ ≤ M_edge * (2 * R) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (h_horiz (-H) (Or.inr rfl))
        rwa [hlenR] at h
      have hb2 : ‖∫ x : ℝ in (-R)..R, f ((x : ℂ) + (H : ℂ) * I)‖ ≤ M_edge * (2 * R) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (h_horiz H (Or.inl rfl))
        rwa [hlenR] at h
      have hb3 : ‖∫ y : ℝ in (-H)..H, f ((R : ℂ) + (y : ℂ) * I)‖ ≤ M_edge * (2 * H) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (h_vert R (Or.inl rfl))
        rwa [hlenH] at h
      have hb4 : ‖∫ y : ℝ in (-H)..H, f (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M_edge * (2 * H) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (h_vert (-R) (Or.inr rfl))
        rwa [hlenH] at h
      have h2H_le : 2 * H ≤ 3 * R := by linarith
      calc ‖(∫ x : ℝ in (-R)..R, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (H : ℂ) * I)) +
              I * (∫ y : ℝ in (-H)..H, f ((R : ℂ) + (y : ℂ) * I)) -
              I * (∫ y : ℝ in (-H)..H, f (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖
          ≤ ‖(∫ x : ℝ in (-R)..R, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (H : ℂ) * I)) +
              I * (∫ y : ℝ in (-H)..H, f ((R : ℂ) + (y : ℂ) * I))‖ +
            ‖I * (∫ y : ℝ in (-H)..H, f (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_sub_le _ _
        _ ≤ ‖(∫ x : ℝ in (-R)..R, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (H : ℂ) * I))‖ +
            ‖I * (∫ y : ℝ in (-H)..H, f ((R : ℂ) + (y : ℂ) * I))‖ +
            ‖I * (∫ y : ℝ in (-H)..H, f (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
              linarith [norm_add_le ((∫ x : ℝ in (-R)..R, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)) -
                (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (H : ℂ) * I)))
                (I * (∫ y : ℝ in (-H)..H, f ((R : ℂ) + (y : ℂ) * I)))]
        _ ≤ ‖∫ x : ℝ in (-R)..R, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)‖ +
            ‖∫ x : ℝ in (-R)..R, f ((x : ℂ) + (H : ℂ) * I)‖ +
            ‖∫ y : ℝ in (-H)..H, f ((R : ℂ) + (y : ℂ) * I)‖ +
            ‖∫ y : ℝ in (-H)..H, f (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
              simp only [norm_mul, Complex.norm_I, one_mul]
              linarith [norm_sub_le (∫ x : ℝ in (-R)..R, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I))
                (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (H : ℂ) * I))]
        _ ≤ M_edge * (2 * R) + M_edge * (2 * R) + M_edge * (2 * H) + M_edge * (2 * H) := by linarith
        _ ≤ M_edge * (10 * R) := by nlinarith
        _ = 160 * ‖u‖ * C_logB * Real.log (4 * R + 2) / R := by
            dsimp [M_edge]; field_simp [hR_pos.ne']; ring
    -- Divide by `2 * Real.pi` to bound `‖resSum‖`, and conclude `zero_density_rect_bound`!
    have hres_norm : ‖resSum‖ ≤
        ((160 / Real.pi) * (‖u‖ + 1) * C_logB) * Real.log (4 * R + 2) / R := by
      have h2pi : (2 * Real.pi) * ‖resSum‖ = ‖Goldbach.rectBoundaryIntegral f (-R) R (-H) H‖ := by
        rw [hcontour, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      calc ‖resSum‖
          = ‖Goldbach.rectBoundaryIntegral f (-R) R (-H) H‖ / (2 * Real.pi) := by
            rw [← h2pi]; field_simp [h2pi_pos.ne']
        _ ≤ (160 * ‖u‖ * C_logB * Real.log (4 * R + 2) / R) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hrect_norm h2pi_pos.le
        _ = (80 / Real.pi) * ‖u‖ * C_logB * Real.log (4 * R + 2) / R := by ring
        _ ≤ ((160 / Real.pi) * (‖u‖ + 1) * C_logB) * Real.log (4 * R + 2) / R := by
            have hfac : 0 ≤ C_logB * Real.log (4 * R + 2) / R :=
              div_nonneg (mul_nonneg hC_logB_nn hlog4_pos.le) hR_pos.le
            have h1 : (80 / Real.pi) * ‖u‖ ≤ (160 / Real.pi) * (‖u‖ + 1) := by
              calc (80 / Real.pi) * ‖u‖
                  ≤ (160 / Real.pi) * ‖u‖ :=
                    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le) (norm_nonneg u)
                _ ≤ (160 / Real.pi) * (‖u‖ + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) Real.pi_pos.le)
            calc (80 / Real.pi) * ‖u‖ * C_logB * Real.log (4 * R + 2) / R
                = ((80 / Real.pi) * ‖u‖) * (C_logB * Real.log (4 * R + 2) / R) := by ring
              _ ≤ ((160 / Real.pi) * (‖u‖ + 1)) * (C_logB * Real.log (4 * R + 2) / R) :=
                  mul_le_mul_of_nonneg_right h1 hfac
              _ = ((160 / Real.pi) * (‖u‖ + 1) * C_logB) * Real.log (4 * R + 2) / R := by ring
    -- Drop nonnegative terms in `S_H \ S`!
    have hS_le_SH :
        (∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) ≤
        (∑ ρ ∈ S_H, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / H ^ 2) *
            (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ρ hρ _ => ?_
      have him_lt : |ρ.im| < H := (Finset.mem_filter.mp hρ).2
      have hsq : ρ.im ^ 2 / H ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos hH_pos 2)]
        have habs_sq : |ρ.im| ^ 2 ≤ H ^ 2 := by nlinarith only [him_lt, abs_nonneg ρ.im]
        simpa [sq_abs] using habs_sq
      have h1 : 0 ≤ 1 - ρ.im ^ 2 / H ^ 2 := sub_nonneg.mpr hsq
      exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) (by norm_num)) (by positivity)
    have hneg_re : -resSum.re ≤ ‖resSum‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    refine ⟨H, hHR, hHR1, ?_⟩
    linarith only [hS_le_SH, hsum_res_re, hneg_re, hres_norm]

/-- **Sharp pointwise zero-density bound** for `Lambda`: for every `τ : ℝ` and every finite set
`S` of zeros of `Lambda`,
`∑ ρ ∈ S, m_ρ * (3/2) / ((3/2)^2 + (τ - ρ.im)^2) ≤ (logDeriv Lambda (2 + I * τ)).re`. -/
theorem zero_density_pointwise (τ : ℝ) (S : Finset ℂ) (hS : ∀ ρ ∈ S, Lambda ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) ≤
      (logDeriv Lambda (2 + (τ : ℂ) * I)).re := by
  let u : ℂ := 3 / 2 + (τ : ℂ) * I
  obtain ⟨R₀, C_err, hR₀_ge10, hC_err_nonneg, hbound⟩ := zero_density_rect_bound τ S hS
  choose H hHR hHR1 hHbd using fun n : ℕ => hbound (R₀ + (n : ℝ)) (by linarith)
  have hR_tendsto : Tendsto (fun n : ℕ => R₀ + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop R₀ tendsto_natCast_atTop_atTop
  have hH_tendsto : Tendsto H atTop atTop :=
    tendsto_atTop_mono hHR hR_tendsto
  have hH_inv_sq : Tendsto (fun n : ℕ => (1 : ℝ) / (H n) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (H n) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hH_tendsto
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  have hlhs_tendsto : Tendsto
      (fun n : ℕ => ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / (H n) ^ 2) *
        (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))
      atTop
      (𝓝 (∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))) := by
    have hterm (ρ : ℂ) : Tendsto
        (fun n : ℕ => (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / (H n) ^ 2) *
          (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))
        atTop
        (𝓝 ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))) := by
      have hfac : Tendsto (fun n : ℕ => 1 - ρ.im ^ 2 / (H n) ^ 2) atTop (𝓝 1) := by
        have hmul : Tendsto (fun n : ℕ => ρ.im ^ 2 * ((1 : ℝ) / (H n) ^ 2)) atTop (𝓝 0) := by
          simpa using hH_inv_sq.const_mul (ρ.im ^ 2)
        have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hmul
        simpa [div_eq_mul_inv] using hsub
      have hmul1 := (tendsto_const_nhds (x := (analyticOrderNatAt Lambda ρ : ℝ))).mul hfac
      have hmul2 := hmul1.mul (tendsto_const_nhds (x := (3 / 2 : ℝ)))
      have hdiv := hmul2.div_const ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)
      simpa using hdiv
    have hsum_lim : ∀ F : Finset ℂ, Tendsto
        (fun n : ℕ => ∑ ρ ∈ F, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / (H n) ^ 2) *
          (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))
        atTop
        (𝓝 (∑ ρ ∈ F, (analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))) := by
      intro F
      induction F using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        have heq : (fun n : ℕ => ∑ ρ ∈ insert a s, (analyticOrderNatAt Lambda ρ : ℝ) *
            (1 - ρ.im ^ 2 / (H n) ^ 2) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) =
            fun n => ((analyticOrderNatAt Lambda a : ℝ) * (1 - a.im ^ 2 / (H n) ^ 2) *
              (3 / 2) / ((3 / 2) ^ 2 + (τ - a.im) ^ 2)) +
              ∑ ρ ∈ s, (analyticOrderNatAt Lambda ρ : ℝ) * (1 - ρ.im ^ 2 / (H n) ^ 2) *
                (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) := by
          ext n; exact Finset.sum_insert ha
        rw [heq, Finset.sum_insert ha]
        exact (hterm a).add ih
    exact hsum_lim S
  have hlog_div : Tendsto (fun n : ℕ => Real.log (4 * (R₀ + (n : ℝ)) + 2) / (R₀ + (n : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => 6 / Real.sqrt (R₀ + (n : ℝ))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hR10 : 10 ≤ R₀ + (n : ℝ) := by linarith
      have hRpos : 0 < R₀ + (n : ℝ) := by linarith
      have hlog_nn : 0 ≤ Real.log (4 * (R₀ + (n : ℝ)) + 2) := Real.log_nonneg (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn hRpos.le)]
      have hsq : Real.log (4 * (R₀ + (n : ℝ)) + 2) = 2 * Real.log (Real.sqrt (4 * (R₀ + (n : ℝ)) + 2)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith)]
      have hlog_le : Real.log (Real.sqrt (4 * (R₀ + (n : ℝ)) + 2)) ≤ Real.sqrt (4 * (R₀ + (n : ℝ)) + 2) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < 4 * (R₀ + (n : ℝ)) + 2))]
      have hsqrt_le : Real.sqrt (4 * (R₀ + (n : ℝ)) + 2) ≤ 3 * Real.sqrt (R₀ + (n : ℝ)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      calc Real.log (4 * (R₀ + (n : ℝ)) + 2) / (R₀ + (n : ℝ))
          ≤ (6 * Real.sqrt (R₀ + (n : ℝ))) / (R₀ + (n : ℝ)) := by
            gcongr; linarith
        _ = 6 / Real.sqrt (R₀ + (n : ℝ)) := by
            have hs_ne : Real.sqrt (R₀ + (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
            have hsq' : Real.sqrt (R₀ + (n : ℝ)) * Real.sqrt (R₀ + (n : ℝ)) = R₀ + (n : ℝ) :=
              Real.mul_self_sqrt hRpos.le
            field_simp [hs_ne]; linarith
    · have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (R₀ + (n : ℝ))) atTop atTop :=
        (Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 b ^ 2, fun x hx => by
          calc b ≤ max 0 b := le_max_right _ _
            _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
            _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx⟩).comp hR_tendsto
      simpa [div_eq_mul_inv, Function.comp_def] using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (6 : ℝ)
  have hP_tendsto : Tendsto (fun n : ℕ => (1 : ℂ) + u ^ 2 / ((H n : ℝ) : ℂ) ^ 2) atTop (𝓝 (1 : ℂ)) := by
    have hinvC : Tendsto (fun n : ℕ => ((1 / (H n) ^ 2 : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp hH_inv_sq
      simpa only [Function.comp_def, Complex.ofReal_zero] using this
    have hmul : Tendsto (fun n : ℕ => u ^ 2 * ((1 / (H n) ^ 2 : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa using hinvC.const_mul (u ^ 2)
    have hadd := (tendsto_const_nhds (x := (1 : ℂ))).add hmul
    refine (by simpa using hadd : Tendsto (fun n : ℕ => (1 : ℂ) + u ^ 2 * ((1 / (H n) ^ 2 : ℝ) : ℂ)) atTop (𝓝 1)).congr fun n => ?_
    push_cast; ring
  have hrhs_tendsto : Tendsto
      (fun n : ℕ => ((logDeriv Lambda (2 + (τ : ℂ) * I)) * (1 + u ^ 2 / ((H n : ℝ) : ℂ) ^ 2)).re +
        C_err * Real.log (4 * (R₀ + (n : ℝ)) + 2) / (R₀ + (n : ℝ)))
      atTop
      (𝓝 (logDeriv Lambda (2 + (τ : ℂ) * I)).re) := by
    have h1 : Tendsto (fun n : ℕ => ((logDeriv Lambda (2 + (τ : ℂ) * I)) * (1 + u ^ 2 / ((H n : ℝ) : ℂ) ^ 2)).re)
        atTop (𝓝 (logDeriv Lambda (2 + (τ : ℂ) * I)).re) := by
      have hm := hP_tendsto.const_mul (logDeriv Lambda (2 + (τ : ℂ) * I))
      have hre := (Complex.continuous_re.tendsto _).comp hm
      simpa only [Function.comp_def, mul_one] using hre
    have h2 : Tendsto (fun n : ℕ => C_err * (Real.log (4 * (R₀ + (n : ℝ)) + 2) / (R₀ + (n : ℝ))))
        atTop (𝓝 0) := by
      simpa using hlog_div.const_mul C_err
    simpa [mul_div_assoc] using h1.add h2
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Filter.Eventually.of_forall hHbd)

/-! ## Section 3: Unit-interval counts, main-window zero sum, and tail zero sum -/

/-- Pointwise zero-density bound with explicit `Real.log (|τ| + 2) + C₀` right-hand side. -/
theorem zero_density_pointwise_log :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (τ : ℝ) (S : Finset ℂ), (∀ ρ ∈ S, Lambda ρ = 0) →
      ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) ≤
        Real.log (|τ| + 2) + C₀ := by
  obtain ⟨C₀, hC₀, hlog⟩ := logDeriv_Lambda_re_two_le
  exact ⟨C₀, hC₀, fun τ S hS => (zero_density_pointwise τ S hS).trans (hlog τ)⟩

/-- Unit-interval zero count: `∑_{ρ ∈ S, y ≤ ρ.im ≤ y + 1} m_ρ ≤ (5/3) * Real.log (|y| + 3) + C₁`. -/
theorem zero_count_unit_interval :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (y : ℝ) (S : Finset ℂ), (∀ ρ ∈ S, Lambda ρ = 0) →
      (∀ ρ ∈ S, y ≤ ρ.im ∧ ρ.im ≤ y + 1) →
        ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) ≤ (5 / 3) * Real.log (|y| + 3) + C₁ := by
  obtain ⟨C₀, hC₀, hpt⟩ := zero_density_pointwise_log
  refine ⟨(5 / 3) * C₀, by positivity, fun y S hS hI => ?_⟩
  have h1 := hpt (y + 1 / 2) S hS
  have hlow : (3 / 5 : ℝ) * ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) ≤
      ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + ((y + 1 / 2) - ρ.im) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨hlo, hhi⟩ := hI ρ hρ
    have hsq : ((y + 1 / 2) - ρ.im) ^ 2 ≤ 1 / 4 := by nlinarith
    have hden : (3 / 2) ^ 2 + ((y + 1 / 2) - ρ.im) ^ 2 ≤ 5 / 2 := by linarith
    have hfrac : (3 / 5 : ℝ) ≤ (3 / 2) / ((3 / 2) ^ 2 + ((y + 1 / 2) - ρ.im) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc (3 / 5 : ℝ) * (analyticOrderNatAt Lambda ρ : ℝ)
        = (analyticOrderNatAt Lambda ρ : ℝ) * (3 / 5) := by ring
      _ ≤ (analyticOrderNatAt Lambda ρ : ℝ) * ((3 / 2) / ((3 / 2) ^ 2 + ((y + 1 / 2) - ρ.im) ^ 2)) :=
          mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
      _ = (analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + ((y + 1 / 2) - ρ.im) ^ 2) := by ring
  have hlog_le : Real.log (|y + 1 / 2| + 2) ≤ Real.log (|y| + 3) := by
    apply Real.log_le_log (by positivity)
    have : |y + 1 / 2| ≤ |y| + 1 / 2 := by
      simpa using abs_add_le y (1 / 2)
    linarith
  linarith

/-- Integer-length half-open interval zero count by induction on `N`. -/
lemma zero_count_interval_bound :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (a : ℝ) (N : ℕ) (S : Finset ℂ), (∀ ρ ∈ S, Lambda ρ = 0) →
      (∀ ρ ∈ S, a < ρ.im ∧ ρ.im ≤ a + (N : ℝ)) →
        ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) ≤
          (N : ℝ) * ((5 / 3) * Real.log (|a| + (N : ℝ) + 3) + C₁) := by
  obtain ⟨C₁, hC₁, hunit⟩ := zero_count_unit_interval
  refine ⟨C₁, hC₁, fun a N => ?_⟩
  induction N with
  | zero =>
    intro S _ hI
    have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ => by
      obtain ⟨h1, h2⟩ := hI ρ hρ; simp at h2; linarith
    simp [hS_empty]
  | succ k ih =>
    intro S hS hI
    let S₁ := S.filter (fun ρ => ρ.im ≤ a + (k : ℝ))
    let S₂ := S.filter (fun ρ => ¬ ρ.im ≤ a + (k : ℝ))
    have hsplit : (∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ)) =
        (∑ ρ ∈ S₁, (analyticOrderNatAt Lambda ρ : ℝ)) +
        (∑ ρ ∈ S₂, (analyticOrderNatAt Lambda ρ : ℝ)) := by
      simpa [S₁, S₂] using (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => ρ.im ≤ a + (k : ℝ))
        (fun ρ => (analyticOrderNatAt Lambda ρ : ℝ))).symm
    have h1 : ∑ ρ ∈ S₁, (analyticOrderNatAt Lambda ρ : ℝ) ≤
        (k : ℝ) * ((5 / 3) * Real.log (|a| + (k : ℝ) + 3) + C₁) :=
      ih S₁ (fun ρ hρ => hS ρ (Finset.mem_filter.mp hρ).1) fun ρ hρ =>
        ⟨(hI ρ (Finset.mem_filter.mp hρ).1).1, (Finset.mem_filter.mp hρ).2⟩
    have h2 : ∑ ρ ∈ S₂, (analyticOrderNatAt Lambda ρ : ℝ) ≤
        (5 / 3) * Real.log (|a + (k : ℝ)| + 3) + C₁ := by
      refine hunit (a + (k : ℝ)) S₂ (fun ρ hρ => hS ρ (Finset.mem_filter.mp hρ).1) fun ρ hρ => ?_
      have hhi := (hI ρ (Finset.mem_filter.mp hρ).1).2
      have hlo : a + (k : ℝ) < ρ.im := not_le.mp (Finset.mem_filter.mp hρ).2
      push_cast at hhi
      exact ⟨hlo.le, by linarith⟩
    have hlog1 : Real.log (|a| + (k : ℝ) + 3) ≤ Real.log (|a| + ((k + 1 : ℕ) : ℝ) + 3) := by
      apply Real.log_le_log (by positivity); push_cast; linarith
    have hlog2 : Real.log (|a + (k : ℝ)| + 3) ≤ Real.log (|a| + ((k + 1 : ℕ) : ℝ) + 3) := by
      apply Real.log_le_log (by positivity)
      have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
      have habs : |a + (k : ℝ)| ≤ |a| + (k : ℝ) := by
        calc |a + (k : ℝ)| ≤ |a| + |(k : ℝ)| := abs_add_le _ _
          _ = |a| + (k : ℝ) := by rw [hk_abs]
      push_cast; linarith
    have h1' : ∑ ρ ∈ S₁, (analyticOrderNatAt Lambda ρ : ℝ) ≤
        (k : ℝ) * ((5 / 3) * Real.log (|a| + ((k + 1 : ℕ) : ℝ) + 3) + C₁) := by
      calc ∑ ρ ∈ S₁, (analyticOrderNatAt Lambda ρ : ℝ)
          ≤ (k : ℝ) * ((5 / 3) * Real.log (|a| + (k : ℝ) + 3) + C₁) := h1
        _ ≤ (k : ℝ) * ((5 / 3) * Real.log (|a| + ((k + 1 : ℕ) : ℝ) + 3) + C₁) := by gcongr
    have h2' : ∑ ρ ∈ S₂, (analyticOrderNatAt Lambda ρ : ℝ) ≤
        (5 / 3) * Real.log (|a| + ((k + 1 : ℕ) : ℝ) + 3) + C₁ := by linarith
    rw [hsplit]
    push_cast at h1' h2' ⊢
    linarith

/-- Elementary numerical bound `3.10 ≤ 2 * Real.arctan (200 / 3)` via `arctan x + arctan (1/x) = π/2`. -/
private lemma arctan_200_div_3_bound : (3.10 : ℝ) ≤ 2 * Real.arctan (200 / 3) := by
  let g : ℝ → ℝ := fun x => Real.arctan x + Real.arctan x⁻¹
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 x := fun x hx => by
    have hx' : x ≠ 0 := ne_of_gt hx
    have h1 : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x
    have h2 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx'
    have h3 : HasDerivAt (fun t : ℝ => Real.arctan t⁻¹) ((1 / (1 + (x⁻¹) ^ 2)) * -(x ^ 2)⁻¹) x :=
      (Real.hasDerivAt_arctan x⁻¹).comp x h2
    have hsum : 1 / (1 + x ^ 2) + (1 / (1 + (x⁻¹) ^ 2)) * -(x ^ 2)⁻¹ = 0 := by
      have hpos1 : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
      have hpos2 : (1 : ℝ) + (x⁻¹) ^ 2 ≠ 0 := by positivity
      field_simp [hx', hpos1, hpos2]
      ring
    have hadd : HasDerivAt (fun t : ℝ => Real.arctan t + Real.arctan t⁻¹)
        (1 / (1 + x ^ 2) + (1 / (1 + (x⁻¹) ^ 2)) * -(x ^ 2)⁻¹) x := h1.add h3
    rw [hsum] at hadd
    exact hadd
  have hg_const : g (200 / 3) = g 1 := by
    have hconvex : Convex ℝ (Set.Ioi (0 : ℝ)) := convex_Ioi 0
    have hdiff : DifferentiableOn ℝ g (Set.Ioi 0) :=
      fun x hx => (hg_deriv x hx).differentiableAt.differentiableWithinAt
    exact hconvex.is_const_of_fderivWithin_eq_zero hdiff (fun x hx => by
      have h2 := ((hg_deriv x hx).hasDerivWithinAt (s := Set.Ioi 0)).hasFDerivWithinAt
      have h3 : fderivWithin ℝ g (Set.Ioi 0) x = ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) :=
        h2.fderivWithin (isOpen_Ioi.uniqueDiffOn x hx)
      rw [h3]
      ext; simp) (by norm_num) (by norm_num)
  have hg1 : g 1 = Real.pi / 2 := by
    dsimp [g]; rw [inv_one, Real.arctan_one]; ring
  have hsum_pi : Real.arctan (200 / 3) + Real.arctan (3 / 200) = Real.pi / 2 := by
    have hinv : ((200 / 3 : ℝ))⁻¹ = 3 / 200 := by norm_num
    simpa [g, hinv, hg1] using hg_const
  have hsmall : Real.arctan (3 / 200) ≤ 3 / 200 := by
    have hcont : Continuous (fun u : ℝ => 1 / (1 + u ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_pow 2))
        (fun u => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)))
    have hint : (∫ u : ℝ in (0 : ℝ)..(3 / 200), 1 / (1 + u ^ 2)) = Real.arctan (3 / 200) - Real.arctan 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => Real.hasDerivAt_arctan u)
        (hcont.intervalIntegrable _ _)
    rw [Real.arctan_zero, sub_zero] at hint
    rw [← hint]
    calc ∫ u : ℝ in (0 : ℝ)..(3 / 200), 1 / (1 + u ^ 2)
        ≤ ∫ _u : ℝ in (0 : ℝ)..(3 / 200), (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun u _ => ?_
          rw [div_le_one (by positivity)]; nlinarith
      _ = 3 / 200 := by simp
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  linarith

/-- Explicit Poisson-kernel integral bound on `[y - 100, y + 100]`. -/
private lemma poisson_integral_100 (y : ℝ) :
    (3.10 : ℝ) ≤ ∫ τ : ℝ in (y - 100)..(y + 100), (3 / 2) / ((3 / 2) ^ 2 + (τ - y) ^ 2) := by
  have hshift : (∫ τ : ℝ in (y - 100)..(y + 100), (3 / 2) / ((3 / 2) ^ 2 + (τ - y) ^ 2)) =
      ∫ u : ℝ in (-100 : ℝ)..100, (3 / 2) / ((3 / 2) ^ 2 + u ^ 2) := by
    have := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => (3 / 2) / ((3 / 2) ^ 2 + u ^ 2)) (a := y - 100) (b := y + 100) y
    simpa [sub_sub_cancel_left, add_sub_cancel_left] using this
  have hscale : (∫ u : ℝ in (-100 : ℝ)..100, (3 / 2) / ((3 / 2) ^ 2 + u ^ 2)) =
      ∫ v : ℝ in (-(200 / 3) : ℝ)..(200 / 3), 1 / (1 + v ^ 2) := by
    have hmul := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => (3 / 2) / ((3 / 2) ^ 2 + u ^ 2))
      (a := -(200 / 3 : ℝ)) (b := (200 / 3 : ℝ)) (by norm_num : (3 / 2 : ℝ) ≠ 0)
    have h1 : (3 / 2 : ℝ) * -(200 / 3) = -100 := by norm_num
    have h2 : (3 / 2 : ℝ) * (200 / 3) = 100 := by norm_num
    rw [h1, h2] at hmul
    have hsmul : (∫ v : ℝ in (-(200 / 3) : ℝ)..(200 / 3), (3 / 2) / ((3 / 2) ^ 2 + ((3 / 2) * v) ^ 2)) =
        ((3 / 2 : ℝ)⁻¹) * ∫ u : ℝ in (-100 : ℝ)..100, (3 / 2) / ((3 / 2) ^ 2 + u ^ 2) := by
      simpa [smul_eq_mul] using hmul
    have h3 : (∫ u : ℝ in (-100 : ℝ)..100, (3 / 2) / ((3 / 2) ^ 2 + u ^ 2)) =
        (3 / 2 : ℝ) * ∫ v : ℝ in (-(200 / 3) : ℝ)..(200 / 3), (3 / 2) / ((3 / 2) ^ 2 + ((3 / 2) * v) ^ 2) := by
      rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    rw [h3, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hden : (1 : ℝ) + v ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg v))
    have hfac : (3 / 2 : ℝ) ^ 2 + ((3 / 2) * v) ^ 2 = (3 / 2) ^ 2 * (1 + v ^ 2) := by ring
    rw [hfac]
    field_simp [hden]
  have hcont : Continuous (fun v : ℝ => 1 / (1 + v ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2))
      (fun v => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg v)))
  have heval : (∫ v : ℝ in (-(200 / 3) : ℝ)..(200 / 3), 1 / (1 + v ^ 2)) =
      Real.arctan (200 / 3) - Real.arctan (-(200 / 3)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => Real.hasDerivAt_arctan v)
      (hcont.intervalIntegrable _ _)
  rw [hshift, hscale, heval, Real.arctan_neg, sub_neg_eq_add, ← two_mul]
  exact arctan_200_div_3_bound

/-- Explicit integral `∫ τ in (t - M)..(t + M), 1 / √(1/4 + (τ - t)^2) ≤ 2 * Real.log (4 * M + 2)`. -/
private lemma integral_inv_sqrt_quarter_add_sq_le (t M : ℝ) (hM : 0 ≤ M) :
    (∫ τ : ℝ in (t - M)..(t + M), 1 / Real.sqrt (1 / 4 + (τ - t) ^ 2)) ≤
      2 * Real.log (4 * M + 2) := by
  let F : ℝ → ℝ := fun τ => Real.log (2 * (τ - t) + Real.sqrt (1 + 4 * (τ - t) ^ 2))
  have harg_pos (τ : ℝ) : 0 < 2 * (τ - t) + Real.sqrt (1 + 4 * (τ - t) ^ 2) := by
    have hsq : |2 * (τ - t)| < Real.sqrt (1 + 4 * (τ - t) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith [neg_abs_le (2 * (τ - t))]
  have hF_deriv (τ : ℝ) : HasDerivAt F (1 / Real.sqrt (1 / 4 + (τ - t) ^ 2)) τ := by
    have hlin : HasDerivAt (fun x : ℝ => x - t) 1 τ := (hasDerivAt_id τ).sub_const t
    have h2 : HasDerivAt (fun x : ℝ => 2 * (x - t)) 2 τ := by
      simpa using hlin.const_mul 2
    have hsq : HasDerivAt (fun x : ℝ => 1 + 4 * (x - t) ^ 2) (8 * (τ - t)) τ := by
      have hp : HasDerivAt (fun x : ℝ => (x - t) ^ 2) (2 * (τ - t)) τ := by
        convert hlin.pow 2 using 1; ring
      have h4p : HasDerivAt (fun x : ℝ => 4 * (x - t) ^ 2) (8 * (τ - t)) τ := by
        have := hp.const_mul 4
        simpa [show 4 * (2 * (τ - t)) = 8 * (τ - t) by ring] using this
      exact h4p.const_add 1
    have hrad_pos : 0 < 1 + 4 * (τ - t) ^ 2 := by positivity
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + 4 * (x - t) ^ 2))
        (8 * (τ - t) / (2 * Real.sqrt (1 + 4 * (τ - t) ^ 2))) τ :=
      hsq.sqrt hrad_pos.ne'
    have harg : HasDerivAt (fun x : ℝ => 2 * (x - t) + Real.sqrt (1 + 4 * (x - t) ^ 2))
        (2 + 8 * (τ - t) / (2 * Real.sqrt (1 + 4 * (τ - t) ^ 2))) τ :=
      h2.add hsqrt
    have hlog := harg.log (harg_pos τ).ne'
    have hval : (2 + 8 * (τ - t) / (2 * Real.sqrt (1 + 4 * (τ - t) ^ 2))) /
        (2 * (τ - t) + Real.sqrt (1 + 4 * (τ - t) ^ 2)) =
        1 / Real.sqrt (1 / 4 + (τ - t) ^ 2) := by
      have hs2 : Real.sqrt (1 + 4 * (τ - t) ^ 2) = 2 * Real.sqrt (1 / 4 + (τ - t) ^ 2) := by
        have h4 : 1 + 4 * (τ - t) ^ 2 = 4 * (1 / 4 + (τ - t) ^ 2) := by ring
        rw [h4, Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      have hs2_ne : Real.sqrt (1 / 4 + (τ - t) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have harg_ne : 2 * (τ - t) + 2 * Real.sqrt (1 / 4 + (τ - t) ^ 2) ≠ 0 := by
        rw [← hs2]; exact (harg_pos τ).ne'
      rw [hs2]
      have hnum : 2 + 8 * (τ - t) / (2 * (2 * Real.sqrt (1 / 4 + (τ - t) ^ 2))) =
          (2 * (τ - t) + 2 * Real.sqrt (1 / 4 + (τ - t) ^ 2)) / Real.sqrt (1 / 4 + (τ - t) ^ 2) := by
        field_simp [hs2_ne]; ring
      rw [hnum, div_div, mul_comm (Real.sqrt _), ← div_div, div_self harg_ne]
    simpa [F, hval] using hlog
  have hcont : Continuous (fun τ : ℝ => 1 / Real.sqrt (1 / 4 + (τ - t) ^ 2)) :=
    continuous_const.div
      ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).sqrt)
      (fun τ => (Real.sqrt_pos.mpr (by positivity)).ne')
  have heq : (∫ τ : ℝ in (t - M)..(t + M), 1 / Real.sqrt (1 / 4 + (τ - t) ^ 2)) =
      F (t + M) - F (t - M) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF_deriv τ) (hcont.intervalIntegrable _ _)
  rw [heq]
  have hprod : (2 * M + Real.sqrt (1 + 4 * M ^ 2)) * (-(2 * M) + Real.sqrt (1 + 4 * M ^ 2)) = 1 := by
    have hsq : Real.sqrt (1 + 4 * M ^ 2) ^ 2 = 1 + 4 * M ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hpos1 : 0 < 2 * M + Real.sqrt (1 + 4 * M ^ 2) := by
    simpa [add_sub_cancel_left] using harg_pos (t + M)
  have hneg : -(2 * M) + Real.sqrt (1 + 4 * M ^ 2) = (2 * M + Real.sqrt (1 + 4 * M ^ 2))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    linarith
  have hdiff : F (t + M) - F (t - M) = 2 * Real.log (2 * M + Real.sqrt (1 + 4 * M ^ 2)) := by
    dsimp [F]
    have h1 : t + M - t = M := by ring
    have h2 : t - M - t = -M := by ring
    rw [h1, h2, neg_sq, mul_neg, hneg, Real.log_inv]
    ring
  rw [hdiff]
  have hsqrt_le : Real.sqrt (1 + 4 * M ^ 2) ≤ 1 + 2 * M := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + 2 * M)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hlog_le : Real.log (2 * M + Real.sqrt (1 + 4 * M ^ 2)) ≤ Real.log (4 * M + 2) :=
    Real.log_le_log hpos1 (by linarith)
  linarith

/-- **Main-window zero sum**: sharp leading constant `2 / 3.05` times `log(|t|+T₀+102) * log(4*(T₀+100)+2)`
plus a lower-order linear log error. -/
theorem zero_sum_main_window :
    ∃ C_main : ℝ, 0 ≤ C_main ∧ ∀ (t T₀ : ℝ), 2 ≤ T₀ →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, Lambda ρ = 0) → (∀ ρ ∈ S, |ρ.im - t| ≤ T₀) →
        ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2) ≤
          (2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
            C_main * Real.log (|t| + T₀ + 30004) := by
  obtain ⟨C₀, hC₀, hpt⟩ := zero_density_pointwise_log
  obtain ⟨C₁, hC₁, hint_cnt⟩ := zero_count_interval_bound
  let C_main : ℝ := 40002 * (5 / 3 + C₁) + (6 / 3.05) * C₀
  refine ⟨C_main, by positivity, fun t T₀ hT₀ S hS hwin => ?_⟩
  let S_near := S.filter (fun ρ => |ρ.im - t| ≤ 10000)
  let S_far := S.filter (fun ρ => ¬ |ρ.im - t| ≤ 10000)
  have hsplit :
      (∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) =
      (∑ ρ ∈ S_near, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) +
      (∑ ρ ∈ S_far, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) := by
    simpa [S_near, S_far] using (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => |ρ.im - t| ≤ 10000)
      (fun ρ => (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2))).symm
  have hlog_big_ge1 : 1 ≤ Real.log (|t| + T₀ + 30004) := by
    have h1 : Real.exp 1 ≤ |t| + T₀ + 30004 := by linarith [Real.exp_one_lt_d9, abs_nonneg t]
    simpa using Real.log_le_log (Real.exp_pos 1) h1
  -- 1. Near zeros `|ρ.im - t| ≤ 10000`: covered by `(t - 10001, t - 10001 + 20001]`.
  have hnear :
      (∑ ρ ∈ S_near, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) ≤
        40002 * (5 / 3 + C₁) * Real.log (|t| + T₀ + 30004) := by
    have h1 : (∑ ρ ∈ S_near, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) ≤
        2 * ∑ ρ ∈ S_near, (analyticOrderNatAt Lambda ρ : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ _ => ?_
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 4 + (ρ.im - t) ^ 2) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt Lambda ρ)]
    have h2 : ∑ ρ ∈ S_near, (analyticOrderNatAt Lambda ρ : ℝ) ≤
        (20001 : ℝ) * ((5 / 3) * Real.log (|t - 10001| + 20001 + 3) + C₁) := by
      simpa using hint_cnt (t - 10001) 20001 S_near
        (fun ρ hρ => hS ρ (Finset.mem_filter.mp hρ).1) fun ρ hρ => by
          have habs := abs_le.mp (Finset.mem_filter.mp hρ).2
          push_cast
          exact ⟨by linarith, by linarith⟩
    have hlog_near : Real.log (|t - 10001| + 20001 + 3) ≤ Real.log (|t| + T₀ + 30004) := by
      apply Real.log_le_log (by positivity)
      have : |t - 10001| ≤ |t| + 10001 := by simpa using abs_sub t 10001
      linarith
    have hC1_le : C₁ ≤ C₁ * Real.log (|t| + T₀ + 30004) := by nlinarith
    nlinarith
  -- 2. Far zeros `10000 < |ρ.im - t| ≤ T₀`: integrate the Poisson-kernel bound on `[t - M, t + M]`.
  let M : ℝ := T₀ + 100
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hfar :
      (∑ ρ ∈ S_far, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) ≤
        (2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
          (6 / 3.05) * C₀ * Real.log (|t| + T₀ + 30004) := by
    -- Pointwise lower bound on each `ρ ∈ S_far` after integrating over `τ ∈ [t - M, t + M]`.
    have hterm (ρ : ℂ) (hρ : ρ ∈ S_far) :
        3.05 * ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) ≤
          ∫ τ : ℝ in (t - M)..(t + M),
            ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) /
              Real.sqrt (1 / 4 + (τ - t) ^ 2) := by
      have hρS : ρ ∈ S := (Finset.mem_filter.mp hρ).1
      have hgt : 10000 < |ρ.im - t| := not_le.mp (Finset.mem_filter.mp hρ).2
      have hle : |ρ.im - t| ≤ T₀ := hwin ρ hρS
      let g : ℝ → ℝ := fun τ =>
        ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) /
          Real.sqrt (1 / 4 + (τ - t) ^ 2)
      have hg_cont : Continuous g :=
        ((continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          (fun x => ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg (x - ρ.im))))).div
          ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).sqrt)
          (fun x => (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg (x - t)))).ne'))
      have hg_nonneg : ∀ τ : ℝ, 0 ≤ g τ := fun τ => by
        dsimp [g]
        exact div_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity))
          (Real.sqrt_nonneg _)
      have hsub1 : t - M ≤ ρ.im - 100 := by
        have := (abs_le.mp hle).1; dsimp [M]; linarith
      have hsub2 : ρ.im + 100 ≤ t + M := by
        have := (abs_le.mp hle).2; dsimp [M]; linarith
      have hrestrict : (∫ τ : ℝ in (ρ.im - 100)..(ρ.im + 100), g τ) ≤
          ∫ τ : ℝ in (t - M)..(t + M), g τ := by
        have hA : (∫ τ : ℝ in (t - M)..(t + M), g τ) =
            (∫ τ : ℝ in (t - M)..(ρ.im - 100), g τ) +
            (∫ τ : ℝ in (ρ.im - 100)..(ρ.im + 100), g τ) +
            (∫ τ : ℝ in (ρ.im + 100)..(t + M), g τ) := by
          rw [intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _)
            (hg_cont.intervalIntegrable _ _),
            intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _)
              (hg_cont.intervalIntegrable _ _)]
        have hI1 : 0 ≤ ∫ τ : ℝ in (t - M)..(ρ.im - 100), g τ :=
          intervalIntegral.integral_nonneg hsub1 (fun τ _ => hg_nonneg τ)
        have hI3 : 0 ≤ ∫ τ : ℝ in (ρ.im + 100)..(t + M), g τ :=
          intervalIntegral.integral_nonneg hsub2 (fun τ _ => hg_nonneg τ)
        linarith
      have hcomp_cont : Continuous (fun τ : ℝ =>
          ((100 / 101 : ℝ) * ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2))) *
            ((3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))) :=
        continuous_const.mul (continuous_const.div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          (fun x => ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < (3 / 2) ^ 2) (sq_nonneg (x - ρ.im)))))
      have hcomp :
          ((100 / 101 : ℝ) * ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2))) *
            (∫ τ : ℝ in (ρ.im - 100)..(ρ.im + 100), (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) ≤
          ∫ τ : ℝ in (ρ.im - 100)..(ρ.im + 100), g τ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith)
          (hcomp_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _) fun τ hτ => ?_
        have hτ_dist : |τ - ρ.im| ≤ 100 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hτt : |τ - t| ≤ (101 / 100) * |ρ.im - t| := by
          have htri : |τ - t| ≤ |τ - ρ.im| + |ρ.im - t| := by
            simpa [sub_add_sub_cancel] using abs_add_le (τ - ρ.im) (ρ.im - t)
          linarith
        have hsq_le : 1 / 4 + (τ - t) ^ 2 ≤ (101 / 100) ^ 2 * (1 / 4 + (ρ.im - t) ^ 2) := by
          have h1 : (τ - t) ^ 2 ≤ ((101 / 100) * |ρ.im - t|) ^ 2 := by
            rw [← sq_abs (τ - t)]
            exact sq_le_sq' (by linarith [abs_nonneg (τ - t), abs_nonneg (ρ.im - t)]) hτt
          rw [mul_pow, sq_abs] at h1
          nlinarith
        have hsqrt_le : Real.sqrt (1 / 4 + (τ - t) ^ 2) ≤ (101 / 100) * Real.sqrt (1 / 4 + (ρ.im - t) ^ 2) := by
          calc Real.sqrt (1 / 4 + (τ - t) ^ 2)
              ≤ Real.sqrt ((101 / 100) ^ 2 * (1 / 4 + (ρ.im - t) ^ 2)) := Real.sqrt_le_sqrt hsq_le
            _ = (101 / 100) * Real.sqrt (1 / 4 + (ρ.im - t) ^ 2) := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        have hinv_le : (100 / 101 : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2) ≤
            1 / Real.sqrt (1 / 4 + (τ - t) ^ 2) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
          linarith
        dsimp [g]
        have hfac_nn : 0 ≤ (analyticOrderNatAt Lambda ρ : ℝ) * ((3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) := by
          positivity
        calc (100 / 101 : ℝ) * ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) *
              ((3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))
            = ((100 / 101 : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) *
                ((analyticOrderNatAt Lambda ρ : ℝ) * ((3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))) := by ring
          _ ≤ (1 / Real.sqrt (1 / 4 + (τ - t) ^ 2)) *
                ((analyticOrderNatAt Lambda ρ : ℝ) * ((3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2))) :=
              mul_le_mul_of_nonneg_right hinv_le hfac_nn
          _ = (analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) /
                Real.sqrt (1 / 4 + (τ - t) ^ 2) := by ring
      have hpoisson : (3.10 : ℝ) ≤
          ∫ τ : ℝ in (ρ.im - 100)..(ρ.im + 100), (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2) :=
        poisson_integral_100 ρ.im
      have hcoef : (3.05 : ℝ) ≤ (100 / 101) * 3.10 := by norm_num
      have hterm_nn : 0 ≤ (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2) :=
        div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      calc 3.05 * ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2))
          ≤ ((100 / 101 : ℝ) * 3.10) * ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcoef hterm_nn
        _ = ((100 / 101 : ℝ) * ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2))) * 3.10 := by
            ring
        _ ≤ ((100 / 101 : ℝ) * ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2))) *
              (∫ τ : ℝ in (ρ.im - 100)..(ρ.im + 100), (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) :=
            mul_le_mul_of_nonneg_left hpoisson (mul_nonneg (by norm_num) hterm_nn)
        _ ≤ ∫ τ : ℝ in (ρ.im - 100)..(ρ.im + 100), g τ := hcomp
        _ ≤ ∫ τ : ℝ in (t - M)..(t + M), g τ := hrestrict
    have hcont_term (ρ : ℂ) : Continuous (fun τ : ℝ =>
        ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) /
          Real.sqrt (1 / 4 + (τ - t) ^ 2)) :=
      (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun x => ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg (x - ρ.im))))).div
        ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).sqrt)
        (fun x => (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg (x - t)))).ne')
    have hcont_rhs : Continuous (fun τ : ℝ =>
        (Real.log (|t| + T₀ + 102) + C₀) * (1 / Real.sqrt (1 / 4 + (τ - t) ^ 2))) :=
      continuous_const.mul (continuous_const.div
        ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).sqrt)
        (fun x => (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg (x - t)))).ne'))
    have hcont_sum : ∀ F : Finset ℂ, Continuous (fun τ : ℝ =>
        ∑ ρ ∈ F, ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) /
          Real.sqrt (1 / 4 + (τ - t) ^ 2)) := by
      intro F
      induction F using Finset.induction with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun τ : ℝ => ∑ ρ ∈ insert a s,
            ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) /
              Real.sqrt (1 / 4 + (τ - t) ^ 2)) =
            fun τ => (((analyticOrderNatAt Lambda a : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - a.im) ^ 2)) /
              Real.sqrt (1 / 4 + (τ - t) ^ 2)) +
              ∑ ρ ∈ s, ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) /
                Real.sqrt (1 / 4 + (τ - t) ^ 2) := by
          ext τ; exact Finset.sum_insert ha
        rw [heq]; exact (hcont_term a).add ih
    have hint_sum_eq : ∀ F : Finset ℂ,
        (∑ ρ ∈ F, ∫ τ : ℝ in (t - M)..(t + M),
            ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) /
              Real.sqrt (1 / 4 + (τ - t) ^ 2)) =
        ∫ τ : ℝ in (t - M)..(t + M),
          ∑ ρ ∈ F, ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) /
            Real.sqrt (1 / 4 + (τ - t) ^ 2) := by
      intro F
      induction F using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih,
          ← intervalIntegral.integral_add ((hcont_term a).intervalIntegrable _ _)
            ((hcont_sum s).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun τ _ => (Finset.sum_insert ha).symm
    have hsum_int :
        3.05 * ∑ ρ ∈ S_far, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2) ≤
          (Real.log (|t| + T₀ + 102) + C₀) * (2 * Real.log (4 * M + 2)) := by
      rw [Finset.mul_sum]
      calc ∑ ρ ∈ S_far, 3.05 * ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2))
          ≤ ∑ ρ ∈ S_far, ∫ τ : ℝ in (t - M)..(t + M),
              ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) /
                Real.sqrt (1 / 4 + (τ - t) ^ 2) := Finset.sum_le_sum hterm
        _ = ∫ τ : ℝ in (t - M)..(t + M),
              ∑ ρ ∈ S_far, ((analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) /
                Real.sqrt (1 / 4 + (τ - t) ^ 2) := hint_sum_eq S_far
        _ ≤ ∫ τ : ℝ in (t - M)..(t + M),
              (Real.log (|t| + T₀ + 102) + C₀) * (1 / Real.sqrt (1 / 4 + (τ - t) ^ 2)) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((hcont_sum S_far).intervalIntegrable _ _)
              (hcont_rhs.intervalIntegrable _ _) fun τ hτ => ?_
            rw [← Finset.sum_div]
            have hpt_τ := hpt τ S_far (fun ρ hρ => hS ρ (Finset.mem_filter.mp hρ).1)
            have hτ_abs : |τ| + 2 ≤ |t| + T₀ + 102 := by
              have h1 : |τ - t| ≤ M := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
              have h2 : |τ| ≤ |τ - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (τ - t) t
              dsimp [M] at h1; linarith
            have hlog_τ : Real.log (|τ| + 2) ≤ Real.log (|t| + T₀ + 102) :=
              Real.log_le_log (by positivity) hτ_abs
            have hnum : (∑ ρ ∈ S_far, (analyticOrderNatAt Lambda ρ : ℝ) * (3 / 2) / ((3 / 2) ^ 2 + (τ - ρ.im) ^ 2)) ≤
                Real.log (|t| + T₀ + 102) + C₀ := by linarith
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
        _ = (Real.log (|t| + T₀ + 102) + C₀) *
              (∫ τ : ℝ in (t - M)..(t + M), 1 / Real.sqrt (1 / 4 + (τ - t) ^ 2)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (Real.log (|t| + T₀ + 102) + C₀) * (2 * Real.log (4 * M + 2)) :=
            mul_le_mul_of_nonneg_left (integral_inv_sqrt_quarter_add_sq_le t M hM_pos.le)
              (add_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) hC₀)
    -- Bound `Real.log (4 * M + 2) ≤ 3 * Real.log (|t| + T₀ + 30004)` for the `C₀` error term.
    have hlogM_le : Real.log (4 * M + 2) ≤ 3 * Real.log (|t| + T₀ + 30004) := by
      have harg : 4 * M + 2 ≤ 4 * (|t| + T₀ + 30004) := by dsimp [M]; linarith [abs_nonneg t]
      have h1 : Real.log (4 * M + 2) ≤ Real.log 4 + Real.log (|t| + T₀ + 30004) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) harg
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 (by norm_num) (Real.exp_pos 1).le
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        simpa using Real.log_le_log (by norm_num) this
      nlinarith
    have hdiv : ∑ ρ ∈ S_far, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2) ≤
        (2 / 3.05) * (Real.log (|t| + T₀ + 102) + C₀) * Real.log (4 * M + 2) := by
      linarith
    dsimp [M] at hdiv hlogM_le
    nlinarith
  rw [hsplit]
  dsimp [C_main]
  linarith

/-- One-sided tail sum over zeros with `t + T₀ < ρ.im` via dyadic blocks and exact telescoping! -/
private lemma zero_sum_tail_pos :
    ∃ C_pos : ℝ, 0 ≤ C_pos ∧ ∀ (t T₀ : ℝ), 2 ≤ T₀ →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, Lambda ρ = 0) → (∀ ρ ∈ S, t + T₀ < ρ.im) →
        ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2 ≤
          C_pos * Real.log (|t| + T₀ + 4) / T₀ := by
  obtain ⟨C₁, hC₁, hint_cnt⟩ := zero_count_interval_bound
  refine ⟨12 * (10 / 3 + C₁), by positivity, fun t T₀ hT₀ S hS hgt => ?_⟩
  -- Pick `K : ℕ` large enough that `∀ ρ ∈ S, ρ.im ≤ t + T₀ * 2 ^ K`.
  have hK_ex : ∃ K : ℕ, ∀ ρ ∈ S, ρ.im ≤ t + T₀ * (2 : ℝ) ^ K := by
    let M_im : ℝ := S.fold max (t + T₀) (fun ρ => ρ.im)
    have hM_le : ∀ ρ ∈ S, ρ.im ≤ M_im := by
      clear hS hgt
      intro ρ hρ
      induction S using Finset.induction with
      | empty => exact absurd hρ (Finset.notMem_empty _)
      | insert a s ha ih =>
        simp only [M_im, Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hρ with rfl | hρs
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih hρs)
    obtain ⟨K, hK⟩ := exists_nat_gt ((M_im - t) / T₀)
    refine ⟨K, fun ρ hρ => ?_⟩
    have h2K : (K : ℝ) < (2 : ℝ) ^ K := by
      have := Nat.lt_two_pow_self (n := K)
      exact_mod_cast this
    have h1 : (M_im - t) / T₀ < (2 : ℝ) ^ K := hK.trans h2K
    have h2 : M_im - t < (2 : ℝ) ^ K * T₀ := (div_lt_iff₀ (by linarith)).mp h1
    linarith [hM_le ρ hρ]
  obtain ⟨K, hK⟩ := hK_ex
  -- Partition `S` into dyadic blocks `B j = {ρ ∈ S | t + T₀ * 2^j < ρ.im ≤ t + T₀ * 2^(j+1)}`.
  let B : ℕ → Finset ℂ := fun j =>
    S.filter (fun ρ => t + T₀ * (2 : ℝ) ^ j < ρ.im ∧ ρ.im ≤ t + T₀ * (2 : ℝ) ^ (j + 1))
  have hS_sub : S ⊆ (Finset.range K).biUnion B := by
    intro ρ hρ
    have hlo : t + T₀ * (2 : ℝ) ^ 0 < ρ.im := by simpa using hgt ρ hρ
    have hhi : ρ.im ≤ t + T₀ * (2 : ℝ) ^ K := hK ρ hρ
    -- Find the largest `j < K` with `t + T₀ * 2^j < ρ.im` (induction on `K`!).
    have hex : ∀ m : ℕ, t + T₀ * (2 : ℝ) ^ 0 < ρ.im → ρ.im ≤ t + T₀ * (2 : ℝ) ^ m →
        ∃ j < m, t + T₀ * (2 : ℝ) ^ j < ρ.im ∧ ρ.im ≤ t + T₀ * (2 : ℝ) ^ (j + 1) := by
      intro m
      induction m with
      | zero => intro h1 h2; linarith
      | succ n ih =>
        intro h1 h2
        by_cases hmid : t + T₀ * (2 : ℝ) ^ n < ρ.im
        · exact ⟨n, Nat.lt_succ_self n, hmid, h2⟩
        · obtain ⟨j, hj, hjl, hjr⟩ := ih h1 (not_lt.mp hmid)
          exact ⟨j, Nat.lt_succ_of_lt hj, hjl, hjr⟩
    obtain ⟨j, hjK, hj1, hj2⟩ := hex K hlo hhi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjK, Finset.mem_filter.mpr ⟨hρ, hj1, hj2⟩⟩
  have hlog_ge1 : 1 ≤ Real.log (|t| + T₀ + 4) := by
    have h1 : Real.exp 1 ≤ |t| + T₀ + 4 := by linarith [Real.exp_one_lt_d9, abs_nonneg t]
    simpa using Real.log_le_log (Real.exp_pos 1) h1
  -- Bound each dyadic block `B j`.
  have hblock (j : ℕ) :
      (∑ ρ ∈ B j, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2) ≤
        2 * ((10 / 3 + C₁) * ((j : ℝ) + 2) / (2 : ℝ) ^ j) * Real.log (|t| + T₀ + 4) / T₀ := by
    let L : ℕ := ⌈T₀ * (2 : ℝ) ^ j⌉₊
    have hL_ge : T₀ * (2 : ℝ) ^ j ≤ (L : ℝ) := Nat.le_ceil _
    have hL_le : (L : ℝ) ≤ 2 * T₀ * (2 : ℝ) ^ j := by
      have h1 : (L : ℝ) < T₀ * (2 : ℝ) ^ j + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ T₀ * (2 : ℝ) ^ j := by
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    have hden (ρ : ℂ) (hρ : ρ ∈ B j) : (T₀ * (2 : ℝ) ^ j) ^ 2 ≤ (ρ.im - t) ^ 2 := by
      have h1 : T₀ * (2 : ℝ) ^ j < ρ.im - t := by linarith [(Finset.mem_filter.mp hρ).2.1]
      nlinarith [show (0 : ℝ) < T₀ * (2 : ℝ) ^ j by positivity]
    have hsum_le : (∑ ρ ∈ B j, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2) ≤
        (∑ ρ ∈ B j, (analyticOrderNatAt Lambda ρ : ℝ)) / (T₀ * (2 : ℝ) ^ j) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun ρ hρ =>
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (hden ρ hρ)
    have hcnt : ∑ ρ ∈ B j, (analyticOrderNatAt Lambda ρ : ℝ) ≤
        (L : ℝ) * ((5 / 3) * Real.log (|t + T₀ * (2 : ℝ) ^ j| + (L : ℝ) + 3) + C₁) := by
      refine hint_cnt (t + T₀ * (2 : ℝ) ^ j) L (B j)
        (fun ρ hρ => hS ρ (Finset.mem_filter.mp hρ).1) fun ρ hρ => ?_
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hρ).2
      refine ⟨h1, ?_⟩
      have hpow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
      rw [hpow] at h2
      linarith
    have hlog_block : Real.log (|t + T₀ * (2 : ℝ) ^ j| + (L : ℝ) + 3) ≤
        ((j : ℝ) + 2) * Real.log (|t| + T₀ + 4) := by
      have harg_le : |t + T₀ * (2 : ℝ) ^ j| + (L : ℝ) + 3 ≤ (|t| + T₀ + 4) * (3 * (2 : ℝ) ^ j) := by
        have hpos_term : |T₀ * (2 : ℝ) ^ j| = T₀ * (2 : ℝ) ^ j := abs_of_pos (by positivity)
        have habs : |t + T₀ * (2 : ℝ) ^ j| ≤ |t| + T₀ * (2 : ℝ) ^ j := by
          calc |t + T₀ * (2 : ℝ) ^ j| ≤ |t| + |T₀ * (2 : ℝ) ^ j| := abs_add_le _ _
            _ = |t| + T₀ * (2 : ℝ) ^ j := by rw [hpos_term]
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith [abs_nonneg t]
      have h1 : Real.log (|t + T₀ * (2 : ℝ) ^ j| + (L : ℝ) + 3) ≤
          Real.log (|t| + T₀ + 4) + Real.log 3 + (j : ℝ) * Real.log 2 := by
        calc Real.log (|t + T₀ * (2 : ℝ) ^ j| + (L : ℝ) + 3)
            ≤ Real.log ((|t| + T₀ + 4) * (3 * (2 : ℝ) ^ j)) := Real.log_le_log (by positivity) harg_le
          _ = Real.log (|t| + T₀ + 4) + Real.log (3 * (2 : ℝ) ^ j) :=
              Real.log_mul (by positivity) (by positivity)
          _ = Real.log (|t| + T₀ + 4) + (Real.log 3 + Real.log ((2 : ℝ) ^ j)) := by
              rw [Real.log_mul (by norm_num) (by positivity)]
          _ = Real.log (|t| + T₀ + 4) + Real.log 3 + (j : ℝ) * Real.log 2 := by
              rw [Real.log_pow]; ring
      have hlog3 : Real.log 3 ≤ Real.log (|t| + T₀ + 4) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      have hlog2 : Real.log 2 ≤ Real.log (|t| + T₀ + 4) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hcnt' : ∑ ρ ∈ B j, (analyticOrderNatAt Lambda ρ : ℝ) ≤
        (2 * T₀ * (2 : ℝ) ^ j) * ((10 / 3 + C₁) * ((j : ℝ) + 2) * Real.log (|t| + T₀ + 4)) := by
      have hinner : (5 / 3) * Real.log (|t + T₀ * (2 : ℝ) ^ j| + (L : ℝ) + 3) + C₁ ≤
          (10 / 3 + C₁) * ((j : ℝ) + 2) * Real.log (|t| + T₀ + 4) := by
        have hC1' : C₁ ≤ C₁ * ((j : ℝ) + 2) * Real.log (|t| + T₀ + 4) := by
          have hj2 : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
          have hprod : 1 ≤ ((j : ℝ) + 2) * Real.log (|t| + T₀ + 4) := by nlinarith
          nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      calc ∑ ρ ∈ B j, (analyticOrderNatAt Lambda ρ : ℝ)
          ≤ (L : ℝ) * ((5 / 3) * Real.log (|t + T₀ * (2 : ℝ) ^ j| + (L : ℝ) + 3) + C₁) := hcnt
        _ ≤ (2 * T₀ * (2 : ℝ) ^ j) * ((10 / 3 + C₁) * ((j : ℝ) + 2) * Real.log (|t| + T₀ + 4)) :=
            mul_le_mul hL_le hinner (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg (t + T₀ * (2 : ℝ) ^ j), Nat.cast_nonneg (α := ℝ) L]))) hC₁) (by positivity)
    have hT2j_ne : T₀ * (2 : ℝ) ^ j ≠ 0 := by positivity
    calc ∑ ρ ∈ B j, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2
        ≤ (∑ ρ ∈ B j, (analyticOrderNatAt Lambda ρ : ℝ)) / (T₀ * (2 : ℝ) ^ j) ^ 2 := hsum_le
      _ ≤ ((2 * T₀ * (2 : ℝ) ^ j) * ((10 / 3 + C₁) * ((j : ℝ) + 2) * Real.log (|t| + T₀ + 4))) /
            (T₀ * (2 : ℝ) ^ j) ^ 2 := div_le_div_of_nonneg_right hcnt' (sq_nonneg _)
      _ = 2 * ((10 / 3 + C₁) * ((j : ℝ) + 2) / (2 : ℝ) ^ j) * Real.log (|t| + T₀ + 4) / T₀ := by
          field_simp [hT2j_ne]
  -- Exact telescoping bound: `∑_{j < K} (j + 2) / 2^j = 6 - (2 K + 6) / 2^K ≤ 6`!
  have htele : ∑ j ∈ Finset.range K, ((j : ℝ) + 2) / (2 : ℝ) ^ j ≤ 6 := by
    have hstep (j : ℕ) :
        ((j : ℝ) + 2) / (2 : ℝ) ^ j =
          (2 * (j : ℝ) + 6) / (2 : ℝ) ^ j - (2 * ((j + 1 : ℕ) : ℝ) + 6) / (2 : ℝ) ^ (j + 1) := by
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      push_cast
      rw [pow_succ]
      field_simp [h2j]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hstep j)]
    have hsub := Finset.sum_range_sub' (fun n : ℕ => (2 * (n : ℝ) + 6) / (2 : ℝ) ^ n) K
    rw [hsub]
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, div_one]
    have hnn : 0 ≤ (2 * (K : ℝ) + 6) / (2 : ℝ) ^ K := by positivity
    linarith
  have hB_disj : ((Finset.range K : Set ℕ).PairwiseDisjoint B) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ hρi hρj
    have hi := (Finset.mem_filter.mp hρi).2
    have hj := (Finset.mem_filter.mp hρj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt'
    · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      nlinarith
    · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt')
      nlinarith
  calc ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2
      ≤ ∑ ρ ∈ (Finset.range K).biUnion B, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range K, ∑ ρ ∈ B j, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2 :=
        Finset.sum_biUnion hB_disj
    _ ≤ ∑ j ∈ Finset.range K,
          2 * ((10 / 3 + C₁) * ((j : ℝ) + 2) / (2 : ℝ) ^ j) * Real.log (|t| + T₀ + 4) / T₀ :=
        Finset.sum_le_sum (fun j _ => hblock j)
    _ = (2 * (10 / 3 + C₁) * Real.log (|t| + T₀ + 4) / T₀) *
          (∑ j ∈ Finset.range K, ((j : ℝ) + 2) / (2 : ℝ) ^ j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (2 * (10 / 3 + C₁) * Real.log (|t| + T₀ + 4) / T₀) * 6 :=
        mul_le_mul_of_nonneg_left htele (by positivity)
    _ = 12 * (10 / 3 + C₁) * Real.log (|t| + T₀ + 4) / T₀ := by ring

/-- **Tail zero sum**: `∑_{ρ ∈ S, |ρ.im - t| > T₀} m_ρ / (ρ.im - t)^2 ≤ C₂ * Real.log (|t| + T₀ + 4) / T₀`. -/
theorem zero_sum_tail :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (t T₀ : ℝ), 2 ≤ T₀ →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, Lambda ρ = 0) → (∀ ρ ∈ S, T₀ < |ρ.im - t|) →
        ∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2 ≤
          C₂ * Real.log (|t| + T₀ + 4) / T₀ := by
  obtain ⟨C_pos, hC_pos, hpos⟩ := zero_sum_tail_pos
  refine ⟨2 * C_pos, by positivity, fun t T₀ hT₀ S hS hgt => ?_⟩
  let S_hi := S.filter (fun ρ => t + T₀ < ρ.im)
  let S_lo := S.filter (fun ρ => ¬ t + T₀ < ρ.im)
  have hsplit :
      (∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2) =
      (∑ ρ ∈ S_hi, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2) +
      (∑ ρ ∈ S_lo, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2) := by
    simpa [S_hi, S_lo] using (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => t + T₀ < ρ.im)
      (fun ρ => (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2)).symm
  have h1 : ∑ ρ ∈ S_hi, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2 ≤
      C_pos * Real.log (|t| + T₀ + 4) / T₀ :=
    hpos t T₀ hT₀ S_hi (fun ρ hρ => hS ρ (Finset.mem_filter.mp hρ).1)
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
  -- Map `S_lo` via conjugation `ρ ↦ conj ρ` to zeros with `-t + T₀ < (conj ρ).im`!
  let S_lo_conj : Finset ℂ := S_lo.image conj
  have h2_eq : (∑ ρ ∈ S_lo, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2) =
      ∑ ρ ∈ S_lo_conj, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - (-t)) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h => by simpa using congrArg conj h)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [analyticOrderNatAt_Lambda_conj, Complex.conj_im]
    congr 1
    ring
  have h2 : ∑ ρ ∈ S_lo_conj, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - (-t)) ^ 2 ≤
      C_pos * Real.log (|-t| + T₀ + 4) / T₀ := by
    refine hpos (-t) T₀ hT₀ S_lo_conj ?_ ?_
    · intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
      rw [Lambda_conj, hS ρ (Finset.mem_filter.mp hρ).1, map_zero]
    · intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
      have hρS : ρ ∈ S := (Finset.mem_filter.mp hρ).1
      have hnot : ¬ t + T₀ < ρ.im := (Finset.mem_filter.mp hρ).2
      have habs : T₀ < |ρ.im - t| := hgt ρ hρS
      rw [Complex.conj_im]
      rcases lt_abs.mp habs with hlt | hlt <;> linarith
  rw [abs_neg] at h2
  rw [hsplit, h2_eq]
  calc ∑ ρ ∈ S_hi, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2 +
        ∑ ρ ∈ S_lo_conj, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - -t) ^ 2
      ≤ C_pos * Real.log (|t| + T₀ + 4) / T₀ + C_pos * Real.log (|t| + T₀ + 4) / T₀ := add_le_add h1 h2
    _ = 2 * C_pos * Real.log (|t| + T₀ + 4) / T₀ := by ring

end TraceLogTail
