import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.ComplementaryWindows
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.BochnerWeilExplicitFormula
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.CitedPremisesK2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.MellinSpectral_P02

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.MellinSpectral (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

open Complex MeasureTheory Set Filter Topology Metric ArithmeticFunction

open BuchstabSwitchingK2.SmoothExplicitFormula

noncomputable section

private lemma grh_poisson_rect_residue
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (y : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0)
    {β : ℝ} (hβ : 8 ≤ β) {M : ℕ} {T' : ℝ}
    (hTM1 : (M : ℝ) ≤ T') (hTM2 : T' ≤ (M : ℝ) + 1)
    (hT'_y : |y| + α + 2 ≤ T')
    (hS_M : ∀ ρ ∈ S, |ρ.im| < (M : ℝ))
    (hTM_hor_ne : ∀ (x η : ℝ), 1 / 2 - β ≤ x → x ≤ 1 / 2 + β → (η = T' ∨ η = -T') →
      DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I) ≠ 0) :
    let σ : ℝ := 1 / 2 + α
    let s0 : ℂ := (σ : ℂ) + (y : ℂ) * I
    let w0 : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (y : ℂ) * I
    let c0 : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
    let ε : ℝ := 1 / β ^ 3
    let K : ℂ → ℂ := fun w => 1 / (s0 - w) - 1 / (w0 - w)
    let E : ℂ → ℂ := fun w => Complex.exp ((ε : ℂ) * (w - c0) ^ 2)
    let F : ℂ → ℂ := fun w =>
      (deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) *
        K w * E w
    let mainRHS : ℝ :=
      Real.log (f : ℝ) +
        (deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0).re +
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0)).re
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) ≤
      mainRHS * Real.exp (ε * α ^ 2) + ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F‖ / (2 * Real.pi) := by
  classical
  intro σ s0 w0 c0 ε K E F mainRHS
  have hα_pos : 0 < α := by linarith
  have hT'_pos : 0 < T' := by linarith [abs_nonneg y]
  have hs0_ne : DirichletCharacter.completedLFunction ψ s0 ≠ 0 := by
    intro hc0
    have := ((completedLFunction_eq_zero_iff_crit'_ms ψ hprim hψ hPrimLine s0).mp hc0).1
    simp [s0, σ] at this; linarith
  have hw0_ne : DirichletCharacter.completedLFunction ψ w0 ≠ 0 := by
    intro hc0
    have := ((completedLFunction_eq_zero_iff_crit'_ms ψ hprim hψ hPrimLine w0).mp hc0).1
    simp [w0] at this; linarith
  have hK_eq : ∀ w : ℂ, w ≠ s0 → w ≠ w0 → K w = -(2 * (α : ℂ)) / ((s0 - w) * (w0 - w)) := by
    intro w hs hw
    have h1 : s0 - w ≠ 0 := sub_ne_zero.mpr hs.symm
    have h2 : w0 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    dsimp [K]; field_simp [h1, h2]; dsimp [s0, w0, σ]; push_cast; ring
  have hK_crit : ∀ γ : ℝ, K ((1 / 2 : ℂ) + (γ : ℂ) * I) = ((2 * α / (α ^ 2 + (γ - y) ^ 2) : ℝ) : ℂ) := by
    intro γ
    set w : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
    have hs : w ≠ s0 := fun h => by have := congrArg Complex.re h; simp [w, s0, σ] at this; linarith
    have hw : w ≠ w0 := fun h => by have := congrArg Complex.re h; simp [w, w0] at this; linarith
    rw [hK_eq w hs hw]
    have hden : (s0 - w) * (w0 - w) = -(((α ^ 2 + (γ - y) ^ 2 : ℝ) : ℂ)) := by
      dsimp [s0, w0, w, σ]; apply Complex.ext <;> simp [sq] <;> ring
    rw [hden, neg_div_neg_eq]; push_cast; rfl
  have hE_diff : Differentiable ℂ E :=
    Complex.differentiable_exp.comp ((differentiable_id.sub_const c0).pow 2 |>.const_mul (ε : ℂ))
  have hE_s0 : E s0 = ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) := by
    dsimp [E, s0, c0, σ]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hE_w0 : E w0 = ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) := by
    dsimp [E, w0, c0]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hE_crit : ∀ γ : ℝ, E ((1 / 2 : ℂ) + (γ : ℂ) * I) = ((Real.exp (-ε * (γ - y) ^ 2) : ℝ) : ℂ) := by
    intro γ; dsimp [E, c0]; rw [Complex.ofReal_exp]; congr 1; apply Complex.ext <;> simp [sq]
  let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := fun n ρ hb hz =>
    Finset.mem_filter.mpr ⟨((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hz⟩, hb⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => 1 / 2 - β < ρ.re ∧ ρ.re < 1 / 2 + β ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0)
  have hS_zeros_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (1 / 2 - β < ρ.re ∧ ρ.re < 1 / 2 + β ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨_, _, him1, him2, hc0⟩
    rcases (completedLFunction_eq_zero_iff_crit'_ms ψ hprim hψ hPrimLine ρ).mp hc0 with ⟨hhalf, hLz⟩
    have hfl : Int.floor ρ.im ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
      rw [Finset.mem_Icc]
      constructor
      · by_contra hlt; push Not at hlt
        have hle : Int.floor ρ.im + 1 ≤ -(M : ℤ) - 1 := by omega
        have hreal : (Int.floor ρ.im : ℝ) + 1 ≤ -(M : ℝ) - 1 := by exact_mod_cast hle
        linarith [Int.lt_floor_add_one ρ.im]
      · by_contra hgt; push Not at hgt
        have hge : (M : ℤ) + 1 ≤ Int.floor ρ.im := by omega
        have hreal : (M : ℝ) + 1 ≤ (Int.floor ρ.im : ℝ) := by exact_mod_cast hge
        linarith [Int.floor_le ρ.im]
    have hcb : ρ ∈ closedBall ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) := by
      rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add]
      rw [hhalf]
      have h1 : (Int.floor ρ.im : ℝ) ≤ ρ.im := Int.floor_le ρ.im
      have h2 : ρ.im < (Int.floor ρ.im : ℝ) + 1 := Int.lt_floor_add_one ρ.im
      nlinarith [sq_nonneg (ρ.im - ((Int.floor ρ.im : ℝ) + 1 / 2))]
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, hfl, hZ_strip_mem (Int.floor ρ.im) ρ hcb hLz⟩
  have hS_sub : S ⊆ S_zeros := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hhalf, hLz⟩
    have him := abs_lt.mp (lt_of_lt_of_le (hS_M ρ hρ) hTM1)
    have hc0 := (completedLFunction_eq_zero_iff_crit'_ms ψ hprim hψ hPrimLine ρ).mpr ⟨hhalf, hLz⟩
    exact (hS_zeros_iff ρ).mpr ⟨by linarith, by linarith, him.1, him.2, hc0⟩
  have hs0_not_Z : s0 ∉ S_zeros := fun h => hs0_ne ((hS_zeros_iff s0).mp h).2.2.2.2
  have hw0_not_Z : w0 ∉ S_zeros := fun h => hw0_ne ((hS_zeros_iff w0).mp h).2.2.2.2
  have hs0_ne_w0 : s0 ≠ w0 := fun h => by
    have := congrArg Complex.re h; simp [s0, w0, σ] at this; linarith
  let P_poles : Finset ℂ := insert s0 (insert w0 S_zeros)
  let res : ℂ → ℂ := fun p =>
    if p = s0 then
      -(deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0) * E s0
    else if p = w0 then
      (deriv (DirichletCharacter.completedLFunction ψ) w0 / DirichletCharacter.completedLFunction ψ w0) * E w0
    else
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * K p * E p
  have hP_in : ∀ p ∈ P_poles, 1 / 2 - β < p.re ∧ p.re < 1 / 2 + β ∧ -T' < p.im ∧ p.im < T' := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · simp [s0, σ]; exact ⟨by linarith, by linarith, by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    · rcases Finset.mem_insert.mp hp' with rfl | hpZ
      · simp [w0]; exact ⟨by linarith, by linarith, by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      · have hz := (hS_zeros_iff p).mp hpZ
        exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩
  have hF_diff : DifferentiableOn ℂ F ((Set.Icc (1 / 2 - β) (1 / 2 + β) ×ℂ Set.Icc (-T') T') \ (P_poles : Set ℂ)) := by
    rintro w ⟨hwR, hwP⟩
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hwR
    rcases hwR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hw_ne_s0 : w ≠ s0 := fun h => hwP (h ▸ Finset.mem_coe.mpr (Finset.mem_insert_self s0 _))
    have hw_ne_w0 : w ≠ w0 := fun h => hwP (h ▸ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self w0 _)))
    have hw_ne_zero : DirichletCharacter.completedLFunction ψ w ≠ 0 := by
      intro hc0
      rcases (completedLFunction_eq_zero_iff_crit'_ms ψ hprim hψ hPrimLine w).mp hc0 with ⟨hhalf, _⟩
      rcases eq_or_lt_of_le hy1 with hyeq | hylt1
      · have hw_eq : w = (w.re : ℂ) + ((-T' : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [hyeq]
        exact hTM_hor_ne w.re (-T') hx1 hx2 (Or.inr rfl) (hw_eq ▸ hc0)
      · rcases eq_or_lt_of_le hy2 with hyeq | hylt2
        · have hw_eq : w = (w.re : ℂ) + (T' : ℂ) * I := by apply Complex.ext <;> simp [hyeq]
          exact hTM_hor_ne w.re T' hx1 hx2 (Or.inl rfl) (hw_eq ▸ hc0)
        · exact hwP (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((hS_zeros_iff w).mpr ⟨by linarith, by linarith, hylt1, hylt2, hc0⟩))))
    have hd_L : DifferentiableAt ℂ (fun u => deriv (DirichletCharacter.completedLFunction ψ) u /
        DirichletCharacter.completedLFunction ψ u) w :=
      (((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt w).deriv.differentiableAt).fun_div
        (DirichletCharacter.differentiable_completedLFunction hψ w) hw_ne_zero
    have hd_K : DifferentiableAt ℂ K w :=
      ((differentiableAt_const _).fun_div ((differentiableAt_const _).sub differentiableAt_id)
        (sub_ne_zero.mpr hw_ne_s0.symm)).sub
      ((differentiableAt_const _).fun_div ((differentiableAt_const _).sub differentiableAt_id)
        (sub_ne_zero.mpr hw_ne_w0.symm))
    exact ((hd_L.mul hd_K).mul (hE_diff w)).differentiableWithinAt
  have hP_res : ∀ p ∈ P_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p, F w = res p / (w - p) + g w := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · let h1 : ℂ → ℂ := fun w =>
        -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) * E w
      let h2 : ℂ → ℂ := fun w =>
        -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) *
          (1 / (w0 - w)) * E w
      have han_ld : AnalyticAt ℂ (fun w => deriv (DirichletCharacter.completedLFunction ψ) w /
          DirichletCharacter.completedLFunction ψ w) s0 :=
        ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt s0).deriv.div
          ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt s0) hs0_ne
      have han_h1 : AnalyticAt ℂ h1 s0 := (han_ld.neg).mul (hE_diff.analyticAt s0)
      have han_h2 : AnalyticAt ℂ h2 s0 :=
        ((han_ld.neg).mul (analyticAt_const.div (analyticAt_const.sub analyticAt_id)
          (sub_ne_zero.mpr hs0_ne_w0.symm))).mul (hE_diff.analyticAt s0)
      have hdslope : AnalyticAt ℂ (dslope h1 s0) s0 := han_h1.dslope s0
      refine ⟨fun w => dslope h1 s0 w + h2 w, hdslope.add han_h2, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ s0)
      have hsub_ne : w - s0 ≠ 0 := sub_ne_zero.mpr hw
      have hds : h1 w = h1 s0 + (w - s0) * dslope h1 s0 w := by
        rw [dslope_of_ne h1 hw, slope_def_field, mul_div_cancel₀ _ hsub_ne]; ring
      have hres_s0 : res s0 = h1 s0 := by simp only [res, ↓reduceIte, h1]
      have hF_split : F w = h1 w / (w - s0) + h2 w := by
        dsimp [F, K, h1, h2]
        rw [show s0 - w = -(w - s0) by ring, div_neg]
        ring
      rw [hF_split, hds, hres_s0, add_div, mul_div_cancel_left₀ _ hsub_ne]
      ring
    · rcases Finset.mem_insert.mp hp' with rfl | hpZ
      · let h1 : ℂ → ℂ := fun w =>
          (deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) * E w
        let h2 : ℂ → ℂ := fun w =>
          (deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) *
            (1 / (s0 - w)) * E w
        have han_ld : AnalyticAt ℂ (fun w => deriv (DirichletCharacter.completedLFunction ψ) w /
            DirichletCharacter.completedLFunction ψ w) w0 :=
          ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt w0).deriv.div
            ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt w0) hw0_ne
        have han_h1 : AnalyticAt ℂ h1 w0 := han_ld.mul (hE_diff.analyticAt w0)
        have han_h2 : AnalyticAt ℂ h2 w0 :=
          (han_ld.mul (analyticAt_const.div (analyticAt_const.sub analyticAt_id)
            (sub_ne_zero.mpr hs0_ne_w0))).mul (hE_diff.analyticAt w0)
        have hdslope : AnalyticAt ℂ (dslope h1 w0) w0 := han_h1.dslope w0
        refine ⟨fun w => dslope h1 w0 w + h2 w, hdslope.add han_h2, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ w0)
        have hsub_ne : w - w0 ≠ 0 := sub_ne_zero.mpr hw
        have hds : h1 w = h1 w0 + (w - w0) * dslope h1 w0 w := by
          rw [dslope_of_ne h1 hw, slope_def_field, mul_div_cancel₀ _ hsub_ne]; ring
        have hres_w0 : res w0 = h1 w0 := by simp only [res, hs0_ne_w0.symm, ↓reduceIte, h1]
        have hF_split : F w = h1 w / (w - w0) + h2 w := by
          dsimp [F, K, h1, h2]
          rw [show w0 - w = -(w - w0) by ring, div_neg]
          ring
        rw [hF_split, hds, hres_w0, add_div, mul_div_cancel_left₀ _ hsub_ne]
        ring
      · have hp_ne_s0 : p ≠ s0 := fun h => hs0_not_Z (h ▸ hpZ)
        have hp_ne_w0 : p ≠ w0 := fun h => hw0_not_Z (h ▸ hpZ)
        have hpc0 : DirichletCharacter.completedLFunction ψ p = 0 := ((hS_zeros_iff p).mp hpZ).2.2.2.2
        have hp_half : p.re = 1 / 2 := ((completedLFunction_eq_zero_iff_crit'_ms ψ hprim hψ hPrimLine p).mp hpc0).1
        have hnot_zero : ¬ (∀ᶠ w in 𝓝 p, DirichletCharacter.completedLFunction ψ w = 0) := by
          intro hev
          have han := (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
          have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ p) hev
          exact hs0_ne (hall (Set.mem_univ s0))
        obtain ⟨h_ld, hh_an, hh_ev⟩ := logDeriv_eq_order_div_add_analytic
          (DirichletCharacter.completedLFunction ψ) p
          ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt p) hnot_zero
        have han_KE : AnalyticAt ℂ (fun w => K w * E w) p :=
          (((analyticAt_const.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hp_ne_s0.symm)).sub
            (analyticAt_const.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hp_ne_w0.symm)))).mul
            (hE_diff.analyticAt p)
        obtain ⟨g, hg_an, hg_ev⟩ := pos_mul_eq_residue_div_add_analytic hh_an han_KE (hh_ev.mono fun _ h => h.2)
        refine ⟨g, hg_an, ?_⟩
        filter_upwards [hg_ev] with w hw
        have hres_p : res p = ((analyticOrderNatAt (DirichletCharacter.completedLFunction ψ) p : ℂ) * (K p * E p)) := by
          simp only [res, hp_ne_s0, hp_ne_w0, ↓reduceIte]
          rw [analyticOrderNatAt_completedLFunction_eq' ψ hψ (by linarith)]
          ring
        rw [hres_p]
        simpa [F, mul_assoc] using hw
  have hrect := residue_rectangle_simple_poles F (1 / 2 - β) (1 / 2 + β) (-T') T' P_poles res
    (by linarith) (by linarith) hP_in hF_diff hP_res
  have hsum_res : ∑ p ∈ P_poles, res p =
      -( (Real.log (f : ℝ) : ℂ) +
         deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0 +
         deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
           DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0) ) * ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) +
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) * K ρ * E ρ := by
    have hs0_not : s0 ∉ insert w0 S_zeros := by
      rw [Finset.mem_insert]; push Not; exact ⟨hs0_ne_w0, hs0_not_Z⟩
    rw [Finset.sum_insert hs0_not, Finset.sum_insert hw0_not_Z]
    have hrs : res s0 = -(deriv (DirichletCharacter.completedLFunction ψ) s0 /
        DirichletCharacter.completedLFunction ψ s0) * ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) := by
      simp only [res, ↓reduceIte, hE_s0]
    have hrw : res w0 = -((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0)) * ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) := by
      simp only [res, hs0_ne_w0.symm, ↓reduceIte, hE_w0]
      have hfe := completedLFunction_neg_logDeriv_one_sub' ψ hprim hψ hw0_ne
      linear_combination -hfe * ((Real.exp (ε * α ^ 2) : ℝ) : ℂ)
    have hrZ : ∑ ρ ∈ S_zeros, res ρ =
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) * K ρ * E ρ := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have h1 : ρ ≠ s0 := fun h => hs0_not_Z (h ▸ hρ)
      have h2 : ρ ≠ w0 := fun h => hw0_not_Z (h ▸ hρ)
      simp only [res, h1, h2, ↓reduceIte]
    rw [hrs, hrw, hrZ]
    ring
  have hre_zeros : ∀ ρ ∈ S_zeros,
      ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) * K ρ * E ρ).re =
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) := by
    intro ρ hρ
    have hhalf : ρ.re = 1 / 2 :=
      ((completedLFunction_eq_zero_iff_crit'_ms ψ hprim hψ hPrimLine ρ).mp ((hS_zeros_iff ρ).mp hρ).2.2.2.2).1
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * I := by apply Complex.ext <;> simp [hhalf]
    have hK_ρ : K ρ = ((2 * α / (α ^ 2 + (ρ.im - y) ^ 2) : ℝ) : ℂ) := by
      conv_lhs => rw [hρ_eq]
      exact hK_crit ρ.im
    have hE_ρ : E ρ = ((Real.exp (-ε * (ρ.im - y) ^ 2) : ℝ) : ℂ) := by
      conv_lhs => rw [hρ_eq]
      exact hE_crit ρ.im
    rw [hK_ρ, hE_ρ]
    simp only [mul_re, natCast_re, natCast_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have hsum_re :
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
          (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) ≤
        mainRHS * Real.exp (ε * α ^ 2) + ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F‖ / (2 * Real.pi) := by
    have hdiv : ∑ p ∈ P_poles, res p = rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F / (2 * Real.pi * I) := by
      have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      exact eq_div_of_mul_eq h2piI (by rw [mul_comm, hrect])
    have hre_eq := congrArg Complex.re (hsum_res.symm.trans hdiv)
    have hre_rhs : (rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F / (2 * Real.pi * I)).re ≤
        ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F‖ / (2 * Real.pi) := by
      calc (rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F / (2 * Real.pi * I)).re
          ≤ ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F / (2 * Real.pi * I)‖ := Complex.re_le_norm _
        _ = ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F‖ / (2 * Real.pi) := by
            rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
    have hre_lhs :
        (-( (Real.log (f : ℝ) : ℂ) +
           deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0 +
           deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
             DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0) ) * ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) +
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) * K ρ * E ρ).re =
        -mainRHS * Real.exp (ε * α ^ 2) +
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
          (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) := by
      rw [add_re, Complex.re_sum, Finset.sum_congr rfl hre_zeros]
      congr 1
      rw [mul_re, neg_re, add_re, add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    linarith
  have hS_le : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) ≤
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
  exact hS_le.trans hsum_re

private lemma grh_poisson_vert_integrand
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (y : ℝ)
    {β : ℝ} (hβ : 8 ≤ β)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (t : ℝ) :
    let σ : ℝ := 1 / 2 + α
    let s0 : ℂ := (σ : ℂ) + (y : ℂ) * I
    let w0 : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (y : ℂ) * I
    let c0 : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
    let D0 : ℝ := dirichletLogDeriv (3 / 2)
    let ε : ℝ := 1 / β ^ 3
    let A : ℝ := β - α
    let K : ℂ → ℂ := fun w => 1 / (s0 - w) - 1 / (w0 - w)
    let E : ℂ → ℂ := fun w => Complex.exp ((ε : ℂ) * (w - c0) ^ 2)
    let F : ℂ → ℂ := fun w =>
      (deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) *
        K w * E w
    DirichletCharacter.completedLFunction ψ (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 ∧
    ‖F (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (1 / β) *
        ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
          (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2))) := by
  intro σ s0 w0 c0 D0 ε A K E F
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hK_eq : ∀ w : ℂ, w ≠ s0 → w ≠ w0 → K w = -(2 * (α : ℂ)) / ((s0 - w) * (w0 - w)) := by
    intro w hs hw
    have h1 : s0 - w ≠ 0 := sub_ne_zero.mpr hs.symm
    have h2 : w0 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    dsimp [K]; field_simp [h1, h2]; dsimp [s0, w0, σ]; push_cast; ring
  set w : ℂ := ((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I
  have hw_ne0 : DirichletCharacter.completedLFunction ψ w ≠ 0 := by
    intro hc0
    have hre := ((completedLFunction_eq_zero_iff_crit'_ms ψ hprim hψ hPrimLine w).mp hc0).1
    simp only [w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at hre
    rcases hsgn with rfl | rfl <;> linarith
  refine ⟨hw_ne0, ?_⟩
  have hE_norm : ‖E w‖ ≤ Real.exp (1 / β) := by
    dsimp [E, w, c0]
    rw [Complex.norm_exp]
    have hre : ((ε : ℂ) * ((((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I) - ((1 / 2 : ℂ) + (y : ℂ) * I)) ^ 2).re =
        ε * ((sgn * β) ^ 2 - (t - y) ^ 2) := by
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sq, sub_re, add_re, sub_im, add_im, mul_im, div_ofNat_re, div_ofNat_im, one_re, one_im, zero_div, I_re, I_im,
        mul_zero, mul_one, add_zero, zero_add]
      ring
    rw [hre]
    have hsgn2 : (sgn * β) ^ 2 = β ^ 2 := by rcases hsgn with rfl | rfl <;> ring
    rw [hsgn2]
    have hεβ : ε * β ^ 2 = 1 / β := by dsimp [ε]; field_simp [hβ_pos.ne']
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - y), hε_pos])
  have hK_norm : ‖K w‖ ≤ 2 * α / (A ^ 2 + (t - y) ^ 2) := by
    have hws : w ≠ s0 := fun h => by
      have := congrArg Complex.re h; simp [w, s0, σ] at this; rcases hsgn with rfl | rfl <;> linarith
    have hww : w ≠ w0 := fun h => by
      have := congrArg Complex.re h; simp [w, w0] at this; rcases hsgn with rfl | rfl <;> linarith
    rw [hK_eq w hws hww, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hα_pos.le, norm_mul]
    have hns1 : A ^ 2 + (t - y) ^ 2 ≤ ‖s0 - w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [s0, w, σ, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
      dsimp [A]
      rcases hsgn with rfl | rfl <;> nlinarith
    have hns2 : A ^ 2 + (t - y) ^ 2 ≤ ‖w0 - w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [w0, w, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
      dsimp [A]
      rcases hsgn with rfl | rfl <;> nlinarith
    have hprod : A ^ 2 + (t - y) ^ 2 ≤ ‖s0 - w‖ * ‖w0 - w‖ := by
      have h1 := Real.sqrt_le_sqrt hns1
      have h2 := Real.sqrt_le_sqrt hns2
      rw [Real.sqrt_sq (norm_nonneg _)] at h1 h2
      calc A ^ 2 + (t - y) ^ 2
          = Real.sqrt (A ^ 2 + (t - y) ^ 2) * Real.sqrt (A ^ 2 + (t - y) ^ 2) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ ‖s0 - w‖ * ‖w0 - w‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
  have hLD_norm : ‖deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w‖ ≤
      Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|) + (1 / 2) * Real.sqrt |t - y| := by
    have hlog_gen : ∀ (χ : DirichletCharacter ℂ f), χ ≠ 1 → ∀ (u : ℂ),
        u.re = 1 / 2 + β → |u.im| = |t| →
        ‖deriv (DirichletCharacter.completedLFunction χ) u / DirichletCharacter.completedLFunction χ u‖ ≤
          D0 + 3 + (1 / 2) * Real.log (2 + β + |y|) + (1 / 2) * Real.sqrt |t - y| := by
      intro χ hχ u hure huim
      have hLu_ne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by linarith)
      rw [completedLFunction_logDeriv_eq_right'_ms χ hχ (by linarith) hLu_ne]
      have htri := norm_add_le
        (deriv (DirichletCharacter.LFunction χ) u / DirichletCharacter.LFunction χ u)
        (deriv (DirichletCharacter.gammaFactor χ) u / DirichletCharacter.gammaFactor χ u)
      have hLu : ‖deriv (DirichletCharacter.LFunction χ) u / DirichletCharacter.LFunction χ u‖ ≤ D0 := by
        have hu_eq : u = ((1 / 2 + β : ℝ) : ℂ) + (u.im : ℂ) * I := by
          apply Complex.ext <;> simp [hure]
        rw [hu_eq]
        exact (norm_logDeriv_LFunction_le_dirichletLogDeriv χ (by linarith)).trans
          (dirichletLogDeriv_antitone (by linarith))
      have hGu := norm_logDeriv_gammaFactor_re_ge_one χ (s := u) (by linarith)
      have hu_le : 1 + (‖u‖ + 1) / 2 ≤ (2 + β + |y|) * (1 + |t - y|) := by
        have h1 := Complex.norm_le_abs_re_add_abs_im u
        rw [hure, abs_of_pos (by linarith), huim] at h1
        have ht_le : |t| ≤ |y| + |t - y| := by
          have := abs_add_le y (t - y); rwa [add_sub_cancel] at this
        nlinarith [abs_nonneg y, abs_nonneg (t - y)]
      have hlog_sq : Real.log (1 + |t - y|) ≤ Real.sqrt |t - y| :=
        log_one_add_le_sqrt' (abs_nonneg _)
      have hlog_le : Real.log (1 + (‖u‖ + 1) / 2) ≤ Real.log (2 + β + |y|) + Real.sqrt |t - y| := by
        calc Real.log (1 + (‖u‖ + 1) / 2)
            ≤ Real.log ((2 + β + |y|) * (1 + |t - y|)) := Real.log_le_log (by positivity) hu_le
          _ = Real.log (2 + β + |y|) + Real.log (1 + |t - y|) :=
              Real.log_mul (by linarith [abs_nonneg y]) (by positivity)
          _ ≤ Real.log (2 + β + |y|) + Real.sqrt |t - y| := by linarith
      linarith
    have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    rcases hsgn with rfl | rfl
    · have h := hlog_gen ψ hψ w (by simp [w]) (by simp [w])
      linarith
    · rw [← norm_neg, completedLFunction_neg_logDeriv_one_sub' ψ hprim hψ hw_ne0]
      have htri := norm_add_le (Real.log (f : ℝ) : ℂ)
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w))
      rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn] at htri
      have h := hlog_gen ψ⁻¹ hψinv (1 - w) (by simp [w]; ring) (by simp [w])
      linarith
  dsimp [F]
  rw [norm_mul, norm_mul]
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have hlogβ_nn : 0 ≤ Real.log (2 + β + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  calc ‖deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w‖ *
          ‖K w‖ * ‖E w‖
      ≤ (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|) + (1 / 2) * Real.sqrt |t - y|) *
          (2 * α / (A ^ 2 + (t - y) ^ 2)) * Real.exp (1 / β) := by
        have h1 := mul_le_mul hLD_norm hK_norm (norm_nonneg _) (by positivity)
        exact mul_le_mul h1 hE_norm (norm_nonneg _) (by positivity)
    _ = Real.exp (1 / β) *
        ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
          (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2))) := by ring

private lemma grh_poisson_rect_edges
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (y : ℝ)
    {β : ℝ} (hβ : 8 ≤ β) {M : ℕ} {T' : ℝ}
    (hMy_ge1 : (1 : ℝ) ≤ (M : ℝ) - |y|)
    (hTM1 : (M : ℝ) ≤ T') (hT'_y : |y| + α + 2 ≤ T')
    (hTM_hor : ∀ (x η : ℝ), 1 / 2 - β ≤ x → x ≤ 1 / 2 + β → (η = T' ∨ η = -T') →
      DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I) ≠ 0 ∧
      ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (η : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I)‖ ≤
        Real.log (f : ℝ) + dirichletLogDeriv (3 / 2) + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) :
    let σ : ℝ := 1 / 2 + α
    let s0 : ℂ := (σ : ℂ) + (y : ℂ) * I
    let w0 : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (y : ℂ) * I
    let c0 : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
    let D0 : ℝ := dirichletLogDeriv (3 / 2)
    let ε : ℝ := 1 / β ^ 3
    let A : ℝ := β - α
    let K : ℂ → ℂ := fun w => 1 / (s0 - w) - 1 / (w0 - w)
    let E : ℂ → ℂ := fun w => Complex.exp ((ε : ℂ) * (w - c0) ^ 2)
    let F : ℂ → ℂ := fun w =>
      (deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) *
        K w * E w
    let C_vert : ℝ := (Real.exp (1 / β) / Real.pi) *
      ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α * Real.pi / A) +
        (1 / 2) * (16 * α / Real.sqrt A))
    let C_hor : ℝ := (2 * β / Real.pi) * (Real.exp (1 / β) * 2 * α)
    let horErr : ℝ :=
      C_hor * (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
        (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2)
    ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F‖ / (2 * Real.pi) ≤ C_vert + horErr := by
  intro σ s0 w0 c0 D0 ε A K E F C_vert C_hor horErr
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hT'_pos : 0 < T' := by linarith [abs_nonneg y]
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hE_diff : Differentiable ℂ E :=
    Complex.differentiable_exp.comp ((differentiable_id.sub_const c0).pow 2 |>.const_mul (ε : ℂ))
  have hK_eq : ∀ w : ℂ, w ≠ s0 → w ≠ w0 → K w = -(2 * (α : ℂ)) / ((s0 - w) * (w0 - w)) := by
    intro w hs hw
    have h1 : s0 - w ≠ 0 := sub_ne_zero.mpr hs.symm
    have h2 : w0 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    dsimp [K]; field_simp [h1, h2]; dsimp [s0, w0, σ]; push_cast; ring
  obtain ⟨hint_lorentz, hint_sqrt⟩ := grh_poisson_vertical_integrals hA_pos y
  unfold rectBdInt
  have hhor_edge : ∀ η : ℝ, (η = T' ∨ η = -T') →
      ‖∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + (η : ℂ) * I)‖ ≤
        (2 * β) * (Real.exp (1 / β) * 2 * α) *
          (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
          (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2) := by
    intro η hη
    have hlen : |(1 / 2 + β) - (1 / 2 - β)| = 2 * β := by rw [show (1 / 2 + β) - (1 / 2 - β) = 2 * β by ring, abs_of_pos (by linarith)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
      (Real.exp (1 / β) * 2 * α) *
        (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
        (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2)) fun x hx => ?_).trans (by rw [hlen]; apply le_of_eq; ring)
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hx1 : 1 / 2 - β ≤ x := hx.1.le
    have hx2 : x ≤ 1 / 2 + β := hx.2
    have hld := (hTM_hor x η hx1 hx2 hη).2
    have hη_dist : (M : ℝ) - |y| ≤ |η - y| := by
      have hη_ge : (M : ℝ) ≤ |η| := by
        rcases hη with rfl | rfl
        · rw [abs_of_pos hT'_pos]; exact hTM1
        · rw [abs_neg, abs_of_pos hT'_pos]; exact hTM1
      have htri := abs_sub_abs_le_abs_sub η y
      linarith
    have hK_hor : ‖K ((x : ℂ) + (η : ℂ) * I)‖ ≤ 2 * α := by
      set w : ℂ := (x : ℂ) + (η : ℂ) * I
      have hws : w ≠ s0 := fun h => by
        have him : η = y := by have := congrArg Complex.im h; simpa [w, s0] using this
        rw [him, sub_self, abs_zero] at hη_dist; linarith
      have hww : w ≠ w0 := fun h => by
        have him : η = y := by have := congrArg Complex.im h; simpa [w, w0] using this
        rw [him, sub_self, abs_zero] at hη_dist; linarith
      rw [hK_eq w hws hww, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hα_pos.le, norm_mul]
      have h1 : 1 ≤ ‖s0 - w‖ := by
        calc (1 : ℝ) ≤ |η - y| := by linarith
          _ = |(s0 - w).im| := by simp [s0, w]; rw [abs_sub_comm]
          _ ≤ ‖s0 - w‖ := Complex.abs_im_le_norm _
      have h2 : 1 ≤ ‖w0 - w‖ := by
        calc (1 : ℝ) ≤ |η - y| := by linarith
          _ = |(w0 - w).im| := by simp [w0, w]; rw [abs_sub_comm]
          _ ≤ ‖w0 - w‖ := Complex.abs_im_le_norm _
      exact div_le_self (by positivity) (by nlinarith only [h1, h2])
    have hE_hor : ‖E ((x : ℂ) + (η : ℂ) * I)‖ ≤ Real.exp (1 / β) * (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2) := by
      dsimp [E, c0]
      rw [Complex.norm_exp]
      have hre : ((ε : ℂ) * (((x : ℂ) + (η : ℂ) * I) - ((1 / 2 : ℂ) + (y : ℂ) * I)) ^ 2).re =
          ε * ((x - 1 / 2) ^ 2 - (η - y) ^ 2) := by
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sq, sub_re, add_re, sub_im, add_im, mul_im, div_ofNat_re, div_ofNat_im, one_re, one_im, zero_div, I_re, I_im,
          mul_zero, mul_one, add_zero, zero_add]
      rw [hre]
      have hx_sq : (x - 1 / 2) ^ 2 ≤ β ^ 2 := by nlinarith only [hx1, hx2]
      have hη_sq : ((M : ℝ) - |y|) ^ 2 ≤ (η - y) ^ 2 := by
        rw [← sq_abs (η - y)]; exact pow_le_pow_left₀ (by linarith only [hMy_ge1]) hη_dist 2
      have hεβ : ε * β ^ 2 = 1 / β := by dsimp [ε]; field_simp [hβ_pos.ne']
      have hsub : ε * ((x - 1 / 2) ^ 2 - (η - y) ^ 2) ≤ 1 / β - ε * ((M : ℝ) - |y|) ^ 2 := by
        nlinarith only [hx_sq, hη_sq, hεβ, hε_pos]
      have hdec : Real.exp (-(ε * ((M : ℝ) - |y|) ^ 2)) ≤ 2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2 := by
        set z := ε * ((M : ℝ) - |y|) ^ 2
        have hz_pos : 0 < z := by dsimp [z]; positivity
        have htay := Real.sum_le_exp_of_nonneg hz_pos.le 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at htay
        norm_num at htay
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos z) (by positivity)]
        linarith only [htay, hz_pos]
      calc Real.exp (ε * ((x - 1 / 2) ^ 2 - (η - y) ^ 2))
          ≤ Real.exp (1 / β - ε * ((M : ℝ) - |y|) ^ 2) := Real.exp_le_exp.mpr hsub
        _ = Real.exp (1 / β) * Real.exp (-(ε * ((M : ℝ) - |y|) ^ 2)) := by
            rw [sub_eq_add_neg, Real.exp_add]
        _ ≤ Real.exp (1 / β) * (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
    dsimp [F]
    rw [norm_mul, norm_mul]
    have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h1 := mul_le_mul hld hK_hor (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hE_hor (norm_nonneg _) (by positivity)
    exact h2.trans_eq (by ring)
  have hvert_edge : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ‖∫ t in (-T')..T', F (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Real.pi * C_vert := by
    intro sgn hsgn
    have hcont_F : ContinuousOn (fun t : ℝ => F (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I)) (Set.uIcc (-T') T') := by
      intro t _
      set w : ℂ := ((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I
      have hw_ne0 := (grh_poisson_vert_integrand hPrimLine ψ hprim hψ hα1 hα2 y hβ sgn hsgn t).1
      have hws : w ≠ s0 := fun h => by
        have := congrArg Complex.re h; simp [w, s0, σ] at this; rcases hsgn with rfl | rfl <;> linarith [hβ, hα2]
      have hww : w ≠ w0 := fun h => by
        have := congrArg Complex.re h; simp [w, w0] at this; rcases hsgn with rfl | rfl <;> linarith [hβ, hα2]
      have hd_F : DifferentiableAt ℂ F w := by
        have hd_L : DifferentiableAt ℂ (fun u => deriv (DirichletCharacter.completedLFunction ψ) u /
            DirichletCharacter.completedLFunction ψ u) w :=
          (((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt w).deriv.differentiableAt).fun_div
            (DirichletCharacter.differentiable_completedLFunction hψ w) hw_ne0
        have hd_K : DifferentiableAt ℂ K w :=
          ((differentiableAt_const (1 : ℂ)).fun_div ((differentiableAt_const s0).sub differentiableAt_id)
            (sub_ne_zero.mpr hws.symm)).sub
          ((differentiableAt_const (1 : ℂ)).fun_div ((differentiableAt_const w0).sub differentiableAt_id)
            (sub_ne_zero.mpr hww.symm))
        exact (hd_L.mul hd_K).mul (hE_diff w)
      have hline : Continuous (fun u : ℝ => ((1 / 2 + sgn * β : ℝ) : ℂ) + (u : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hcomp : ContinuousAt (fun u : ℝ => F (((1 / 2 + sgn * β : ℝ) : ℂ) + (u : ℂ) * I)) t :=
        ContinuousAt.comp (g := F) (f := fun u : ℝ => ((1 / 2 + sgn * β : ℝ) : ℂ) + (u : ℂ) * I)
          hd_F.continuousAt (hline.continuousAt (x := t))
      exact hcomp.continuousWithinAt
    have hc1_c : Continuous (fun t : ℝ => (1 : ℝ) / (A ^ 2 + (t - y) ^ 2)) := by
      refine continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) ?_
      intro t; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hA_pos) (sq_nonneg (t - y))).ne'
    have hc2_c : Continuous (fun t : ℝ => Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)) := by
      refine (Real.continuous_sqrt.comp (continuous_abs.comp (continuous_id.sub continuous_const))).div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) ?_
      intro t; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hA_pos) (sq_nonneg (t - y))).ne'
    have hcont_maj : ContinuousOn (fun t : ℝ =>
        Real.exp (1 / β) *
          ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
            (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)))) (Set.uIcc (-T') T') := by
      have heq : (fun t : ℝ => Real.exp (1 / β) *
          ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
            (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)))) =
        fun t => Real.exp (1 / β) *
          ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α) * (1 / (A ^ 2 + (t - y) ^ 2)) +
            α * (Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2))) := by ext t; ring
      rw [heq]
      exact (continuous_const.mul ((continuous_const.mul hc1_c).add (continuous_const.mul hc2_c))).continuousOn
    calc ‖∫ t in (-T')..T', F (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t in (-T')..T', ‖F (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith [hT'_pos])
      _ ≤ ∫ t in (-T')..T', Real.exp (1 / β) *
            ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
              (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2))) :=
          intervalIntegral.integral_mono_on (by linarith [hT'_pos])
            (hcont_F.norm.intervalIntegrable (μ := volume))
            (hcont_maj.intervalIntegrable (μ := volume)) fun t _ =>
              (grh_poisson_vert_integrand hPrimLine ψ hprim hψ hα1 hα2 y hβ sgn hsgn t).2
      _ ≤ Real.pi * C_vert := by
          have hrew : (fun t : ℝ => Real.exp (1 / β) *
              ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
                (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)))) =
            fun t => Real.exp (1 / β) *
              (((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α)) * (1 / (A ^ 2 + (t - y) ^ 2)) +
                α * (Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2))) := by ext t; ring
          rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
            ((hc1_c.const_mul _).intervalIntegrable _ _)
            ((hc2_c.const_mul _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          have hl := hint_lorentz T' hT'_pos.le
          have hs := hint_sqrt T' (by linarith [hT'_y, hα_pos])
          have hc_nn : 0 ≤ (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α) := by
            have : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
            have : 0 ≤ Real.log (2 + β + |y|) := Real.log_nonneg (by linarith [abs_nonneg y, hβ])
            positivity
          have hinner :
              (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α) *
                  (∫ t in (-T')..T', (1 : ℝ) / (A ^ 2 + (t - y) ^ 2)) +
                α * (∫ t in (-T')..T', Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)) ≤
              (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α * Real.pi / A) +
                (1 / 2) * (16 * α / Real.sqrt A) := by
            have h1 := mul_le_mul_of_nonneg_left hl hc_nn
            have h2 := mul_le_mul_of_nonneg_left hs hα_pos.le
            have hr1 : (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α) * (Real.pi / A) =
                (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α * Real.pi / A) := by ring
            have hr2 : α * (8 / Real.sqrt A) = (1 / 2) * (16 * α / Real.sqrt A) := by ring
            linarith [h1, h2, hr1, hr2]
          have hmul := mul_le_mul_of_nonneg_left hinner (Real.exp_pos (1 / β)).le
          dsimp [C_vert]
          have hpi_cancel : Real.pi * (Real.exp (1 / β) / Real.pi) = Real.exp (1 / β) :=
            mul_div_cancel₀ _ Real.pi_pos.ne'
          conv_rhs => rw [← mul_assoc, hpi_cancel]
          exact hmul
  have htri := norm_sub_le
    ((∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
     (∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + (T' : ℂ) * I)) +
     I * (∫ t in (-T')..T', F (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * I)))
    (I * (∫ t in (-T')..T', F (((1 / 2 - β : ℝ) : ℂ) + (t : ℂ) * I)))
  have htri2 := norm_add_le
    ((∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
     (∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + (T' : ℂ) * I)))
    (I * (∫ t in (-T')..T', F (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * I)))
  have htri3 := norm_sub_le
    (∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I))
    (∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + (T' : ℂ) * I))
  rw [norm_mul, norm_I, one_mul] at htri htri2
  have hv_pos : ‖∫ t in (-T')..T', F (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Real.pi * C_vert := by
    simpa [one_mul] using hvert_edge 1 (Or.inl rfl)
  have hv_neg : ‖∫ t in (-T')..T', F (((1 / 2 - β : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Real.pi * C_vert := by
    simpa [neg_one_mul, sub_eq_add_neg] using hvert_edge (-1) (Or.inr rfl)
  have hh_pos := hhor_edge T' (Or.inl rfl)
  have hh_neg := hhor_edge (-T') (Or.inr rfl)
  have htot_norm :
      ‖((∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + (T' : ℂ) * I)) +
        I * (∫ t in (-T')..T', F (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * I))) -
        I * (∫ t in (-T')..T', F (((1 / 2 - β : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      2 * Real.pi * (C_vert + horErr) := by
    have hhor_eq : 2 * ((2 * β) * (Real.exp (1 / β) * 2 * α) *
        (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
        (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2)) = 2 * Real.pi * horErr := by
      dsimp [horErr, C_hor]; field_simp [Real.pi_pos.ne']
    linarith [htri, htri2, htri3, hv_pos, hv_neg, hh_pos, hh_neg, hhor_eq]
  rw [div_le_iff₀ (by positivity)]
  exact htot_norm.trans_eq (mul_comm _ _)

private lemma grh_poisson_fixed_beta
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (y : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0)
    {β : ℝ} (hβ : 8 ≤ β) :
    let σ : ℝ := 1 / 2 + α
    let s0 : ℂ := (σ : ℂ) + (y : ℂ) * I
    let w0 : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (y : ℂ) * I
    let mainRHS : ℝ :=
      Real.log (f : ℝ) +
        (deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0).re +
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0)).re
    let D0 : ℝ := dirichletLogDeriv (3 / 2)
    let ε : ℝ := 1 / β ^ 3
    let A : ℝ := β - α
    let C_vert : ℝ := (Real.exp (1 / β) / Real.pi) *
      ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α * Real.pi / A) +
        (1 / 2) * (16 * α / Real.sqrt A))
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) ≤
      mainRHS * Real.exp (ε * α ^ 2) + C_vert := by
  classical
  intro σ s0 w0 mainRHS D0 ε A C_vert
  have hLine_ψ : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    hPrimLine f ψ hprim
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  let M0 : ℕ := max 4 (Nat.ceil |y| + 4)
  let C_hor : ℝ := (2 * β / Real.pi) * (Real.exp (1 / β) * 2 * α)
  let horErr : ℕ → ℝ := fun M =>
    C_hor * (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
      (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2)
  have hhor_tend : Tendsto horErr atTop (𝓝 0) := by
    have hinv : Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdom : Tendsto (fun M : ℕ => (C_hor * (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + β + 1) ^ 2) *
        (32 / ε ^ 2)) * (((M : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
      have hinv2 : Tendsto (fun M : ℕ => (((M : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa [sq] using hinv.mul hinv
      simpa using hinv2.const_mul _
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [Filter.eventually_ge_atTop (max M0 (Nat.ceil (2 * |y|) + 1))] with M hM
      dsimp [horErr, C_hor]
      have : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (max M0 (Nat.ceil (2 * |y|) + 2))] with M hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have hMy : (M : ℝ) / 2 ≤ (M : ℝ) - |y| := by
        have : 2 * |y| ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * |y|) ≤ M))
        linarith
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      have hnum : Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 ≤
          (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + β + 1) ^ 2) * (M : ℝ) ^ 2 := by
        have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
        have hlin : Real.log (f : ℝ) + 15 + (M : ℝ) + β ≤ (Real.log (f : ℝ) + 15 + β + 1) * (M : ℝ) := by nlinarith
        have hsq := pow_le_pow_left₀ (by linarith) hlin 2
        rw [mul_pow] at hsq
        nlinarith [sq_nonneg ((M : ℝ) - 1)]
      have hden : (ε * ((M : ℝ) / 2) ^ 2) ^ 2 ≤ (ε * ((M : ℝ) - |y|) ^ 2) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMy 2) hε_pos.le
      have hfrac : 2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2 ≤ (32 / ε ^ 2) / (M : ℝ) ^ 4 := by
        have hrew : (32 / ε ^ 2) / (M : ℝ) ^ 4 = 2 / (ε * ((M : ℝ) / 2) ^ 2) ^ 2 := by
          field_simp [hε_pos.ne', hM_pos.ne']; ring
        rw [hrew]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      dsimp [horErr]
      have hC_nn : 0 ≤ C_hor := by dsimp [C_hor]; positivity
      calc C_hor * (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
            (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2)
          ≤ C_hor * ((Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + β + 1) ^ 2) * (M : ℝ) ^ 2) *
              ((32 / ε ^ 2) / (M : ℝ) ^ 4) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hnum hC_nn) hfrac (by positivity) (by positivity)
        _ = (C_hor * (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + β + 1) ^ 2) *
              (32 / ε ^ 2)) * (((M : ℝ))⁻¹) ^ 2 := by
            field_simp [hM_pos.ne']
  refine ge_of_tendsto (by simpa only [add_zero] using
    (tendsto_const_nhds (x := mainRHS * Real.exp (ε * α ^ 2) + C_vert)).add hhor_tend) ?_
  have hS_in_gen : ∀ (T : Finset ℂ), ∀ᶠ M : ℕ in atTop, ∀ ρ ∈ T, |ρ.im| < (M : ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a.im|, ih] with M ha hs ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρs
      · exact ha
      · exact hs ρ hρs
  filter_upwards [Filter.eventually_ge_atTop (max M0 (Nat.ceil (|y| + α + 2) + 1)), hS_in_gen S] with M hM hS_M
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
  obtain ⟨T', hTM1, hTM2, hTM_hor⟩ := grh_poisson_good_height ψ hprim hψ hLine_ψ hβ hM4
  have hMy_ge1 : (1 : ℝ) ≤ (M : ℝ) - |y| := by
    have : |y| + α + 2 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (|y| + α + 2) ≤ M))
    linarith
  have hT'_y : |y| + α + 2 ≤ T' := by
    have h1 : |y| + α + 2 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (|y| + α + 2) ≤ M))
    linarith
  have hres := grh_poisson_rect_residue hPrimLine ψ hprim hψ hα1 hα2 y S hS hβ hTM1 hTM2 hT'_y hS_M
    (fun x η hx1 hx2 hη => (hTM_hor x η hx1 hx2 hη).1)
  have hedg := grh_poisson_rect_edges hPrimLine ψ hprim hψ hα1 hα2 y hβ hMy_ge1 hTM1 hT'_y hTM_hor
  exact (hres.trans (add_le_add le_rfl hedg)).trans_eq (add_assoc _ _ _).symm

theorem grh_poisson_zero_density_primitive
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (y : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) ≤
      Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |y|) := by
  classical
  have hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine :=
    CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hα_pos : 0 < α := by linarith
  set σ : ℝ := 1 / 2 + α
  have hσ1 : 1 < σ := by dsimp [σ]; linarith
  have hσ3 : σ ≤ 3 := by dsimp [σ]; linarith
  set s0 : ℂ := (σ : ℂ) + (y : ℂ) * I
  set w0 : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (y : ℂ) * I
  have h1w0 : 1 - w0 = (σ : ℂ) + ((-y : ℝ) : ℂ) * I := by
    dsimp [w0, σ]; apply Complex.ext <;> simp; ring
  have hLs0_ne : DirichletCharacter.LFunction ψ s0 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [s0]; linarith)
  have hLinv_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - w0) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by rw [h1w0]; simp; linarith)
  let mainRHS : ℝ :=
    Real.log (f : ℝ) +
      (deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0).re +
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
        DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0)).re
  have hmainRHS_le : mainRHS ≤ Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |y|) := by
    dsimp [mainRHS]
    rw [completedLFunction_logDeriv_eq_right'_ms ψ hψ (by simp [s0]; linarith) hLs0_ne,
      completedLFunction_logDeriv_eq_right'_ms ψ⁻¹ hψinv (by rw [h1w0]; simp; linarith) hLinv_ne, add_re, add_re]
    have hL1 := (Complex.re_le_norm _).trans (norm_logDeriv_LFunction_le_dirichletLogDeriv ψ hσ1 (y := y))
    have hL2 : (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - w0) /
        DirichletCharacter.LFunction ψ⁻¹ (1 - w0)).re ≤ dirichletLogDeriv σ := by
      rw [h1w0]
      exact (Complex.re_le_norm _).trans (norm_logDeriv_LFunction_le_dirichletLogDeriv ψ⁻¹ hσ1 (y := -y))
    have hG1 := re_logDeriv_gammaFactor_le ψ hσ1 hσ3 (y := y)
    have hG2 : (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - w0) /
        DirichletCharacter.gammaFactor ψ⁻¹ (1 - w0)).re ≤
        -(1 / 2) * Real.log (628 / 100) + (1 / 2) * Real.log (4 + |y|) := by
      rw [h1w0]
      simpa [abs_neg] using re_logDeriv_gammaFactor_le ψ⁻¹ hσ1 hσ3 (y := -y)
    have hGα : 2 * dirichletLogDeriv σ - Real.log (628 / 100) ≤ clampedGAlpha α := by
      unfold clampedGAlpha
      have hslack : (0 : ℝ) ≤ 1 / (3 * (1 / 2 + α) ^ 2) := by positivity
      calc 2 * dirichletLogDeriv σ - Real.log (628 / 100)
          ≤ 2 * dirichletLogDeriv (1 / 2 + α) + 1 / (3 * (1 / 2 + α) ^ 2) - Real.log (628 / 100) := by
            dsimp [σ]; linarith
        _ ≤ max 0 _ := le_max_right _ _
    linarith
  set D0 : ℝ := dirichletLogDeriv (3 / 2)
  have hlim_lhs : Tendsto (fun k : ℕ =>
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2))
      atTop (𝓝 (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)))) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv3 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) ^ 3))) atTop (𝓝 0) := by
      have h := (hinv.mul hinv).mul hinv
      simp only [mul_zero] at h
      exact h.congr fun k => by ring
    have hterm : ∀ ρ ∈ S, Tendsto (fun k : ℕ =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
          (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2))
        atTop (𝓝 ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
          (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)))) := by
      intro ρ _
      have h0 : Tendsto (fun k : ℕ => -(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2) atTop (𝓝 0) := by
        simpa using (hinv3.neg.mul_const ((ρ.im - y) ^ 2))
      simpa [Function.comp_def, Real.exp_zero, mul_one] using (Real.continuous_exp.tendsto 0 |>.comp h0).const_mul _
    have htend_sum : ∀ (T : Finset ℂ),
        (∀ ρ ∈ T, Tendsto (fun k : ℕ =>
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2))
          atTop (𝓝 ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * α / (α ^ 2 + (ρ.im - y) ^ 2))))) →
        Tendsto (fun k : ℕ =>
          ∑ ρ ∈ T, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2))
          atTop (𝓝 (∑ ρ ∈ T, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)))) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        have heq : (fun k : ℕ =>
            ∑ ρ ∈ insert a t, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
              (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2)) =
          fun k : ℕ =>
            (analyticOrderNatAt (DirichletCharacter.LFunction ψ) a : ℝ) *
              (2 * α / (α ^ 2 + (a.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (a.im - y) ^ 2) +
            ∑ ρ ∈ t, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
              (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2) := by
          ext k; exact Finset.sum_insert ha
        rw [heq, Finset.sum_insert ha]
        exact (hT a (Finset.mem_insert_self a t)).add (ih fun ρ hρ => hT ρ (Finset.mem_insert_of_mem hρ))
    exact htend_sum S hterm
  have hlim_rhs : Tendsto (fun k : ℕ =>
      let β : ℝ := (k : ℝ)
      let ε : ℝ := 1 / β ^ 3
      let A : ℝ := β - α
      mainRHS * Real.exp (ε * α ^ 2) +
        (Real.exp (1 / β) / Real.pi) *
          ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α * Real.pi / A) +
            (1 / 2) * (16 * α / Real.sqrt A)))
      atTop (𝓝 mainRHS) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv3 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) ^ 3))) atTop (𝓝 0) := by
      have h := (hinv.mul hinv).mul hinv
      simp only [mul_zero] at h
      exact h.congr fun k => by ring
    have h1 : Tendsto (fun k : ℕ => mainRHS * Real.exp ((1 / (k : ℝ) ^ 3) * α ^ 2)) atTop (𝓝 mainRHS) := by
      have h0 : Tendsto (fun k : ℕ => (1 / (k : ℝ) ^ 3) * α ^ 2) atTop (𝓝 0) := by
        simpa using (hinv3.mul_const (α ^ 2))
      simpa [Function.comp_def, Real.exp_zero, mul_one] using (Real.continuous_exp.tendsto 0 |>.comp h0).const_mul mainRHS
    have hexp_beta : Tendsto (fun k : ℕ => Real.exp (1 / (k : ℝ)) / Real.pi) atTop (𝓝 (1 / Real.pi)) := by
      simpa [Function.comp_def, one_div, Real.exp_zero] using (Real.continuous_exp.tendsto 0 |>.comp hinv).div_const Real.pi
    have hA_inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) - α)) atTop (𝓝 0) := by
      have hAt : Tendsto (fun k : ℕ => (k : ℝ) - α) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hAt
    have hsqrtA_inv : Tendsto (fun k : ℕ => 1 / Real.sqrt ((k : ℝ) - α)) atTop (𝓝 0) := by
      have hAt : Tendsto (fun k : ℕ => (k : ℝ) - α) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hsq : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) - α)) atTop atTop :=
        Filter.tendsto_atTop.mpr fun B => by
          filter_upwards [hAt.eventually_ge_atTop (max 0 B ^ 2)] with k hk
          calc B ≤ max 0 B := le_max_right _ _
            _ = Real.sqrt (max 0 B ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
            _ ≤ Real.sqrt ((k : ℝ) - α) := Real.sqrt_le_sqrt hk
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsq
    have hlog_div_A : Tendsto (fun k : ℕ => Real.log (2 + (k : ℝ) + |y|) / ((k : ℝ) - α)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun k : ℕ => (Real.sqrt (2 + |y|) + 1) * (1 / Real.sqrt ((k : ℝ) - α)) * 2) atTop (𝓝 0) := by
        simpa using (hsqrtA_inv.const_mul _).mul_const 2
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [Filter.eventually_ge_atTop (8 : ℕ)] with k hk
        have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact div_nonneg (Real.log_nonneg (by linarith [abs_nonneg y])) (by linarith)
      · filter_upwards [Filter.eventually_ge_atTop (8 : ℕ)] with k hk
        have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hA_ge : (k : ℝ) / 2 ≤ (k : ℝ) - α := by linarith
        have hlog_le : Real.log (2 + (k : ℝ) + |y|) ≤ Real.sqrt (1 + (k : ℝ) + |y|) := by
          have := log_one_add_le_sqrt' (u := 1 + (k : ℝ) + |y|) (by linarith [abs_nonneg y])
          rwa [show 1 + (1 + (k : ℝ) + |y|) = 2 + (k : ℝ) + |y| by ring] at this
        have hsq_le : Real.sqrt (1 + (k : ℝ) + |y|) ≤ (Real.sqrt (2 + |y|) + 1) * Real.sqrt ((k : ℝ) - α) := by
          have h1 : 1 + (k : ℝ) + |y| ≤ (2 + |y|) * ((k : ℝ) - α) + ((k : ℝ) - α) := by nlinarith [abs_nonneg y]
          have h2 : (2 + |y|) * ((k : ℝ) - α) + ((k : ℝ) - α) ≤ ((Real.sqrt (2 + |y|) + 1) * Real.sqrt ((k : ℝ) - α)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]
            have hsq2 : Real.sqrt (2 + |y|) ^ 2 = 2 + |y| := Real.sq_sqrt (by linarith [abs_nonneg y])
            nlinarith [Real.sqrt_nonneg (2 + |y|)]
          exact (Real.sqrt_le_sqrt (h1.trans h2)).trans (by
            rw [Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _))])
        have hA_pos : 0 < (k : ℝ) - α := by linarith
        have hsqA_pos : 0 < Real.sqrt ((k : ℝ) - α) := Real.sqrt_pos.mpr hA_pos
        calc Real.log (2 + (k : ℝ) + |y|) / ((k : ℝ) - α)
            ≤ ((Real.sqrt (2 + |y|) + 1) * Real.sqrt ((k : ℝ) - α)) / ((k : ℝ) - α) :=
              div_le_div_of_nonneg_right (hlog_le.trans hsq_le) hA_pos.le
          _ = (Real.sqrt (2 + |y|) + 1) * (1 / Real.sqrt ((k : ℝ) - α)) := by
              have hsq : Real.sqrt ((k : ℝ) - α) ^ 2 = (k : ℝ) - α := Real.sq_sqrt hA_pos.le
              field_simp [hsqA_pos.ne']; rw [hsq]
          _ ≤ (Real.sqrt (2 + |y|) + 1) * (1 / Real.sqrt ((k : ℝ) - α)) * 2 := by
              have : 0 ≤ (Real.sqrt (2 + |y|) + 1) * (1 / Real.sqrt ((k : ℝ) - α)) := by positivity
              linarith
    have h2 : Tendsto (fun k : ℕ =>
        (Real.exp (1 / (k : ℝ)) / Real.pi) *
          ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + (k : ℝ) + |y|)) * (2 * α * Real.pi / ((k : ℝ) - α)) +
            (1 / 2) * (16 * α / Real.sqrt ((k : ℝ) - α)))) atTop (𝓝 0) := by
      have hinner : Tendsto (fun k : ℕ =>
          ((Real.log (f : ℝ) + D0 + 3) * (2 * α * Real.pi)) * (1 / ((k : ℝ) - α)) +
          ((1 / 2) * (2 * α * Real.pi)) * (Real.log (2 + (k : ℝ) + |y|) / ((k : ℝ) - α)) +
          ((1 / 2) * (16 * α)) * (1 / Real.sqrt ((k : ℝ) - α))) atTop (𝓝 0) := by
        simpa using ((hA_inv.const_mul _).add (hlog_div_A.const_mul _)).add (hsqrtA_inv.const_mul _)
      have hcongr : (fun k : ℕ =>
          ((Real.log (f : ℝ) + D0 + 3) * (2 * α * Real.pi)) * (1 / ((k : ℝ) - α)) +
          ((1 / 2) * (2 * α * Real.pi)) * (Real.log (2 + (k : ℝ) + |y|) / ((k : ℝ) - α)) +
          ((1 / 2) * (16 * α)) * (1 / Real.sqrt ((k : ℝ) - α))) =
        fun k : ℕ =>
          (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + (k : ℝ) + |y|)) * (2 * α * Real.pi / ((k : ℝ) - α)) +
            (1 / 2) * (16 * α / Real.sqrt ((k : ℝ) - α)) := by ext k; ring
      rw [hcongr] at hinner
      simpa using hexp_beta.mul hinner
    simpa using h1.add h2
  have hle_main : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) ≤ mainRHS := by
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Filter.eventually_ge_atTop (8 : ℕ)] with k hk
    exact grh_poisson_fixed_beta hPrimLine ψ hprim hψ hα1 hα2 y S hS (by exact_mod_cast hk)
  exact hle_main.trans hmainRHS_le

theorem log_four_add_shift_le (t δ : ℝ) :
    Real.log (4 + |t + δ|) ≤ Real.log (4 + |t|) + Real.log (1 + |δ| / 4) := by
  have h1 : 4 + |t + δ| ≤ (4 + |t|) * (1 + |δ| / 4) := by
    have htri := abs_add_le t δ
    nlinarith [abs_nonneg t, abs_nonneg δ]
  calc Real.log (4 + |t + δ|)
      ≤ Real.log ((4 + |t|) * (1 + |δ| / 4)) := Real.log_le_log (by positivity) h1
    _ = Real.log (4 + |t|) + Real.log (1 + |δ| / 4) :=
        Real.log_mul (by positivity) (by positivity)

theorem zeroIntervalCount_pointwise
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2)
    (c : ℝ) {span : ℝ} (_hspan : 0 ≤ span)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 ∧
      c - span / 2 ≤ ρ.im ∧ ρ.im ≤ c + span / 2) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      ((α ^ 2 + (span / 2) ^ 2) / (2 * α)) *
        (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |c|)) := by
  have hα_pos : 0 < α := by linarith
  have hden_pos : 0 < α ^ 2 + (span / 2) ^ 2 := by positivity
  have hpoiss := grh_poisson_zero_density_primitive hGRH ψ hprim hψ hα1 hα2 c S
    (fun ρ hρ => ⟨(hS ρ hρ).1, (hS ρ hρ).2.1⟩)
  have hlow : (2 * α / (α ^ 2 + (span / 2) ^ 2)) *
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - c) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hmem := (hS ρ hρ).2.2
    have habs : |ρ.im - c| ≤ span / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (ρ.im - c) ^ 2 ≤ (span / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hcomb := hlow.trans hpoiss
  exact ((le_div_iff₀' (by positivity : (0 : ℝ) < 2 * α / (α ^ 2 + (span / 2) ^ 2))).mpr hcomb).trans_eq (by
    field_simp [hα_pos.ne', hden_pos.ne'])

private lemma arctan_ge_pi_div_two_sub_inv {u : ℝ} (hu : 0 < u) :
    Real.pi / 2 - 1 / u ≤ Real.arctan u := by
  have hanti : AntitoneOn (fun x : ℝ => Real.arctan x + 1 / x) (Set.Ici u) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => 1 / (1 + x ^ 2) + -(x ^ 2)⁻¹)
      (convex_Ici u) ?_ ?_ ?_
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hu hx
      exact (Real.continuous_arctan.continuousAt.add
        (continuousAt_const.div continuousAt_id hx_pos.ne')).continuousWithinAt
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hu (interior_subset hx)
      have h1 := Real.hasDerivAt_arctan x
      have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) / t) (-(x ^ 2)⁻¹) x := by
        simpa [one_div] using hasDerivAt_inv hx_pos.ne'
      exact (h1.fun_add h2).hasDerivWithinAt
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hu (interior_subset hx)
      have hle : (1 + x ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hx_pos) (by linarith)
      rw [one_div]
      linarith
  have htend : Tendsto (fun x : ℝ => Real.arctan x + 1 / x) atTop (𝓝 (Real.pi / 2)) := by
    have h1 : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    simpa only [add_zero] using h1.add h2
  have hge : Real.pi / 2 ≤ Real.arctan u + 1 / u := by
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop u] with x hx
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hu := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

theorem zeroIntervalCount_arctan
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2)
    (c : ℝ) {span E : ℝ} (hspan : 0 ≤ span) (hE : 0 < E)
    (hker : 0 < (314 / 100 : ℝ) - α / E - α / (span + E))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 ∧
      c - span / 2 ≤ ρ.im ∧ ρ.im ≤ c + span / 2) :
    let kernel := (314 / 100 : ℝ) - α / E - α / (span + E)
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      ((span + 2 * E) / (2 * kernel)) *
        (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |c| + span / 2 + E)) := by
  intro kernel
  have hα_pos : 0 < α := by linarith
  set L : ℝ := c - span / 2 - E
  set R : ℝ := c + span / 2 + E
  have hLR : L ≤ R := by dsimp [L, R]; linarith
  have hRL : R - L = span + 2 * E := by dsimp [L, R]; ring

  have hker_lb : ∀ ρ ∈ S,
      2 * kernel ≤ ∫ y in L..R, 2 * α / (α ^ 2 + (ρ.im - y) ^ 2) := by
    intro ρ hρ
    have hmem := (hS ρ hρ).2.2
    have hd : ∀ y ∈ Set.uIcc L R,
        HasDerivAt (fun u : ℝ => 2 * Real.arctan ((u - ρ.im) / α))
          (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) y := by
      intro y _
      have hlin : HasDerivAt (fun u : ℝ => (u - ρ.im) / α) (1 / α) y := by
        simpa using ((hasDerivAt_id y).sub_const ρ.im).div_const α
      refine (hlin.arctan.const_mul 2).congr_deriv ?_
      field_simp [hα_pos.ne']
      ring
    have hcont : ContinuousOn (fun y : ℝ => 2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) (Set.uIcc L R) := by
      refine continuousOn_const.div (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).pow 2)) ?_
      intro y _; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hα_pos) (sq_nonneg (ρ.im - y))).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    set d1 : ℝ := R - ρ.im
    set d2 : ℝ := ρ.im - L
    have hd1_ge : E ≤ d1 := by dsimp [d1, R]; linarith [hmem.2]
    have hd2_ge : E ≤ d2 := by dsimp [d2, L]; linarith [hmem.1]
    have hd_sum : d1 + d2 = span + 2 * E := by dsimp [d1, d2, L, R]; ring
    have hd1_pos : 0 < d1 := lt_of_lt_of_le hE hd1_ge
    have hd2_pos : 0 < d2 := lt_of_lt_of_le hE hd2_ge
    have ha1 := arctan_ge_pi_div_two_sub_inv (div_pos hd1_pos hα_pos)
    have ha2 := arctan_ge_pi_div_two_sub_inv (div_pos hd2_pos hα_pos)
    have hneg_eq : (L - ρ.im) / α = -(d2 / α) := by dsimp [d2]; ring
    rw [hneg_eq, Real.arctan_neg]
    have hinv_sum : 1 / d1 + 1 / d2 ≤ 1 / E + 1 / (span + E) := by
      have hprod : E * (span + E) ≤ d1 * d2 := by nlinarith
      have hlhs : 1 / d1 + 1 / d2 = (span + 2 * E) / (d1 * d2) := by
        field_simp [hd1_pos.ne', hd2_pos.ne']; linarith
      have hrhs : 1 / E + 1 / (span + E) = (span + 2 * E) / (E * (span + E)) := by
        field_simp [hE.ne', (show span + E ≠ 0 by linarith)]; ring
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) hprod
    have hpi : (314 / 100 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
    have h1a : 1 / (d1 / α) = α / d1 := by field_simp [hα_pos.ne', hd1_pos.ne']
    have h2a : 1 / (d2 / α) = α / d2 := by field_simp [hα_pos.ne', hd2_pos.ne']
    rw [h1a] at ha1; rw [h2a] at ha2
    have hmul : α / d1 + α / d2 ≤ α / E + α / (span + E) := by
      have := mul_le_mul_of_nonneg_left hinv_sum hα_pos.le
      linarith [show α * (1 / d1 + 1 / d2) = α / d1 + α / d2 by ring,
        show α * (1 / E + 1 / (span + E)) = α / E + α / (span + E) by ring]
    dsimp [kernel]
    linarith

  have hint_term : ∀ ρ ∈ S, IntervalIntegrable
      (fun y : ℝ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2))) volume L R := fun ρ _ => by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).pow 2)) ?_)
    intro y _; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hα_pos) (sq_nonneg (ρ.im - y))).ne'
  have hint_rhs : IntervalIntegrable
      (fun _ : ℝ => Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |c| + span / 2 + E)) volume L R :=
    intervalIntegrable_const
  have hpointwise : ∀ y ∈ Set.Icc L R,
      (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2))) ≤
      Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |c| + span / 2 + E) := by
    intro y hy
    have hpoiss := grh_poisson_zero_density_primitive hGRH ψ hprim hψ hα1 hα2 y S
      (fun ρ hρ => ⟨(hS ρ hρ).1, (hS ρ hρ).2.1⟩)
    have hy_abs : |y| ≤ |c| + span / 2 + E := by
      have h1 : |y - c| ≤ span / 2 + E := abs_le.mpr ⟨by dsimp [L] at hy; linarith [hy.1], by dsimp [R] at hy; linarith [hy.2]⟩
      have h2 := abs_add_le c (y - c)
      rw [add_sub_cancel] at h2
      linarith
    have hlog : Real.log (4 + |y|) ≤ Real.log (4 + |c| + span / 2 + E) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hint_sum : IntervalIntegrable (fun y : ℝ =>
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2))) volume L R :=
    intervalIntegrable_finset_sum' S hint_term
  have hmono := intervalIntegral.integral_mono_on hLR hint_sum hint_rhs hpointwise
  rw [intervalIntegral_finset_sum' S hint_term, intervalIntegral.integral_const,
    smul_eq_mul, hRL] at hmono
  have hlow : (2 * kernel) * ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      ∑ ρ ∈ S, ∫ y in L..R, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    rw [intervalIntegral.integral_const_mul, mul_comm (2 * kernel)]
    exact mul_le_mul_of_nonneg_left (hker_lb ρ hρ) (Nat.cast_nonneg _)
  have hcomb := hlow.trans hmono
  have hker_pos : 0 < 2 * kernel := by dsimp [kernel]; linarith
  exact ((le_div_iff₀' hker_pos).mpr hcomb).trans_eq (by
    field_simp [hker_pos.ne'])

theorem wideZeroBin_tail_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2)
    {E w C : ℝ} (hE : 1 ≤ E) (hw : 0 < w) (hC : 0 ≤ C) (t : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 ∧
      E + w ≤ |ρ.im - t|) :
    let factor := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
    let tailScale := (2 * factor / w) * C
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
      (tailScale / E) * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) +
        tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) := by
  intro factor tailScale
  classical
  have hα_pos : 0 < α := by linarith
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hfac_nn : 0 ≤ factor := by dsimp [factor]; positivity

  have hex_K_gen : ∀ (T : Finset ℂ), ∃ K : ℕ, ∀ ρ ∈ T, |ρ.im - t| < E + ((K : ℝ) + 1) * w := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨K1, hK1⟩ := ih
      obtain ⟨K2, hK2⟩ := exists_nat_gt ((|a.im - t| - E) / w)
      refine ⟨max K1 K2, fun ρ hρ => ?_⟩
      rcases Finset.mem_insert.mp hρ with rfl | hρs
      · have h1 : |ρ.im - t| - E < (K2 : ℝ) * w := (div_lt_iff₀ hw).mp hK2
        have hle : (K2 : ℝ) ≤ ((max K1 K2 : ℕ) : ℝ) := by exact_mod_cast le_max_right K1 K2
        nlinarith
      · have hle : (K1 : ℝ) ≤ ((max K1 K2 : ℕ) : ℝ) := by exact_mod_cast le_max_left K1 K2
        nlinarith [hK1 ρ hρs]
  obtain ⟨K, hK⟩ := hex_K_gen S
  let U : ℕ → Finset ℂ := fun k => S.filter fun ρ =>
    E + ((k : ℝ) + 1) * w ≤ ρ.im - t ∧ ρ.im - t < E + ((k : ℝ) + 2) * w
  let L : ℕ → Finset ℂ := fun k => S.filter fun ρ =>
    E + ((k : ℝ) + 1) * w ≤ t - ρ.im ∧ t - ρ.im < E + ((k : ℝ) + 2) * w

  have hcover : S ⊆ (Finset.range K).biUnion (fun k => U k ∪ L k) := by
    intro ρ hρ
    have hlow := (hS ρ hρ).2.2
    have hhi := hK ρ hρ
    have hk_nn : 0 ≤ (|ρ.im - t| - (E + w)) / w := div_nonneg (by linarith) hw.le
    let k : ℕ := Nat.floor ((|ρ.im - t| - (E + w)) / w)
    have hk_le : (k : ℝ) ≤ (|ρ.im - t| - (E + w)) / w := Nat.floor_le hk_nn
    have hk_lt : (|ρ.im - t| - (E + w)) / w < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt_K : k < K := by
      have h1 : (k : ℝ) < (K : ℝ) := by
        have h2 : (|ρ.im - t| - (E + w)) / w < (K : ℝ) := (div_lt_iff₀ hw).mpr (by linarith)
        linarith
      exact_mod_cast h1
    have hbound1 : E + ((k : ℝ) + 1) * w ≤ |ρ.im - t| := by
      have := (le_div_iff₀ hw).mp hk_le; linarith
    have hbound2 : |ρ.im - t| < E + ((k : ℝ) + 2) * w := by
      have := (div_lt_iff₀ hw).mp hk_lt; linarith
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_K, ?_⟩
    by_cases hpos : 0 ≤ ρ.im - t
    · rw [abs_of_nonneg hpos] at hbound1 hbound2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, hbound1, hbound2⟩)
    · push Not at hpos
      have habs : |ρ.im - t| = t - ρ.im := by rw [abs_of_neg hpos]; ring
      rw [habs] at hbound1 hbound2
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, hbound1, hbound2⟩)

  set M_base : ℝ := Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)
  have hM_base_nn : 0 ≤ M_base := by
    have h1 : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h2 : 0 ≤ clampedGAlpha α := clampedGAlpha_nonneg α
    have h3 : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    dsimp [M_base]; linarith
  have hbin_bound : ∀ k : ℕ,
      (∑ ρ ∈ U k ∪ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2)) ≤
      (2 * factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
        (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
    intro k
    have hU_sum : ∑ ρ ∈ U k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
        (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
          (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
      have hstep1 : ∑ ρ ∈ U k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
          (C / (E + ((k : ℝ) + 1) * w) ^ 2) * ∑ ρ ∈ U k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        have hlo := (Finset.mem_filter.mp hρ).2.1
        have hpos : 0 < E + ((k : ℝ) + 1) * w := by positivity
        exact div_le_div_of_nonneg_left hC (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hlo 2)
      have hcnt := zeroIntervalCount_pointwise hGRH ψ hprim hψ hα1 hα2
        (t + E + ((k : ℝ) + 3 / 2) * w) hw.le (U k) fun ρ hρ => by
          obtain ⟨hρS, h1, h2⟩ := Finset.mem_filter.mp hρ
          exact ⟨(hS ρ hρS).1, (hS ρ hρS).2.1, by linarith, by linarith⟩
      have hlog := log_four_add_shift_le t (E + ((k : ℝ) + 3 / 2) * w)
      have hrew : t + E + ((k : ℝ) + 3 / 2) * w = t + (E + ((k : ℝ) + 3 / 2) * w) := by ring
      rw [hrew] at hcnt
      rw [abs_of_pos (by positivity : 0 < E + ((k : ℝ) + 3 / 2) * w)] at hlog
      have hcnt2 : ∑ ρ ∈ U k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
          factor * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
        dsimp [factor, M_base]
        have hinner : Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t + (E + ((k : ℝ) + 3 / 2) * w)|) ≤
            Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) := by linarith
        exact hcnt.trans (mul_le_mul_of_nonneg_left (by linarith) hfac_nn)
      calc _ ≤ (C / (E + ((k : ℝ) + 1) * w) ^ 2) *
              (factor * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4))) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hcnt2 (by positivity))
        _ = (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
              (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by ring
    have hL_sum : ∑ ρ ∈ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
        (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
          (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
      have hstep1 : ∑ ρ ∈ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
          (C / (E + ((k : ℝ) + 1) * w) ^ 2) * ∑ ρ ∈ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        have hlo := (Finset.mem_filter.mp hρ).2.1
        have hpos : 0 < E + ((k : ℝ) + 1) * w := by positivity
        have hsq : (E + ((k : ℝ) + 1) * w) ^ 2 ≤ (ρ.im - t) ^ 2 := by
          rw [show (ρ.im - t) ^ 2 = (t - ρ.im) ^ 2 by ring]
          exact pow_le_pow_left₀ hpos.le hlo 2
        exact div_le_div_of_nonneg_left hC (sq_pos_of_pos hpos) hsq
      have hcnt := zeroIntervalCount_pointwise hGRH ψ hprim hψ hα1 hα2
        (t + (-(E + ((k : ℝ) + 3 / 2) * w))) hw.le (L k) fun ρ hρ => by
          obtain ⟨hρS, h1, h2⟩ := Finset.mem_filter.mp hρ
          exact ⟨(hS ρ hρS).1, (hS ρ hρS).2.1, by linarith, by linarith⟩
      have hlog := log_four_add_shift_le t (-(E + ((k : ℝ) + 3 / 2) * w))
      rw [abs_neg, abs_of_pos (by positivity : 0 < E + ((k : ℝ) + 3 / 2) * w)] at hlog
      have hcnt2 : ∑ ρ ∈ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
          factor * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
        dsimp [factor, M_base]
        exact hcnt.trans (mul_le_mul_of_nonneg_left (by linarith) hfac_nn)
      calc _ ≤ (C / (E + ((k : ℝ) + 1) * w) ^ 2) *
              (factor * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4))) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hcnt2 (by positivity))
        _ = (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
              (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by ring
    have hunion : ∑ ρ ∈ U k ∪ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
        (∑ ρ ∈ U k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2)) +
        (∑ ρ ∈ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2)) := by
      have h1 := Finset.sum_union_inter (s₁ := U k) (s₂ := L k)
        (f := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2))
      have h2 : 0 ≤ ∑ ρ ∈ U k ∩ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have h2fac :
        (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) +
        (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) =
        (2 * factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
      ring
    linarith [hunion, hU_sum, hL_sum, h2fac]

  have hsum_inv : ∑ k ∈ Finset.range K, w / (E + ((k : ℝ) + 1) * w) ^ 2 ≤ 1 / E := by
    have hstep : ∀ k : ℕ, w / (E + ((k : ℝ) + 1) * w) ^ 2 ≤
        ∫ u in (E + (k : ℝ) * w)..(E + ((k : ℝ) + 1) * w), (1 : ℝ) / u ^ 2 := by
      intro k
      have hle : E + (k : ℝ) * w ≤ E + ((k : ℝ) + 1) * w := by linarith
      have hc : ContinuousOn (fun u : ℝ => (1 : ℝ) / u ^ 2) (Set.uIcc (E + (k : ℝ) * w) (E + ((k : ℝ) + 1) * w)) := by
        rw [Set.uIcc_of_le hle]; intro u hu
        have hu0 : u ≠ 0 := by linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
        (hc.intervalIntegrable (μ := volume))
        (f := fun _ => (1 : ℝ) / (E + ((k : ℝ) + 1) * w) ^ 2) fun u hu => by
          have hu_pos : 0 < u := by linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]
          exact one_div_le_one_div_of_le (sq_pos_of_pos hu_pos) (pow_le_pow_left₀ hu_pos.le hu.2 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hdiff : E + ((k : ℝ) + 1) * w - (E + (k : ℝ) * w) = w := by ring
      rw [hdiff] at hmono; linarith [show w * (1 / (E + ((k : ℝ) + 1) * w) ^ 2) = w / (E + ((k : ℝ) + 1) * w) ^ 2 by ring]
    have hjoin_gen : ∀ n : ℕ, ∑ k ∈ Finset.range n, ∫ u in (E + (k : ℝ) * w)..(E + ((k : ℝ) + 1) * w), (1 : ℝ) / u ^ 2 =
        ∫ u in E..(E + (n : ℝ) * w), (1 : ℝ) / u ^ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show E + ((m + 1 : ℕ) : ℝ) * w = E + ((m : ℝ) + 1) * w by push_cast; ring]
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) ≤ (m : ℝ) * w by positivity] : E ≤ E + (m : ℝ) * w)] at hu
          have hu0 : u ≠ 0 := by linarith [hu.1]
          exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith : E + (m : ℝ) * w ≤ E + ((m : ℝ) + 1) * w)] at hu
          have hu0 : u ≠ 0 := by linarith [hu.1, show (0 : ℝ) ≤ (m : ℝ) * w by positivity]
          exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
    calc ∑ k ∈ Finset.range K, w / (E + ((k : ℝ) + 1) * w) ^ 2
        ≤ ∑ k ∈ Finset.range K, ∫ u in (E + (k : ℝ) * w)..(E + ((k : ℝ) + 1) * w), (1 : ℝ) / u ^ 2 :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = ∫ u in E..(E + (K : ℝ) * w), (1 : ℝ) / u ^ 2 := hjoin_gen K
      _ = 1 / E - 1 / (E + (K : ℝ) * w) :=
          integral_inv_sq_Icc hE_pos (by linarith [show (0 : ℝ) ≤ (K : ℝ) * w by positivity])
      _ ≤ 1 / E := by
          have hnn : 0 ≤ 1 / (E + (K : ℝ) * w) := by positivity
          linarith
  have hsum_log : ∑ k ∈ Finset.range K,
      (w / (E + ((k : ℝ) + 1) * w) ^ 2) * Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) ≤
      (Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2) := by
    let maj : ℝ → ℝ := fun u => (Real.log u + (1 + w / 2) / u) / u ^ 2
    have hstep : ∀ k : ℕ,
        (w / (E + ((k : ℝ) + 1) * w) ^ 2) * Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) ≤
        ∫ u in (E + (k : ℝ) * w)..(E + ((k : ℝ) + 1) * w), maj u := by
      intro k
      have hle : E + (k : ℝ) * w ≤ E + ((k : ℝ) + 1) * w := by linarith
      have hc : ContinuousOn maj (Set.uIcc (E + (k : ℝ) * w) (E + ((k : ℝ) + 1) * w)) := by
        rw [Set.uIcc_of_le hle]; intro u hu
        have hu_pos : 0 < u := by linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]
        exact (((Real.continuousAt_log hu_pos.ne').add (continuousAt_const.div continuousAt_id hu_pos.ne')).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 hu_pos.ne')).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
        (hc.intervalIntegrable (μ := volume))
        (f := fun _ => Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) / (E + ((k : ℝ) + 1) * w) ^ 2)
        fun u hu => by
          have hu_pos : 0 < u := by linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]
          have harg : 1 + (E + ((k : ℝ) + 3 / 2) * w) / 4 ≤ u * (1 + (1 + w / 2) / u) := by
            have hu_eq : u * (1 + (1 + w / 2) / u) = u + 1 + w / 2 := by field_simp [hu_pos.ne']; ring
            rw [hu_eq]
            linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]
          have hlog_le : Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) ≤ Real.log u + (1 + w / 2) / u := by
            calc Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)
                ≤ Real.log (u * (1 + (1 + w / 2) / u)) := Real.log_le_log (by positivity) harg
              _ = Real.log u + Real.log (1 + (1 + w / 2) / u) := Real.log_mul hu_pos.ne' (by positivity)
              _ ≤ Real.log u + (1 + w / 2) / u := by
                  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (1 + w / 2) / u by positivity)]
          exact div_le_div₀ (by have : 0 ≤ Real.log u := Real.log_nonneg (by linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]); positivity)
            hlog_le (sq_pos_of_pos hu_pos) (pow_le_pow_left₀ hu_pos.le hu.2 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hdiff : E + ((k : ℝ) + 1) * w - (E + (k : ℝ) * w) = w := by ring
      rw [hdiff] at hmono
      linarith [show w * (Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) / (E + ((k : ℝ) + 1) * w) ^ 2) =
        (w / (E + ((k : ℝ) + 1) * w) ^ 2) * Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) by ring]
    have hjoin_gen : ∀ n : ℕ, ∑ k ∈ Finset.range n, ∫ u in (E + (k : ℝ) * w)..(E + ((k : ℝ) + 1) * w), maj u =
        ∫ u in E..(E + (n : ℝ) * w), maj u := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show E + ((m + 1 : ℕ) : ℝ) * w = E + ((m : ℝ) + 1) * w by push_cast; ring]
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) ≤ (m : ℝ) * w by positivity] : E ≤ E + (m : ℝ) * w)] at hu
          have hu0 : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
          exact (((Real.continuousAt_log hu0).add (continuousAt_const.div continuousAt_id hu0)).div
            (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith : E + (m : ℝ) * w ≤ E + ((m : ℝ) + 1) * w)] at hu
          have hu0 : u ≠ 0 := (by linarith [hu.1, show (0 : ℝ) ≤ (m : ℝ) * w by positivity] : 0 < u).ne'
          exact (((Real.continuousAt_log hu0).add (continuousAt_const.div continuousAt_id hu0)).div
            (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
    have hftc : ∫ u in E..(E + (K : ℝ) * w), maj u ≤ (Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2) := by
      let F : ℝ → ℝ := fun u => -((Real.log u + 1) / u + (1 + w / 2) / (2 * u ^ 2))
      have hd : ∀ u ∈ Set.uIcc E (E + (K : ℝ) * w), HasDerivAt F (maj u) u := by
        intro u hu
        rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) ≤ (K : ℝ) * w by positivity])] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hE_pos hu.1).ne'
        have hd1 := ((Real.hasDerivAt_log hu0).add_const 1).fun_div (hasDerivAt_id u) hu0
        have hd2 := (hasDerivAt_const u (1 + w / 2)).fun_div ((hasDerivAt_pow 2 u).const_mul 2)
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu0))
        refine (hd1.fun_add hd2).fun_neg.congr_deriv ?_
        dsimp [maj]; field_simp [hu0]; ring
      have hc : ContinuousOn maj (Set.uIcc E (E + (K : ℝ) * w)) := by
        rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) ≤ (K : ℝ) * w by positivity])]; intro u hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hE_pos hu.1).ne'
        exact (((Real.continuousAt_log hu0).add (continuousAt_const.div continuousAt_id hu0)).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
      dsimp [F]
      have hEK1 : 1 ≤ E + (K : ℝ) * w := by linarith [show (0 : ℝ) ≤ (K : ℝ) * w by positivity]
      have hnn : 0 ≤ (Real.log (E + (K : ℝ) * w) + 1) / (E + (K : ℝ) * w) + (1 + w / 2) / (2 * (E + (K : ℝ) * w) ^ 2) := by
        have := Real.log_nonneg hEK1; positivity
      linarith
    exact (Finset.sum_le_sum fun k _ => hstep k).trans ((hjoin_gen K) ▸ hftc)

  have hS_le : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
      ∑ k ∈ Finset.range K,
        ∑ ρ ∈ U k ∪ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity).trans
      (sum_biUnion_le_of_nonneg (Finset.range K) (fun k => U k ∪ L k) fun _ => by positivity)
  calc _ ≤ ∑ k ∈ Finset.range K,
            (2 * factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
              (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) :=
        hS_le.trans (Finset.sum_le_sum fun k _ => hbin_bound k)
    _ = tailScale * M_base * (∑ k ∈ Finset.range K, w / (E + ((k : ℝ) + 1) * w) ^ 2) +
        tailScale * (∑ k ∈ Finset.range K,
          (w / (E + ((k : ℝ) + 1) * w) ^ 2) * Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [tailScale]; field_simp [hw.ne']
    _ ≤ tailScale * M_base * (1 / E) + tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) := by
        have ht_nn : 0 ≤ tailScale := by dsimp [tailScale]; positivity
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv (mul_nonneg ht_nn hM_base_nn))
          (mul_le_mul_of_nonneg_left hsum_log ht_nn)
    _ = (tailScale / E) * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) +
        tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) := by
        dsimp [M_base]; ring

end

end BuchstabSwitchingK2.FiniteSlabs
