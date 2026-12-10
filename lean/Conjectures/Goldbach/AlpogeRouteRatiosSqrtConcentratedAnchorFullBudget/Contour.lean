import Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin.Transform
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Kernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin.Wide
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Transform

/- Adapts single_pair_inversion_on_five_fourths and single_pair_contour_shift
from AlpogeRouteRatiosSqrtPrimitiveMellinInversion (commit 0e43c602,
blob 32553bac), keeping its kernel fixed while translating the two L arguments. -/
namespace ConcAnchorShift
open ShiftedLogMellin (ldConst ldConst_nonneg wide_bound vertical_line_shift log_mul_exp_absorb)
open Complex Real Set Filter MeasureTheory Metric ArithmeticFunction
open ConcentratedKernel
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope (integrable_exp_neg_mul_abs)
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open scoped BigOperators Topology Classical
noncomputable section
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1800000 in
lemma single_pair_contour_shift
    (hGRH : GRH) {N q : ℕ} [NeZero q] (hN : 2 ≤ N) (hq : 3 ≤ q)
    {χ₁ χ₂ : DirichletCharacter ℂ q} (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let σ₀ : ℝ := 1 / 2 + η
    let σ₁ : ℝ := 5 / 4
    Integrable (fun p : ℝ × ℝ =>
      charPairKernel N q χ₁ χ₂ α β ((σ₀ : ℂ) + (p.1 : ℂ) * I) ((σ₀ : ℂ) + (p.2 : ℂ) * I)) ∧
    (∫ p : ℝ × ℝ,
      charPairKernel N q χ₁ χ₂ α β ((σ₀ : ℂ) + (p.1 : ℂ) * I) ((σ₀ : ℂ) + (p.2 : ℂ) * I)) =
    ∫ p : ℝ × ℝ,
      charPairKernel N q χ₁ χ₂ α β ((σ₁ : ℂ) + (p.1 : ℂ) * I) ((σ₁ : ℂ) + (p.2 : ℂ) * I) := by
  intro σ₀ σ₁
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
  have hσ₀_gt : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_le : σ₀ ≤ σ₁ := by dsimp [σ₀, σ₁]; linarith
  have hmin : min σ₀ σ₁ = σ₀ := min_eq_left hσ₀_le
  have hmax : max σ₀ σ₁ = σ₁ := max_eq_right hσ₀_le
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
  have hsubU : ∀ w : ℂ, min σ₀ σ₁ ≤ w.re → w.re ≤ max σ₀ σ₁ → w ∈ U := by
    intro w hlo _
    rw [hmin] at hlo
    change 1 / 2 < w.re
    linarith
  have shifted (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (r : ℝ) (hr : 0 ≤ r) :
      DifferentiableOn ℂ (fun s : ℂ => deriv χ.LFunction (s+(r:ℂ)) / χ.LFunction (s+(r:ℂ))) U :=
    (nonprincipal_logDeriv_differentiableOn hGRH χ hχ).comp (differentiableOn_id.add_const (r:ℂ))
      (fun s hs => by change 1/2 < s.re at hs; change 1/2 < (s+(r:ℂ)).re
                      simp only [Complex.add_re,Complex.ofReal_re]; linarith)
  have hld1 := shifted χ₁ hχ₁ α hα
  have hld2 := shifted χ₂ hχ₂ β hβ
  have hdiff_left : ∀ {t : ℂ}, t ∈ U →
      DifferentiableOn ℂ (fun s : ℂ => charPairKernel N q χ₁ χ₂ α β s t) U := by
    intro t ht s hs
    have hNdiff : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (z + t)) s :=
      (differentiableAt_id.add_const t).const_cpow (Or.inl hNC)
    have hWdiff : DifferentiableAt ℂ (fun z : ℂ => Wfn z t) s :=
      Wfn_differentiableAt_left (by change 1 / 2 < s.re at hs; linarith)
        (by change 1 / 2 < t.re at ht; linarith)
    exact (((hNdiff.differentiableWithinAt.mul hWdiff.differentiableWithinAt).mul
      (hld1 s hs)).mul_const _)
  have hdiff_right : ∀ {s : ℂ}, s ∈ U →
      DifferentiableOn ℂ (fun t : ℂ => charPairKernel N q χ₁ χ₂ α β s t) U := by
    intro s hs t ht
    have hNdiff : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (s + z)) t :=
      (differentiableAt_id.const_add s).const_cpow (Or.inl hNC)
    have hWdiff : DifferentiableAt ℂ (fun z : ℂ => Wfn s z) t :=
      Wfn_differentiableAt_right (by change 1 / 2 < s.re at hs; linarith)
        (by change 1 / 2 < t.re at ht; linarith)
    exact (((hNdiff.differentiableWithinAt.mul hWdiff.differentiableWithinAt).mul_const _).mul
      (hld2 t ht))
  let B := max (ldConst χ₁ η) (ldConst χ₂ η)
  have hCpos : 0 ≤ B := (ldConst_nonneg χ₁ hη0).trans (le_max_left _ _)
  set M : ℝ := (N : ℝ) ^ (5 / 2 : ℝ) * WConst *
    (B * (8 * (q : ℝ))) * (B * (8 * (q : ℝ)))
  have hM0 : 0 ≤ M := by
    have hC := hCpos
    have hW := WConst_pos.le
    dsimp [M]
    positivity
  have hbound_strip : ∀ {s t : ℂ}, σ₀ ≤ s.re → s.re ≤ σ₁ → σ₀ ≤ t.re → t.re ≤ σ₁ →
      ‖charPairKernel N q χ₁ χ₂ α β s t‖ ≤
        M * Real.exp (-(1 / 4) * |s.im|) * Real.exp (-(1 / 4) * |t.im|) := by
    intro s t hs0 hs1 ht0 ht1
    dsimp only [charPairKernel]
    rw [norm_mul, norm_mul, norm_mul]
    have hNp : ‖(N : ℂ) ^ (s + t)‖ ≤ (N : ℝ) ^ (5 / 2 : ℝ) := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hN0,
        Complex.add_re]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [σ₁] at hs1 ht1; linarith)
    have hW := ConcentratedKernel.decay_proof.bound (s := s) (t := t)
      (by dsimp [σ₀] at hs0; linarith) (by dsimp [σ₁] at hs1; linarith)
      (by dsimp [σ₀] at ht0; linarith) (by dsimp [σ₁] at ht1; linarith)
    have shifted_bound (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (r : ℝ) (hr : 0 ≤ r)
        (hb : ldConst χ η ≤ B) (z : ℂ) (hz : σ₀ ≤ z.re) :
        ‖deriv χ.LFunction (z+(r:ℂ)) / χ.LFunction (z+(r:ℂ))‖ ≤
        B*Real.log ((q:ℝ)*(2+|z.im|)) := by
      have h := wide_bound hGRH hq χ hne hη0 (z:=z+(r:ℂ))
        (by simp only [Complex.add_re,Complex.ofReal_re]; dsimp [σ₀] at hz; linarith)
      simp only [Complex.add_im,Complex.ofReal_im,add_zero] at h
      apply h.trans (mul_le_mul_of_nonneg_right hb _)
      apply Real.log_nonneg
      have hqR : (3:ℝ) ≤ q := by exact_mod_cast hq
      nlinarith only [hqR,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (abs_nonneg z.im)]
    have h1 := shifted_bound χ₁ hχ₁ α hα (le_max_left _ _) s hs0
    have h2 := shifted_bound χ₂ hχ₂ β hβ (le_max_right _ _) t ht0
    have ha1 := log_mul_exp_absorb hq s.im
    have ha2 := log_mul_exp_absorb hq t.im
    have hW_nn : 0 ≤ WConst := WConst_pos.le

    have hlog1_nn : 0 ≤ Real.log ((q : ℝ) * (2 + |s.im|)) := by
      apply Real.log_nonneg
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      nlinarith [abs_nonneg s.im]
    have hlog2_nn : 0 ≤ Real.log ((q : ℝ) * (2 + |t.im|)) := by
      apply Real.log_nonneg
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      nlinarith [abs_nonneg t.im]
    calc
      ‖(N : ℂ) ^ (s + t)‖ * ‖Wfn s t‖ *
          ‖deriv χ₁.LFunction (s+(α:ℂ)) / χ₁.LFunction (s+(α:ℂ))‖ *
          ‖deriv χ₂.LFunction (t+(β:ℂ)) / χ₂.LFunction (t+(β:ℂ))‖
          ≤ (N : ℝ) ^ (5 / 2 : ℝ) *
              (WConst * Real.exp (-(1 / 2) * |s.im|) * Real.exp (-(1 / 2) * |t.im|)) *
              (B * Real.log ((q : ℝ) * (2 + |s.im|))) *
              (B * Real.log ((q : ℝ) * (2 + |t.im|))) := by gcongr
      _ = (N : ℝ) ^ (5 / 2 : ℝ) * WConst *
            (B * (Real.log ((q : ℝ) * (2 + |s.im|)) * Real.exp (-(1 / 2) * |s.im|))) *
            (B * (Real.log ((q : ℝ) * (2 + |t.im|)) * Real.exp (-(1 / 2) * |t.im|))) := by
            ring
      _ ≤ (N : ℝ) ^ (5 / 2 : ℝ) * WConst *
            (B * ((8 * (q : ℝ)) * Real.exp (-(1 / 4) * |s.im|))) *
            (B * ((8 * (q : ℝ)) * Real.exp (-(1 / 4) * |t.im|))) := by gcongr
      _ = M * Real.exp (-(1 / 4) * |s.im|) * Real.exp (-(1 / 4) * |t.im|) := by dsimp [M]; ring
  let H : ℝ → ℝ → ℝ × ℝ → ℂ := fun a b p =>
    charPairKernel N q χ₁ χ₂ α β ((a : ℂ) + (p.1 : ℂ) * I) ((b : ℂ) + (p.2 : ℂ) * I)
  have hH_int : ∀ a b : ℝ, σ₀ ≤ a → a ≤ σ₁ → σ₀ ≤ b → b ≤ σ₁ → Integrable (H a b) := by
    intro a b ha0 ha1 hb0 hb1
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hcont : Continuous (H a b) := by
      have h1 : Continuous (fun p : ℝ × ℝ => (N : ℂ) ^ (((a : ℂ) + (p.1 : ℂ) * I) + ((b : ℂ) + (p.2 : ℂ) * I))) :=
        ((differentiable_id.const_cpow (Or.inl hNC)).continuous).comp (by fun_prop)
      have h2 := Wfn_continuous_on_lines ha_pos hb_pos
      have h3 : Continuous (fun p : ℝ × ℝ =>
          deriv χ₁.LFunction (((a : ℂ) + (p.1 : ℂ) * I)+(α:ℂ)) / χ₁.LFunction (((a : ℂ) + (p.1 : ℂ) * I)+(α:ℂ))) :=
        hld1.continuousOn.comp_continuous (by fun_prop)
          (fun p => by show 1 / 2 < ((a : ℂ) + (p.1 : ℂ) * I).re; simp; linarith)
      have h4 : Continuous (fun p : ℝ × ℝ =>
          deriv χ₂.LFunction (((b : ℂ) + (p.2 : ℂ) * I)+(β:ℂ)) / χ₂.LFunction (((b : ℂ) + (p.2 : ℂ) * I)+(β:ℂ))) :=
        hld2.continuousOn.comp_continuous (by fun_prop)
          (fun p => by show 1 / 2 < ((b : ℂ) + (p.2 : ℂ) * I).re; simp; linarith)
      exact ((h1.mul h2).mul h3).mul h4
    have hexp := (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4)).mul_prod
      (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4))
    refine (hexp.const_mul M).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with p
    have hb' := hbound_strip (s := (a : ℂ) + (p.1 : ℂ) * I) (t := (b : ℂ) + (p.2 : ℂ) * I)
      (by simp; exact ha0) (by simp; exact ha1) (by simp; exact hb0) (by simp; exact hb1)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hb'
    simpa [H, mul_assoc] using hb'
  have hInt00 : Integrable (H σ₀ σ₀) := hH_int σ₀ σ₀ le_rfl hσ₀_le le_rfl hσ₀_le
  have hInt10 : Integrable (H σ₁ σ₀) := hH_int σ₁ σ₀ hσ₀_le le_rfl le_rfl hσ₀_le
  have hInt11 : Integrable (H σ₁ σ₁) := hH_int σ₁ σ₁ hσ₀_le le_rfl hσ₀_le le_rfl
  have hstep1 : ∀ y : ℝ, (∫ x : ℝ, H σ₀ σ₀ (x, y)) = ∫ x : ℝ, H σ₁ σ₀ (x, y) := by
    intro y
    have htU : ((σ₀ : ℂ) + (y : ℂ) * I) ∈ U := by
      show 1 / 2 < ((σ₀ : ℂ) + (y : ℂ) * I).re; simp; linarith
    refine vertical_line_shift (f := fun s => charPairKernel N q χ₁ χ₂ α β s ((σ₀ : ℂ) + (y : ℂ) * I))
      (C := M * Real.exp (-(1 / 4) * |y|)) (α := 1 / 4) (by norm_num)
      hsubU (hdiff_left htU) ?_
    intro τ x hτ0 hτ1
    rw [hmin] at hτ0
    rw [hmax] at hτ1
    have hb' := hbound_strip (s := (τ : ℂ) + (x : ℂ) * I) (t := (σ₀ : ℂ) + (y : ℂ) * I)
      (by simp; exact hτ0) (by simp; exact hτ1) (by simp) (by simp; exact hσ₀_le)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hb'
    linarith
  have hstep2 : ∀ x : ℝ, (∫ y : ℝ, H σ₁ σ₀ (x, y)) = ∫ y : ℝ, H σ₁ σ₁ (x, y) := by
    intro x
    have hsU : ((σ₁ : ℂ) + (x : ℂ) * I) ∈ U := by
      show 1 / 2 < ((σ₁ : ℂ) + (x : ℂ) * I).re; simp; linarith
    refine vertical_line_shift (f := fun t => charPairKernel N q χ₁ χ₂ α β ((σ₁ : ℂ) + (x : ℂ) * I) t)
      (C := M * Real.exp (-(1 / 4) * |x|)) (α := 1 / 4) (by norm_num)
      hsubU (hdiff_right hsU) ?_
    intro τ y hτ0 hτ1
    rw [hmin] at hτ0
    rw [hmax] at hτ1
    have hb' := hbound_strip (s := (σ₁ : ℂ) + (x : ℂ) * I) (t := (τ : ℂ) + (y : ℂ) * I)
      (by simp; exact hσ₀_le) (by simp) (by simp; exact hτ0) (by simp; exact hτ1)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hb'
    linarith
  refine ⟨hInt00, ?_⟩
  change (∫ p : ℝ × ℝ, H σ₀ σ₀ p ∂(volume.prod volume)) =
    ∫ p : ℝ × ℝ, H σ₁ σ₁ p ∂(volume.prod volume)
  calc
    (∫ p : ℝ × ℝ, H σ₀ σ₀ p ∂(volume.prod volume))
        = ∫ x : ℝ, ∫ y : ℝ, H σ₀ σ₀ (x, y) := MeasureTheory.integral_prod (H σ₀ σ₀) hInt00
    _ = ∫ y : ℝ, ∫ x : ℝ, H σ₀ σ₀ (x, y) :=
          MeasureTheory.integral_integral_swap (f := fun x y => H σ₀ σ₀ (x, y)) hInt00
    _ = ∫ y : ℝ, ∫ x : ℝ, H σ₁ σ₀ (x, y) :=
          MeasureTheory.integral_congr_ae (Eventually.of_forall hstep1)
    _ = ∫ x : ℝ, ∫ y : ℝ, H σ₁ σ₀ (x, y) :=
          (MeasureTheory.integral_integral_swap (f := fun x y => H σ₁ σ₀ (x, y)) hInt10).symm
    _ = ∫ x : ℝ, ∫ y : ℝ, H σ₁ σ₁ (x, y) :=
          MeasureTheory.integral_congr_ae (Eventually.of_forall hstep2)
    _ = ∫ p : ℝ × ℝ, H σ₁ σ₁ p ∂(volume.prod volume) :=
          (MeasureTheory.integral_prod (H σ₁ σ₁) hInt11).symm

/-! ### Section 4: Assembly over primitive characters -/


end
end ConcAnchorShift
