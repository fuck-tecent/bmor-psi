import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Kernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Transform
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin.Coefficient

/- Adapts single_pair_inversion_on_five_fourths and single_pair_contour_shift
from AlpogeRouteRatiosSqrtPrimitiveMellinInversion (commit 0e43c602,
blob 32553bac), keeping its kernel fixed while translating the two L arguments. -/
namespace ConcAnchorShift
open ShiftedLogMellin (tilt term_tilt summable_tilt series_tilt)
open Complex Real Set Filter MeasureTheory Metric ArithmeticFunction
open ConcentratedKernel
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope (integrable_exp_neg_mul_abs)
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open scoped BigOperators Topology Classical
noncomputable section
def shiftWeight (N : ℕ) (p : ℕ × ℕ) (α β : ℝ) : ℝ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else weightFn N p * (p.1 : ℝ)^(-α) * (p.2 : ℝ)^(-β)
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1800000 in
lemma single_pair_inversion_on_five_fourths
    {N q : ℕ} [NeZero q] (hN : 2 ≤ N)
    (χ₁ χ₂ : DirichletCharacter ℂ q) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let σ : ℝ := 5 / 4
    let gχ : ℕ × ℕ → ℂ := fun p =>
      (shiftWeight N p α β : ℂ) * χ₁ (p.1 : ZMod q) * χ₂ (p.2 : ZMod q)
    Summable gχ ∧
      (∫ u : ℝ × ℝ,
        charPairKernel N q χ₁ χ₂ α β ((σ : ℂ) + (u.1 : ℂ) * I) ((σ : ℂ) + (u.2 : ℂ) * I)) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        ∑' p : ℕ × ℕ, gχ p := by
  intro σ gχ
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
  let c₁ : ℕ → ℂ := tilt (fun n => χ₁ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) α
  let c₂ : ℕ → ℂ := tilt (fun m => χ₂ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) β
  have hc₁ : LSeriesSummable c₁ (σ : ℂ) :=
    summable_tilt (nonprincipal_twist_vonMangoldt_summable χ₁ (by simp only [Complex.add_re,Complex.ofReal_re]; dsimp only [σ]; linarith))
  have hc₂ : LSeriesSummable c₂ (σ : ℂ) :=
    summable_tilt (nonprincipal_twist_vonMangoldt_summable χ₂ (by simp only [Complex.add_re,Complex.ofReal_re]; dsimp only [σ]; linarith))
  let G : ℕ × ℕ → ℝ × ℝ → ℂ := fun p u =>
    let s : ℂ := (σ : ℂ) + (u.1 : ℂ) * I
    let t : ℂ := (σ : ℂ) + (u.2 : ℂ) * I
    LSeries.term c₁ s p.1 * LSeries.term c₂ t p.2 * (N : ℂ) ^ (s + t) * Wfn s t
  have hGc (p : ℕ × ℕ) : Continuous (G p) := by
    by_cases hp1 : p.1 = 0
    · simp only [G, hp1, LSeries.term_zero, zero_mul]; exact continuous_const
    · by_cases hp2 : p.2 = 0
      · simp only [G, hp2, LSeries.term_zero, mul_zero, zero_mul]; exact continuous_const
      · have h1 : Continuous (fun u : ℝ × ℝ => LSeries.term c₁ ((σ : ℂ) + (u.1 : ℂ) * I) p.1) := by
          simp only [LSeries.term_of_ne_zero hp1, div_eq_mul_inv, ← Complex.cpow_neg]
          exact continuous_const.mul
            (((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hp1))).continuous).comp
              (by fun_prop))
        have h2 : Continuous (fun u : ℝ × ℝ => LSeries.term c₂ ((σ : ℂ) + (u.2 : ℂ) * I) p.2) := by
          simp only [LSeries.term_of_ne_zero hp2, div_eq_mul_inv, ← Complex.cpow_neg]
          exact continuous_const.mul
            (((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hp2))).continuous).comp
              (by fun_prop))
        have h3 : Continuous (fun u : ℝ × ℝ => (N : ℂ) ^ (((σ : ℂ) + (u.1 : ℂ) * I) + ((σ : ℂ) + (u.2 : ℂ) * I))) :=
          ((differentiable_id.const_cpow (Or.inl hNC)).continuous).comp (by fun_prop)
        exact ((h1.mul h2).mul h3).mul (Wfn_continuous_on_lines (by norm_num [σ]) (by norm_num [σ]))
  have hexp_int : Integrable (fun u : ℝ × ℝ =>
      Real.exp (-(1 / 2) * |u.1|) * Real.exp (-(1 / 2) * |u.2|)) :=
    (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).mul_prod
      (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2))
  have hGn (p : ℕ × ℕ) (u : ℝ × ℝ) :
      ‖G p u‖ ≤
        ((N : ℝ) ^ (σ + σ) * WConst *
          (‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖)) *
          (Real.exp (-(1 / 2) * |u.1|) * Real.exp (-(1 / 2) * |u.2|)) := by
    dsimp [G]
    rw [norm_mul, norm_mul, norm_mul]
    have ht1 : ‖LSeries.term c₁ ((σ : ℂ) + (u.1 : ℂ) * I) p.1‖ = ‖LSeries.term c₁ (σ : ℂ) p.1‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
    have ht2 : ‖LSeries.term c₂ ((σ : ℂ) + (u.2 : ℂ) * I) p.2‖ = ‖LSeries.term c₂ (σ : ℂ) p.2‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
    have hNp : ‖(N : ℂ) ^ (((σ : ℂ) + (u.1 : ℂ) * I) + ((σ : ℂ) + (u.2 : ℂ) * I))‖ =
        (N : ℝ) ^ (σ + σ) := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hN0]
      simp
    have hW := ConcentratedKernel.decay_proof.bound (s := (σ : ℂ) + (u.1 : ℂ) * I) (t := (σ : ℂ) + (u.2 : ℂ) * I)
      (by simp [σ]; norm_num) (by simp [σ]; norm_num) (by simp [σ]; norm_num) (by simp [σ]; norm_num)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hW
    rw [ht1, ht2, hNp]
    calc
      ‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖ * (N : ℝ) ^ (σ + σ) *
          ‖Wfn ((σ : ℂ) + (u.1 : ℂ) * I) ((σ : ℂ) + (u.2 : ℂ) * I)‖
          ≤ ‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖ * (N : ℝ) ^ (σ + σ) *
              (WConst * Real.exp (-(1 / 2) * |u.1|) * Real.exp (-(1 / 2) * |u.2|)) := by
            gcongr
      _ = ((N : ℝ) ^ (σ + σ) * WConst *
            (‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖)) *
            (Real.exp (-(1 / 2) * |u.1|) * Real.exp (-(1 / 2) * |u.2|)) := by ring
  have hGi (p : ℕ × ℕ) : Integrable (G p) :=
    (hexp_int.const_mul _).mono' (hGc p).aestronglyMeasurable (Eventually.of_forall (hGn p))
  have hprod_summ : Summable (fun p : ℕ × ℕ =>
      ‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖) :=
    hc₁.norm.mul_of_nonneg hc₂.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hsum_int : Summable (fun p : ℕ × ℕ => ∫ u : ℝ × ℝ, ‖G p u‖) := by
    set J : ℝ := ∫ u : ℝ × ℝ, Real.exp (-(1 / 2) * |u.1|) * Real.exp (-(1 / 2) * |u.2|)
    have hmaj : Summable (fun p : ℕ × ℕ =>
        ((N : ℝ) ^ (σ + σ) * WConst * J) *
          (‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖)) :=
      hprod_summ.mul_left _
    refine hmaj.of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) (fun p => ?_)
    have hle := integral_mono (hGi p).norm (hexp_int.const_mul _) (hGn p)
    rw [integral_const_mul] at hle
    dsimp only [J]
    linarith
  have hterm_eq (p : ℕ × ℕ) : (∫ u : ℝ × ℝ, G p u) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = gχ p := by
    by_cases hp1 : p.1 = 0
    · have hG0 : ∀ u, G p u = 0 := fun u => by simp [G, hp1]
      simp_rw [hG0]
      rw [integral_zero, zero_div]
      simp [gχ, shiftWeight, weightFn, hp1]
    · by_cases hp2 : p.2 = 0
      · have hG0 : ∀ u, G p u = 0 := fun u => by simp [G, hp2]
        simp_rw [hG0]
        rw [integral_zero, zero_div]
        simp [gχ, shiftWeight, weightFn, hp2]
      · have hp1R : 0 < (p.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp1
        have hp2R : 0 < (p.2 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp2
        have hrew : (∫ u : ℝ × ℝ, G p u) =
            (c₁ p.1 * c₂ p.2) *
              ∫ u : ℝ × ℝ,
                (((p.1 : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (u.1 : ℂ) * I)) *
                (((p.2 : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (u.2 : ℂ) * I)) *
                Wfn ((σ : ℂ) + (u.1 : ℂ) * I) ((σ : ℂ) + (u.2 : ℂ) * I) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          set s : ℂ := (σ : ℂ) + (u.1 : ℂ) * I
          set t : ℂ := (σ : ℂ) + (u.2 : ℂ) * I
          dsimp only [G]
          have hdiv1 : (((p.1 : ℝ) / N : ℝ) : ℂ) ^ (-s) = (p.1 : ℂ) ^ (-s) / (N : ℂ) ^ (-s) := by
            rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hp1R.le hN0.le,
              Complex.ofReal_natCast, Complex.ofReal_natCast]
          have hdiv2 : (((p.2 : ℝ) / N : ℝ) : ℂ) ^ (-t) = (p.2 : ℂ) ^ (-t) / (N : ℂ) ^ (-t) := by
            rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hp2R.le hN0.le,
              Complex.ofReal_natCast, Complex.ofReal_natCast]
          rw [LSeries.term_of_ne_zero hp1, LSeries.term_of_ne_zero hp2, hdiv1, hdiv2,
            Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg,
            Complex.cpow_add _ _ hNC]
          simp only [div_eq_mul_inv, inv_inv]
          ring
        rw [hrew, mul_div_assoc,
          double_mellin_inversion (div_pos hp1R hN0) (div_pos hp2R hN0)
            (by norm_num [σ]) (by norm_num [σ])]
        simp only [gχ, shiftWeight, if_neg (not_or_intro hp1 hp2), weightFn, sqrtSel, c₁, c₂, tilt]
        rw [← add_div]
        push_cast
        rw [ofReal_selW_re]
        ring
  have hg_summ : Summable gχ := by
    refine Summable.of_norm_bounded (hsum_int.div_const ((2 * Real.pi) ^ 2)) fun p => ?_
    rw [← hterm_eq p, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 2)]
    exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)
  refine ⟨hg_summ, ?_⟩
  have hpointwise (u : ℝ × ℝ) :
      ∑' p : ℕ × ℕ, G p u =
        charPairKernel N q χ₁ χ₂ α β ((σ : ℂ) + (u.1 : ℂ) * I) ((σ : ℂ) + (u.2 : ℂ) * I) := by
    set s : ℂ := (σ : ℂ) + (u.1 : ℂ) * I
    set t : ℂ := (σ : ℂ) + (u.2 : ℂ) * I
    have hs1 : 1 < s.re := by simp [s, σ]; norm_num
    have ht1 : 1 < t.re := by simp [t, σ]; norm_num
    have hcs1 : Summable (fun n : ℕ => ‖LSeries.term c₁ s n‖) :=
      (summable_tilt (nonprincipal_twist_vonMangoldt_summable χ₁ (s:=s+(α:ℂ)) (by simp only [Complex.add_re,Complex.ofReal_re]; linarith))).norm
    have hcs2 : Summable (fun m : ℕ => ‖LSeries.term c₂ t m‖) :=
      (summable_tilt (nonprincipal_twist_vonMangoldt_summable χ₂ (s:=t+(β:ℂ)) (by simp only [Complex.add_re,Complex.ofReal_re]; linarith))).norm
    have hfact : (∑' p : ℕ × ℕ, G p u) =
        (∑' p : ℕ × ℕ, LSeries.term c₁ s p.1 * LSeries.term c₂ t p.2) *
          ((N : ℂ) ^ (s + t) * Wfn s t) := by
      rw [← tsum_mul_right]
      exact tsum_congr fun p => by dsimp [G, s, t]; ring
    rw [hfact, ← tsum_mul_tsum_of_summable_norm hcs1 hcs2]
    change (LSeries c₁ s * LSeries c₂ t) * ((N : ℂ) ^ (s + t) * Wfn s t) = _
    have hL1 := nonprincipal_logDeriv_eq_neg_LSeries χ₁ (s:=s+(α:ℂ)) (by simp only [Complex.add_re,Complex.ofReal_re]; linarith)
    have hL2 := nonprincipal_logDeriv_eq_neg_LSeries χ₂ (s:=t+(β:ℂ)) (by simp only [Complex.add_re,Complex.ofReal_re]; linarith)
    dsimp only [charPairKernel, c₁, c₂] at *
    rw [series_tilt,series_tilt,hL1, hL2]
    ring
  have hswap : (∫ u : ℝ × ℝ, charPairKernel N q χ₁ χ₂ α β ((σ : ℂ) + (u.1 : ℂ) * I)
      ((σ : ℂ) + (u.2 : ℂ) * I)) = ∑' p : ℕ × ℕ, ∫ u : ℝ × ℝ, G p u := by
    simp_rw [← hpointwise]
    exact (integral_tsum_of_summable_integral_norm hGi hsum_int).symm
  rw [hswap, ← tsum_div_const]
  exact tsum_congr hterm_eq


end
end ConcAnchorShift
