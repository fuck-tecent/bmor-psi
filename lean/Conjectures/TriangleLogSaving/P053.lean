import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Topology

namespace P053Aux

private lemma hasDerivAt_neg_inv_one_add {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    HasDerivAt (fun t : ℝ => -((1 + t)⁻¹)) (((1 + x) ^ (2 : ℕ))⁻¹) x := by
  have hpos : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ici.mp hx]
  have harg : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hinv := (harg.inv hpos.ne').neg
  convert hinv using 1
  field_simp [hpos.ne']

private lemma tendsto_neg_inv_one_add :
    Tendsto (fun t : ℝ => -((1 + t)⁻¹)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have h2 : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h1
  simpa using h2.neg

private lemma integral_Ioi_inv_sq :
    (∫ t in Set.Ioi (0 : ℝ), ((1 + t) ^ (2 : ℕ))⁻¹) = 1 := by
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ((1 + x) ^ (2 : ℕ))⁻¹ := by
    intro x _; positivity
  have hEq := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x hx => hasDerivAt_neg_inv_one_add hx) hnn tendsto_neg_inv_one_add
  simp only [add_zero, inv_one, zero_sub, neg_neg] at hEq
  exact hEq

private lemma integrable_Ioi_inv_sq :
    IntegrableOn (fun t : ℝ => ((1 + t) ^ (2 : ℕ))⁻¹) (Set.Ioi 0) volume := by
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ((1 + x) ^ (2 : ℕ))⁻¹ := by
    intro x _; positivity
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx => hasDerivAt_neg_inv_one_add hx) hnn tendsto_neg_inv_one_add

private lemma integrable_abs_inv_sq :
    Integrable (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹) volume := by
  have hpos : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹) (Set.Ioi 0) volume := by
    refine integrable_Ioi_inv_sq.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
  have hpos_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hpos
  have hneg_ind : Integrable ((Set.Iio (0 : ℝ)).indicator (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹)) volume := by
    have h1 := hpos_ind.comp_neg
    have hrew : (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => ((1 + |x|) ^ (2 : ℕ))⁻¹) (-t)) =
        (Set.Iio (0 : ℝ)).indicator (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹) := by
      ext t
      by_cases ht : t < 0
      · have hnt : (0 : ℝ) < -t := by linarith
        simp [Set.indicator_of_mem, Set.mem_Ioi, Set.mem_Iio, ht, hnt, abs_neg]
      · have hnt : ¬ ((0 : ℝ) < -t) := by linarith
        simp [Set.indicator_of_notMem, Set.mem_Ioi, Set.mem_Iio, ht, hnt]
    rwa [hrew] at h1
  have hneg_Iio : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹) (Set.Iio 0) volume :=
    (integrable_indicator_iff measurableSet_Iio).mp hneg_ind
  have hneg : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹) (Set.Iic 0) volume :=
    hneg_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hunion := hneg.union hpos
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

private lemma integral_abs_inv_sq :
    (∫ t : ℝ, ((1 + |t|) ^ (2 : ℕ))⁻¹) = 2 := by
  have hpos_int : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹) (Set.Ioi 0) volume :=
    integrable_abs_inv_sq.integrableOn
  have hneg_int : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹) (Set.Iic 0) volume :=
    integrable_abs_inv_sq.integrableOn
  have hsplit : (∫ t : ℝ, ((1 + |t|) ^ (2 : ℕ))⁻¹) =
      (∫ t in Set.Iic (0 : ℝ), ((1 + |t|) ^ (2 : ℕ))⁻¹) +
      (∫ t in Set.Ioi (0 : ℝ), ((1 + |t|) ^ (2 : ℕ))⁻¹) := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 => by
          have h1 := Set.mem_Iic.mp ht1; have h2 := Set.mem_Ioi.mp ht2; linarith)
        measurableSet_Ioi hneg_int hpos_int,
      Set.Iic_union_Ioi, setIntegral_univ]
  have hpos_val : (∫ t in Set.Ioi (0 : ℝ), ((1 + |t|) ^ (2 : ℕ))⁻¹) = 1 := by
    have hcongr : (∫ t in Set.Ioi (0 : ℝ), ((1 + |t|) ^ (2 : ℕ))⁻¹) =
        ∫ t in Set.Ioi (0 : ℝ), ((1 + t) ^ (2 : ℕ))⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    rw [hcongr, integral_Ioi_inv_sq]
  have hneg_val : (∫ t in Set.Iic (0 : ℝ), ((1 + |t|) ^ (2 : ℕ))⁻¹) = 1 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Iio]
    have hneg_eq := MeasureTheory.integral_neg_eq_self
      ((Set.Iio (0 : ℝ)).indicator (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹)) volume
    have hrew : (fun t : ℝ => (Set.Iio (0 : ℝ)).indicator (fun x : ℝ => ((1 + |x|) ^ (2 : ℕ))⁻¹) (-t)) =
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹) := by
      ext t
      by_cases ht : (0 : ℝ) < t
      · have hnt : -t < 0 := by linarith
        simp [Set.indicator_of_mem, Set.mem_Ioi, Set.mem_Iio, ht, hnt, abs_neg]
      · have hnt : ¬ (-t < 0) := by linarith
        simp [Set.indicator_of_notMem, Set.mem_Ioi, Set.mem_Iio, ht, hnt]
    rw [← hneg_eq, hrew, integral_indicator measurableSet_Ioi, hpos_val]
  rw [hsplit, hneg_val, hpos_val]; norm_num

end P053Aux

theorem Conjectures.TriangleLogSaving.P053 : (∀ (σ A C0 CW : ℝ) (Lderiv MW : ℂ → ℂ),
  0 < σ → σ < 1 / 2 → 0 ≤ A → 0 ≤ C0 → 0 ≤ CW →
  (∀ t : ℝ, ‖Lderiv ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ C0 * Real.rpow (1 + |t|) A) →
  (∀ t : ℝ, ‖MW ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ CW * Real.rpow (1 + |t|) (-(A + 2))) →
  ∀ X : ℝ, 1 ≤ X →
    let f : ℝ → ℂ := fun t =>
      Lderiv ((σ : ℂ) + Complex.I * (t : ℂ)) *
        MW ((σ : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (Real.log X : ℂ))
    MeasureTheory.Integrable f MeasureTheory.volume →
    ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, f t‖
      ≤ (C0 * CW / Real.pi) * Real.rpow X σ) := by
  intro σ A C0 CW Lderiv MW hσ _hσ2 _hA hC0 hCW hL hM X hX f hf_int
  have hX_pos : 0 < X := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpt : ∀ t : ℝ, ‖f t‖ ≤ (C0 * CW * Real.rpow X σ) * ((1 + |t|) ^ (2 : ℕ))⁻¹ := by
    intro t
    dsimp only [f]
    rw [norm_mul, norm_mul]
    have hexp_norm : ‖Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (Real.log X : ℂ))‖ =
        Real.rpow X σ := by
      rw [Complex.norm_exp]
      change Real.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (Real.log X : ℂ)).re = X ^ σ
      rw [Real.rpow_def_of_pos hX_pos]
      congr 1
      simp only [add_mul, mul_assoc, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hexp_norm]
    have hbase_pos : 0 < 1 + |t| := by positivity
    have hprod_rpow : Real.rpow (1 + |t|) A * Real.rpow (1 + |t|) (-(A + 2)) =
        ((1 + |t|) ^ (2 : ℕ))⁻¹ := by
      change (1 + |t|) ^ A * (1 + |t|) ^ (-(A + 2)) = ((1 + |t|) ^ (2 : ℕ))⁻¹
      rw [← Real.rpow_add hbase_pos]
      have harg : A + -(A + 2) = -((2 : ℕ) : ℝ) := by norm_num
      rw [harg, Real.rpow_neg hbase_pos.le, Real.rpow_natCast]
    have hLM : ‖Lderiv ((σ : ℂ) + Complex.I * (t : ℂ))‖ * ‖MW ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
        (C0 * CW) * ((1 + |t|) ^ (2 : ℕ))⁻¹ := by
      have h1 := mul_le_mul (hL t) (hM t) (norm_nonneg _) (mul_nonneg hC0 (Real.rpow_nonneg hbase_pos.le _))
      have h2 : C0 * Real.rpow (1 + |t|) A * (CW * Real.rpow (1 + |t|) (-(A + 2))) =
          (C0 * CW) * (Real.rpow (1 + |t|) A * Real.rpow (1 + |t|) (-(A + 2))) := by ring
      rw [h2, hprod_rpow] at h1
      exact h1
    have hmul : ‖Lderiv ((σ : ℂ) + Complex.I * (t : ℂ))‖ * ‖MW ((σ : ℂ) + Complex.I * (t : ℂ))‖ *
        Real.rpow X σ ≤ (C0 * CW) * ((1 + |t|) ^ (2 : ℕ))⁻¹ * Real.rpow X σ :=
      mul_le_mul_of_nonneg_right hLM (Real.rpow_nonneg hX_pos.le σ)
    have hrearr : (C0 * CW) * ((1 + |t|) ^ (2 : ℕ))⁻¹ * Real.rpow X σ =
        (C0 * CW * Real.rpow X σ) * ((1 + |t|) ^ (2 : ℕ))⁻¹ := by ring
    exact hmul.trans_eq hrearr
  have hnorm_int : ‖∫ t : ℝ, f t‖ ≤ 2 * (C0 * CW * Real.rpow X σ) := by
    have h1 : ‖∫ t : ℝ, f t‖ ≤ ∫ t : ℝ, ‖f t‖ := norm_integral_le_integral_norm f
    have h2 : (∫ t : ℝ, ‖f t‖) ≤ ∫ t : ℝ, (C0 * CW * Real.rpow X σ) * ((1 + |t|) ^ (2 : ℕ))⁻¹ :=
      integral_mono hf_int.norm (P053Aux.integrable_abs_inv_sq.const_mul _) hpt
    rw [integral_const_mul, P053Aux.integral_abs_inv_sq] at h2
    linarith
  rw [norm_mul]
  have hcoef : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [one_div, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
  rw [hcoef]
  have hmul := mul_le_mul_of_nonneg_left hnorm_int (by positivity : 0 ≤ 1 / (2 * Real.pi))
  have hsimp : 1 / (2 * Real.pi) * (2 * (C0 * CW * Real.rpow X σ)) =
      (C0 * CW / Real.pi) * Real.rpow X σ := by
    field_simp [hpi_pos.ne']
  linarith
