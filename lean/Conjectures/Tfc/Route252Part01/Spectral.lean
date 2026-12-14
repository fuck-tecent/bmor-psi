import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

namespace Route252Helpers

abbrev ISet : Set ℝ := Set.Icc (-1 : ℝ) 1

abbrev FieldT := ContinuousMap ISet ℝ

noncomputable abbrev mu : Measure ISet :=
  ((MeasureTheory.volume : Measure ℝ).comap (Subtype.val : ISet → ℝ)).withDensity
    (fun t => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2)))

noncomputable abbrev vFun : ISet → ℝ := fun t => (1 + t.val) / 2

noncomputable abbrev UFun (l : ℕ) (t : ISet) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val

noncomputable abbrev cfFun (W : ISet → ℝ) (l : ℕ) : ℝ :=
  ∫ t, W t * UFun l t ∂mu

noncomputable abbrev wFun : ℝ → ℝ :=
  Function.invFun (fun s : ℝ => s + s ^ 5)

noncomputable abbrev bOfV (v : ℝ) : ℝ :=
  if v = 1 then 3 else min 3 ((12 / 25 : ℝ) * v / (1 - v))

noncomputable abbrev srcFun (t : ISet) (s : ℝ) : ℝ :=
  let z := vFun t * s
  let b := bOfV (vFun t)
  let c := max (-b) (min b z)
  let y := wFun c
  if vFun t = 0 then 0 else 5 / (vFun t) ^ 2 * (y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c))

noncomputable abbrev nsFun (W : FieldT) (t : ISet) : ℝ :=
  srcFun t (W t)

noncomputable def cosI (θ : ℝ) : ISet :=
  ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

lemma continuous_cosI : Continuous cosI :=
  Continuous.subtype_mk Real.continuous_cos _

/-! ### Section 1: Semicircle Measure and Chebyshev U Orthonormality -/

lemma integral_mu_eq (f : ISet → ℝ) (hf : Continuous f) :
    ∫ t, f t ∂mu =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (cosI θ) * (Real.sin θ) ^ 2 := by
  have hmeas_dens : Measurable (fun t : ISet =>
      ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2))) := by
    fun_prop
  have hlt : ∀ᵐ t ∂((volume : Measure ℝ).comap (Subtype.val : ISet → ℝ)),
      ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2)) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  dsimp only [mu]
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_dens hlt]
  let g : ℝ → ℝ := fun x =>
    if hx : x ∈ ISet then
      ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) * f ⟨x, hx⟩
    else 0
  have hg_sub : ∀ t : ISet,
      (ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2))).toReal • f t = g t.val := by
    intro t
    have hnn : 0 ≤ (2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2) := by positivity
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    dsimp only [g]
    rw [dif_pos t.property]
  simp_rw [hg_sub]
  have hmap := (MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))).integral_map
    (μ := (volume : Measure ℝ).comap (Subtype.val : ISet → ℝ)) (g := g)
  rw [map_comap_subtype_coe measurableSet_Icc] at hmap
  rw [← hmap]
  have hIoc : ∫ x in Set.Icc (-1 : ℝ) 1, g x = ∫ x in Set.Ioc (-1 : ℝ) 1, g x :=
    setIntegral_congr_set Ioc_ae_eq_Icc.symm
  rw [hIoc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hg_cont : ContinuousOn g (Real.cos '' Set.uIcc (0 : ℝ) Real.pi) := by
    have himg : Real.cos '' Set.uIcc (0 : ℝ) Real.pi ⊆ ISet := by
      rintro _ ⟨θ, _, rfl⟩
      exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    refine ContinuousOn.mono ?_ himg
    intro x hx
    have hsub : ContinuousWithinAt (fun y : ℝ =>
        ((2 / Real.pi) * Real.sqrt (1 - y ^ 2)) *
          f ⟨max (-1) (min 1 y), by simp [max_le_iff, le_max_iff]⟩) ISet x := by
      have h1 : Continuous (fun y : ℝ => (2 / Real.pi) * Real.sqrt (1 - y ^ 2)) := by fun_prop
      have h2 : Continuous (fun y : ℝ => (⟨max (-1) (min 1 y), by
          simp [max_le_iff, le_max_iff]⟩ : ISet)) :=
        Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
      exact (h1.mul (hf.comp h2)).continuousWithinAt
    refine hsub.congr (fun y hy => ?_) ?_
    · have hclamp : max (-1 : ℝ) (min 1 y) = y := by
        rw [min_eq_right hy.2, max_eq_right hy.1]
      simp only [g, dif_pos hy]
      congr 2
      exact Subtype.ext hclamp.symm
    · have hclamp : max (-1 : ℝ) (min 1 x) = x := by
        rw [min_eq_right hx.2, max_eq_right hx.1]
      simp only [g, dif_pos hx]
      congr 2
      exact Subtype.ext hclamp.symm
  have hsub := intervalIntegral.integral_comp_mul_deriv''
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := g)
    Real.continuous_cos.continuousOn
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    Real.continuous_sin.neg.continuousOn hg_cont
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have h1 : ∫ x in (-1 : ℝ)..1, g x = -(∫ θ in (0 : ℝ)..Real.pi, (g ∘ Real.cos) θ * -Real.sin θ) := by
    linarith
  rw [h1, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun θ hθ => ?_)
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hsqrt : Real.sqrt (1 - (Real.cos θ) ^ 2) = Real.sin θ := by
    have hcs : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hcs]
    exact Real.sqrt_sq hsin_nn
  have hmem : Real.cos θ ∈ ISet := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  simp only [Function.comp_apply, g, dif_pos hmem, hsqrt]
  change -((2 / Real.pi) * Real.sin θ * f (cosI θ) * -Real.sin θ) =
    (2 / Real.pi) * (f (cosI θ) * (Real.sin θ) ^ 2)
  ring

lemma mu_univ_eq_one : ∫ _ : ISet, (1 : ℝ) ∂mu = 1 := by
  rw [integral_mu_eq (fun _ => 1) continuous_const]
  simp only [one_mul, integral_sin_sq, Real.sin_zero, Real.sin_pi]
  field_simp [Real.pi_ne_zero]
  ring

lemma integrable_mu_of_continuous {f : ISet → ℝ} (hf : Continuous f) :
    Integrable f mu := by
  have hfin : IsFiniteMeasure mu := by
    constructor
    dsimp only [mu]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∀ t : ISet, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2)) ≤
        ENNReal.ofReal (2 / Real.pi) := by
      intro t
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : 1 - (t.val) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t.val]
      have hrt : Real.sqrt (1 - (t.val) ^ 2) ≤ 1 := by
        calc Real.sqrt (1 - (t.val) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
          _ = 1 := Real.sqrt_one
      nlinarith [div_pos zero_lt_two Real.pi_pos]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_const]
    have hvol : ((volume : Measure ℝ).comap (Subtype.val : ISet → ℝ)) Set.univ < ∞ := by
      rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe]
      change volume (Set.Icc (-1 : ℝ) 1) < ∞
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma U_cos_mul_sin (l : ℕ) (θ : ℝ) :
    UFun l (cosI θ) * Real.sin θ = Real.sin (((l : ℝ) + 1) * θ) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 =>
      simp [UFun, cosI, Polynomial.Chebyshev.U_zero]
    | 1 =>
      simp only [UFun, cosI, Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      have : (1 + 1 : ℝ) * θ = 2 * θ := by ring
      rw [this, Real.sin_two_mul]
      ring
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hrec : Polynomial.Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (n : ℤ) := by
        have hz : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
        have hz1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
        rw [hz, hz1]
        exact Polynomial.Chebyshev.U_add_two ℝ (n : ℤ)
      dsimp only [UFun, cosI] at h1 h0 ⊢
      rw [hrec]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      calc
        (2 * Real.cos θ * (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval (Real.cos θ) -
            (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ)) * Real.sin θ
          = 2 * Real.cos θ * ((Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval (Real.cos θ) *
              Real.sin θ) -
            ((Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ) * Real.sin θ) := by ring
        _ = 2 * Real.cos θ * Real.sin ((((n + 1 : ℕ) : ℝ) + 1) * θ) -
            Real.sin (((n : ℝ) + 1) * θ) := by rw [h1, h0]
        _ = Real.sin ((((n + 2 : ℕ) : ℝ) + 1) * θ) := by
            have ha : (((n + 2 : ℕ) : ℝ) + 1) * θ = ((((n + 1 : ℕ) : ℝ) + 1) * θ) + θ := by
              push_cast; ring
            have hb : (((n : ℝ) + 1) * θ) = ((((n + 1 : ℕ) : ℝ) + 1) * θ) - θ := by
              push_cast; ring
            rw [ha, hb, Real.sin_add, Real.sin_sub]
            ring

lemma abs_sin_nat_mul_le (k : ℕ) (θ : ℝ) :
    |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * |Real.sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    rw [h, Real.sin_add]
    have h1 : |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ| ≤
        |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| :=
      abs_add_le _ _
    have h2 : |Real.sin ((k : ℝ) * θ) * Real.cos θ| ≤ |Real.sin ((k : ℝ) * θ)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    have h3 : |Real.cos ((k : ℝ) * θ) * Real.sin θ| ≤ |Real.sin θ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    push_cast
    linarith

lemma abs_U_le (l : ℕ) (t : ISet) : |UFun l t| ≤ (l : ℝ) + 1 := by
  by_cases h1 : t.val = 1
  · have : UFun l t = (l : ℝ) + 1 := by
      dsimp only [UFun]
      rw [h1, Polynomial.Chebyshev.U_eval_one]
      push_cast; ring
    rw [this, abs_of_pos (by positivity)]
  · by_cases hm1 : t.val = -1
    · have : UFun l t = ((l : ℤ).negOnePow : ℝ) * ((l : ℝ) + 1) := by
        dsimp only [UFun]
        rw [hm1, Polynomial.Chebyshev.U_eval_neg_one]
        push_cast; ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (l : ℝ) + 1)]
      have hnp : |(((l : ℤ).negOnePow : ℤ) : ℝ)| = (1 : ℝ) := by
        rcases Int.even_or_odd (l : ℤ) with h | h
        · rw [Int.negOnePow_even _ h]; simp
        · rw [Int.negOnePow_odd _ h]; simp
      simpa using hnp
    · let θ := Real.arccos t.val
      have hcos : Real.cos θ = t.val := Real.cos_arccos t.property.1 t.property.2
      have hθ0 : 0 < θ := Real.arccos_pos.mpr (lt_of_le_of_ne t.property.2 h1)
      have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr (lt_of_le_of_ne t.property.1 (Ne.symm hm1))
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
      have ht_eq : t = cosI θ := Subtype.ext hcos.symm
      have hprod := U_cos_mul_sin l θ
      rw [← ht_eq] at hprod
      have habs : |UFun l t| * Real.sin θ = |Real.sin (((l : ℝ) + 1) * θ)| := by
        rw [← abs_of_pos hsin_pos, ← abs_mul, hprod]
      have hbd := abs_sin_nat_mul_le (l + 1) θ
      rw [abs_of_pos hsin_pos] at hbd
      push_cast at hbd
      nlinarith

lemma integral_cos_nat_mul (k : ℕ) (hk : 0 < k) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x => Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => (k : ℝ) * x) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have h2 := (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ h1
    simpa [mul_div_cancel_right₀ _ hk_ne] using h2.div_const (k : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [Real.sin_nat_mul_pi]

lemma integral_sin_mul_sin (l m : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      Real.sin (((l : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ) =
      if l = m then 1 else 0 := by
  by_cases hlm : l = m
  · subst hlm
    rw [if_pos rfl]
    have hrew : (fun θ : ℝ => Real.sin (((l : ℝ) + 1) * θ) * Real.sin (((l : ℝ) + 1) * θ)) =
        fun θ => (1 - Real.cos (((2 * (l + 1) : ℕ) : ℝ) * θ)) / 2 := by
      ext θ
      have hcos : Real.cos (((2 * (l + 1) : ℕ) : ℝ) * θ) =
          1 - 2 * (Real.sin (((l : ℝ) + 1) * θ)) ^ 2 := by
        have : ((2 * (l + 1) : ℕ) : ℝ) * θ = 2 * (((l : ℝ) + 1) * θ) := by push_cast; ring
        rw [this, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (((l : ℝ) + 1) * θ)]
      rw [hcos]
      ring
    rw [hrew, intervalIntegral.integral_div,
      intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_cos_nat_mul (2 * (l + 1)) (by omega)]
    simp only [sub_zero, smul_eq_mul, mul_one]
    field_simp [Real.pi_ne_zero]
  · rw [if_neg hlm]
    wlog hlt : l < m generalizing l m
    · have hml : m < l := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hlm)
      simpa [mul_comm] using this m l (Ne.symm hlm) hml
    have hrew : (fun θ : ℝ => Real.sin (((l : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ)) =
        fun θ => (Real.cos (((m - l : ℕ) : ℝ) * θ) - Real.cos (((m + l + 2 : ℕ) : ℝ) * θ)) / 2 := by
      ext θ
      have h1 : ((m - l : ℕ) : ℝ) * θ = ((m : ℝ) + 1) * θ - ((l : ℝ) + 1) * θ := by
        rw [Nat.cast_sub hlt.le]; ring
      have h2 : ((m + l + 2 : ℕ) : ℝ) * θ = ((m : ℝ) + 1) * θ + ((l : ℝ) + 1) * θ := by
        push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    rw [hrew, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_cos_nat_mul (m - l) (by omega), integral_cos_nat_mul (m + l + 2) (by omega)]
    ring

lemma integral_cos_mul_cos (l m : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos (((l : ℝ) + 1) * θ) * Real.cos (((m : ℝ) + 1) * θ) =
      if l = m then 1 else 0 := by
  by_cases hlm : l = m
  · subst hlm
    rw [if_pos rfl]
    have hrew : (fun θ : ℝ => Real.cos (((l : ℝ) + 1) * θ) * Real.cos (((l : ℝ) + 1) * θ)) =
        fun θ => (1 + Real.cos (((2 * (l + 1) : ℕ) : ℝ) * θ)) / 2 := by
      ext θ
      have hcos : Real.cos (((2 * (l + 1) : ℕ) : ℝ) * θ) =
          2 * (Real.cos (((l : ℝ) + 1) * θ)) ^ 2 - 1 := by
        have : ((2 * (l + 1) : ℕ) : ℝ) * θ = 2 * (((l : ℝ) + 1) * θ) := by push_cast; ring
        rw [this, Real.cos_two_mul]
      rw [hcos]
      ring
    rw [hrew, intervalIntegral.integral_div,
      intervalIntegral.integral_add intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_cos_nat_mul (2 * (l + 1)) (by omega)]
    simp only [sub_zero, add_zero, smul_eq_mul, mul_one]
    field_simp [Real.pi_ne_zero]
  · rw [if_neg hlm]
    wlog hlt : l < m generalizing l m
    · have hml : m < l := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hlm)
      simpa [mul_comm] using this m l (Ne.symm hlm) hml
    have hrew : (fun θ : ℝ => Real.cos (((l : ℝ) + 1) * θ) * Real.cos (((m : ℝ) + 1) * θ)) =
        fun θ => (Real.cos (((m - l : ℕ) : ℝ) * θ) + Real.cos (((m + l + 2 : ℕ) : ℝ) * θ)) / 2 := by
      ext θ
      have h1 : ((m - l : ℕ) : ℝ) * θ = ((m : ℝ) + 1) * θ - ((l : ℝ) + 1) * θ := by
        rw [Nat.cast_sub hlt.le]; ring
      have h2 : ((m + l + 2 : ℕ) : ℝ) * θ = ((m : ℝ) + 1) * θ + ((l : ℝ) + 1) * θ := by
        push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    rw [hrew, intervalIntegral.integral_div,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_cos_nat_mul (m - l) (by omega), integral_cos_nat_mul (m + l + 2) (by omega)]
    ring

lemma continuous_U (l : ℕ) : Continuous (UFun l) :=
  ((Polynomial.Chebyshev.U ℝ (l : ℤ)).continuous).comp continuous_subtype_val

lemma cf_U (m l : ℕ) : cfFun (UFun m) l = if l = m then 1 else 0 := by
  dsimp only [cfFun]
  rw [integral_mu_eq (fun t => UFun m t * UFun l t)
    (Continuous.mul (continuous_U m) (continuous_U l))]
  have hcongr : ∀ θ, UFun m (cosI θ) * UFun l (cosI θ) * (Real.sin θ) ^ 2 =
      Real.sin (((l : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ) := by
    intro θ
    calc
      UFun m (cosI θ) * UFun l (cosI θ) * (Real.sin θ) ^ 2
        = (UFun l (cosI θ) * Real.sin θ) * (UFun m (cosI θ) * Real.sin θ) := by ring
      _ = Real.sin (((l : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ) := by
          rw [U_cos_mul_sin l θ, U_cos_mul_sin m θ]
  simp_rw [hcongr]
  exact integral_sin_mul_sin l m

lemma cf_add {f g : ISet → ℝ} (hf : Continuous f) (hg : Continuous g) (l : ℕ) :
    cfFun (fun t => f t + g t) l = cfFun f l + cfFun g l := by
  dsimp only [cfFun]
  have : (fun t => (f t + g t) * UFun l t) = fun t => f t * UFun l t + g t * UFun l t := by
    ext t; ring
  rw [this, integral_add
    (integrable_mu_of_continuous (f := fun t => f t * UFun l t) (hf.mul (continuous_U l)))
    (integrable_mu_of_continuous (f := fun t => g t * UFun l t) (hg.mul (continuous_U l)))]

lemma cf_sub {f g : ISet → ℝ} (hf : Continuous f) (hg : Continuous g) (l : ℕ) :
    cfFun (fun t => f t - g t) l = cfFun f l - cfFun g l := by
  dsimp only [cfFun]
  have : (fun t => (f t - g t) * UFun l t) = fun t => f t * UFun l t - g t * UFun l t := by
    ext t; ring
  rw [this, integral_sub
    (integrable_mu_of_continuous (f := fun t => f t * UFun l t) (hf.mul (continuous_U l)))
    (integrable_mu_of_continuous (f := fun t => g t * UFun l t) (hg.mul (continuous_U l)))]

lemma cf_const_mul {f : ISet → ℝ} (c : ℝ) (l : ℕ) :
    cfFun (fun t => c * f t) l = c * cfFun f l := by
  dsimp only [cfFun]
  have : (fun t => c * f t * UFun l t) = fun t => c * (f t * UFun l t) := by ext t; ring
  rw [this, integral_const_mul]

lemma cf_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (idx : ι → ℕ) (l : ℕ) :
    cfFun (fun t => ∑ i ∈ s, a i * UFun (idx i) t) l =
      ∑ i ∈ s, a i * (if l = idx i then 1 else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cfFun]
  | insert x s hxs ih =>
    have hcont1 : Continuous (fun t => a x * UFun (idx x) t) := continuous_const.mul (continuous_U _)
    have hcont2 : Continuous (fun t => ∑ i ∈ s, a i * UFun (idx i) t) :=
      continuous_finsetSum s (fun i _ => continuous_const.mul (continuous_U _))
    have hfun : (fun t => ∑ i ∈ insert x s, a i * UFun (idx i) t) =
        fun t => a x * UFun (idx x) t + ∑ i ∈ s, a i * UFun (idx i) t := by
      ext t; exact Finset.sum_insert hxs
    rw [hfun, cf_add hcont1 hcont2 l, cf_const_mul, cf_U, ih, Finset.sum_insert hxs]

lemma l2_poly_fin (N : ℕ) (a : Fin (N + 1) → ℝ) :
    ∫ t, (∑ i : Fin (N + 1), a i * UFun i.val t) ^ 2 ∂mu = ∑ i : Fin (N + 1), (a i) ^ 2 := by
  have hcont : Continuous (fun t => ∑ i : Fin (N + 1), a i * UFun i.val t) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_U _))
  have hexp : (fun t => (∑ i : Fin (N + 1), a i * UFun i.val t) ^ 2) =
      fun t => ∑ i : Fin (N + 1), a i * ((∑ j : Fin (N + 1), a j * UFun j.val t) * UFun i.val t) := by
    ext t
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hexp, integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul]
    have hcf : ∫ t, (∑ j : Fin (N + 1), a j * UFun j.val t) * UFun i.val t ∂mu =
        ∑ j : Fin (N + 1), a j * (if i.val = j.val then 1 else 0) :=
      cf_finset_sum Finset.univ a (fun j => j.val) i.val
    rw [hcf]
    have hsum : ∑ j : Fin (N + 1), a j * (if i.val = j.val then 1 else 0) = a i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, sq]
  · intro i _
    exact integrable_mu_of_continuous (continuous_const.mul (hcont.mul (continuous_U _)))

lemma l2_sub_partial_sum (f : ISet → ℝ) (hf : Continuous f) (M : ℕ) :
    ∫ t, (f t - ∑ j ∈ Finset.range M, cfFun f j * UFun j t) ^ 2 ∂mu =
      (∫ t, (f t) ^ 2 ∂mu) - ∑ j ∈ Finset.range M, (cfFun f j) ^ 2 := by
  let P : ISet → ℝ := fun t => ∑ j ∈ Finset.range M, cfFun f j * UFun j t
  have hPcont : Continuous P :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_U j))
  have hexp : (fun t => (f t - P t) ^ 2) = fun t => (f t) ^ 2 - 2 * (f t * P t) + (P t) ^ 2 := by
    ext t; ring
  rw [hexp, integral_add
    (integrable_mu_of_continuous (f := fun t => (f t) ^ 2 - 2 * (f t * P t))
      (by fun_prop))
    (integrable_mu_of_continuous (f := fun t => (P t) ^ 2) (by fun_prop)),
    integral_sub (integrable_mu_of_continuous (f := fun t => (f t) ^ 2) (by fun_prop))
      (integrable_mu_of_continuous (f := fun t => 2 * (f t * P t)) (by fun_prop)),
    integral_const_mul]
  have hcross : ∫ t, f t * P t ∂mu = ∑ j ∈ Finset.range M, (cfFun f j) ^ 2 := by
    have : (fun t => f t * P t) = fun t => ∑ j ∈ Finset.range M, cfFun f j * (f t * UFun j t) := by
      ext t; dsimp only [P]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [integral_const_mul, ← sq]
    · intro j _
      exact integrable_mu_of_continuous (continuous_const.mul (hf.mul (continuous_U j)))
  have hP2 : ∫ t, (P t) ^ 2 ∂mu = ∑ j ∈ Finset.range M, (cfFun f j) ^ 2 := by
    have : (fun t => (P t) ^ 2) =
        fun t => ∑ j ∈ Finset.range M, cfFun f j * (P t * UFun j t) := by
      ext t; dsimp only [P]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [integral_const_mul]
      have hcf := cf_finset_sum (Finset.range M) (cfFun f) (fun k => k) j
      change cfFun f j * cfFun P j = (cfFun f j) ^ 2
      dsimp only [P]
      rw [hcf]
      have hsum : ∑ k ∈ Finset.range M, cfFun f k * (if j = k then 1 else 0) = cfFun f j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hnot; exact absurd hj hnot
      rw [hsum, sq]
    · intro j _
      exact integrable_mu_of_continuous (continuous_const.mul (hPcont.mul (continuous_U j)))
  rw [hcross, hP2]
  ring

lemma bessel_cf (f : ISet → ℝ) (hf : Continuous f) (M : ℕ) :
    ∑ j ∈ Finset.range M, (cfFun f j) ^ 2 ≤ ∫ t, (f t) ^ 2 ∂mu := by
  have hnn : 0 ≤ ∫ t, (f t - ∑ j ∈ Finset.range M, cfFun f j * UFun j t) ^ 2 ∂mu :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [l2_sub_partial_sum f hf M] at hnn
  linarith

lemma bessel_cos {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 Real.pi)
    (hh2 : IntervalIntegrable (fun θ => (h θ) ^ 2) volume 0 Real.pi) (M : ℕ) :
    ∑ j ∈ Finset.range M, ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        h θ * Real.cos (((j : ℝ) + 1) * θ)) ^ 2 ≤
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (h θ) ^ 2 := by
  let a : ℕ → ℝ := fun j =>
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, h θ * Real.cos (((j : ℝ) + 1) * θ)
  let P : ℝ → ℝ := fun θ => ∑ j ∈ Finset.range M, a j * Real.cos (((j : ℝ) + 1) * θ)
  have hPcont : Continuous P := by dsimp only [P]; fun_prop
  have hhc : ∀ j : ℕ, IntervalIntegrable (fun θ => h θ * Real.cos (((j : ℝ) + 1) * θ)) volume 0 Real.pi := by
    intro j
    exact hh.mul_continuousOn (by fun_prop)
  have hP_int : IntervalIntegrable (fun θ => h θ * P θ) volume 0 Real.pi :=
    hh.mul_continuousOn hPcont.continuousOn
  have hP2_int : IntervalIntegrable (fun θ => (P θ) ^ 2) volume 0 Real.pi :=
    (hPcont.pow 2).intervalIntegrable _ _
  have hnn : 0 ≤ (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (h θ - P θ) ^ 2 := by
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ => sq_nonneg _)
  have hexp : ∫ θ in (0 : ℝ)..Real.pi, (h θ - P θ) ^ 2 =
      (∫ θ in (0 : ℝ)..Real.pi, (h θ) ^ 2) - 2 * (∫ θ in (0 : ℝ)..Real.pi, h θ * P θ) +
        (∫ θ in (0 : ℝ)..Real.pi, (P θ) ^ 2) := by
    have hfun : (fun θ => (h θ - P θ) ^ 2) = fun θ => (h θ) ^ 2 - 2 * (h θ * P θ) + (P θ) ^ 2 := by
      ext θ; ring
    rw [hfun, intervalIntegral.integral_add (hh2.sub (hP_int.const_mul 2)) hP2_int,
      intervalIntegral.integral_sub hh2 (hP_int.const_mul 2), intervalIntegral.integral_const_mul]
  have hcross : (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, h θ * P θ =
      ∑ j ∈ Finset.range M, (a j) ^ 2 := by
    have hfun : (fun θ => h θ * P θ) =
        fun θ => ∑ j ∈ Finset.range M, a j * (h θ * Real.cos (((j : ℝ) + 1) * θ)) := by
      ext θ; dsimp only [P]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hfun, intervalIntegral.integral_finsetSum (fun j _ => (hhc j).const_mul (a j)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [intervalIntegral.integral_const_mul]
    dsimp only [a]
    ring
  have hP2 : (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (P θ) ^ 2 =
      ∑ j ∈ Finset.range M, (a j) ^ 2 := by
    have hfun : (fun θ => (P θ) ^ 2) =
        fun θ => ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
          (a j * a k) * (Real.cos (((j : ℝ) + 1) * θ) * Real.cos (((k : ℝ) + 1) * θ)) := by
      ext θ; dsimp only [P]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hfun, intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [intervalIntegral.integral_finsetSum (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
    have hinner : ∑ k ∈ Finset.range M,
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          a j * a k * (Real.cos (((j : ℝ) + 1) * θ) * Real.cos (((k : ℝ) + 1) * θ)) =
        ∑ k ∈ Finset.range M, a j * a k * (if j = k then 1 else 0) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [intervalIntegral.integral_const_mul]
      have hc := integral_cos_mul_cos j k
      calc
        (2 / Real.pi) * (a j * a k * ∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (((j : ℝ) + 1) * θ) * Real.cos (((k : ℝ) + 1) * θ))
          = (a j * a k) * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (((j : ℝ) + 1) * θ) * Real.cos (((k : ℝ) + 1) * θ)) := by ring
        _ = a j * a k * (if j = k then 1 else 0) := by rw [hc]
    rw [hinner, Finset.sum_eq_single j]
    · simp [sq]
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hnot; exact absurd hj hnot
  rw [hexp] at hnn
  have hcomb : (2 / Real.pi) * ((∫ θ in (0 : ℝ)..Real.pi, (h θ) ^ 2) -
      2 * (∫ θ in (0 : ℝ)..Real.pi, h θ * P θ) + ∫ θ in (0 : ℝ)..Real.pi, (P θ) ^ 2) =
      (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (h θ) ^ 2) - ∑ j ∈ Finset.range M, (a j) ^ 2 := by
    linarith [hcross, hP2]
  rw [hcomb] at hnn
  linarith

lemma chebyshev_U_natDegree_and_lead (d : ℕ) :
    (Polynomial.Chebyshev.U ℝ (d : ℤ)).natDegree = d ∧
    (Polynomial.Chebyshev.U ℝ (d : ℤ)).leadingCoeff = (2 : ℝ) ^ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => simp [Polynomial.Chebyshev.U_zero]
    | 1 =>
      rw [Nat.cast_one, Polynomial.Chebyshev.U_one]
      have hdeg : (2 * Polynomial.X : ℝ[X]).natDegree = 1 := by
        simpa using Polynomial.natDegree_C_mul_X (2 : ℝ) (by norm_num)
      have hlead : (2 * Polynomial.X : ℝ[X]).leadingCoeff = 2 := by
        rw [Polynomial.leadingCoeff, hdeg]
        simp
      exact ⟨hdeg, by simpa using hlead⟩
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hrec : Polynomial.Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (n : ℤ) := by
        have hz : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
        have hz1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
        rw [hz, hz1]
        exact Polynomial.Chebyshev.U_add_two ℝ (n : ℤ)
      rw [hrec]
      set q1 := Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)
      set q0 := Polynomial.Chebyshev.U ℝ (n : ℤ)
      have hq1_ne : q1 ≠ 0 := by
        intro h; rw [h, Polynomial.leadingCoeff_zero] at h1; exact (pow_pos zero_lt_two _).ne' h1.2.symm
      have h2X_ne : (2 * Polynomial.X : ℝ[X]) ≠ 0 := by
        intro h
        have := congr_arg (fun p : ℝ[X] => p.coeff 1) h
        simp at this
      have hdeg2X : (2 * Polynomial.X : ℝ[X]).natDegree = 1 := by
        simpa using Polynomial.natDegree_C_mul_X (2 : ℝ) (by norm_num)
      have hlead2X : (2 * Polynomial.X : ℝ[X]).leadingCoeff = 2 := by
        rw [Polynomial.leadingCoeff, hdeg2X]; simp
      have hdeg_mul : (2 * Polynomial.X * q1).natDegree = n + 2 := by
        rw [Polynomial.natDegree_mul h2X_ne hq1_ne, hdeg2X, h1.1]; omega
      have hlead_mul : (2 * Polynomial.X * q1).leadingCoeff = (2 : ℝ) ^ (n + 2) := by
        rw [Polynomial.leadingCoeff_mul, hlead2X, h1.2]; ring
      have hlt : q0.natDegree < (2 * Polynomial.X * q1).natDegree := by omega
      constructor
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg_mul]
      · rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt), hlead_mul]

lemma polynomial_eq_chebyshev_sum (P : ℝ[X]) :
    ∃ (M : ℕ) (a : ℕ → ℝ), ∀ t : ISet,
      P.eval t.val = ∑ j ∈ Finset.range M, a j * UFun j t := by
  suffices ∀ d : ℕ, ∀ P : ℝ[X], P.natDegree ≤ d →
      ∃ a : ℕ → ℝ, ∀ t : ISet, P.eval t.val = ∑ j ∈ Finset.range (d + 1), a j * UFun j t by
    obtain ⟨a, ha⟩ := this P.natDegree P le_rfl
    exact ⟨P.natDegree + 1, a, ha⟩
  intro d
  induction d with
  | zero =>
    intro P hP
    refine ⟨fun j => if j = 0 then P.coeff 0 else 0, ?_⟩
    intro t
    have hPeq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
    rw [hPeq]
    simp [UFun, Polynomial.Chebyshev.U_zero]
  | succ d ih =>
    intro P hP
    let c : ℝ := P.coeff (d + 1) / (2 : ℝ) ^ (d + 1)
    let Q : ℝ[X] := P - Polynomial.C c * Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)
    have hQdeg : Q.natDegree ≤ d := by
      have hU := chebyshev_U_natDegree_and_lead (d + 1)
      by_contra hgt
      push Not at hgt
      have hQ_le : Q.natDegree ≤ d + 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hP ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hU.1)
      have hQ_eq : Q.natDegree = d + 1 := le_antisymm hQ_le (by omega)
      have hcoeff : Q.coeff (d + 1) = 0 := by
        dsimp only [Q]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hUl : (Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)).coeff (d + 1) = (2 : ℝ) ^ (d + 1) := by
          have hdeg : (Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)).natDegree = d + 1 := hU.1
          calc (Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)).coeff (d + 1)
              = (Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)).coeff
                  (Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)).natDegree := by rw [hdeg]
            _ = (Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)).leadingCoeff := rfl
            _ = (2 : ℝ) ^ (d + 1) := hU.2
        rw [hUl]
        dsimp only [c]
        have h2ne : (2 : ℝ) ^ (d + 1) ≠ 0 := (pow_pos zero_lt_two _).ne'
        field_simp [h2ne]
        ring
      have hne : Q.coeff Q.natDegree ≠ 0 := by
        refine Polynomial.leadingCoeff_ne_zero.mpr ?_
        intro h0; rw [h0] at hQ_eq; simp at hQ_eq
      rw [hQ_eq] at hne
      exact hne hcoeff
    obtain ⟨a, ha⟩ := ih Q hQdeg
    refine ⟨fun j => if j = d + 1 then c else a j, ?_⟩
    intro t
    rw [Finset.sum_range_succ]
    have hsum : ∑ j ∈ Finset.range (d + 1), (if j = d + 1 then c else a j) * UFun j t =
        ∑ j ∈ Finset.range (d + 1), a j * UFun j t := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have : j ≠ d + 1 := (Finset.mem_range.mp hj).ne
      simp [this]
    rw [hsum, ← ha t]
    dsimp only [Q, UFun]
    rw [if_pos rfl]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    ring

lemma parseval_field (f : FieldT) :
    Summable (fun l : ℕ => (cfFun f l) ^ 2) ∧
      (∑' l : ℕ, (cfFun f l) ^ 2) = ∫ t, (f t) ^ 2 ∂mu := by
  have hs : Summable (fun l : ℕ => (cfFun f l) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) (bessel_cf f f.continuous)
  refine ⟨hs, ?_⟩
  have hle : (∑' l : ℕ, (cfFun f l) ^ 2) ≤ ∫ t, (f t) ^ 2 ∂mu :=
    hs.tsum_le_of_sum_range_le (bessel_cf f f.continuous)
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  set δ := (∫ t, (f t) ^ 2 ∂mu) - (∑' l : ℕ, (cfFun f l) ^ 2)
  have hδ : 0 < δ := sub_pos.mpr hlt
  set ε := Real.sqrt (δ / 2)
  have hε : 0 < ε := Real.sqrt_pos.mpr (half_pos hδ)
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (-1 : ℝ) 1 f ε hε
  obtain ⟨M, a, ha⟩ := polynomial_eq_chebyshev_sum P
  let Q : ISet → ℝ := fun t => ∑ j ∈ Finset.range M, a j * UFun j t
  let S : ISet → ℝ := fun t => ∑ j ∈ Finset.range M, cfFun f j * UFun j t
  have hQcont : Continuous Q :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_U j))
  have hScont : Continuous S :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_U j))
  have hpt : ∀ t : ISet, (f t - Q t) ^ 2 ≤ ε ^ 2 := by
    intro t
    have hnorm : |P.eval t.val - f t| ≤ ‖P.toContinuousMapOn ISet - f‖ :=
      ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn ISet - f) t
    have hlt' : |f t - Q t| < ε := by
      have : Q t = P.eval t.val := (ha t).symm
      rw [this, abs_sub_comm]
      exact lt_of_le_of_lt hnorm hP
    rw [← sq_abs (f t - Q t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlt'.le 2
  have hint_Q : ∫ t, (f t - Q t) ^ 2 ∂mu ≤ ε ^ 2 := by
    calc
      ∫ t, (f t - Q t) ^ 2 ∂mu ≤ ∫ _ : ISet, ε ^ 2 ∂mu :=
        integral_mono (integrable_mu_of_continuous ((f.continuous.sub hQcont).pow 2))
          (integrable_mu_of_continuous continuous_const) hpt
      _ = ε ^ 2 * ∫ _ : ISet, (1 : ℝ) ∂mu := by
          have : (fun _ : ISet => ε ^ 2) = fun _ => ε ^ 2 * 1 := by ext; ring
          rw [this, integral_const_mul]
      _ = ε ^ 2 := by rw [mu_univ_eq_one, mul_one]
  have horth : ∫ t, (f t - S t) * (S t - Q t) ∂mu = 0 := by
    have hrew : (fun t => (f t - S t) * (S t - Q t)) =
        fun t => ∑ j ∈ Finset.range M, (cfFun f j - a j) * ((f t - S t) * UFun j t) := by
      ext t
      dsimp only [S, Q]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hrew, integral_finsetSum]
    · refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [integral_const_mul]
      have hcf0 : cfFun (fun t => f t - S t) j = 0 := by
        rw [cf_sub f.continuous hScont j]
        have hS := cf_finset_sum (Finset.range M) (cfFun f) (fun k => k) j
        change cfFun f j - cfFun S j = 0
        dsimp only [S]
        rw [hS, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hnot; exact absurd hj hnot
      change (cfFun f j - a j) * cfFun (fun t => f t - S t) j = 0
      rw [hcf0, mul_zero]
    · intro j _
      exact integrable_mu_of_continuous
        (continuous_const.mul ((f.continuous.sub hScont).mul (continuous_U j)))
  have hpyth : ∫ t, (f t - Q t) ^ 2 ∂mu =
      (∫ t, (f t - S t) ^ 2 ∂mu) + ∫ t, (S t - Q t) ^ 2 ∂mu := by
    have hfun : (fun t => (f t - Q t) ^ 2) =
        fun t => (f t - S t) ^ 2 + 2 * ((f t - S t) * (S t - Q t)) + (S t - Q t) ^ 2 := by
      ext t; ring
    rw [hfun, integral_add
      (integrable_mu_of_continuous (f := fun t => (f t - S t) ^ 2 + 2 * ((f t - S t) * (S t - Q t)))
        (by fun_prop))
      (integrable_mu_of_continuous (f := fun t => (S t - Q t) ^ 2) (by fun_prop)),
      integral_add (integrable_mu_of_continuous (f := fun t => (f t - S t) ^ 2) (by fun_prop))
        (integrable_mu_of_continuous (f := fun t => 2 * ((f t - S t) * (S t - Q t))) (by fun_prop)),
      integral_const_mul, horth]
    ring
  have hS_le_Q : ∫ t, (f t - S t) ^ 2 ∂mu ≤ ∫ t, (f t - Q t) ^ 2 ∂mu := by
    rw [hpyth]
    linarith [integral_nonneg (μ := mu) (fun t => sq_nonneg (S t - Q t))]
  have hsum_le : ∑ j ∈ Finset.range M, (cfFun f j) ^ 2 ≤ ∑' l : ℕ, (cfFun f l) ^ 2 :=
    hs.sum_le_tsum (Finset.range M) (fun _ _ => sq_nonneg _)
  have hS_eq := l2_sub_partial_sum f f.continuous M
  have hε2 : ε ^ 2 = δ / 2 := Real.sq_sqrt (half_pos hδ).le
  linarith


/-! ### Section 2: Finite Measure, Lintegral Pullback, and L2 Parseval / Polarization -/

lemma UFun_zero (t : ISet) : UFun 0 t = 1 := by
  dsimp only [UFun]
  simp [Polynomial.Chebyshev.U_zero]

lemma UFun_one (t : ISet) : UFun 1 t = 2 * t.val := by
  dsimp only [UFun]
  simp [Polynomial.Chebyshev.U_one]

lemma continuous_vFun : Continuous vFun :=
  (continuous_const.add continuous_subtype_val).div_const 2

lemma vFun_eq_cheb (t : ISet) :
    vFun t = (1 / 2 : ℝ) * UFun 0 t + (1 / 4 : ℝ) * UFun 1 t := by
  rw [UFun_zero, UFun_one]
  dsimp only [vFun]; ring

instance isFiniteMeasure_mu : IsFiniteMeasure mu := by
  constructor
  dsimp only [mu]
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∀ t : ISet, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2)) ≤
      ENNReal.ofReal (2 / Real.pi) := by
    intro t
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : 1 - (t.val) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t.val]
    have hrt : Real.sqrt (1 - (t.val) ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - (t.val) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
        _ = 1 := Real.sqrt_one
    nlinarith [div_pos zero_lt_two Real.pi_pos]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_const]
  have hvol : ((volume : Measure ℝ).comap (Subtype.val : ISet → ℝ)) Set.univ < ∞ := by
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe]
    change volume (Set.Icc (-1 : ℝ) 1) < ∞
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol

lemma lintegral_mu_eq {f : ISet → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂mu =
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal ((2 / Real.pi) * (Real.sin θ) ^ 2) * f (cosI θ) := by
  have hmeas_dens : Measurable (fun t : ISet =>
      ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2))) := by
    fun_prop
  dsimp only [mu]
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_dens hf]
  let g : ℝ → ℝ≥0∞ := fun x =>
    if hx : x ∈ ISet then
      ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) * f ⟨x, hx⟩
    else 0
  have hg_sub : (fun t : ISet =>
      ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2)) * f t) = fun t => g t.val := by
    ext t
    simp only [g, dif_pos t.property]
  change ∫⁻ t : ISet, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2)) * f t ∂((volume : Measure ℝ).comap (Subtype.val : ISet → ℝ)) = _
  rw [hg_sub]
  have hmap := (MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))).lintegral_map
    (μ := (volume : Measure ℝ).comap (Subtype.val : ISet → ℝ)) (f := g)
  rw [map_comap_subtype_coe measurableSet_Icc] at hmap
  rw [← hmap]
  have hIoo : ∫⁻ x in Set.Icc (-1 : ℝ) 1, g x = ∫⁻ x in Set.Ioo (-1 : ℝ) 1, g x :=
    setLIntegral_congr Ioo_ae_eq_Icc.symm
  rw [hIoo]
  have himg : Real.cos '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (-1 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      exact ⟨by rw [← Real.cos_pi]; exact Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi,
        by rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Real.arccos x, ⟨?_, ?_⟩, Real.cos_arccos h1.le h2.le⟩
      · exact Real.arccos_pos.mpr h2
      · exact Real.arccos_lt_pi.mpr h1
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hmem : Real.cos θ ∈ ISet := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hsqrt : Real.sqrt (1 - (Real.cos θ) ^ 2) = Real.sin θ := by
    have hcs : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hcs, Real.sqrt_sq hsin_pos.le]
  simp only [g, dif_pos hmem, abs_neg, abs_of_pos hsin_pos, hsqrt]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hsin_pos.le]
  congr 1
  congr 1; ring

lemma memLp_two_mu_integrable_mul_U {f : ISet → ℝ} (hf : MemLp f 2 mu) (l : ℕ) :
    Integrable (fun t : ISet => f t * UFun l t) mu := by
  have hf1 : Integrable f mu := hf.integrable one_le_two
  refine (hf1.norm.const_mul ((l : ℝ) + 1)).mono'
    (hf.aestronglyMeasurable.mul (continuous_U l).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left (abs_U_le l t) (abs_nonneg (f t))
  linarith

lemma memLp_two_mu_integrable_sq {f : ISet → ℝ} (hf : MemLp f 2 mu) :
    Integrable (fun t : ISet => (f t) ^ 2) mu := by
  have h2 := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  refine h2.congr (Filter.Eventually.of_forall (fun t => ?_))
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]

lemma memLp_two_mu_integrable_mul {f g : ISet → ℝ} (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
    Integrable (fun t : ISet => f t * g t) mu := by
  have hsq : Integrable (fun t : ISet => (f t) ^ 2 + (g t) ^ 2) mu :=
    (memLp_two_mu_integrable_sq hf).add (memLp_two_mu_integrable_sq hg)
  refine hsq.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f t| - |g t|), sq_abs (f t), sq_abs (g t)]

lemma memLp_of_continuous_mu {f : ISet → ℝ} (hf : Continuous f) : MemLp f 2 mu :=
  MemLp.of_bound hf.aestronglyMeasurable
    (‖(⟨f, hf⟩ : FieldT)‖)
    (Filter.Eventually.of_forall (fun t => ContinuousMap.norm_coe_le_norm (⟨f, hf⟩ : FieldT) t))

lemma l2_sub_partial_sum_memLp {f : ISet → ℝ} (hf : MemLp f 2 mu) (M : ℕ) :
    ∫ t, (f t - ∑ j ∈ Finset.range M, cfFun f j * UFun j t) ^ 2 ∂mu =
      (∫ t, (f t) ^ 2 ∂mu) - ∑ j ∈ Finset.range M, (cfFun f j) ^ 2 := by
  let S : ISet → ℝ := fun t => ∑ j ∈ Finset.range M, cfFun f j * UFun j t
  have hS_cont : Continuous S :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_U j))
  have hS_mem : MemLp S 2 mu := memLp_of_continuous_mu hS_cont
  have hcross : ∫ t, f t * S t ∂mu = ∑ j ∈ Finset.range M, (cfFun f j) ^ 2 := by
    have hrew : (fun t => f t * S t) = fun t => ∑ j ∈ Finset.range M, cfFun f j * (f t * UFun j t) := by
      ext t; dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hrew, integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [integral_const_mul]; change cfFun f j * cfFun f j = (cfFun f j) ^ 2; ring
    · intro j _; exact (memLp_two_mu_integrable_mul_U hf j).const_mul _
  have hSsq : ∫ t, (S t) ^ 2 ∂mu = ∑ j ∈ Finset.range M, (cfFun f j) ^ 2 := by
    have hrew : (fun t => (S t) ^ 2) = fun t => ∑ j ∈ Finset.range M, cfFun f j * (S t * UFun j t) := by
      ext t; dsimp only [S]; rw [sq, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hrew, integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [integral_const_mul]
      have hcfS : ∫ t, S t * UFun j t ∂mu = cfFun f j := by
        change cfFun S j = cfFun f j
        dsimp only [S]
        rw [cf_finset_sum (Finset.range M) (cfFun f) (fun k => k) j, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hnot; exact absurd hj hnot
      rw [hcfS]; ring
    · intro j _; exact integrable_mu_of_continuous (continuous_const.mul (hS_cont.mul (continuous_U j)))
  have hexp : (fun t => (f t - S t) ^ 2) = fun t => ((f t) ^ 2 - 2 * (f t * S t)) + (S t) ^ 2 := by
    ext t; ring
  have hf2 : Integrable (fun t => (f t) ^ 2) mu := memLp_two_mu_integrable_sq hf
  have h2fS : Integrable (fun t => 2 * (f t * S t)) mu := (memLp_two_mu_integrable_mul hf hS_mem).const_mul 2
  have hf2sub : Integrable (fun t => (f t) ^ 2 - 2 * (f t * S t)) mu := hf2.sub h2fS
  have hS2 : Integrable (fun t => (S t) ^ 2) mu := integrable_mu_of_continuous (hS_cont.pow 2)
  rw [hexp, integral_add hf2sub hS2, integral_sub hf2 h2fS, integral_const_mul, hcross, hSsq]
  ring

lemma bessel_memLp {f : ISet → ℝ} (hf : MemLp f 2 mu) (M : ℕ) :
    ∑ j ∈ Finset.range M, (cfFun f j) ^ 2 ≤ ∫ t, (f t) ^ 2 ∂mu := by
  have hnn : 0 ≤ ∫ t, (f t - ∑ j ∈ Finset.range M, cfFun f j * UFun j t) ^ 2 ∂mu :=
    integral_nonneg (fun _ => sq_nonneg _)
  linarith [l2_sub_partial_sum_memLp hf M]

lemma parseval_memLp {f : ISet → ℝ} (hf : MemLp f 2 mu) :
    Summable (fun l : ℕ => (cfFun f l) ^ 2) ∧
      (∑' l : ℕ, (cfFun f l) ^ 2) = ∫ t, (f t) ^ 2 ∂mu := by
  have hs : Summable (fun l : ℕ => (cfFun f l) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) (bessel_memLp hf)
  refine ⟨hs, ?_⟩
  have hle : (∑' l : ℕ, (cfFun f l) ^ 2) ≤ ∫ t, (f t) ^ 2 ∂mu :=
    hs.tsum_le_of_sum_range_le (bessel_memLp hf)
  refine le_antisymm hle ?_
  have hsqrt_le : Real.sqrt (∫ t, (f t) ^ 2 ∂mu) ≤ Real.sqrt (∑' l : ℕ, (cfFun f l) ^ 2) := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hε2_pos : (0 : ℝ) < ε / 2 := half_pos hε
    have hε_ne : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2_pos).ne'
    obtain ⟨g, hgnorm, hg_mem⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) hε_ne
    let gF : FieldT := ⟨g, g.continuous⟩
    have hgF_mem : MemLp (fun t => gF t) 2 mu := hg_mem
    have hdiff_mem : MemLp (fun t => f t - gF t) 2 mu := hf.sub hgF_mem
    have hdiff_sq_le : ∫ t, (f t - gF t) ^ 2 ∂mu ≤ (ε / 2) ^ 2 := by
      have heLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hdiff_mem.aestronglyMeasurable
      have h1 : (∫⁻ t, ‖f t - gF t‖ₑ ^ (2 : ℝ) ∂mu) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (ε / 2) := by
        simpa [Pi.sub_apply, ENNReal.toReal_ofNat] using (heLp.symm.trans_le hgnorm)
      have h2 : ∫⁻ t, ‖f t - gF t‖ₑ ^ (2 : ℝ) ∂mu ≤ ENNReal.ofReal ((ε / 2) ^ 2) := by
        have hpow := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hε2_pos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two] at hpow
        exact hpow
      have h3 : ∫⁻ t, ENNReal.ofReal ((f t - gF t) ^ 2) ∂mu ≤ ENNReal.ofReal ((ε / 2) ^ 2) := by
        refine le_trans (le_of_eq ?_) h2
        refine lintegral_congr (fun t => ?_)
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      have hint := memLp_two_mu_integrable_sq hdiff_mem
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h3
    have htri_L2 : Real.sqrt (∫ t, (f t) ^ 2 ∂mu) ≤
        Real.sqrt (∫ t, (gF t) ^ 2 ∂mu) + Real.sqrt (∫ t, (f t - gF t) ^ 2 ∂mu) := by
      have ha : 0 ≤ ∫ t, (gF t) ^ 2 ∂mu := integral_nonneg (fun _ => sq_nonneg _)
      have hb : 0 ≤ ∫ t, (f t - gF t) ^ 2 ∂mu := integral_nonneg (fun _ => sq_nonneg _)
      have hg2_int : Integrable (fun t => (gF t) ^ 2) mu := memLp_two_mu_integrable_sq hgF_mem
      have hd2_int : Integrable (fun t => (f t - gF t) ^ 2) mu := memLp_two_mu_integrable_sq hdiff_mem
      have hgd_int : Integrable (fun t => gF t * (f t - gF t)) mu := memLp_two_mu_integrable_mul hgF_mem hdiff_mem
      have hcs : ∫ t, gF t * (f t - gF t) ∂mu ≤
          Real.sqrt (∫ t, (gF t) ^ 2 ∂mu) * Real.sqrt (∫ t, (f t - gF t) ^ 2 ∂mu) := by
        by_cases hA0 : ∫ t, (gF t) ^ 2 ∂mu = 0
        · have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg2_int).mp hA0
          have h0 : ∫ t, gF t * (f t - gF t) ∂mu = 0 := by
            rw [integral_congr_ae (by filter_upwards [hae0] with t ht; rw [sq_eq_zero_iff.mp ht, zero_mul]), integral_zero]
          rw [h0, hA0, Real.sqrt_zero, zero_mul]
        · have hApos : 0 < ∫ t, (gF t) ^ 2 ∂mu := lt_of_le_of_ne ha (Ne.symm hA0)
          set c := (∫ t, gF t * (f t - gF t) ∂mu) / ∫ t, (gF t) ^ 2 ∂mu
          have hnn : 0 ≤ ∫ t, ((f t - gF t) - c * gF t) ^ 2 ∂mu := integral_nonneg (fun _ => sq_nonneg _)
          have hexp : (fun t => ((f t - gF t) - c * gF t) ^ 2) =
              fun t => ((f t - gF t) ^ 2 - 2 * c * (gF t * (f t - gF t))) + c ^ 2 * (gF t) ^ 2 := by
            ext t; ring
          have hsub_int : Integrable (fun t => (f t - gF t) ^ 2 - 2 * c * (gF t * (f t - gF t))) mu :=
            hd2_int.sub (hgd_int.const_mul (2 * c))
          rw [hexp, integral_add hsub_int (hg2_int.const_mul (c ^ 2)),
            integral_sub hd2_int (hgd_int.const_mul (2 * c)),
            integral_const_mul, integral_const_mul] at hnn
          have hsq_le : (∫ t, gF t * (f t - gF t) ∂mu) ^ 2 ≤
              (∫ t, (gF t) ^ 2 ∂mu) * (∫ t, (f t - gF t) ^ 2 ∂mu) := by
            have hc_mul : c * ∫ t, (gF t) ^ 2 ∂mu = ∫ t, gF t * (f t - gF t) ∂mu :=
              div_mul_cancel₀ _ hApos.ne'
            have hmul := mul_nonneg hApos.le hnn
            nlinarith [sq_nonneg c]
          have hrhs_sq : (Real.sqrt (∫ t, (gF t) ^ 2 ∂mu) * Real.sqrt (∫ t, (f t - gF t) ^ 2 ∂mu)) ^ 2 =
              (∫ t, (gF t) ^ 2 ∂mu) * (∫ t, (f t - gF t) ^ 2 ∂mu) := by
            rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
          have hprod_nn : 0 ≤ Real.sqrt (∫ t, (gF t) ^ 2 ∂mu) * Real.sqrt (∫ t, (f t - gF t) ^ 2 ∂mu) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          nlinarith
      have hf_eq : ∫ t, (f t) ^ 2 ∂mu =
          (∫ t, (gF t) ^ 2 ∂mu) + 2 * (∫ t, gF t * (f t - gF t) ∂mu) + ∫ t, (f t - gF t) ^ 2 ∂mu := by
        have hrew : (fun t => (f t) ^ 2) = fun t => ((gF t) ^ 2 + 2 * (gF t * (f t - gF t))) + (f t - gF t) ^ 2 := by
          ext t; ring
        have hadd_int : Integrable (fun t => (gF t) ^ 2 + 2 * (gF t * (f t - gF t))) mu :=
          hg2_int.add (hgd_int.const_mul 2)
        rw [hrew, integral_add hadd_int hd2_int, integral_add hg2_int (hgd_int.const_mul 2), integral_const_mul]
      have hsq : ∫ t, (f t) ^ 2 ∂mu ≤
          (Real.sqrt (∫ t, (gF t) ^ 2 ∂mu) + Real.sqrt (∫ t, (f t - gF t) ^ 2 ∂mu)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
        linarith
      exact (Real.sqrt_le_iff).mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩
    have hdiff_summ : Summable (fun l : ℕ => (cfFun (fun t => f t - gF t) l) ^ 2) :=
      summable_of_sum_range_le (fun _ => sq_nonneg _) (bessel_memLp hdiff_mem)
    have hdiff_tsum_le : (∑' l : ℕ, (cfFun (fun t => f t - gF t) l) ^ 2) ≤ (ε / 2) ^ 2 :=
      le_trans (hdiff_summ.tsum_le_of_sum_range_le (bessel_memLp hdiff_mem)) hdiff_sq_le
    obtain ⟨hg_summ, hg_parseval⟩ := parseval_field gF
    have hcf_sub : ∀ l : ℕ, cfFun gF l = cfFun f l - cfFun (fun t => f t - gF t) l := by
      intro l
      dsimp only [cfFun]
      have hrew : (fun t => (f t - gF t) * UFun l t) = fun t => f t * UFun l t - gF t * UFun l t := by
        ext t; ring
      rw [hrew, integral_sub (memLp_two_mu_integrable_mul_U hf l) (memLp_two_mu_integrable_mul_U hgF_mem l)]
      ring
    have htri_l2 : Real.sqrt (∑' l : ℕ, (cfFun gF l) ^ 2) ≤
        Real.sqrt (∑' l : ℕ, (cfFun f l) ^ 2) +
          Real.sqrt (∑' l : ℕ, (cfFun (fun t => f t - gF t) l) ^ 2) := by
      have ha : 0 ≤ ∑' l : ℕ, (cfFun f l) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
      have hb : 0 ≤ ∑' l : ℕ, (cfFun (fun t => f t - gF t) l) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
      refine (Real.sqrt_le_iff).mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      refine hg_summ.tsum_le_of_sum_range_le (fun N => ?_)
      have hfin_cs : (∑ l ∈ Finset.range N, |cfFun f l| * |cfFun (fun t => f t - gF t) l|) ^ 2 ≤
          (∑ l ∈ Finset.range N, (cfFun f l) ^ 2) *
            (∑ l ∈ Finset.range N, (cfFun (fun t => f t - gF t) l) ^ 2) := by
        simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
          (fun l => |cfFun f l|) (fun l => |cfFun (fun t => f t - gF t) l|)
      have hS1 : ∑ l ∈ Finset.range N, (cfFun f l) ^ 2 ≤ ∑' l : ℕ, (cfFun f l) ^ 2 :=
        hs.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
      have hS2 : ∑ l ∈ Finset.range N, (cfFun (fun t => f t - gF t) l) ^ 2 ≤
          ∑' l : ℕ, (cfFun (fun t => f t - gF t) l) ^ 2 :=
        hdiff_summ.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
      have hcs_tsum : ∑ l ∈ Finset.range N, |cfFun f l| * |cfFun (fun t => f t - gF t) l| ≤
          Real.sqrt (∑' l : ℕ, (cfFun f l) ^ 2) *
            Real.sqrt (∑' l : ℕ, (cfFun (fun t => f t - gF t) l) ^ 2) := by
        have hmul_le : (∑ l ∈ Finset.range N, |cfFun f l| * |cfFun (fun t => f t - gF t) l|) ^ 2 ≤
            (Real.sqrt (∑' l : ℕ, (cfFun f l) ^ 2) *
              Real.sqrt (∑' l : ℕ, (cfFun (fun t => f t - gF t) l) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
          exact le_trans hfin_cs (mul_le_mul hS1 hS2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ha)
        have hsum_nn : 0 ≤ ∑ l ∈ Finset.range N, |cfFun f l| * |cfFun (fun t => f t - gF t) l| :=
          Finset.sum_nonneg (fun l _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have hprod_nn : 0 ≤ Real.sqrt (∑' l : ℕ, (cfFun f l) ^ 2) *
            Real.sqrt (∑' l : ℕ, (cfFun (fun t => f t - gF t) l) ^ 2) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith
      have hsum_le : ∑ l ∈ Finset.range N, (cfFun gF l) ^ 2 ≤
          (∑ l ∈ Finset.range N, (cfFun f l) ^ 2) +
            2 * (∑ l ∈ Finset.range N, |cfFun f l| * |cfFun (fun t => f t - gF t) l|) +
            ∑ l ∈ Finset.range N, (cfFun (fun t => f t - gF t) l) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun l _ => ?_)
        rw [hcf_sub l]
        have h1 : -(cfFun f l * cfFun (fun t => f t - gF t) l) ≤ |cfFun f l| * |cfFun (fun t => f t - gF t) l| := by
          rw [← abs_mul]; exact neg_le_abs _
        nlinarith
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      linarith
    have hr1 : Real.sqrt (∫ t, (f t - gF t) ^ 2 ∂mu) ≤ ε / 2 :=
      (Real.sqrt_le_iff).mpr ⟨hε2_pos.le, hdiff_sq_le⟩
    have hr2 : Real.sqrt (∑' l : ℕ, (cfFun (fun t => f t - gF t) l) ^ 2) ≤ ε / 2 :=
      (Real.sqrt_le_iff).mpr ⟨hε2_pos.le, hdiff_tsum_le⟩
    rw [← hg_parseval] at htri_L2
    linarith
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))] at h1
  exact h1

lemma polarization_memLp {f g : ISet → ℝ} (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
    Summable (fun l : ℕ => cfFun f l * cfFun g l) ∧
      (∑' l : ℕ, cfFun f l * cfFun g l) = ∫ t, f t * g t ∂mu := by
  have hadd : MemLp (fun t => f t + g t) 2 mu := hf.add hg
  have hsub : MemLp (fun t => f t - g t) 2 mu := hf.sub hg
  obtain ⟨hp_s, hp_eq⟩ := parseval_memLp hadd
  obtain ⟨hm_s, hm_eq⟩ := parseval_memLp hsub
  have hcf_add : ∀ l : ℕ, cfFun (fun t => f t + g t) l = cfFun f l + cfFun g l := fun l => by
    dsimp only [cfFun]
    have : (fun t => (f t + g t) * UFun l t) = fun t => f t * UFun l t + g t * UFun l t := by ext t; ring
    rw [this, integral_add (memLp_two_mu_integrable_mul_U hf l) (memLp_two_mu_integrable_mul_U hg l)]
  have hcf_sub : ∀ l : ℕ, cfFun (fun t => f t - g t) l = cfFun f l - cfFun g l := fun l => by
    dsimp only [cfFun]
    have : (fun t => (f t - g t) * UFun l t) = fun t => f t * UFun l t - g t * UFun l t := by ext t; ring
    rw [this, integral_sub (memLp_two_mu_integrable_mul_U hf l) (memLp_two_mu_integrable_mul_U hg l)]
  have hterm : (fun l : ℕ => cfFun f l * cfFun g l) =
      fun l => (1 / 4 : ℝ) * ((cfFun (fun t => f t + g t) l) ^ 2 - (cfFun (fun t => f t - g t) l) ^ 2) := by
    ext l; rw [hcf_add l, hcf_sub l]; ring
  have hs : Summable (fun l : ℕ => cfFun f l * cfFun g l) := by
    rw [hterm]
    exact (hp_s.sub hm_s).mul_left (1 / 4 : ℝ)
  refine ⟨hs, ?_⟩
  rw [hterm, tsum_mul_left, hp_s.tsum_sub hm_s, hp_eq, hm_eq]
  rw [← integral_sub (memLp_two_mu_integrable_sq hadd) (memLp_two_mu_integrable_sq hsub),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => by ring))

end Route252Helpers
