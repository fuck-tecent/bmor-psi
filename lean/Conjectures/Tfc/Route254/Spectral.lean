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
import Mathlib.Topology.MetricSpace.Contracting

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

namespace Route254Helpers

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

/-! ### Section 2: Properties of w and src (Global Lipschitz Constant L = 6) -/

lemma g_strictMono : StrictMono (fun s : ℝ => s + s ^ 5) := by
  intro a b hab
  have h5 : a ^ 5 < b ^ 5 := Odd.strictMono_pow (by decide : Odd 5) hab
  linarith

lemma g_surj : Function.Surjective (fun s : ℝ => s + s ^ 5) := by
  intro c
  have hcont : Continuous (fun s : ℝ => s + s ^ 5) := by fun_prop
  let M : ℝ := |c| + 1
  have hlo : (-M) + (-M) ^ 5 ≤ c := by
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have h5 : 0 ≤ M ^ 5 := pow_nonneg hM 5
    have hneg : (-M) ^ 5 = -(M ^ 5) := by ring
    rw [hneg]
    linarith [neg_abs_le c]
  have hhi : c ≤ M + M ^ 5 := by
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have h5 : 0 ≤ M ^ 5 := pow_nonneg hM 5
    linarith [le_abs_self c]
  have hivt := intermediate_value_Icc (by dsimp only [M]; linarith [abs_nonneg c] : -M ≤ M)
    hcont.continuousOn
  obtain ⟨y, _, hy⟩ := hivt ⟨hlo, hhi⟩
  exact ⟨y, hy⟩

lemma w_spec (c : ℝ) : wFun c + (wFun c) ^ 5 = c :=
  Function.invFun_eq (g_surj c)

lemma w_g (y : ℝ) : wFun (y + y ^ 5) = y :=
  g_strictMono.injective (w_spec (y + y ^ 5))

lemma w_zero : wFun 0 = 0 := by
  simpa using w_g 0

lemma w_neg (c : ℝ) : wFun (-c) = -wFun c := by
  refine g_strictMono.injective ?_
  rw [w_spec (-c)]
  have h := w_spec c
  linarith [show (-wFun c) ^ 5 = -(wFun c) ^ 5 by ring]

lemma w_strictMono : StrictMono wFun := by
  intro a b hab
  by_contra hle
  push Not at hle
  have := g_strictMono.monotone hle
  rw [w_spec a, w_spec b] at this
  linarith

lemma abs_w_le (c : ℝ) : |wFun c| ≤ |c| := by
  have hspec := w_spec c
  rcases le_total 0 (wFun c) with h | h
  · have h5 : 0 ≤ (wFun c) ^ 5 := pow_nonneg h 5
    have hc : 0 ≤ c := by linarith
    rw [abs_of_nonneg h, abs_of_nonneg hc]
    linarith
  · have h5 : (wFun c) ^ 5 ≤ 0 := by
      have : 0 ≤ (-wFun c) ^ 5 := pow_nonneg (by linarith) 5
      linarith [show (-wFun c) ^ 5 = -(wFun c) ^ 5 by ring]
    have hc : c ≤ 0 := by linarith
    rw [abs_of_nonpos h, abs_of_nonpos hc]
    linarith

lemma w_lip (a b : ℝ) : |wFun a - wFun b| ≤ |a - b| := by
  set x := wFun a
  set y := wFun b
  have ha : x + x ^ 5 = a := w_spec a
  have hb : y + y ^ 5 = b := w_spec b
  have hdiff : a - b = (x - y) *
      (1 + x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) := by
    calc a - b = (x + x ^ 5) - (y + y ^ 5) := by rw [ha, hb]
      _ = (x - y) * (1 + x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) := by ring
  have hfac : 1 ≤ 1 + x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 + x * y / 2), sq_nonneg (y ^ 2 + x * y / 2), sq_nonneg (x * y)]
  rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < 1 + x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4)]
  nlinarith [abs_nonneg (x - y)]

lemma continuous_w : Continuous wFun := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (w_lip y x) hy

lemma hasDerivAt_w (c : ℝ) :
    HasDerivAt wFun (1 / (1 + 5 * (wFun c) ^ 4)) c := by
  have hg : HasDerivAt (fun y : ℝ => y + y ^ 5) (1 + 5 * (wFun c) ^ 4) (wFun c) := by
    have h1 := (hasDerivAt_id (wFun c)).add (hasDerivAt_pow 5 (wFun c))
    refine h1.congr_deriv ?_
    norm_num
  have hpos : 0 < 1 + 5 * (wFun c) ^ 4 := by positivity
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun t => (1 / slope (fun y : ℝ => y + y ^ 5) (wFun c) (wFun t)))
      (𝓝[≠] c) (𝓝 (1 / (1 + 5 * (wFun c) ^ 4))) := by
    have hcont_at : Tendsto wFun (𝓝[≠] c) (𝓝[≠] (wFun c)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_w.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      intro heq
      have hne : t ≠ c := ht
      have heq' : wFun t = wFun c := heq
      exact hne (by rw [← w_spec t, ← w_spec c, heq'])
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hg).comp hcont_at
    exact tendsto_const_nhds.div hsl hpos.ne'
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htc : t ≠ c := ht
  have hne : wFun t ≠ wFun c := fun heq => htc (by rw [← w_spec t, ← w_spec c, heq])
  simp only [slope_def_field, w_spec]
  field_simp [sub_ne_zero.mpr htc, sub_ne_zero.mpr hne]

noncomputable def phi (c : ℝ) : ℝ := (wFun c) ^ 3

noncomputable def phi' (c : ℝ) : ℝ :=
  3 * (wFun c) ^ 2 / (1 + 5 * (wFun c) ^ 4)

noncomputable def phi'' (c : ℝ) : ℝ :=
  6 * wFun c * (1 - 5 * (wFun c) ^ 4) / (1 + 5 * (wFun c) ^ 4) ^ 3

lemma hasDerivAt_phi (c : ℝ) : HasDerivAt phi (phi' c) c := by
  have h := (hasDerivAt_w c).pow 3
  refine h.congr_deriv ?_
  dsimp only [phi']
  norm_num
  ring

lemma hasDerivAt_phi' (c : ℝ) : HasDerivAt phi' (phi'' c) c := by
  have hw := hasDerivAt_w c
  have hnum : HasDerivAt (fun x => 3 * (wFun x) ^ 2)
      (3 * (2 * wFun c * (1 / (1 + 5 * (wFun c) ^ 4)))) c := by
    refine ((hw.pow 2).const_mul 3).congr_deriv ?_
    norm_num
  have hden : HasDerivAt (fun x => 1 + 5 * (wFun x) ^ 4)
      (20 * (wFun c) ^ 3 * (1 / (1 + 5 * (wFun c) ^ 4))) c := by
    refine ((hasDerivAt_const c (1 : ℝ)).add ((hw.pow 4).const_mul 5)).congr_deriv ?_
    norm_num; ring
  have hden_ne : 1 + 5 * (wFun c) ^ 4 ≠ 0 := by positivity
  refine (hnum.div hden hden_ne).congr_deriv ?_
  dsimp only [phi'']
  field_simp [hden_ne]
  ring

noncomputable def clampCubic (b z : ℝ) : ℝ :=
  let c := max (-b) (min b z)
  phi c + phi' c * (z - c)

noncomputable def clampCubicDerivB (b z : ℝ) : ℝ :=
  if b < z then phi'' b * (z - b)
  else if z < -b then -(phi'' (-b) * (z + b))
  else 0

noncomputable def clampCubicDerivZ (b z : ℝ) : ℝ :=
  phi' (max (-b) (min b z))

lemma hasDerivAt_clampCubic_z {b z₀ : ℝ} (hb : 0 < b) :
    HasDerivAt (fun z => clampCubic b z) (clampCubicDerivZ b z₀) z₀ := by
  rcases lt_trichotomy z₀ b with hlt | heq | hgt
  · rcases lt_trichotomy z₀ (-b) with hlt2 | heq2 | hgt2
    · have hev : (fun z => clampCubic b z) =ᶠ[𝓝 z₀]
          fun z => phi (-b) + phi' (-b) * (z - (-b)) := by
        filter_upwards [gt_mem_nhds hlt2] with z hz
        have h1 : min b z = z := min_eq_right (by linarith)
        have h2 : max (-b) z = -b := max_eq_left (le_of_lt hz)
        dsimp only [clampCubic]
        rw [h1, h2]
      have hd : HasDerivAt (fun z => phi (-b) + phi' (-b) * (z - (-b))) (phi' (-b)) z₀ := by
        have h1 := ((hasDerivAt_id z₀).sub_const (-b)).const_mul (phi' (-b))
        have h2 := (hasDerivAt_const z₀ (phi (-b))).add h1
        refine h2.congr_deriv (by ring)
      have hcz : clampCubicDerivZ b z₀ = phi' (-b) := by
        dsimp only [clampCubicDerivZ]
        rw [min_eq_right (by linarith), max_eq_left (le_of_lt hlt2)]
      rw [hcz]
      exact hd.congr_of_eventuallyEq hev
    · subst heq2
      have hcz : clampCubicDerivZ b (-b) = phi' (-b) := by
        dsimp only [clampCubicDerivZ]
        rw [min_eq_right (by linarith), max_eq_left le_rfl]
      rw [hcz, hasDerivAt_iff_isLittleO]
      have hphi := hasDerivAt_iff_isLittleO.mp (hasDerivAt_phi (-b))
      rw [Asymptotics.isLittleO_iff] at hphi ⊢
      intro ε hε
      filter_upwards [hphi hε, gt_mem_nhds (show (-b) < b by linarith)] with z hz1 hz2
      rcases le_total z (-b) with hle | hge
      · have h1 : min b z = z := min_eq_right (by linarith)
        have h2 : max (-b) z = -b := max_eq_left hle
        dsimp only [clampCubic]
        rw [h1, h2, min_eq_right (by linarith : -b ≤ b), max_eq_left le_rfl]
        simp only [sub_self, mul_zero, add_zero, smul_eq_mul]
        have : phi (-b) + phi' (-b) * (z - -b) - phi (-b) - (z - -b) * phi' (-b) = 0 := by ring
        rw [this, norm_zero]
        exact mul_nonneg (le_of_lt hε) (norm_nonneg _)
      · have h1 : min b z = z := min_eq_right (le_of_lt hz2)
        have h2 : max (-b) z = z := max_eq_right hge
        dsimp only [clampCubic]
        rw [h1, h2, min_eq_right (by linarith : -b ≤ b), max_eq_left le_rfl]
        simpa [sub_self, mul_zero, add_zero] using hz1
    · have hev : (fun z => clampCubic b z) =ᶠ[𝓝 z₀] phi := by
        filter_upwards [Ioo_mem_nhds hgt2 hlt] with z hz
        dsimp only [clampCubic]
        rw [min_eq_right (le_of_lt hz.2), max_eq_right (le_of_lt hz.1)]
        ring
      have hcz : clampCubicDerivZ b z₀ = phi' z₀ := by
        dsimp only [clampCubicDerivZ]
        rw [min_eq_right (le_of_lt hlt), max_eq_right (le_of_lt hgt2)]
      rw [hcz]
      exact (hasDerivAt_phi z₀).congr_of_eventuallyEq hev
  · subst z₀
    have hcz : clampCubicDerivZ b b = phi' b := by
      dsimp only [clampCubicDerivZ]
      rw [min_self, max_eq_right (by linarith)]
    rw [hcz, hasDerivAt_iff_isLittleO]
    have hphi := hasDerivAt_iff_isLittleO.mp (hasDerivAt_phi b)
    rw [Asymptotics.isLittleO_iff] at hphi ⊢
    intro ε hε
    filter_upwards [hphi hε, lt_mem_nhds (show -b < b by linarith)] with z hz1 hz2
    rcases le_total z b with hle | hge
    · have h1 : min b z = z := min_eq_right hle
      have h2 : max (-b) z = z := max_eq_right (le_of_lt hz2)
      dsimp only [clampCubic]
      rw [h1, h2, min_self, max_eq_right (by linarith : -b ≤ b)]
      simpa [sub_self, mul_zero, add_zero] using hz1
    · have h1 : min b z = b := min_eq_left hge
      have h2 : max (-b) b = b := max_eq_right (by linarith)
      dsimp only [clampCubic]
      rw [h1, h2, min_self, max_eq_right (by linarith : -b ≤ b)]
      simp only [sub_self, mul_zero, add_zero, smul_eq_mul]
      have : phi b + phi' b * (z - b) - phi b - (z - b) * phi' b = 0 := by ring
      rw [this, norm_zero]
      exact mul_nonneg (le_of_lt hε) (norm_nonneg _)
  · have hev : (fun z => clampCubic b z) =ᶠ[𝓝 z₀] fun z => phi b + phi' b * (z - b) := by
      filter_upwards [lt_mem_nhds hgt] with z hz
      dsimp only [clampCubic]
      rw [min_eq_left (le_of_lt hz), max_eq_right (by linarith)]
    have hd : HasDerivAt (fun z => phi b + phi' b * (z - b)) (phi' b) z₀ := by
      have h1 := ((hasDerivAt_id z₀).sub_const b).const_mul (phi' b)
      have h2 := (hasDerivAt_const z₀ (phi b)).add h1
      refine h2.congr_deriv (by ring)
    have hcz : clampCubicDerivZ b z₀ = phi' b := by
      dsimp only [clampCubicDerivZ]
      rw [min_eq_left (le_of_lt hgt), max_eq_right (by linarith)]
    rw [hcz]
    exact hd.congr_of_eventuallyEq hev

lemma hasDerivAt_clampCubic {b z : ℝ → ℝ} {b' z' θ₀ : ℝ}
    (hb : HasDerivAt b b' θ₀) (hz : HasDerivAt z z' θ₀) (hbpos : 0 < b θ₀) :
    HasDerivAt (fun θ => clampCubic (b θ) (z θ))
      (clampCubicDerivB (b θ₀) (z θ₀) * b' + clampCubicDerivZ (b θ₀) (z θ₀) * z') θ₀ := by
  have hbc : ContinuousAt b θ₀ := hb.continuousAt
  have hzc : ContinuousAt z θ₀ := hz.continuousAt
  have hphi'_cont : Continuous phi' :=
    (continuous_const.mul (continuous_w.pow 2)).div
      (continuous_const.add (continuous_const.mul (continuous_w.pow 4))) (fun x => by positivity)
  have hnb : HasDerivAt (fun θ => -b θ) (-b') θ₀ := hb.neg
  have hnbc : ContinuousAt (fun θ => -b θ) θ₀ := hbc.neg
  rcases lt_trichotomy (z θ₀) (b θ₀) with hlt | heq | hgt
  · rcases lt_trichotomy (z θ₀) (-b θ₀) with hlt2 | heq2 | hgt2
    · have hev : (fun θ => clampCubic (b θ) (z θ)) =ᶠ[𝓝 θ₀]
          fun θ => phi (-b θ) + phi' (-b θ) * (z θ - (-b θ)) := by
        have h1 : ∀ᶠ θ in 𝓝 θ₀, z θ < -b θ := hzc.eventually_lt hnbc hlt2
        have h2 : ∀ᶠ θ in 𝓝 θ₀, 0 < b θ := hbc.eventually (lt_mem_nhds hbpos)
        filter_upwards [h1, h2] with θ hθ1 hθ2
        dsimp only [clampCubic]
        rw [min_eq_right (by linarith), max_eq_left (le_of_lt hθ1)]
      have hd1 : HasDerivAt (fun θ => phi (-b θ)) (phi' (-b θ₀) * -b') θ₀ := by
        simpa only [Function.comp_def] using (hasDerivAt_phi (-b θ₀)).comp θ₀ hnb
      have hd2 : HasDerivAt (fun θ => phi' (-b θ)) (phi'' (-b θ₀) * -b') θ₀ := by
        simpa only [Function.comp_def] using (hasDerivAt_phi' (-b θ₀)).comp θ₀ hnb
      have hd3 : HasDerivAt (fun θ => z θ - (-b θ)) (z' - (-b')) θ₀ := hz.sub hnb
      have hd := hd1.add (hd2.mul hd3)
      have hval : clampCubicDerivB (b θ₀) (z θ₀) * b' + clampCubicDerivZ (b θ₀) (z θ₀) * z' =
          phi' (-b θ₀) * -b' + (phi'' (-b θ₀) * -b' * (z θ₀ - -b θ₀) + phi' (-b θ₀) * (z' - -b')) := by
        dsimp only [clampCubicDerivB, clampCubicDerivZ]
        rw [if_neg (not_lt.mpr (le_of_lt hlt)), if_pos hlt2,
          min_eq_right (by linarith), max_eq_left (le_of_lt hlt2)]
        ring
      rw [hval]
      exact hd.congr_of_eventuallyEq hev
    · have hval : clampCubicDerivB (b θ₀) (z θ₀) * b' + clampCubicDerivZ (b θ₀) (z θ₀) * z' =
          phi' (-b θ₀) * z' := by
        dsimp only [clampCubicDerivB, clampCubicDerivZ]
        rw [heq2, if_neg (by linarith), if_neg (lt_irrefl _),
          min_eq_right (by linarith), max_eq_left le_rfl]
        ring
      rw [hval, hasDerivAt_iff_isLittleO]
      have hcc0 : clampCubic (b θ₀) (z θ₀) = phi (-b θ₀) := by
        dsimp only [clampCubic]
        rw [heq2, min_eq_right (by linarith), max_eq_left le_rfl]; ring
      have hDz : HasDerivAt (fun θ => phi (z θ)) (phi' (z θ₀) * z') θ₀ :=
        (hasDerivAt_phi (z θ₀)).comp θ₀ hz
      have hDb : HasDerivAt (fun θ => phi (-b θ)) (phi' (-b θ₀) * (-b')) θ₀ := by
        simpa only [Function.comp_def] using (hasDerivAt_phi (-b θ₀)).comp θ₀ hnb
      have hDz_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hDz)
      have hDb_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hDb)
      have hZb_O : ∀ᶠ θ in 𝓝 θ₀, |z θ - (-b θ)| ≤ (|z'| + |b'| + 1) * |θ - θ₀| := by
        have hz1 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hz) (by norm_num : (0 : ℝ) < 1 / 2)
        have hb1 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hnb) (by norm_num : (0 : ℝ) < 1 / 2)
        filter_upwards [hz1, hb1] with θ h1 h2
        simp only [Real.norm_eq_abs, smul_eq_mul] at h1 h2
        have htri : |z θ - (-b θ)| ≤ |z θ - z θ₀| + |-b θ - (-b θ₀)| := by
          have : z θ - (-b θ) = (z θ - z θ₀) - (-b θ - (-b θ₀)) := by linarith
          rw [this]; exact abs_sub _ _
        have hz_bd : |z θ - z θ₀| ≤ (|z'| + 1 / 2) * |θ - θ₀| := by
          have := abs_sub_abs_le_abs_sub (z θ - z θ₀) ((θ - θ₀) * z')
          rw [abs_mul] at this
          nlinarith [abs_nonneg (θ - θ₀)]
        have hb_bd : |-b θ - (-b θ₀)| ≤ (|b'| + 1 / 2) * |θ - θ₀| := by
          have := abs_sub_abs_le_abs_sub (-b θ - (-b θ₀)) ((θ - θ₀) * (-b'))
          rw [abs_mul, abs_neg] at this
          nlinarith [abs_nonneg (θ - θ₀)]
        linarith
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      set K := |z'| + |b'| + 1
      have hK_pos : 0 < K := by dsimp only [K]; positivity
      have hphic : ∀ᶠ θ in 𝓝 θ₀, |phi' (-b θ) - phi' (-b θ₀)| ≤ ε / (3 * K) := by
        have ht : Tendsto (fun θ => phi' (-b θ)) (𝓝 θ₀) (𝓝 (phi' (-b θ₀))) :=
          hphi'_cont.continuousAt.comp hnbc
        filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / (3 * K)))] with θ hθ
        change dist (phi' (-b θ)) (phi' (-b θ₀)) < ε / (3 * K) at hθ
        rw [Real.dist_eq] at hθ
        exact le_of_lt hθ
      have hlt_b : ∀ᶠ θ in 𝓝 θ₀, z θ < b θ := hzc.eventually_lt hbc hlt
      have hb_pos_ev : ∀ᶠ θ in 𝓝 θ₀, 0 < b θ := hbc.eventually (lt_mem_nhds hbpos)
      filter_upwards [hDz_o hε, hDb_o (by linarith : 0 < ε / 3),
        (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (hz.sub hnb)))
          (by positivity : 0 < ε / (3 * (|phi' (-b θ₀)| + 1))),
        hZb_O, hphic, hlt_b, hb_pos_ev] with θ hDzθ hDbθ hZbm hZbθ hpc hltb hbθ
      simp only [Real.norm_eq_abs, smul_eq_mul, Pi.sub_apply] at hDzθ hDbθ hZbm ⊢
      rcases le_total (z θ) (-b θ) with hle | hge
      · have hcc : clampCubic (b θ) (z θ) = phi (-b θ) + phi' (-b θ) * (z θ - (-b θ)) := by
          dsimp only [clampCubic]
          rw [min_eq_right (by linarith), max_eq_left hle]
        rw [hcc, hcc0]
        have hdecomp : phi (-b θ) + phi' (-b θ) * (z θ - -b θ) - phi (-b θ₀) -
            (θ - θ₀) * (phi' (-b θ₀) * z') =
            (phi (-b θ) - phi (-b θ₀) - (θ - θ₀) * (phi' (-b θ₀) * -b')) +
            phi' (-b θ₀) * ((z θ - -b θ) - (z θ₀ - -b θ₀) - (θ - θ₀) * (z' - -b')) +
            (phi' (-b θ) - phi' (-b θ₀)) * (z θ - -b θ) := by
          rw [heq2]; ring
        rw [hdecomp]
        have ht1 : |phi (-b θ) - phi (-b θ₀) - (θ - θ₀) * (phi' (-b θ₀) * -b')| ≤
            (ε / 3) * |θ - θ₀| := hDbθ
        have ht2 : |phi' (-b θ₀) * ((z θ - -b θ) - (z θ₀ - -b θ₀) - (θ - θ₀) * (z' - -b'))| ≤
            (ε / 3) * |θ - θ₀| := by
          rw [abs_mul]
          calc
            |phi' (-b θ₀)| * |(z θ - -b θ) - (z θ₀ - -b θ₀) - (θ - θ₀) * (z' - -b')|
              ≤ |phi' (-b θ₀)| * (ε / (3 * (|phi' (-b θ₀)| + 1)) * |θ - θ₀|) :=
                mul_le_mul_of_nonneg_left hZbm (abs_nonneg _)
            _ = (|phi' (-b θ₀)| / (|phi' (-b θ₀)| + 1)) * (ε / 3 * |θ - θ₀|) := by
                field_simp [show |phi' (-b θ₀)| + 1 ≠ 0 by positivity]
            _ ≤ 1 * (ε / 3 * |θ - θ₀|) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [div_le_one (by positivity)]; linarith
            _ = (ε / 3) * |θ - θ₀| := one_mul _
        have ht3 : |(phi' (-b θ) - phi' (-b θ₀)) * (z θ - -b θ)| ≤ (ε / 3) * |θ - θ₀| := by
          rw [abs_mul]
          calc
            |phi' (-b θ) - phi' (-b θ₀)| * |z θ - -b θ|
              ≤ (ε / (3 * K)) * (K * |θ - θ₀|) :=
                mul_le_mul hpc hZbθ (abs_nonneg _) (by positivity)
            _ = (ε / 3) * |θ - θ₀| := by field_simp [hK_pos.ne']
        have htri := abs_add_le
          ((phi (-b θ) - phi (-b θ₀) - (θ - θ₀) * (phi' (-b θ₀) * -b')) +
            phi' (-b θ₀) * ((z θ - -b θ) - (z θ₀ - -b θ₀) - (θ - θ₀) * (z' - -b')))
          ((phi' (-b θ) - phi' (-b θ₀)) * (z θ - -b θ))
        have htri2 := abs_add_le
          (phi (-b θ) - phi (-b θ₀) - (θ - θ₀) * (phi' (-b θ₀) * -b'))
          (phi' (-b θ₀) * ((z θ - -b θ) - (z θ₀ - -b θ₀) - (θ - θ₀) * (z' - -b')))
        linarith
      · have hcc : clampCubic (b θ) (z θ) = phi (z θ) := by
          dsimp only [clampCubic]
          rw [min_eq_right (le_of_lt hltb), max_eq_right hge]; ring
        rw [hcc, hcc0, ← heq2]
        exact hDzθ
    · have hev : (fun θ => clampCubic (b θ) (z θ)) =ᶠ[𝓝 θ₀] fun θ => phi (z θ) := by
        have h1 : ∀ᶠ θ in 𝓝 θ₀, -b θ < z θ := hnbc.eventually_lt hzc hgt2
        have h2 : ∀ᶠ θ in 𝓝 θ₀, z θ < b θ := hzc.eventually_lt hbc hlt
        filter_upwards [h1, h2] with θ hθ1 hθ2
        dsimp only [clampCubic]
        rw [min_eq_right (le_of_lt hθ2), max_eq_right (le_of_lt hθ1)]; ring
      have hval : clampCubicDerivB (b θ₀) (z θ₀) * b' + clampCubicDerivZ (b θ₀) (z θ₀) * z' =
          phi' (z θ₀) * z' := by
        dsimp only [clampCubicDerivB, clampCubicDerivZ]
        rw [if_neg (not_lt.mpr (le_of_lt hlt)), if_neg (not_lt.mpr (le_of_lt hgt2)),
          min_eq_right (le_of_lt hlt), max_eq_right (le_of_lt hgt2)]
        ring
      rw [hval]
      exact ((hasDerivAt_phi (z θ₀)).comp θ₀ hz).congr_of_eventuallyEq hev
  · have hval : clampCubicDerivB (b θ₀) (z θ₀) * b' + clampCubicDerivZ (b θ₀) (z θ₀) * z' =
        phi' (b θ₀) * z' := by
      dsimp only [clampCubicDerivB, clampCubicDerivZ]
      rw [heq, if_neg (lt_irrefl _), if_neg (by linarith),
        min_self, max_eq_right (by linarith)]
      ring
    rw [hval, hasDerivAt_iff_isLittleO]
    have hcc0 : clampCubic (b θ₀) (z θ₀) = phi (b θ₀) := by
      dsimp only [clampCubic]
      rw [heq, min_self, max_eq_right (by linarith)]; ring
    have hDz : HasDerivAt (fun θ => phi (z θ)) (phi' (z θ₀) * z') θ₀ :=
      (hasDerivAt_phi (z θ₀)).comp θ₀ hz
    have hDb : HasDerivAt (fun θ => phi (b θ)) (phi' (b θ₀) * b') θ₀ :=
      (hasDerivAt_phi (b θ₀)).comp θ₀ hb
    have hDz_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hDz)
    have hDb_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hDb)
    have hZb_O : ∀ᶠ θ in 𝓝 θ₀, |z θ - b θ| ≤ (|z'| + |b'| + 1) * |θ - θ₀| := by
      have hz1 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hz) (by norm_num : (0 : ℝ) < 1 / 2)
      have hb1 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hb) (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [hz1, hb1] with θ h1 h2
      simp only [Real.norm_eq_abs, smul_eq_mul] at h1 h2
      have htri : |z θ - b θ| ≤ |z θ - z θ₀| + |b θ - b θ₀| := by
        have : z θ - b θ = (z θ - z θ₀) - (b θ - b θ₀) := by linarith
        rw [this]; exact abs_sub _ _
      have hz_bd : |z θ - z θ₀| ≤ (|z'| + 1 / 2) * |θ - θ₀| := by
        have := abs_sub_abs_le_abs_sub (z θ - z θ₀) ((θ - θ₀) * z')
        rw [abs_mul] at this
        nlinarith [abs_nonneg (θ - θ₀)]
      have hb_bd : |b θ - b θ₀| ≤ (|b'| + 1 / 2) * |θ - θ₀| := by
        have := abs_sub_abs_le_abs_sub (b θ - b θ₀) ((θ - θ₀) * b')
        rw [abs_mul] at this
        nlinarith [abs_nonneg (θ - θ₀)]
      linarith
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    set K := |z'| + |b'| + 1
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    have hphic : ∀ᶠ θ in 𝓝 θ₀, |phi' (b θ) - phi' (b θ₀)| ≤ ε / (3 * K) := by
      have ht : Tendsto (fun θ => phi' (b θ)) (𝓝 θ₀) (𝓝 (phi' (b θ₀))) :=
        hphi'_cont.continuousAt.comp hbc
      filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / (3 * K)))] with θ hθ
      change dist (phi' (b θ)) (phi' (b θ₀)) < ε / (3 * K) at hθ
      rw [Real.dist_eq] at hθ
      exact le_of_lt hθ
    have hgt_nb : ∀ᶠ θ in 𝓝 θ₀, -b θ < z θ := hnbc.eventually_lt hzc (by linarith)
    have hb_pos_ev : ∀ᶠ θ in 𝓝 θ₀, 0 < b θ := hbc.eventually (lt_mem_nhds hbpos)
    filter_upwards [hDz_o hε, hDb_o (by linarith : 0 < ε / 3),
      (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (hz.sub hb)))
        (by positivity : 0 < ε / (3 * (|phi' (b θ₀)| + 1))),
      hZb_O, hphic, hgt_nb, hb_pos_ev] with θ hDzθ hDbθ hZbm hZbθ hpc hgtnb hbθ
    simp only [Real.norm_eq_abs, smul_eq_mul, Pi.sub_apply] at hDzθ hDbθ hZbm ⊢
    rcases le_total (z θ) (b θ) with hle | hge
    · have hcc : clampCubic (b θ) (z θ) = phi (z θ) := by
        dsimp only [clampCubic]
        rw [min_eq_right hle, max_eq_right (le_of_lt hgtnb)]; ring
      rw [hcc, hcc0, ← heq]
      exact hDzθ
    · have hcc : clampCubic (b θ) (z θ) = phi (b θ) + phi' (b θ) * (z θ - b θ) := by
        dsimp only [clampCubic]
        rw [min_eq_left hge, max_eq_right (by linarith)]
      rw [hcc, hcc0]
      have hdecomp : phi (b θ) + phi' (b θ) * (z θ - b θ) - phi (b θ₀) -
          (θ - θ₀) * (phi' (b θ₀) * z') =
          (phi (b θ) - phi (b θ₀) - (θ - θ₀) * (phi' (b θ₀) * b')) +
          phi' (b θ₀) * ((z θ - b θ) - (z θ₀ - b θ₀) - (θ - θ₀) * (z' - b')) +
          (phi' (b θ) - phi' (b θ₀)) * (z θ - b θ) := by
        rw [heq]; ring
      rw [hdecomp]
      have ht1 : |phi (b θ) - phi (b θ₀) - (θ - θ₀) * (phi' (b θ₀) * b')| ≤
          (ε / 3) * |θ - θ₀| := hDbθ
      have ht2 : |phi' (b θ₀) * ((z θ - b θ) - (z θ₀ - b θ₀) - (θ - θ₀) * (z' - b'))| ≤
          (ε / 3) * |θ - θ₀| := by
        rw [abs_mul]
        calc
          |phi' (b θ₀)| * |(z θ - b θ) - (z θ₀ - b θ₀) - (θ - θ₀) * (z' - b')|
            ≤ |phi' (b θ₀)| * (ε / (3 * (|phi' (b θ₀)| + 1)) * |θ - θ₀|) :=
              mul_le_mul_of_nonneg_left hZbm (abs_nonneg _)
          _ = (|phi' (b θ₀)| / (|phi' (b θ₀)| + 1)) * (ε / 3 * |θ - θ₀|) := by
              field_simp [show |phi' (b θ₀)| + 1 ≠ 0 by positivity]
          _ ≤ 1 * (ε / 3 * |θ - θ₀|) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [div_le_one (by positivity)]; linarith
          _ = (ε / 3) * |θ - θ₀| := one_mul _
      have ht3 : |(phi' (b θ) - phi' (b θ₀)) * (z θ - b θ)| ≤ (ε / 3) * |θ - θ₀| := by
        rw [abs_mul]
        calc
          |phi' (b θ) - phi' (b θ₀)| * |z θ - b θ|
            ≤ (ε / (3 * K)) * (K * |θ - θ₀|) :=
              mul_le_mul hpc hZbθ (abs_nonneg _) (by positivity)
          _ = (ε / 3) * |θ - θ₀| := by field_simp [hK_pos.ne']
      have htri := abs_add_le
        ((phi (b θ) - phi (b θ₀) - (θ - θ₀) * (phi' (b θ₀) * b')) +
          phi' (b θ₀) * ((z θ - b θ) - (z θ₀ - b θ₀) - (θ - θ₀) * (z' - b')))
        ((phi' (b θ) - phi' (b θ₀)) * (z θ - b θ))
      have htri2 := abs_add_le
        (phi (b θ) - phi (b θ₀) - (θ - θ₀) * (phi' (b θ₀) * b'))
        (phi' (b θ₀) * ((z θ - b θ) - (z θ₀ - b θ₀) - (θ - θ₀) * (z' - b')))
      linarith
  · have hev : (fun θ => clampCubic (b θ) (z θ)) =ᶠ[𝓝 θ₀]
        fun θ => phi (b θ) + phi' (b θ) * (z θ - b θ) := by
      have h1 : ∀ᶠ θ in 𝓝 θ₀, b θ < z θ := hbc.eventually_lt hzc hgt
      have h2 : ∀ᶠ θ in 𝓝 θ₀, 0 < b θ := hbc.eventually (lt_mem_nhds hbpos)
      filter_upwards [h1, h2] with θ hθ1 hθ2
      dsimp only [clampCubic]
      rw [min_eq_left (le_of_lt hθ1), max_eq_right (by linarith)]
    have hd1 : HasDerivAt (fun θ => phi (b θ)) (phi' (b θ₀) * b') θ₀ :=
      (hasDerivAt_phi (b θ₀)).comp θ₀ hb
    have hd2 : HasDerivAt (fun θ => phi' (b θ)) (phi'' (b θ₀) * b') θ₀ :=
      (hasDerivAt_phi' (b θ₀)).comp θ₀ hb
    have hd3 : HasDerivAt (fun θ => z θ - b θ) (z' - b') θ₀ := hz.sub hb
    have hd := hd1.add (hd2.mul hd3)
    have hval : clampCubicDerivB (b θ₀) (z θ₀) * b' + clampCubicDerivZ (b θ₀) (z θ₀) * z' =
        phi' (b θ₀) * b' + (phi'' (b θ₀) * b' * (z θ₀ - b θ₀) + phi' (b θ₀) * (z' - b')) := by
      dsimp only [clampCubicDerivB, clampCubicDerivZ]
      rw [if_pos hgt, min_eq_left (le_of_lt hgt), max_eq_right (by linarith)]
      ring
    rw [hval]
    exact hd.congr_of_eventuallyEq hev

lemma slope_bound_17_3 {v c : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hc : |c| ≤ bOfV v) :
    0 ≤ (15 / v) * ((wFun c) ^ 2 / (1 + 5 * (wFun c) ^ 4)) ∧
      (15 / v) * ((wFun c) ^ 2 / (1 + 5 * (wFun c) ^ 4)) < 17 / 3 := by
  set y : ℝ := wFun c
  set y0 : ℝ := |y|
  have hy0_nn : 0 ≤ y0 := abs_nonneg y
  have hy2 : y ^ 2 = y0 ^ 2 := (sq_abs y).symm
  have hy4 : y ^ 4 = y0 ^ 4 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (y0 ^ 2) ^ 2 := by rw [hy2]
      _ = y0 ^ 4 := by ring
  have hden : 0 < 1 + 5 * y ^ 4 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos hv0 hden)]
  rw [hy2, hy4]
  by_cases hv : 3 / 5 ≤ v
  · have hquad : 0 < 17 * (1 + 5 * y0 ^ 4) - 75 * y0 ^ 2 := by
      have hid : 17 * (1 + 5 * y0 ^ 4) - 75 * y0 ^ 2 =
          85 * (y0 ^ 2 - 15 / 34) ^ 2 + 31 / 68 := by ring
      rw [hid]
      positivity
    have h1 : 45 * y0 ^ 2 < 17 * (3 / 5 : ℝ) * (1 + 5 * y0 ^ 4) := by linarith only [hquad]
    have h2 : 17 * (3 / 5 : ℝ) * (1 + 5 * y0 ^ 4) ≤ 17 * v * (1 + 5 * y0 ^ 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) (by positivity)
    linarith only [h1, h2]
  · push Not at hv
    by_cases hyz : y0 = 0
    · rw [hyz]
      have hpos : (0 : ℝ) < 17 / 3 * (v * (1 + 5 * (0 : ℝ) ^ 4)) := by positivity
      linarith only [hpos]
    · have hy0_pos : 0 < y0 := lt_of_le_of_ne hy0_nn (Ne.symm hyz)
      have hv_ne1 : v ≠ 1 := by linarith only [hv]
      have h1v : 0 < 1 - v := by linarith only [hv]
      have hb_le : bOfV v ≤ (12 / 25 : ℝ) * v / (1 - v) := by
        dsimp only [bOfV]; rw [if_neg hv_ne1]; exact min_le_right _ _
      have hc_eq : |c| = y0 * (1 + y0 ^ 4) := by
        have hgw : y + y ^ 5 = c := w_spec c
        rw [← hgw, show y + y ^ 5 = y * (1 + y ^ 4) by ring, abs_mul,
          abs_of_pos (by positivity : 0 < 1 + y ^ 4), hy4]
      have hcv : |c| * (1 - v) ≤ (12 / 25 : ℝ) * v := by
        have h1 : |c| ≤ (12 / 25 : ℝ) * v / (1 - v) := le_trans hc hb_le
        exact (le_div_iff₀ h1v).mp h1
      have hv_low : 25 * (y0 * (1 + y0 ^ 4)) ≤ (25 * (y0 * (1 + y0 ^ 4)) + 12) * v := by
        rw [hc_eq] at hcv
        linarith only [hcv]
      have hpoly : 9 * y0 * (12 + 25 * y0 + 25 * y0 ^ 5) <
          85 * (1 + y0 ^ 4) * (1 + 5 * y0 ^ 4) := by
        have hid : 85 * (1 + y0 ^ 4) * (1 + 5 * y0 ^ 4) -
            9 * y0 * (12 + 25 * y0 + 25 * y0 ^ 5) =
            425 * (y0 ^ 4 - 9 / 34 * y0 ^ 2) ^ 2 + 15 / 68 * y0 ^ 4 +
            480 * (y0 ^ 2 - 111 / 320) ^ 2 + 108 * (y0 - 1 / 2) ^ 2 + 157 / 640 := by ring
        have hpos : 0 < 425 * (y0 ^ 4 - 9 / 34 * y0 ^ 2) ^ 2 + 15 / 68 * y0 ^ 4 +
            480 * (y0 ^ 2 - 111 / 320) ^ 2 + 108 * (y0 - 1 / 2) ^ 2 + 157 / 640 := by
          positivity
        linarith only [hid, hpos]
      have hfac : 0 < 25 * (y0 * (1 + y0 ^ 4)) + 12 := by positivity
      have hmul1 : 45 * y0 ^ 2 * (25 * (y0 * (1 + y0 ^ 4)) + 12) <
          17 * (25 * (y0 * (1 + y0 ^ 4))) * (1 + 5 * y0 ^ 4) := by
        have heq1 : 45 * y0 ^ 2 * (25 * (y0 * (1 + y0 ^ 4)) + 12) =
            (5 * y0) * (9 * y0 * (12 + 25 * y0 + 25 * y0 ^ 5)) := by ring
        have heq2 : 17 * (25 * (y0 * (1 + y0 ^ 4))) * (1 + 5 * y0 ^ 4) =
            (5 * y0) * (85 * (1 + y0 ^ 4) * (1 + 5 * y0 ^ 4)) := by ring
        rw [heq1, heq2]
        exact mul_lt_mul_of_pos_left hpoly (by positivity)
      have hmul2 : 17 * (25 * (y0 * (1 + y0 ^ 4))) * (1 + 5 * y0 ^ 4) ≤
          17 * ((25 * (y0 * (1 + y0 ^ 4)) + 12) * v) * (1 + 5 * y0 ^ 4) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv_low (by norm_num))
          (by positivity)
      have hcomb : (45 * y0 ^ 2) * (25 * (y0 * (1 + y0 ^ 4)) + 12) <
          (17 * v * (1 + 5 * y0 ^ 4)) * (25 * (y0 * (1 + y0 ^ 4)) + 12) := by
        have hlt := lt_of_lt_of_le hmul1 hmul2
        have hrew : 17 * ((25 * (y0 * (1 + y0 ^ 4)) + 12) * v) * (1 + 5 * y0 ^ 4) =
            (17 * v * (1 + 5 * y0 ^ 4)) * (25 * (y0 * (1 + y0 ^ 4)) + 12) := by ring
        rwa [hrew] at hlt
      have hres : 45 * y0 ^ 2 < 17 * v * (1 + 5 * y0 ^ 4) :=
        lt_of_mul_lt_mul_right hcomb hfac.le
      linarith only [hres]

lemma bOfV_pos {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) : 0 < bOfV v := by
  dsimp only [bOfV]
  split_ifs with h
  · norm_num
  · have : 0 < 1 - v := by linarith [lt_of_le_of_ne hv1 h]
    exact lt_min (by norm_num) (by positivity)

lemma src_zero (t : ISet) : srcFun t 0 = 0 := by
  dsimp only [srcFun]
  split_ifs with h
  · rfl
  · have hv0 : 0 < vFun t := by
      have : 0 ≤ vFun t := by dsimp only [vFun]; linarith [t.property.1]
      exact lt_of_le_of_ne this (Ne.symm h)
    have hv1 : vFun t ≤ 1 := by dsimp only [vFun]; linarith [t.property.2]
    have hb : 0 < bOfV (vFun t) := bOfV_pos hv0 hv1
    simp [min_eq_right hb.le, max_eq_right (by linarith : -bOfV (vFun t) ≤ 0), w_zero]

lemma src_lip (t : ISet) (s₁ s₂ : ℝ) :
    |srcFun t s₁ - srcFun t s₂| ≤ (17 / 3 : ℝ) * |s₁ - s₂| := by
  by_cases hv : vFun t = 0
  · simp [srcFun, hv]
  · have hv0 : 0 < vFun t := by
      have : 0 ≤ vFun t := by dsimp only [vFun]; linarith [t.property.1]
      exact lt_of_le_of_ne this (Ne.symm hv)
    have hv1 : vFun t ≤ 1 := by dsimp only [vFun]; linarith [t.property.2]
    have hb : 0 < bOfV (vFun t) := bOfV_pos hv0 hv1
    have hfun : (fun s => srcFun t s) = fun s => 5 / (vFun t) ^ 2 * clampCubic (bOfV (vFun t)) (vFun t * s) := by
      ext s; simp [srcFun, hv, clampCubic, phi, phi']
    rw [show srcFun t s₁ - srcFun t s₂ =
        (fun s => 5 / (vFun t) ^ 2 * clampCubic (bOfV (vFun t)) (vFun t * s)) s₁ -
        (fun s => 5 / (vFun t) ^ 2 * clampCubic (bOfV (vFun t)) (vFun t * s)) s₂ by
      rw [← hfun]]
    have hderiv : ∀ s ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt (fun s => 5 / (vFun t) ^ 2 * clampCubic (bOfV (vFun t)) (vFun t * s))
          ((15 / vFun t) * (wFun (max (-bOfV (vFun t)) (min (bOfV (vFun t)) (vFun t * s)))) ^ 2 /
            (1 + 5 * (wFun (max (-bOfV (vFun t)) (min (bOfV (vFun t)) (vFun t * s)))) ^ 4))
          Set.univ s := by
      intro s _
      have h1 : HasDerivAt (fun x => vFun t * x) (vFun t) s := by
        simpa using (hasDerivAt_id s).const_mul (vFun t)
      have h2 := ((hasDerivAt_clampCubic_z (b := bOfV (vFun t)) (z₀ := vFun t * s) hb).comp s h1).const_mul
        (5 / (vFun t) ^ 2)
      refine h2.hasDerivWithinAt.congr_deriv ?_
      dsimp only [clampCubicDerivZ, phi']
      field_simp [hv0.ne']
      ring
    have hbd : ∀ s ∈ (Set.univ : Set ℝ),
        ‖(15 / vFun t) * (wFun (max (-bOfV (vFun t)) (min (bOfV (vFun t)) (vFun t * s)))) ^ 2 /
          (1 + 5 * (wFun (max (-bOfV (vFun t)) (min (bOfV (vFun t)) (vFun t * s)))) ^ 4)‖ ≤ 17 / 3 := by
      intro s _
      set c := max (-bOfV (vFun t)) (min (bOfV (vFun t)) (vFun t * s))
      have hc_le : |c| ≤ bOfV (vFun t) := by
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hsb := slope_bound_17_3 hv0 hv1 hc_le
      rw [Real.norm_eq_abs, mul_div_assoc, abs_of_nonneg hsb.1]
      exact hsb.2.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd convex_univ
      (Set.mem_univ s₂) (Set.mem_univ s₁)
    simpa [Real.norm_eq_abs] using hmvt

lemma abs_src_le (t : ISet) (s : ℝ) : |srcFun t s| ≤ (17 / 3 : ℝ) * |s| := by
  simpa [src_zero] using src_lip t s 0

lemma continuous_ns (W : FieldT) : Continuous (nsFun W) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases hv0 : vFun t₀ = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let M := ‖W‖
    have hM : 0 ≤ M := norm_nonneg W
    set δ := min (1 / 2) (ε / (1280 + 960 * M + 1))
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at ht
    rw [Real.dist_eq]
    dsimp only [nsFun]
    rw [show srcFun t₀ (W t₀) = 0 by simp [srcFun, hv0], sub_zero]
    by_cases hvt : vFun t = 0
    · simp [srcFun, hvt, hε]
    · have hv_pos : 0 < vFun t := lt_of_le_of_ne (by dsimp only [vFun]; linarith [t.property.1]) (Ne.symm hvt)
      have hvt_lt : vFun t < δ / 2 := by
        have ht0 : t₀.val = -1 := by dsimp only [vFun] at hv0; linarith
        have : |t.val - (-1)| < δ := by rwa [← ht0]
        dsimp only [vFun]
        have := (abs_lt.mp this).2
        linarith
      have hvt_half : vFun t < 1 / 2 := by linarith [min_le_left (1 / 2) (ε / (1280 + 960 * M + 1))]
      have hv_ne1 : vFun t ≠ 1 := by linarith
      have hb_le : bOfV (vFun t) ≤ 4 * vFun t := by
        dsimp only [bOfV]; rw [if_neg hv_ne1]
        refine le_trans (min_le_right _ _) ?_
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      set b := bOfV (vFun t)
      set z := vFun t * W t
      set c := max (-b) (min b z)
      set y := wFun c
      have hc_le : |c| ≤ b := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [bOfV_pos hv_pos (by linarith)]) (min_le_left _ _)⟩
      have hy_le : |y| ≤ 4 * vFun t := le_trans (abs_w_le c) (le_trans hc_le hb_le)
      have hzc_le : |z - c| ≤ |z| := by
        have hb0 : 0 ≤ b := (bOfV_pos hv_pos (by linarith)).le
        rcases le_total z (-b) with h1 | h1
        · have : c = -b := by dsimp only [c]; rw [min_eq_right (by linarith), max_eq_left h1]
          rw [this, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rcases le_total z b with h2 | h2
          · have : c = z := by dsimp only [c]; rw [min_eq_right h2, max_eq_right h1]
            simp [this]
          · have : c = b := by dsimp only [c]; rw [min_eq_left h2, max_eq_right (by linarith)]
            rw [this, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      have hWt : |W t| ≤ M := ContinuousMap.norm_coe_le_norm W t
      have hz_le : |z| ≤ vFun t * M := by
        dsimp only [z]; rw [abs_mul, abs_of_pos hv_pos]
        exact mul_le_mul_of_nonneg_left hWt hv_pos.le
      have h15 : (1 : ℝ) ≤ 1 + 5 * y ^ 4 := by linarith [pow_nonneg (sq_nonneg y) 2]
      have hbound : |srcFun t (W t)| ≤ (320 + 240 * M) * vFun t := by
        dsimp only [srcFun]
        rw [if_neg hvt, abs_mul, abs_of_pos (by positivity : 0 < 5 / (vFun t) ^ 2)]
        have htri : |y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c)| ≤
            |y| ^ 3 + 3 * |y| ^ 2 * |z - c| := by
          refine le_trans (abs_add_le _ _) (add_le_add (by rw [abs_pow]) ?_)
          rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow,
            abs_of_pos (by linarith : 0 < 1 + 5 * y ^ 4)]
          have hdiv : 3 * |y| ^ 2 / (1 + 5 * y ^ 4) ≤ 3 * |y| ^ 2 :=
            div_le_self (by positivity) h15
          exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
        have hy3 : |y| ^ 3 ≤ 64 * (vFun t) ^ 3 := by
          have := pow_le_pow_left₀ (abs_nonneg y) hy_le 3
          linarith [show (4 * vFun t) ^ 3 = 64 * (vFun t) ^ 3 by ring]
        have hy2 : |y| ^ 2 ≤ 16 * (vFun t) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg y) hy_le 2
          linarith [show (4 * vFun t) ^ 2 = 16 * (vFun t) ^ 2 by ring]
        have hprod : 3 * |y| ^ 2 * |z - c| ≤ 48 * M * (vFun t) ^ 3 := by
          calc 3 * |y| ^ 2 * |z - c| ≤ 3 * (16 * (vFun t) ^ 2) * (vFun t * M) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hy2 (by norm_num))
                  (le_trans hzc_le hz_le) (abs_nonneg _) (by positivity)
            _ = 48 * M * (vFun t) ^ 3 := by ring
        calc
          5 / (vFun t) ^ 2 * |y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c)|
            ≤ 5 / (vFun t) ^ 2 * (64 * (vFun t) ^ 3 + 48 * M * (vFun t) ^ 3) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (320 + 240 * M) * vFun t := by field_simp [hv_pos.ne']; ring
      have hδ2 : δ ≤ ε / (1280 + 960 * M + 1) := min_le_right _ _
      have hlt_ε : (320 + 240 * M) * vFun t < ε := by
        have hv_le : vFun t < ε / (1280 + 960 * M + 1) := by linarith
        have hden : 0 < 1280 + 960 * M + 1 := by positivity
        have hmul : (320 + 240 * M) * vFun t ≤ (320 + 240 * M) * (ε / (1280 + 960 * M + 1)) :=
          mul_le_mul_of_nonneg_left hv_le.le (by positivity)
        have hlt2 : (320 + 240 * M) * (ε / (1280 + 960 * M + 1)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hden]
          nlinarith
        linarith
      exact lt_of_le_of_lt hbound hlt_ε
  · have hv_pos : 0 < vFun t₀ :=
      lt_of_le_of_ne (by dsimp only [vFun]; linarith [t₀.property.1]) (Ne.symm hv0)
    have hv_cont : Continuous vFun := (continuous_const.add continuous_subtype_val).div_const 2
    have hb_cont : ContinuousAt (fun t => bOfV (vFun t)) t₀ := by
      by_cases hv_big : 25 / 29 < vFun t₀
      · have hev : (fun t => bOfV (vFun t)) =ᶠ[𝓝 t₀] fun _ => (3 : ℝ) := by
          filter_upwards [hv_cont.continuousAt.eventually (lt_mem_nhds hv_big)] with t ht
          dsimp only [bOfV]
          split_ifs with h1
          · rfl
          · have h1v : 0 < 1 - vFun t := lt_of_le_of_ne (by dsimp only [vFun]; linarith [t.property.2]) (Ne.symm (sub_ne_zero.mpr (Ne.symm h1)))
            refine min_eq_left ?_
            rw [le_div_iff₀ h1v]; linarith
        exact continuousAt_const.congr hev.symm
      · push Not at hv_big
        have hv_lt1 : vFun t₀ < 1 := by linarith
        have hev : (fun t => bOfV (vFun t)) =ᶠ[𝓝 t₀]
            fun t => min 3 ((12 / 25 : ℝ) * vFun t / (1 - vFun t)) := by
          filter_upwards [hv_cont.continuousAt.eventually (gt_mem_nhds hv_lt1)] with t ht
          dsimp only [bOfV]; rw [if_neg (ne_of_lt ht)]
        have hcont_rhs : ContinuousAt (fun t => min 3 ((12 / 25 : ℝ) * vFun t / (1 - vFun t))) t₀ := by
          refine continuousAt_const.min ?_
          exact (continuousAt_const.mul hv_cont.continuousAt).div
            (continuousAt_const.sub hv_cont.continuousAt) (by linarith)
        exact hcont_rhs.congr hev.symm
    have hev : nsFun W =ᶠ[𝓝 t₀]
        fun t => 5 / (vFun t) ^ 2 * clampCubic (bOfV (vFun t)) (vFun t * W t) := by
      filter_upwards [hv_cont.continuousAt.eventually (lt_mem_nhds hv_pos)] with t ht
      dsimp only [nsFun, srcFun, clampCubic, phi, phi']
      rw [if_neg ht.ne']
    have hphi_cont : Continuous phi := continuous_w.pow 3
    have hphi'_cont : Continuous phi' :=
      (continuous_const.mul (continuous_w.pow 2)).div
        (continuous_const.add (continuous_const.mul (continuous_w.pow 4))) (fun _ => by positivity)
    have hcc_cont : ContinuousAt (fun t => clampCubic (bOfV (vFun t)) (vFun t * W t)) t₀ := by
      have hc_cont : ContinuousAt (fun t => max (-bOfV (vFun t)) (min (bOfV (vFun t)) (vFun t * W t))) t₀ :=
        hb_cont.neg.max (hb_cont.min (hv_cont.continuousAt.mul W.continuous.continuousAt))
      dsimp only [clampCubic]
      exact (hphi_cont.continuousAt.comp hc_cont).add
        ((hphi'_cont.continuousAt.comp hc_cont).mul
          ((hv_cont.continuousAt.mul W.continuous.continuousAt).sub hc_cont))
    have hrhs : ContinuousAt (fun t => 5 / (vFun t) ^ 2 * clampCubic (bOfV (vFun t)) (vFun t * W t)) t₀ :=
      (continuousAt_const.div (hv_cont.continuousAt.pow 2) (pow_ne_zero 2 hv_pos.ne')).mul hcc_cont
    exact hrhs.congr hev.symm



lemma abs_src_le_five_halves_sq (t : ISet) (s : ℝ) :
    |srcFun t s| ≤ (5 / 2 : ℝ) * s ^ 2 := by
  by_cases hv : vFun t = 0
  · simp [srcFun, hv]; positivity
  · have hv0 : 0 < vFun t := by
      have : 0 ≤ vFun t := by dsimp only [vFun]; linarith [t.property.1]
      exact lt_of_le_of_ne this (Ne.symm hv)
    have hv1 : vFun t ≤ 1 := by dsimp only [vFun]; linarith [t.property.2]
    have hb : 0 < bOfV (vFun t) := bOfV_pos hv0 hv1
    -- Reduce to s >= 0 via oddness of srcFun
    have hnonneg : ∀ s₀ : ℝ, 0 ≤ s₀ → |srcFun t s₀| ≤ (5 / 2 : ℝ) * s₀ ^ 2 := by
      intro s₀ hs₀
      set z := vFun t * s₀
      have hz0 : 0 ≤ z := mul_nonneg hv0.le hs₀
      set b := bOfV (vFun t)
      set c := max (-b) (min b z)
      have hc_eq : c = min b z := max_eq_right (le_min (by linarith) (by linarith))
      have hc0 : 0 ≤ c := by rw [hc_eq]; exact le_min hb.le hz0
      have hcz : c ≤ z := by rw [hc_eq]; exact min_le_right b z
      set y := wFun c
      have hy0 : 0 ≤ y := by
        have := w_strictMono.monotone hc0
        rwa [w_zero] at this
      have hyc : y + y ^ 5 = c := w_spec c
      have hden : 0 < 1 + 5 * y ^ 4 := by positivity
      have hsrc_eq : srcFun t s₀ = 5 / (vFun t) ^ 2 * (y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c)) := by
        dsimp only [srcFun, bOfV, z, b, c, y]
        rw [if_neg hv]
      have hsrc_nn : 0 ≤ srcFun t s₀ := by
        rw [hsrc_eq]
        have h1 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
        have h2 : 0 ≤ 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c) := by
          exact mul_nonneg (div_nonneg (by positivity) hden.le) (sub_nonneg.mpr hcz)
        exact mul_nonneg (by positivity) (add_nonneg h1 h2)
      rw [abs_of_nonneg hsrc_nn, hsrc_eq]
      -- Goal: 5 / v^2 * (y^3 + 3 y^2 / (1 + 5 y^4) * (z - c)) <= (5/2) * s₀^2 = (5/2) * z^2 / v^2
      have hs_eq : (5 / 2 : ℝ) * s₀ ^ 2 = 5 / (vFun t) ^ 2 * ((1 / 2 : ℝ) * z ^ 2) := by
        have hvt_ne : vFun t ≠ 0 := hv0.ne'
        have hz_sq : z ^ 2 = (vFun t) ^ 2 * s₀ ^ 2 := by dsimp only [z]; ring
        rw [hz_sq]
        have hmul : 5 / (vFun t) ^ 2 * ((1 / 2 : ℝ) * ((vFun t) ^ 2 * s₀ ^ 2)) =
            ((vFun t) ^ 2 / (vFun t) ^ 2) * ((5 / 2 : ℝ) * s₀ ^ 2) := by ring
        rw [hmul, div_self (pow_ne_zero 2 hvt_ne), one_mul]
      rw [hs_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- Goal: y^3 + 3 y^2 / (1 + 5 y^4) * (z - c) <= (1/2) * z^2
      -- Equivalently: (1 + 5 y^4) * z^2 - 2 * (1 + 5 y^4) * y^3 - 6 * y^2 * (z - c) >= 0
      suffices hmain : 2 * (1 + 5 * y ^ 4) * y ^ 3 + 6 * y ^ 2 * (z - c) ≤ (1 + 5 * y ^ 4) * z ^ 2 by
        have hmul : (y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c)) * (1 + 5 * y ^ 4) ≤
            (1 / 2 : ℝ) * z ^ 2 * (1 + 5 * y ^ 4) := by
          have hL : (y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c)) * (1 + 5 * y ^ 4) =
              (1 + 5 * y ^ 4) * y ^ 3 + 3 * y ^ 2 * (z - c) := by field_simp [hden.ne']
          rw [hL]; linarith
        exact le_of_mul_le_mul_right hmul hden
      have hQ0 : 2 * y ^ 3 ≤ c ^ 2 := by
        rw [← hyc]
        have h1 : 2 * y ≤ 1 + 2 * y ^ 4 := by
          nlinarith [sq_nonneg (y ^ 2 - 1 / 2), sq_nonneg (y - 1 / 2)]
        have h2 : 0 ≤ y ^ 8 := by positivity
        have h3 : 2 * y ≤ (1 + y ^ 4) ^ 2 := by nlinarith
        have h4 : (y + y ^ 5) ^ 2 = y ^ 2 * (1 + y ^ 4) ^ 2 := by ring
        rw [h4]
        nlinarith [sq_nonneg y]
      by_cases hy_big : (13 / 20 : ℝ) ≤ y
      · -- Vertex <= c: derivative wrt z is >= 0 for z >= c
        have hslope : 3 * y ^ 2 ≤ (1 + 5 * y ^ 4) * c := by
          rw [← hyc]
          have hy2 : (169 / 400 : ℝ) ≤ y ^ 2 := by nlinarith
          have hy4 : (28561 / 160000 : ℝ) ≤ y ^ 4 := by nlinarith
          have hlin : 3 * y ≤ 1 + 6 * y ^ 4 := by
            nlinarith [sq_nonneg (y ^ 2 - 1 / 2), sq_nonneg (y - 13 / 20)]
          have h5 : 0 ≤ 5 * y ^ 8 := by positivity
          have hfac : (1 + 5 * y ^ 4) * (y + y ^ 5) = y * (1 + 6 * y ^ 4 + 5 * y ^ 8) := by ring
          rw [hfac]
          nlinarith
        have hdiff : (1 + 5 * y ^ 4) * z ^ 2 - (2 * (1 + 5 * y ^ 4) * y ^ 3 + 6 * y ^ 2 * (z - c)) =
            (1 + 5 * y ^ 4) * (c ^ 2 - 2 * y ^ 3) +
            (z - c) * ((1 + 5 * y ^ 4) * (z + c) - 6 * y ^ 2) := by ring
        have hterm1 : 0 ≤ (1 + 5 * y ^ 4) * (c ^ 2 - 2 * y ^ 3) :=
          mul_nonneg hden.le (by linarith)
        have hterm2 : 0 ≤ (z - c) * ((1 + 5 * y ^ 4) * (z + c) - 6 * y ^ 2) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      · -- 0 <= y < 13/20: quadratic in z is >= 0 for ALL z!
        push Not at hy_big
        have hy4_lt : y ^ 4 ≤ 1 / 5 := by
          have hy2 : y ^ 2 ≤ (13 / 20 : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hdisc : 9 * y ≤ 4 * (1 - y ^ 4) * (1 + 5 * y ^ 4) := by
          have hpoly : 4 * (1 - y ^ 4) * (1 + 5 * y ^ 4) = 4 + 16 * y ^ 4 - 20 * y ^ 8 := by ring
          rw [hpoly]
          have h8 : 20 * y ^ 8 ≤ 4 * y ^ 4 := by nlinarith [pow_nonneg hy0 4]
          have h12 : 9 * y ≤ 4 + 12 * y ^ 4 := by
            nlinarith [sq_nonneg (y ^ 2 - 1 / 3), sq_nonneg (y - 9 / 16)]
          linarith
        have hsq : 0 ≤ ((1 + 5 * y ^ 4) * z - 3 * y ^ 2) ^ 2 := sq_nonneg _
        have hcomb2 : (1 + 5 * y ^ 4) * ((1 + 5 * y ^ 4) * z ^ 2 -
            (2 * (1 + 5 * y ^ 4) * y ^ 3 + 6 * y ^ 2 * (z - c))) =
            ((1 + 5 * y ^ 4) * z - 3 * y ^ 2) ^ 2 +
            y ^ 3 * (4 * (1 - y ^ 4) * (1 + 5 * y ^ 4) - 9 * y) := by
          rw [← hyc]; ring
        have hnn : 0 ≤ (1 + 5 * y ^ 4) * ((1 + 5 * y ^ 4) * z ^ 2 -
            (2 * (1 + 5 * y ^ 4) * y ^ 3 + 6 * y ^ 2 * (z - c))) := by
          rw [hcomb2]
          exact add_nonneg hsq (mul_nonneg (pow_nonneg hy0 3) (by linarith))
        have hsub : 0 ≤ (1 + 5 * y ^ 4) * z ^ 2 -
            (2 * (1 + 5 * y ^ 4) * y ^ 3 + 6 * y ^ 2 * (z - c)) :=
          nonneg_of_mul_nonneg_right hnn hden
        linarith
    rcases le_total 0 s with hs | hs
    · exact hnonneg s hs
    · have hodd : srcFun t (-s) = -srcFun t s := by
        dsimp only [srcFun]
        rw [if_neg hv, if_neg hv]
        set b := if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25 : ℝ) * vFun t / (1 - vFun t))
        have hb' : 0 < b := hb
        have hmin : max (-b) (min b (vFun t * (-s))) = -(max (-b) (min b (vFun t * s))) := by
          have : vFun t * (-s) = -(vFun t * s) := by ring
          rw [this]
          rcases le_total (vFun t * s) b with h1 | h1 <;>
          rcases le_total (-b) (vFun t * s) with h2 | h2
          · rw [min_eq_right h1, max_eq_right h2, min_eq_right (by linarith), max_eq_right (by linarith)]
          · rw [min_eq_right h1, max_eq_left h2, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
          · rw [min_eq_right (by linarith : -(vFun t * s) ≤ b), max_eq_left (by linarith),
              min_eq_left h1, max_eq_right (by linarith : -b ≤ b)]
          · linarith [hb']
        rw [hmin, w_neg]
        ring
      have h1 := hnonneg (-s) (by linarith)
      rw [hodd, abs_neg, neg_sq] at h1
      exact h1

end Route254Helpers
