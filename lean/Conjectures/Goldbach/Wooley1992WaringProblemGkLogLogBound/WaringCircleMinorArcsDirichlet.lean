import Mathlib
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleCore
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsAux
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.SmoothNumbers
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingPrep
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingAux

/-!
# Dirichlet Kernel Decoupling and Vaughan Smooth Factorization for Wooley (1992)

Supporting module for `WaringCircleMinorArcs.lean`:
1. One-sided Dirichlet kernel `dirichletKernel`, pointwise and `L¹` majorant bounds,
   and truncation decoupling `norm_sum_trunc_le_dirichlet`.
2. Vaughan's canonical smooth factorization `vaughanV`, uniqueness, `sum_coprime_smooth_vaughan_partition`,
   and the `q`-friable / `q`-coprime split `norm_smoothWeylSum_friable_split`.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

open scoped BigOperators
open MeasureTheory Finset

/-! ## Section 1: Dirichlet Kernel Bounds and Truncation Decoupling -/

/-- Membership characterization for `WaringCircleAssembly.smoothSet`. -/
theorem mem_smoothSet_iff {P R n : ℕ} :
    n ∈ smoothSet P R ↔ 1 ≤ n ∧ n ≤ P ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ R := by
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hsm⟩
    exact ⟨h1, h2, fun p hp hpd => hsm p ⟨hp, hpd, by omega⟩⟩
  · rintro ⟨h1, h2, hsm⟩
    exact ⟨⟨h1, h2⟩, fun p ⟨hp, hpd, _⟩ => hsm p hp hpd⟩

/-- The one-sided Dirichlet kernel `D_U(θ) = ∑_{m=1}^U e(-θ m)`. -/
noncomputable def dirichletKernel (U : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 U, eAdd (-(θ * (m : ℝ)))

private theorem continuous_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ : ℝ => ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem continuous_dirichletKernel (U : ℕ) : Continuous (dirichletKernel U) := by
  change Continuous (fun θ : ℝ => ∑ m ∈ Finset.Icc 1 U, eAdd (-(θ * (m : ℝ))))
  refine continuous_finset_sum_c _ _ (fun m _ => ?_)
  have hfun : (fun θ : ℝ => eAdd (-(θ * (m : ℝ)))) = fun θ => eAdd (θ * (-(m : ℝ))) := by
    ext θ; congr 1; ring
  rw [hfun]
  exact continuous_eAdd_mul (-(m : ℝ))

theorem norm_dirichletKernel_le_card (U : ℕ) (θ : ℝ) : ‖dirichletKernel U θ‖ ≤ (U : ℝ) := by
  unfold dirichletKernel
  calc ‖∑ m ∈ Finset.Icc 1 U, eAdd (-(θ * (m : ℝ)))‖
      ≤ ∑ m ∈ Finset.Icc 1 U, ‖eAdd (-(θ * (m : ℝ)))‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc 1 U, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro m _; exact norm_eAdd _
    _ = (U : ℝ) := by simp

/-- Lower bound `‖e(-θ) - 1‖ ≥ 4 * distToInt θ`. -/
theorem four_mul_distToInt_le_norm_eAdd_neg_sub_one (θ : ℝ) :
    4 * distToInt θ ≤ ‖eAdd (-θ) - 1‖ := by
  set n : ℤ := round θ
  set δ : ℝ := θ - (n : ℝ)
  have hδ_abs : |δ| = distToInt θ := rfl
  have hδ_le : |δ| ≤ 1 / 2 := abs_sub_round θ
  have heq : eAdd (-θ) = eAdd (-δ) := by
    have h1 : -θ = -δ + ((-n : ℤ) : ℝ) := by dsimp only [δ]; push_cast; ring
    rw [h1, eAdd_add_int]
  rw [heq]
  have hnorm_sq : ‖eAdd (-δ) - 1‖ ^ 2 = (2 * Real.sin (Real.pi * δ)) ^ 2 := by
    unfold eAdd
    have h1 : (2 * Real.pi * Complex.I * ((-δ : ℝ) : ℂ)) = ((-2 * Real.pi * δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I]
    set φ : ℝ := -2 * Real.pi * δ
    have hre : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).re = Real.cos φ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).im = Real.sin φ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (φ / 2)
      have h3 : 2 * (φ / 2) = φ := by ring
      rw [h3] at h2
      have h4 := Real.sin_sq_add_cos_sq (φ / 2)
      linarith
    have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
      have h2 := Real.sin_two_mul (φ / 2)
      have h3 : 2 * (φ / 2) = φ := by ring
      rwa [h3] at h2
    have hhalf : φ / 2 = -(Real.pi * δ) := by dsimp only [φ]; ring
    have hsc := Real.sin_sq_add_cos_sq (φ / 2)
    rw [hcos, hsin]
    have hsin_neg : Real.sin (φ / 2) ^ 2 = Real.sin (Real.pi * δ) ^ 2 := by
      rw [hhalf, Real.sin_neg]; ring
    nlinarith [hsin_neg]
  have hnorm_eq : ‖eAdd (-δ) - 1‖ = 2 * Real.sin (Real.pi * |δ|) := by
    have h1 := congrArg Real.sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
      have hnn : 0 ≤ Real.sin (Real.pi * |δ|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      rcases le_total 0 δ with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (by rwa [abs_of_nonneg hpos] at hnn)]
      · rw [abs_of_nonpos hneg]
        have h2 : Real.pi * (-δ) = -(Real.pi * δ) := by ring
        rw [h2, Real.sin_neg]
        have h3 : Real.sin (Real.pi * δ) ≤ 0 := by
          have hnn' : 0 ≤ -Real.sin (Real.pi * δ) := by
            rw [← Real.sin_neg, ← h2]
            rwa [abs_of_nonpos hneg] at hnn
          linarith
        exact abs_of_nonpos h3
    rw [h1, hsin_abs]
  rw [hnorm_eq, ← hδ_abs]
  have hjordan : 2 / Real.pi * (Real.pi * |δ|) ≤ Real.sin (Real.pi * |δ|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have hsimp : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by
    field_simp [Real.pi_ne_zero]
  rw [hsimp] at hjordan
  linarith

/-- Pointwise bound `‖D_U(θ)‖ ≤ 1 / (2 * distToInt θ)` whenever `distToInt θ > 0`. -/
theorem norm_dirichletKernel_le_inv_dist (U : ℕ) {θ : ℝ} (hθ : 0 < distToInt θ) :
    ‖dirichletKernel U θ‖ ≤ 1 / (2 * distToInt θ) := by
  have hgeom : (eAdd (-θ) - 1) * dirichletKernel U θ =
      eAdd (-(θ * ((U + 1 : ℕ) : ℝ))) - eAdd (-θ) := by
    unfold dirichletKernel
    induction U with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), mul_add, ih]
      have hmul : eAdd (-θ) * eAdd (-(θ * ((n + 1 : ℕ) : ℝ))) =
          eAdd (-(θ * ((n + 2 : ℕ) : ℝ))) := by
        rw [← eAdd_add]; congr 1; push_cast; ring
      calc (eAdd (-θ) - 1) * eAdd (-(θ * ((n + 1 : ℕ) : ℝ))) +
            (eAdd (-(θ * ((n + 1 : ℕ) : ℝ))) - eAdd (-θ))
          = eAdd (-θ) * eAdd (-(θ * ((n + 1 : ℕ) : ℝ))) - eAdd (-θ) := by ring
        _ = eAdd (-(θ * ((n + 2 : ℕ) : ℝ))) - eAdd (-θ) := by rw [hmul]
  have hnum : ‖(eAdd (-θ) - 1) * dirichletKernel U θ‖ ≤ 2 := by
    rw [hgeom]
    calc ‖eAdd (-(θ * ((U + 1 : ℕ) : ℝ))) - eAdd (-θ)‖
        ≤ ‖eAdd (-(θ * ((U + 1 : ℕ) : ℝ)))‖ + ‖eAdd (-θ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_eAdd, norm_eAdd]
      _ = 2 := by norm_num
  rw [norm_mul] at hnum
  have hden := four_mul_distToInt_le_norm_eAdd_neg_sub_one θ
  have hprod : (4 * distToInt θ) * ‖dirichletKernel U θ‖ ≤ 2 := by
    calc (4 * distToInt θ) * ‖dirichletKernel U θ‖
        ≤ ‖eAdd (-θ) - 1‖ * ‖dirichletKernel U θ‖ :=
          mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ ≤ 2 := hnum
  rw [le_div_iff₀ (by linarith : 0 < 2 * distToInt θ)]
  linarith

/-- Majorant for `‖D_U(θ)‖` uniform over `U ≤ X`: `min X (1 / (2 * distToInt θ))`. -/
noncomputable def dirichletMajorant (X : ℕ) (θ : ℝ) : ℝ :=
  if distToInt θ = 0 then (X : ℝ) else min (X : ℝ) (1 / (2 * distToInt θ))

theorem dirichletMajorant_nonneg (X : ℕ) (θ : ℝ) : 0 ≤ dirichletMajorant X θ := by
  unfold dirichletMajorant
  split_ifs with h
  · exact Nat.cast_nonneg X
  · exact le_min (Nat.cast_nonneg X)
      (div_nonneg zero_le_one (mul_nonneg (by norm_num) (distToInt_nonneg θ)))

theorem norm_dirichletKernel_le_majorant {U X : ℕ} (hUX : U ≤ X) (θ : ℝ) :
    ‖dirichletKernel U θ‖ ≤ dirichletMajorant X θ := by
  unfold dirichletMajorant
  have hcard : ‖dirichletKernel U θ‖ ≤ (X : ℝ) :=
    (norm_dirichletKernel_le_card U θ).trans (by exact_mod_cast hUX)
  split_ifs with h
  · exact hcard
  · have hpos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h)
    exact le_min hcard (norm_dirichletKernel_le_inv_dist U hpos)

private theorem continuous_distToInt : Continuous distToInt := by
  rw [continuous_iff_continuousAt]
  intro x; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 : distToInt y ≤ distToInt x + distToInt (y - x) := by
    conv_lhs => rw [show y = x + (y - x) by ring]
    exact distToInt_add_le x (y - x)
  have h2 : distToInt x ≤ distToInt y + distToInt (x - y) := by
    conv_lhs => rw [show x = y + (x - y) by ring]
    exact distToInt_add_le y (x - y)
  have h3 : distToInt (y - x) ≤ |y - x| := distToInt_le_abs _
  have h4 : distToInt (x - y) ≤ |y - x| := by
    rw [← abs_neg, neg_sub]; exact distToInt_le_abs _
  rw [abs_lt]; constructor <;> linarith

private theorem intervalIntegrable_dirichletMajorant (X : ℕ) :
    IntervalIntegrable (dirichletMajorant X) volume 0 1 := by
  have hdm_meas : Measurable (dirichletMajorant X) := by
    unfold dirichletMajorant
    exact Measurable.ite (measurableSet_eq_fun continuous_distToInt.measurable measurable_const)
      measurable_const
      (measurable_const.min (measurable_const.div (measurable_const.mul continuous_distToInt.measurable)))
  refine (intervalIntegrable_const (c := (X : ℝ))).mono_fun hdm_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun θ => ?_))
  have h1 : ‖dirichletMajorant X θ‖ = dirichletMajorant X θ :=
    Real.norm_of_nonneg (dirichletMajorant_nonneg X θ)
  have h2 : ‖(X : ℝ)‖ = (X : ℝ) := Real.norm_of_nonneg (Nat.cast_nonneg X)
  dsimp only
  rw [h1, h2]
  unfold dirichletMajorant
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- `L¹` integral of `dirichletMajorant X` on `[0, 1]` is at most `1 + Real.log X`. -/
theorem integral_dirichletMajorant_le {X : ℕ} (hX : 1 ≤ X) :
    (∫ θ in (0 : ℝ)..1, dirichletMajorant X θ) ≤ 1 + Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set a : ℝ := 1 / (2 * (X : ℝ))
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_le : a ≤ 1 / 2 := by
    dsimp only [a]
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let g : ℝ → ℝ := fun θ =>
    if θ ≤ a then (X : ℝ)
    else if θ ≤ 1 / 2 then 1 / (2 * θ)
    else if θ ≤ 1 - a then 1 / (2 * (1 - θ))
    else (X : ℝ)
  have hle_g : ∀ θ ∈ Set.Icc (0 : ℝ) 1, dirichletMajorant X θ ≤ g θ := by
    intro θ hθ
    have hcard : dirichletMajorant X θ ≤ (X : ℝ) := by
      unfold dirichletMajorant
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    dsimp only [g]
    split_ifs with h1 h2 h3
    · exact hcard
    · have hθ_pos : 0 < θ := by linarith
      have hdist : distToInt θ = θ := by
        rw [distToInt_eq_abs_of_le_half (by rw [abs_of_nonneg hθ.1]; exact h2),
          abs_of_nonneg hθ.1]
      unfold dirichletMajorant
      rw [hdist, ite_eq_right_iff.mpr (fun hz => (hθ_pos.ne' hz).elim)]
      exact min_le_right _ _
    · have h1θ_pos : 0 < 1 - θ := by linarith
      have hdist : distToInt θ = 1 - θ := by
        have hsub : θ = (θ - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [hsub, distToInt_add_int]
        have habs : |θ - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hθ.2]
        rw [distToInt_eq_abs_of_le_half habs, abs_of_nonpos (by linarith [hθ.2])]
        ring
      unfold dirichletMajorant
      rw [hdist, ite_eq_right_iff.mpr (fun hz => (h1θ_pos.ne' hz).elim)]
      exact min_le_right _ _
    · exact hcard
  have hg_meas : Measurable g := by
    dsimp only [g]
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.div (measurable_const.mul measurable_id)) ?_
    refine Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.div (measurable_const.mul (measurable_const.sub measurable_id)))
      measurable_const
  have hg_bd : ∀ θ, ‖g θ‖ ≤ (X : ℝ) := by
    intro θ
    dsimp only [g]
    split_ifs with h1 h2 h3
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg X)]
    · have hpos : 0 < 2 * θ := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have h2θ : 1 / (X : ℝ) ≤ 2 * θ := by
        have : a < θ := lt_of_not_ge h1
        dsimp only [a] at this
        have hmul : 1 < 2 * (X : ℝ) * θ := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (X : ℝ))).mp this
          linarith
        rw [div_le_iff₀ hX_pos]; linarith
      rw [div_le_iff₀ hpos]
      have := (div_le_iff₀ hX_pos).mp h2θ
      linarith
    · have hpos : 0 < 2 * (1 - θ) := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have h2θ : 1 / (X : ℝ) ≤ 2 * (1 - θ) := by
        have : a ≤ 1 - θ := by linarith
        dsimp only [a] at this
        have hmul : 1 ≤ 2 * (X : ℝ) * (1 - θ) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (X : ℝ))).mp this
          linarith
        rw [div_le_iff₀ hX_pos]; linarith
      rw [div_le_iff₀ hpos]
      have := (div_le_iff₀ hX_pos).mp h2θ
      linarith
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg X)]
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := by
    intro u v
    exact (intervalIntegrable_const (c := (X : ℝ))).mono_fun hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun θ => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg X)]; exact hg_bd θ))
  have hmono : (∫ θ in (0 : ℝ)..1, dirichletMajorant X θ) ≤ ∫ θ in (0 : ℝ)..1, g θ :=
    intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_dirichletMajorant X)
      (hg_int 0 1) hle_g
  have hsplit : (∫ θ in (0 : ℝ)..1, g θ) =
      (∫ θ in (0 : ℝ)..a, g θ) + (∫ θ in a..(1 / 2 : ℝ), g θ) +
      (∫ θ in (1 / 2 : ℝ)..(1 - a), g θ) + (∫ θ in (1 - a)..1, g θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg_int 0 a) (hg_int a (1 / 2)),
      intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (1 / 2)) (hg_int (1 / 2) (1 - a)),
      intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (1 - a)) (hg_int (1 - a) 1)]
  have hI1 : (∫ θ in (0 : ℝ)..a, g θ) = 1 / 2 := by
    have hcongr : (∫ θ in (0 : ℝ)..a, g θ) = ∫ _θ in (0 : ℝ)..a, (X : ℝ) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le ha_pos.le] at hθ
      dsimp only [g]
      exact ite_eq_left_iff.mpr (fun hn => (hn hθ.2).elim)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [a]; field_simp [hX_pos.ne']; ring
  have hI4 : (∫ θ in (1 - a)..1, g θ) = 1 / 2 := by
    have hcongr : (∫ θ in (1 - a)..1, g θ) = ∫ _θ in (1 - a)..1, (X : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      dsimp only [g]
      have hn1 : ¬ (θ ≤ a) := by linarith [hθ.1]
      have hn2 : ¬ (θ ≤ 1 / 2) := by linarith [hθ.1]
      have hn3 : ¬ (θ ≤ 1 - a) := by linarith [hθ.1]
      simp only [hn1, hn2, hn3, ite_false]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [a]; field_simp [hX_pos.ne']; ring
  have hI2 : (∫ θ in a..(1 / 2 : ℝ), g θ) = (1 / 2) * Real.log (X : ℝ) := by
    have hcongr : (∫ θ in a..(1 / 2 : ℝ), g θ) = ∫ θ in a..(1 / 2 : ℝ), (1 / 2 : ℝ) * θ⁻¹ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le ha_le] at hθ
      dsimp only [g]
      have hn1 : ¬ (θ ≤ a) := not_le.mpr hθ.1
      simp only [hn1, hθ.2, ite_false, ite_true]
      have hθ0 : θ ≠ 0 := by linarith [hθ.1]
      field_simp [hθ0]
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    dsimp only [a]
    have hdiv : (1 / 2 : ℝ) / (1 / (2 * (X : ℝ))) = (X : ℝ) := by field_simp [hX_pos.ne']
    rw [hdiv]
  have hI3 : (∫ θ in (1 / 2 : ℝ)..(1 - a), g θ) = (1 / 2) * Real.log (X : ℝ) := by
    have hcongr : (∫ θ in (1 / 2 : ℝ)..(1 - a), g θ) =
        ∫ θ in (1 / 2 : ℝ)..(1 - a), (1 / 2 : ℝ) * (1 - θ)⁻¹ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      dsimp only [g]
      have hn1 : ¬ (θ ≤ a) := by linarith [hθ.1]
      have hn2 : ¬ (θ ≤ 1 / 2) := not_le.mpr hθ.1
      simp only [hn1, hn2, hθ.2, ite_false, ite_true]
      have h1θ0 : 1 - θ ≠ 0 := by linarith [hθ.2]
      field_simp [h1θ0]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hsub : (∫ θ in (1 / 2 : ℝ)..(1 - a), (1 - θ)⁻¹) = ∫ u in a..(1 / 2 : ℝ), u⁻¹ := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u⁻¹) (1 : ℝ)
        (a := (1 / 2 : ℝ)) (b := 1 - a)
      have heq1 : (1 : ℝ) - (1 - a) = a := by ring
      have heq2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
      rwa [heq1, heq2] at h1
    rw [hsub, integral_inv_of_pos ha_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    dsimp only [a]
    have hdiv : (1 / 2 : ℝ) / (1 / (2 * (X : ℝ))) = (X : ℝ) := by field_simp [hX_pos.ne']
    rw [hdiv]
  linarith

/-- Truncation decoupling via the Dirichlet kernel: if `S ⊆ Finset.Icc 1 X`, `U v ≤ X`
for all `v ∈ V`, and `∑ v ∈ V, ‖∑ u ∈ S, f v u * eAdd (θ * u)‖ ≤ B` for all `θ ∈ [0, 1]`,
then `‖∑ v ∈ V, ∑ u ∈ S.filter (· ≤ U v), f v u‖ ≤ B * (1 + Real.log X)`. -/
theorem norm_sum_trunc_le_dirichlet {ι : Type*} (V : Finset ι) (S : Finset ℕ) (X : ℕ)
    (hX : 1 ≤ X) (hS : S ⊆ Finset.Icc 1 X) (U : ι → ℕ) (hU : ∀ v ∈ V, U v ≤ X)
    (f : ι → ℕ → ℂ) (B : ℝ) (hB_nn : 0 ≤ B)
    (hB : ∀ θ : ℝ, ∑ v ∈ V, ‖∑ u ∈ S, f v u * eAdd (θ * (u : ℝ))‖ ≤ B) :
    ‖∑ v ∈ V, ∑ u ∈ S.filter (fun u => u ≤ U v), f v u‖ ≤ B * (1 + Real.log (X : ℝ)) := by
  have hid : ∀ v ∈ V,
      (∑ u ∈ S.filter (fun u => u ≤ U v), f v u) =
        ∫ θ in (0 : ℝ)..1, dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ))) := by
    intro v _
    have hexpand : ∀ θ : ℝ,
        dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ))) =
          ∑ m ∈ Finset.Icc 1 (U v), ∑ u ∈ S,
            f v u * eAdd (θ * (((u : ℤ) - (m : ℤ) : ℤ) : ℝ)) := by
      intro θ
      unfold dirichletKernel
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      have hmul : eAdd (-(θ * (m : ℝ))) * (f v u * eAdd (θ * (u : ℝ))) =
          f v u * (eAdd (-(θ * (m : ℝ))) * eAdd (θ * (u : ℝ))) := by ring
      rw [hmul, ← eAdd_add]
      congr 2; push_cast; ring
    simp_rw [hexpand]
    rw [intervalIntegral_finset_sum]
    · have hinner : ∀ m ∈ Finset.Icc 1 (U v),
          (∫ θ in (0 : ℝ)..1, ∑ u ∈ S, f v u * eAdd (θ * (((u : ℤ) - (m : ℤ) : ℤ) : ℝ))) =
            ∑ u ∈ S, if u = m then f v u else 0 := by
        intro m _
        rw [intervalIntegral_finset_sum]
        · apply Finset.sum_congr rfl
          intro u _
          rw [intervalIntegral.integral_const_mul, integral_eAdd_int]
          have hiff : ((u : ℤ) - (m : ℤ) = 0) ↔ u = m := by omega
          by_cases h : u = m
          · rw [ite_eq_left_iff.mpr (fun hn => (hn (hiff.mpr h)).elim),
              ite_eq_left_iff.mpr (fun hn => (hn h).elim), mul_one]
          · rw [ite_eq_right_iff.mpr (fun h' => (h (hiff.mp h')).elim),
              ite_eq_right_iff.mpr (fun h' => (h h').elim), mul_zero]
        · intro u _
          exact (continuous_const.mul (continuous_eAdd_mul _)).intervalIntegrable 0 1
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (hS hu)).1
      by_cases hle : u ≤ U v
      · have hmem : u ∈ Finset.Icc 1 (U v) := Finset.mem_Icc.mpr ⟨hu1, hle⟩
        rw [ite_eq_left_iff.mpr (fun hn => (hn hle).elim)]
        rw [Finset.sum_eq_single u (fun m _ hmu => ite_eq_right_iff.mpr (fun h => (hmu h.symm).elim))
          (fun hnot => (hnot hmem).elim)]
        simp
      · rw [ite_eq_right_iff.mpr (fun h => (hle h).elim)]
        symm
        apply Finset.sum_eq_zero
        intro m hm
        have hne : u ≠ m := by
          have := (Finset.mem_Icc.mp hm).2
          omega
        simp [hne]
    · intro m _
      exact (continuous_finset_sum_c S (fun u θ => f v u * eAdd (θ * (((u : ℤ) - (m : ℤ) : ℤ) : ℝ)))
        (fun u _ => continuous_const.mul (continuous_eAdd_mul _))).intervalIntegrable 0 1
  have hcont_v : ∀ v ∈ V, Continuous (fun θ : ℝ =>
      dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ)))) := by
    intro v _
    exact (continuous_dirichletKernel (U v)).mul
      (continuous_finset_sum_c S (fun u θ => f v u * eAdd (θ * (u : ℝ)))
        (fun u _ => continuous_const.mul (continuous_eAdd_mul _)))
  rw [Finset.sum_congr rfl hid, ← intervalIntegral_finset_sum V _ (fun v hv => (hcont_v v hv).intervalIntegrable 0 1)]
  have hnorm_le : ‖∫ θ in (0 : ℝ)..1, ∑ v ∈ V,
      dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ)))‖ ≤
      ∫ θ in (0 : ℝ)..1, ‖∑ v ∈ V, dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ)))‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ v ∈ V, dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ)))‖ ≤
        B * dirichletMajorant X θ := by
    intro θ _
    calc ‖∑ v ∈ V, dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ)))‖
        ≤ ∑ v ∈ V, ‖dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ)))‖ := norm_sum_le _ _
      _ = ∑ v ∈ V, ‖dirichletKernel (U v) θ‖ * ‖∑ u ∈ S, f v u * eAdd (θ * (u : ℝ))‖ := by
          apply Finset.sum_congr rfl; intro v _; exact norm_mul _ _
      _ ≤ ∑ v ∈ V, dirichletMajorant X θ * ‖∑ u ∈ S, f v u * eAdd (θ * (u : ℝ))‖ := by
          apply Finset.sum_le_sum; intro v hv
          exact mul_le_mul_of_nonneg_right (norm_dirichletKernel_le_majorant (hU v hv) θ) (norm_nonneg _)
      _ = dirichletMajorant X θ * ∑ v ∈ V, ‖∑ u ∈ S, f v u * eAdd (θ * (u : ℝ))‖ := by
          rw [← Finset.mul_sum]
      _ ≤ dirichletMajorant X θ * B :=
          mul_le_mul_of_nonneg_left (hB θ) (dirichletMajorant_nonneg X θ)
      _ = B * dirichletMajorant X θ := mul_comm _ _
  have hcont_lhs : Continuous (fun θ : ℝ =>
      ‖∑ v ∈ V, dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ)))‖) :=
    (continuous_finset_sum_c V _ hcont_v).norm
  have hint_le : (∫ θ in (0 : ℝ)..1, ‖∑ v ∈ V, dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ)))‖) ≤
      ∫ θ in (0 : ℝ)..1, B * dirichletMajorant X θ :=
    intervalIntegral.integral_mono_on (by norm_num) (hcont_lhs.intervalIntegrable 0 1)
      ((intervalIntegrable_dirichletMajorant X).const_mul B) hpt
  rw [intervalIntegral.integral_const_mul] at hint_le
  calc ‖∫ θ in (0 : ℝ)..1, ∑ v ∈ V, dirichletKernel (U v) θ * (∑ u ∈ S, f v u * eAdd (θ * (u : ℝ)))‖
      ≤ B * ∫ θ in (0 : ℝ)..1, dirichletMajorant X θ := hnorm_le.trans hint_le
    _ ≤ B * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (integral_dirichletMajorant_le hX) hB_nn

/-! ## Section 2: Vaughan Canonical Factorization and `q`-Friable Split -/

/-- Vaughan's canonical divisor `vaughanV M' m`: repeatedly strips `m.minFac` while
the quotient still exceeds `M'`. For `1 ≤ M' < m`, yields `v ∣ m` with `M' < v`,
`v / v.minFac ≤ M'`, and every prime factor of `m / v` at most `v.minFac`. -/
def vaughanV (M' : ℕ) : ℕ → ℕ
  | m =>
    if _h : 1 < m ∧ M' < m / m.minFac then
      vaughanV M' (m / m.minFac)
    else m
termination_by m => m
decreasing_by
  exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

theorem vaughanV_spec {M' m : ℕ} (hM' : 1 ≤ M') (hm : M' < m) :
    vaughanV M' m ∣ m ∧ M' < vaughanV M' m ∧
      vaughanV M' m / (vaughanV M' m).minFac ≤ M' ∧
      ∀ p : ℕ, p.Prime → p ∣ m / vaughanV M' m → p ≤ (vaughanV M' m).minFac := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm1 : 1 < m := by omega
    have hp_prime : m.minFac.Prime := Nat.minFac_prime hm1.ne'
    have hp_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    rw [vaughanV]
    by_cases hcond : M' < m / m.minFac
    · have hif : 1 < m ∧ M' < m / m.minFac := ⟨hm1, hcond⟩
      rw [dite_eq_left_iff.mpr (fun hn => (hn hif).elim)]
      have hlt : m / m.minFac < m := Nat.div_lt_self (by omega) hp_prime.one_lt
      obtain ⟨hdvd', hgt', hdiv', hsm'⟩ := ih (m / m.minFac) hlt hcond
      set v := vaughanV M' (m / m.minFac)
      have hv_dvd_m : v ∣ m := hdvd'.trans (Nat.div_dvd_of_dvd hp_dvd)
      have hv1 : 1 < v := by omega
      have hv_min_prime : v.minFac.Prime := Nat.minFac_prime hv1.ne'
      have hmin_le : m.minFac ≤ v.minFac :=
        Nat.minFac_le_of_dvd hv_min_prime.two_le ((Nat.minFac_dvd v).trans hv_dvd_m)
      refine ⟨hv_dvd_m, hgt', hdiv', fun p hp hpd => ?_⟩
      have hm_eq : m / v = m.minFac * ((m / m.minFac) / v) := by
        obtain ⟨t, ht⟩ := hdvd'
        have h1 : m = m.minFac * (v * t) := by
          calc m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' hp_dvd).symm
            _ = m.minFac * (v * t) := by rw [ht]
        have h2 : m / v = m.minFac * t :=
          Nat.div_eq_of_eq_mul_left (by omega : 0 < v) (by
            calc m = m.minFac * (v * t) := h1
              _ = (m.minFac * t) * v := by ring)
        have h3 : (m / m.minFac) / v = t := by
          rw [ht, Nat.mul_div_cancel_left _ (by omega)]
        rw [h2, h3]
      rw [hm_eq] at hpd
      rcases hp.dvd_mul.mp hpd with hpm | hpt
      · have : p = m.minFac := (Nat.prime_dvd_prime_iff_eq hp hp_prime).mp hpm
        omega
      · exact hsm' p hp hpt
    · have hnot : ¬ (1 < m ∧ M' < m / m.minFac) := fun h => hcond h.2
      rw [dite_eq_right_iff.mpr (fun h => (hnot h).elim)]
      refine ⟨dvd_rfl, hm, Nat.le_of_not_lt hcond, fun p hp hpd => ?_⟩
      rw [Nat.div_self (by omega)] at hpd
      exact absurd (Nat.dvd_one.mp hpd) hp.ne_one

/-- Uniqueness of Vaughan's canonical factorization `(ϖ, v, u)` with `v * u = m`. -/
theorem vaughan_factor_unique {M' ϖ₁ ϖ₂ v₁ v₂ u₁ u₂ : ℕ}
    (hM' : 1 ≤ M')
    (h1_gt : M' < v₁) (h1_min : v₁.minFac = ϖ₁) (h1_div : v₁ / ϖ₁ ≤ M')
    (h1_u : 1 ≤ u₁) (h1_usm : ∀ p : ℕ, p.Prime → p ∣ u₁ → p ≤ ϖ₁)
    (h2_gt : M' < v₂) (h2_min : v₂.minFac = ϖ₂) (h2_div : v₂ / ϖ₂ ≤ M')
    (h2_u : 1 ≤ u₂) (h2_usm : ∀ p : ℕ, p.Prime → p ∣ u₂ → p ≤ ϖ₂)
    (heq : v₁ * u₁ = v₂ * u₂) :
    ϖ₁ = ϖ₂ ∧ v₁ = v₂ ∧ u₁ = u₂ := by
  have hno_lt : ∀ {ϖa ϖb va vb ua ub : ℕ},
      M' < va → va.minFac = ϖa → va / ϖa ≤ M' →
      (∀ p : ℕ, p.Prime → p ∣ ua → p ≤ ϖa) →
      M' < vb → vb.minFac = ϖb →
      va * ua = vb * ub → ϖa < ϖb → False := by
    intro ϖa ϖb va vb ua ub hva_gt hva_min hva_div hua_sm hvb_gt hvb_min hmul hlt
    have hcop_vb_ua : Nat.Coprime vb ua := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set p := (Nat.gcd vb ua).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hp_dvd_vb : p ∣ vb := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hp_dvd_ua : p ∣ ua := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hge : ϖb ≤ p := by
        rw [← hvb_min]; exact Nat.minFac_le_of_dvd hp.two_le hp_dvd_vb
      have hle : p ≤ ϖa := hua_sm p hp hp_dvd_ua
      omega
    have hvb_dvd_va : vb ∣ va := hcop_vb_ua.dvd_of_dvd_mul_right ⟨ub, hmul⟩
    have hcop_vb_ϖa : Nat.Coprime vb ϖa := by
      have hϖa_prime : ϖa.Prime := by
        rw [← hva_min]; exact Nat.minFac_prime (by omega)
      rw [Nat.coprime_comm]
      refine hϖa_prime.coprime_iff_not_dvd.mpr (fun hd => ?_)
      have hge : ϖb ≤ ϖa := by
        rw [← hvb_min]; exact Nat.minFac_le_of_dvd hϖa_prime.two_le hd
      omega
    have hϖa_dvd_va : ϖa ∣ va := by rw [← hva_min]; exact Nat.minFac_dvd va
    have hvb_dvd_div : vb ∣ va / ϖa := by
      have h1 : vb ∣ ϖa * (va / ϖa) := by rwa [Nat.mul_div_cancel' hϖa_dvd_va]
      exact hcop_vb_ϖa.dvd_of_dvd_mul_left h1
    have hdiv_pos : 0 < va / ϖa := by
      rcases Nat.eq_zero_or_pos (va / ϖa) with hz | hpos
      · have : va = 0 := by rw [← Nat.mul_div_cancel' hϖa_dvd_va, hz, mul_zero]
        omega
      · exact hpos
    have hle : vb ≤ va / ϖa := Nat.le_of_dvd hdiv_pos hvb_dvd_div
    omega
  have hϖ_eq : ϖ₁ = ϖ₂ := by
    rcases lt_trichotomy ϖ₁ ϖ₂ with hlt | heq' | hgt
    · exact absurd hlt (fun h => hno_lt h1_gt h1_min h1_div h1_usm h2_gt h2_min heq h)
    · exact heq'
    · exact absurd hgt (fun h => hno_lt h2_gt h2_min h2_div h2_usm h1_gt h1_min heq.symm h)
  subst hϖ_eq
  have hfac_eq_ne : ∀ p : ℕ, p ≠ ϖ₁ → v₁.factorization p = v₂.factorization p := by
    intro p hne
    by_cases hp : p.Prime
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hn1 : ¬ (p ∣ v₁) := fun hd => by
          have : ϖ₁ ≤ p := by rw [← h1_min]; exact Nat.minFac_le_of_dvd hp.two_le hd
          omega
        have hn2 : ¬ (p ∣ v₂) := fun hd => by
          have : ϖ₁ ≤ p := by rw [← h2_min]; exact Nat.minFac_le_of_dvd hp.two_le hd
          omega
        rw [Nat.factorization_eq_zero_of_not_dvd hn1, Nat.factorization_eq_zero_of_not_dvd hn2]
      · have hnu1 : ¬ (p ∣ u₁) := fun hd => by have := h1_usm p hp hd; omega
        have hnu2 : ¬ (p ∣ u₂) := fun hd => by have := h2_usm p hp hd; omega
        have hf1 : (v₁ * u₁).factorization p = v₁.factorization p := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnu1, add_zero]
        have hf2 : (v₂ * u₂).factorization p = v₂.factorization p := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnu2, add_zero]
        rw [← hf1, ← hf2, heq]
    · rw [Nat.factorization_eq_zero_of_not_prime v₁ hp, Nat.factorization_eq_zero_of_not_prime v₂ hp]
  have hfac_at : v₁.factorization ϖ₁ = v₂.factorization ϖ₁ := by
    have hno_lt_val : ∀ {va vb : ℕ},
        M' < va → va.minFac = ϖ₁ →
        M' < vb → vb.minFac = ϖ₁ → vb / ϖ₁ ≤ M' →
        (∀ p, p ≠ ϖ₁ → va.factorization p = vb.factorization p) →
        va.factorization ϖ₁ < vb.factorization ϖ₁ → False := by
      intro va vb hva_gt _ hvb_gt hvb_min hvb_div hne_eq hlt_val
      have hϖ_dvd_vb : ϖ₁ ∣ vb := by rw [← hvb_min]; exact Nat.minFac_dvd vb
      have hϖ_prime : ϖ₁.Prime := by rw [← hvb_min]; exact Nat.minFac_prime (by omega)
      have hvb_div_pos : 0 < vb / ϖ₁ := by
        rcases Nat.eq_zero_or_pos (vb / ϖ₁) with hz | hpos
        · have : vb = 0 := by rw [← Nat.mul_div_cancel' hϖ_dvd_vb, hz, mul_zero]
          omega
        · exact hpos
      have hdvd : va ∣ vb / ϖ₁ := by
        refine (Nat.factorization_le_iff_dvd (by omega) (by omega)).mp (fun p => ?_)
        rw [Nat.factorization_div hϖ_dvd_vb, Finsupp.tsub_apply, hϖ_prime.factorization]
        by_cases hp : p = ϖ₁
        · subst hp; simp only [Finsupp.single_eq_same]; omega
        · simp [Ne.symm hp, hne_eq p hp]
      have hle : va ≤ vb / ϖ₁ := Nat.le_of_dvd hvb_div_pos hdvd
      omega
    rcases lt_trichotomy (v₁.factorization ϖ₁) (v₂.factorization ϖ₁) with hlt | heq' | hgt
    · exact absurd hlt (hno_lt_val h1_gt h1_min h2_gt h2_min h2_div hfac_eq_ne)
    · exact heq'
    · exact absurd hgt (hno_lt_val h2_gt h2_min h1_gt h1_min h1_div (fun p h => (hfac_eq_ne p h).symm))
  have hv_eq : v₁ = v₂ := by
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p = ϖ₁
    · subst hp; exact hfac_at
    · exact hfac_eq_ne p hp
  subst hv_eq
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < v₁) heq⟩

/-- Vaughan's canonical partition of `{m ∈ smoothSet P' R | M' < m ∧ Coprime m q}`
into triples `(ϖ, v, u)` with `ϖ ≤ R` prime, `v ∈ Ioc M' (M' * R)` coprime to `q`,
and `u ∈ smoothSet X ϖ` coprime to `q` with `u ≤ P' / v` (where `P' / (M' + 1) ≤ X`). -/
theorem sum_coprime_smooth_vaughan_partition {α : Type*} [AddCommMonoid α]
    (P' M' R q X : ℕ) (hM' : 1 ≤ M') (hX_ge : P' / (M' + 1) ≤ X) (F : ℕ → α) :
    ∑ m ∈ (smoothSet P' R).filter (fun m => M' < m ∧ Nat.Coprime m q), F m =
      ∑ ϖ ∈ (Finset.Icc 2 R).filter Nat.Prime,
        ∑ v ∈ (Finset.Ioc M' (M' * R)).filter
            (fun v => v.minFac = ϖ ∧ v / ϖ ≤ M' ∧ (∀ p ∈ v.primeFactors, p ≤ R) ∧ Nat.Coprime v q),
          ∑ u ∈ ((smoothSet X ϖ).filter (fun u => Nat.Coprime u q)).filter (fun u => u ≤ P' / v),
            F (v * u) := by
  set T := (smoothSet P' R).filter (fun m => M' < m ∧ Nat.Coprime m q)
  set Pset := (Finset.Icc 2 R).filter Nat.Prime
  let Vset : ℕ → Finset ℕ := fun ϖ =>
    (Finset.Ioc M' (M' * R)).filter
      (fun v => v.minFac = ϖ ∧ v / ϖ ≤ M' ∧ (∀ p ∈ v.primeFactors, p ≤ R) ∧ Nat.Coprime v q)
  let Uset : ℕ → ℕ → Finset ℕ := fun ϖ v =>
    ((smoothSet X ϖ).filter (fun u => Nat.Coprime u q)).filter (fun u => u ≤ P' / v)
  set SigmaT : Finset ((ϖ : ℕ) × (v : ℕ) × ℕ) :=
    Pset.sigma (fun ϖ => (Vset ϖ).sigma (fun v => Uset ϖ v))
  have hrhs : (∑ ϖ ∈ Pset, ∑ v ∈ Vset ϖ, ∑ u ∈ Uset ϖ v, F (v * u)) =
      ∑ x ∈ SigmaT, F (x.2.1 * x.2.2) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro ϖ _
    rw [Finset.sum_sigma]
  rw [hrhs]
  symm
  refine Finset.sum_nbij'
    (fun x => x.2.1 * x.2.2)
    (fun m => ⟨(vaughanV M' m).minFac, vaughanV M' m, m / vaughanV M' m⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨ϖ, v, u⟩ hx
    simp only [SigmaT, Finset.mem_sigma] at hx
    rcases hx with ⟨hϖ, hv, hu⟩
    have hϖ' := Finset.mem_filter.mp hϖ
    have hϖ_le_R : ϖ ≤ R := (Finset.mem_Icc.mp hϖ'.1).2
    have hv' := Finset.mem_filter.mp hv
    have hv_Ioc := Finset.mem_Ioc.mp hv'.1
    have hu' := Finset.mem_filter.mp hu
    have hu_f := Finset.mem_filter.mp hu'.1
    have hu_sm := mem_smoothSet_iff.mp hu_f.1
    rw [Finset.mem_filter, mem_smoothSet_iff]
    have hv1 : 1 ≤ v := by have := hv_Ioc.1; omega
    refine ⟨⟨one_le_mul_of_one_le_of_one_le hv1 hu_sm.1, ?_, ?_⟩, ?_, hv'.2.2.2.2.mul_left hu_f.2⟩
    · calc v * u ≤ v * (P' / v) := Nat.mul_le_mul_left v hu'.2
        _ ≤ P' := Nat.mul_div_le P' v
    · intro p hp hpd
      rcases hp.dvd_mul.mp hpd with hpv | hpu
      · exact hv'.2.2.2.1 p (Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩)
      · exact (hu_sm.2.2 p hp hpu).trans hϖ_le_R
    · calc M' < v := hv_Ioc.1
        _ = v * 1 := (mul_one v).symm
        _ ≤ v * u := Nat.mul_le_mul_left v hu_sm.1
  · intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hm_sm := mem_smoothSet_iff.mp hm'.1
    obtain ⟨hdvd, hgt, hdiv, husm⟩ := vaughanV_spec hM' hm'.2.1
    set v := vaughanV M' m
    set ϖ := v.minFac
    set u := m / v
    have hv_gt1 : 1 < v := by omega
    have hϖ_prime : ϖ.Prime := Nat.minFac_prime hv_gt1.ne'
    have hϖ_dvd_v : ϖ ∣ v := Nat.minFac_dvd v
    have hϖ_le_R : ϖ ≤ R := hm_sm.2.2 ϖ hϖ_prime (hϖ_dvd_v.trans hdvd)
    have hv_le_MR : v ≤ M' * R := by
      calc v = (v / ϖ) * ϖ := (Nat.div_mul_cancel hϖ_dvd_v).symm
        _ ≤ M' * R := Nat.mul_le_mul hdiv hϖ_le_R
    have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hu_le_div : u ≤ P' / v := Nat.div_le_div_right hm_sm.2.1
    have hu_le_X : u ≤ X :=
      hu_le_div.trans ((Nat.div_le_div_left (by omega : M' + 1 ≤ v) (by omega)).trans hX_ge)
    have hcop_v : Nat.Coprime v q := hm'.2.2.coprime_dvd_left hdvd
    have hcop_u : Nat.Coprime u q := hm'.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd)
    simp only [SigmaT, Finset.mem_sigma]
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hϖ_prime.two_le, hϖ_le_R⟩, hϖ_prime⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hv_le_MR⟩, rfl, hdiv, ?_, hcop_v⟩
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      exact hm_sm.2.2 p hp'.1 (hp'.2.1.trans hdvd)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_smoothSet_iff.mpr ⟨hu_pos, hu_le_X, husm⟩, hcop_u⟩, hu_le_div⟩
  · intro ⟨ϖ, v, u⟩ hx
    simp only [SigmaT, Finset.mem_sigma] at hx
    rcases hx with ⟨hϖ, hv, hu⟩
    have hv' := Finset.mem_filter.mp hv
    have hv_Ioc := Finset.mem_Ioc.mp hv'.1
    have hu' := Finset.mem_filter.mp hu
    have hu_sm := mem_smoothSet_iff.mp (Finset.mem_filter.mp hu'.1).1
    have hm_gt : M' < v * u := by
      calc M' < v := hv_Ioc.1
        _ = v * 1 := (mul_one v).symm
        _ ≤ v * u := Nat.mul_le_mul_left v hu_sm.1
    obtain ⟨hdvd, hgt, hdiv, husm⟩ := vaughanV_spec hM' hm_gt
    have hu'_pos : 1 ≤ v * u / vaughanV M' (v * u) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (by omega) hu_sm.1) hdvd) (by omega)
    have hmul_eq : vaughanV M' (v * u) * (v * u / vaughanV M' (v * u)) = v * u :=
      Nat.mul_div_cancel' hdvd
    obtain ⟨hϖeq, hveq, hueq⟩ := vaughan_factor_unique hM' hgt rfl hdiv hu'_pos husm
      hv_Ioc.1 hv'.2.1 hv'.2.2.1 hu_sm.1 hu_sm.2.2 hmul_eq
    exact Sigma.ext hϖeq (heq_of_eq (Sigma.ext hveq (heq_of_eq hueq)))
  · intro m hm
    have hm' := Finset.mem_filter.mp hm
    obtain ⟨hdvd, _, _, _⟩ := vaughanV_spec hM' hm'.2.1
    exact Nat.mul_div_cancel' hdvd

private theorem friablePart_mul_eq_left {d m q : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hfr : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q) (hcop : Nat.Coprime m q) :
    friablePart (d * m) q = d := by
  have hd0 : d ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hdm0 : d * m ≠ 0 := mul_ne_zero hd0 hm0
  unfold friablePart
  have hfilter : (d * m).primeFactors.filter (fun p => p ∣ q) = d.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hpdm, _⟩, hpq⟩
      refine ⟨hp, ?_, hd0⟩
      rcases hp.dvd_mul.mp hpdm with hpd | hpm
      · exact hpd
      · exact absurd (Nat.dvd_gcd hpm hpq) (by rw [hcop.gcd_eq_one]; exact hp.not_dvd_one)
    · rintro ⟨hp, hpd, _⟩
      exact ⟨⟨hp, hpd.trans (dvd_mul_right d m), hdm0⟩, hfr p hp hpd⟩
  rw [hfilter]
  have hcongr : ∏ p ∈ d.primeFactors, p ^ ((d * m).factorization p) =
      ∏ p ∈ d.primeFactors, p ^ (d.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have hnot_m : ¬ (p ∣ m) := fun hpm =>
      absurd (Nat.dvd_gcd hpm (hfr p hp'.1 hp'.2.1))
        (by rw [hcop.gcd_eq_one]; exact hp'.1.not_dvd_one)
    rw [Nat.factorization_mul hd0 hm0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot_m, add_zero]
  rw [hcongr]
  have h1 := Nat.prod_factorization_pow_eq_self hd0
  simpa [Finsupp.prod, Nat.support_factorization] using h1

private theorem coprimePart_mul_eq_right {d m q : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hfr : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q) (hcop : Nat.Coprime m q) :
    coprimePart (d * m) q = m := by
  have hdm0 : d * m ≠ 0 := mul_ne_zero (by omega) (by omega)
  have h1 := friablePart_mul_coprimePart hdm0 q
  rw [friablePart_mul_eq_left hd hm hfr hcop] at h1
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h1

/-- Membership characterization for `qFriableSet Q q`. -/
theorem mem_qFriableSet_iff {Q q d : ℕ} :
    d ∈ qFriableSet Q q ↔ 1 ≤ d ∧ d ≤ Q ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q := by
  classical
  simp only [qFriableSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private theorem sum_S3_friable_fiber (k P₁ M R q : ℕ) (α : ℝ) :
    ∑ n ∈ (smoothSet P₁ R).filter (fun n => M < n ∧ friablePart n q ≤ M),
        eAdd (α * ((n ^ k : ℕ) : ℝ)) =
      ∑ d ∈ (qFriableSet M q).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ R),
        ∑ m ∈ (smoothSet (P₁ / d) R).filter (fun m => M / d < m ∧ Nat.Coprime m q),
          eAdd (α * (((d * m : ℕ) : ℝ) ^ k)) := by
  have hmaps_d : ∀ n ∈ (smoothSet P₁ R).filter (fun n => M < n ∧ friablePart n q ≤ M),
      friablePart n q ∈ (qFriableSet M q).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ R) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn_sm := mem_smoothSet_iff.mp hn'.1
    have hn0 : n ≠ 0 := by omega
    have hmemP := friablePart_mem_qFriableSet (q := q) hn_sm.1 hn_sm.2.1
    rw [mem_qFriableSet_iff] at hmemP
    refine Finset.mem_filter.mpr ⟨mem_qFriableSet_iff.mpr ⟨hmemP.1, hn'.2.2, hmemP.2.2⟩, ?_⟩
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have hdvd : friablePart n q ∣ n := ⟨coprimePart n q, (friablePart_mul_coprimePart hn0 q).symm⟩
    exact hn_sm.2.2 p hp'.1 (hp'.2.1.trans hdvd)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_d]
  apply Finset.sum_congr rfl
  intro d hd
  have hd_f := Finset.mem_filter.mp hd
  have hd_fr := mem_qFriableSet_iff.mp hd_f.1
  refine Finset.sum_nbij' (fun n => coprimePart n q) (fun m => d * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnS := Finset.mem_filter.mp hn'.1
    have hn_sm := mem_smoothSet_iff.mp hnS.1
    have hn0 : n ≠ 0 := by omega
    have hfac : d * coprimePart n q = n := by
      rw [← hn'.2]; exact friablePart_mul_coprimePart hn0 q
    have hcp_pos : 1 ≤ coprimePart n q := coprimePart_pos hn0 q
    have hcp_le : coprimePart n q ≤ P₁ / d := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < d), mul_comm, hfac]; exact hn_sm.2.1
    have hcp_gt : M / d < coprimePart n q := by
      by_contra hle
      have h1 : coprimePart n q ≤ M / d := Nat.le_of_not_lt hle
      have h2 : d * coprimePart n q ≤ M := by
        calc d * coprimePart n q ≤ d * (M / d) := Nat.mul_le_mul_left d h1
          _ ≤ M := Nat.mul_div_le M d
      omega
    have hcp_sm : coprimePart n q ∈ smoothSet (P₁ / d) R := by
      rw [mem_smoothSet_iff]
      exact ⟨hcp_pos, hcp_le, fun p hp hpd => hn_sm.2.2 p hp (hpd.trans ⟨d, by rw [mul_comm, hfac]⟩)⟩
    exact Finset.mem_filter.mpr ⟨hcp_sm, hcp_gt, coprime_coprimePart n q⟩
  · intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hm_sm := mem_smoothSet_iff.mp hm'.1
    have hdm_le : d * m ≤ P₁ := by
      calc d * m ≤ d * (P₁ / d) := Nat.mul_le_mul_left d hm_sm.2.1
        _ ≤ P₁ := Nat.mul_div_le P₁ d
    have hdm_gt : M < d * m := by
      have h1 : M < d * (M / d + 1) := by
        have := Nat.div_add_mod M d
        have := Nat.mod_lt M (by omega : 0 < d)
        linarith [Nat.mul_add d (M / d) 1]
      have h2 : d * (M / d + 1) ≤ d * m := Nat.mul_le_mul_left d (by omega)
      omega
    have hfr_eq : friablePart (d * m) q = d :=
      friablePart_mul_eq_left hd_fr.1 hm_sm.1 hd_fr.2.2 hm'.2.2
    have hdm_sm : d * m ∈ smoothSet P₁ R := by
      rw [mem_smoothSet_iff]
      refine ⟨one_le_mul_of_one_le_of_one_le hd_fr.1 hm_sm.1, hdm_le, fun p hp hpd => ?_⟩
      rcases hp.dvd_mul.mp hpd with hpd1 | hpd2
      · exact hd_f.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd1, by omega⟩)
      · exact hm_sm.2.2 p hp hpd2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdm_sm, hdm_gt, ?_⟩, hfr_eq⟩
    rw [hfr_eq]; exact hd_fr.2.1
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (mem_smoothSet_iff.mp (Finset.mem_filter.mp hn'.1).1).1; omega
    rw [← hn'.2]; exact friablePart_mul_coprimePart hn0 q
  · intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hm_sm := mem_smoothSet_iff.mp hm'.1
    exact coprimePart_mul_eq_right hd_fr.1 hm_sm.1 hd_fr.2.2 hm'.2.2
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (mem_smoothSet_iff.mp (Finset.mem_filter.mp hn'.1).1).1; omega
    have hfac : d * coprimePart n q = n := by
      rw [← hn'.2]; exact friablePart_mul_coprimePart hn0 q
    rw [hfac]; push_cast; rfl

/-- Split `smoothWeylSum k P₁ R α` by `n ≤ M`, `M < friablePart n q`, and
`d = friablePart n q ∈ (qFriableSet M q).filter (R-smooth)` with `M / d < coprimePart n q`. -/
theorem norm_smoothWeylSum_friable_split (k P₁ M R q : ℕ) (hM : 1 ≤ M) (_hq : 1 ≤ q) (α : ℝ) :
    ‖smoothWeylSum k P₁ R α‖ ≤
      (M : ℝ) + ((qFriableSet P₁ q).card : ℝ) * ((P₁ / M : ℕ) : ℝ) +
      ∑ d ∈ (qFriableSet M q).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ R),
        ‖∑ m ∈ (smoothSet (P₁ / d) R).filter (fun m => M / d < m ∧ Nat.Coprime m q),
          eAdd (α * (((d * m : ℕ) : ℝ) ^ k))‖ := by
  set S := smoothSet P₁ R
  set S1 := S.filter (fun n => n ≤ M)
  set S2 := S.filter (fun n => M < n ∧ M < friablePart n q)
  set S3 := S.filter (fun n => M < n ∧ friablePart n q ≤ M)
  have hpart : ∑ n ∈ S, eAdd (α * ((n ^ k : ℕ) : ℝ)) =
      (∑ n ∈ S1, eAdd (α * ((n ^ k : ℕ) : ℝ))) +
      (∑ n ∈ S2, eAdd (α * ((n ^ k : ℕ) : ℝ))) +
      (∑ n ∈ S3, eAdd (α * ((n ^ k : ℕ) : ℝ))) := by
    have h12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have h12_3 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by omega),
        Finset.disjoint_filter.mpr (fun _ _ h2 h3 => by omega)⟩
    have hunion : S1 ∪ S2 ∪ S3 = S := by
      ext n
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
      · intro hn
        rcases le_or_gt n M with h1 | h1
        · exact Or.inl (Or.inl ⟨hn, h1⟩)
        · rcases lt_or_ge M (friablePart n q) with h2 | h2
          · exact Or.inl (Or.inr ⟨hn, h1, h2⟩)
          · exact Or.inr ⟨hn, h1, h2⟩
    rw [← hunion, Finset.sum_union h12_3, Finset.sum_union h12]
  have hS1 : ‖∑ n ∈ S1, eAdd (α * ((n ^ k : ℕ) : ℝ))‖ ≤ (M : ℝ) := by
    have hsub : S1 ⊆ Finset.Icc 1 M := fun n hn => by
      have h1 := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(mem_smoothSet_iff.mp h1.1).1, h1.2⟩
    calc ‖∑ n ∈ S1, eAdd (α * ((n ^ k : ℕ) : ℝ))‖
        ≤ ∑ n ∈ S1, ‖eAdd (α * ((n ^ k : ℕ) : ℝ))‖ := norm_sum_le _ _
      _ = (S1.card : ℝ) := by
          rw [Finset.sum_congr rfl (fun _ _ => norm_eAdd _)]; simp
      _ ≤ ((Finset.Icc 1 M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (M : ℝ) := by simp
  have hS2 : ‖∑ n ∈ S2, eAdd (α * ((n ^ k : ℕ) : ℝ))‖ ≤
      ((qFriableSet P₁ q).card : ℝ) * ((P₁ / M : ℕ) : ℝ) := by
    have hcard : S2.card ≤ (qFriableSet P₁ q).card * (P₁ / M) := by
      set target : Finset (ℕ × ℕ) := qFriableSet P₁ q ×ˢ Finset.Icc 1 (P₁ / M)
      have hmaps : Set.MapsTo (fun n => (friablePart n q, coprimePart n q)) (S2 : Set ℕ) (target : Set (ℕ × ℕ)) := by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hn_sm := mem_smoothSet_iff.mp hn'.1
        have hn0 : n ≠ 0 := by omega
        have hfac := friablePart_mul_coprimePart hn0 q
        have hfr_mem : friablePart n q ∈ qFriableSet P₁ q :=
          friablePart_mem_qFriableSet hn_sm.1 hn_sm.2.1
        have hcp_pos : 1 ≤ coprimePart n q := coprimePart_pos hn0 q
        have hcp_le : coprimePart n q ≤ P₁ / M := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
          calc coprimePart n q * M ≤ coprimePart n q * friablePart n q :=
                Nat.mul_le_mul_left _ (le_of_lt hn'.2.2)
            _ = n := by rw [mul_comm]; exact hfac
            _ ≤ P₁ := hn_sm.2.1
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hfr_mem, Finset.mem_Icc.mpr ⟨hcp_pos, hcp_le⟩⟩)
      have hinj : Set.InjOn (fun n => (friablePart n q, coprimePart n q)) (S2 : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        have h1 : n₁ ≠ 0 := by have := (mem_smoothSet_iff.mp (Finset.mem_filter.mp hn₁).1).1; omega
        have h2 : n₂ ≠ 0 := by have := (mem_smoothSet_iff.mp (Finset.mem_filter.mp hn₂).1).1; omega
        have hf : friablePart n₁ q = friablePart n₂ q := congrArg Prod.fst heq
        have hc : coprimePart n₁ q = coprimePart n₂ q := congrArg Prod.snd heq
        rw [← friablePart_mul_coprimePart h1 q, ← friablePart_mul_coprimePart h2 q, hf, hc]
      calc S2.card ≤ target.card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = (qFriableSet P₁ q).card * (P₁ / M) := by rw [Finset.card_product, Nat.card_Icc]; simp
    calc ‖∑ n ∈ S2, eAdd (α * ((n ^ k : ℕ) : ℝ))‖
        ≤ ∑ n ∈ S2, ‖eAdd (α * ((n ^ k : ℕ) : ℝ))‖ := norm_sum_le _ _
      _ = (S2.card : ℝ) := by
          rw [Finset.sum_congr rfl (fun _ _ => norm_eAdd _)]; simp
      _ ≤ ((qFriableSet P₁ q).card : ℝ) * ((P₁ / M : ℕ) : ℝ) := by exact_mod_cast hcard
  have hS3 : ‖∑ n ∈ S3, eAdd (α * ((n ^ k : ℕ) : ℝ))‖ ≤
      ∑ d ∈ (qFriableSet M q).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ R),
        ‖∑ m ∈ (smoothSet (P₁ / d) R).filter (fun m => M / d < m ∧ Nat.Coprime m q),
          eAdd (α * (((d * m : ℕ) : ℝ) ^ k))‖ := by
    rw [show ∑ n ∈ S3, eAdd (α * ((n ^ k : ℕ) : ℝ)) =
      ∑ d ∈ (qFriableSet M q).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ R),
        ∑ m ∈ (smoothSet (P₁ / d) R).filter (fun m => M / d < m ∧ Nat.Coprime m q),
          eAdd (α * (((d * m : ℕ) : ℝ) ^ k)) from sum_S3_friable_fiber k P₁ M R q α]
    exact norm_sum_le _ _
  have htri : ‖smoothWeylSum k P₁ R α‖ ≤
      ‖∑ n ∈ S1, eAdd (α * ((n ^ k : ℕ) : ℝ))‖ +
      ‖∑ n ∈ S2, eAdd (α * ((n ^ k : ℕ) : ℝ))‖ +
      ‖∑ n ∈ S3, eAdd (α * ((n ^ k : ℕ) : ℝ))‖ := by
    have heq : smoothWeylSum k P₁ R α =
        (∑ n ∈ S1, eAdd (α * ((n ^ k : ℕ) : ℝ))) +
        (∑ n ∈ S2, eAdd (α * ((n ^ k : ℕ) : ℝ))) +
        (∑ n ∈ S3, eAdd (α * ((n ^ k : ℕ) : ℝ))) := hpart
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
