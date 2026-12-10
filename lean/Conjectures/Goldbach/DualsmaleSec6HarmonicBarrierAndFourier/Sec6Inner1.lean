import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section5And6Deep
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Cores
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.TailAndSection6
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Analytic
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF4
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-
Copyright (C) Dave Goel 2026-now. Licensed under the Apache License, Version 2.0.
Adapted from https://github.com/david44hello/paper_dual-mean-value-conjecture
Source file: lean/DualSmale/Proofs/Section6InnerAndEstimates.lean
-/

section
noncomputable section

namespace DualSmale.Proofs

open DualSmale Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial


lemma hasDerivAt_finset_prod_complex' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f f' : ι → ℝ → ℂ) (a : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i a) a) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, f' i a * ∏ k ∈ s.erase i, f k a) a := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const a (1 : ℂ)
  | @insert j t hjt ih =>
    have hj : HasDerivAt (f j) (f' j a) a := hf j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, HasDerivAt (f i) (f' i a) a := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod := hj.mul (ih ht)
    have hfun : (fun x => ∏ i ∈ insert j t, f i x) = fun x => f j x * ∏ i ∈ t, f i x := by
      ext x; exact Finset.prod_insert hjt
    rw [hfun]
    convert hprod using 1
    rw [Finset.sum_insert hjt, Finset.erase_insert hjt, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hij : j ≠ i := fun h => hjt (h ▸ hi)
    have herase : (insert j t).erase i = insert j (t.erase i) := Finset.erase_insert_of_ne hij
    have hj_not : j ∉ t.erase i := fun h => hjt (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hj_not]; ring

lemma finset_prod_le_prod_nonneg' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)

lemma integrableOn_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : Set α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) U μ) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) U μ := by
  induction s using Finset.induction_on with
  | empty => simpa using (integrableOn_zero (s := U) (μ := μ))
  | @insert a t hat ih =>
    have hcongr : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma setIntegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : Set α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) U μ) :
    ∫ x in U, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x in U, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hcongr : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum_aux t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hat]

lemma continuousOn_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    {U : Set α} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) U := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const (c := (0 : ℂ)) (s := U))
  | @insert a t hat ih =>
    have hcongr : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma continuousAt_finset_prod_aux {α ι : Type*} [TopologicalSpace α]
    {x₀ : α} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x => ∏ i ∈ s, f i x) x₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const (y := (1 : ℂ)) (x := x₀))
  | @insert a t hat ih =>
    have hcongr : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x := by
      ext x; exact Finset.prod_insert hat
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Part 1: Product Definitions, Majorants & Quantitative Holomorphic Inverse Function Theorem -/

/-- Outer critical-factor product `B(z) = ∏_{l=1}^N (1 - α_l z)`. -/
def outerProd {N : ℕ} (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∏ l : Fin N, (1 - α l * z)

/-- Inner critical-factor product `E(z) = ∏_{i=1}^k (1 - z / x_i)`. -/
def innerProd {k : ℕ} (x : Fin k → ℂ) (z : ℂ) : ℂ :=
  ∏ i : Fin k, (1 - z / x i)

/-- Convex quadratic majorant `m(z) = -N Re z + N (1 + v) |z|² / 2` for `log |B(z)|`. -/
def quadMajorant (N : ℕ) (v : ℝ) (z : ℂ) : ℝ :=
  -(N : ℝ) * z.re + (N : ℝ) * (1 + v) * ‖z‖ ^ 2 / 2

/-- Inner-site logarithmic counting function `Λ(ρ) = ∑_{i=1}^k log(1 + ρ / (N |x_i|))`. -/
def lambdaCount (N k : ℕ) (x : Fin k → ℂ) (ρ : ℝ) : ℝ :=
  ∑ i : Fin k, Real.log (1 + ρ / ((N : ℝ) * ‖x i‖))

/-- Antiderivative `G(z) = ∫₀¹ z B(t z) E(t z) dt` with `G(0) = 0` and `G'(z) = B(z) E(z)`. -/
def factoredAntideriv {N k : ℕ} (α : Fin N → ℂ) (x : Fin k → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * outerProd α ((t : ℂ) * z) * innerProd x ((t : ℂ) * z)

lemma exists_outer_re_ge_one {N : ℕ} (hN : 1 ≤ N) (α : Fin N → ℂ)
    (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) :
    ∃ j : Fin N, (1 : ℝ) ≤ (α j).re := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ l : Fin N, α l = (N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (N : ℂ) * w) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1
    exact h1
  have hsum_re : ∑ l : Fin N, (α l).re = (N : ℝ) := by
    have h1 := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h1
  by_contra hall
  push_neg at hall
  have hlt : ∑ l : Fin N, (α l).re < ∑ _l : Fin N, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun l _ => hall l)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
  linarith

/-- Exact quadratic majorant bound `log ‖B(z)‖ ≤ -N Re z + N (1 + v) ‖z‖² / 2` whenever
    `N⁻¹ ∑ α_l = 1` and `v = N⁻¹ ∑ ‖α_l - 1‖²`. -/
theorem outerProd_log_norm_le_quadMajorant {N : ℕ} (hN : 1 ≤ N) (α : Fin N → ℂ)
    (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1)
    {z : ℂ} (hBne : outerProd α z ≠ 0) :
    let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
    Real.log ‖outerProd α z‖ ≤ quadMajorant N v z := by
  intro v
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_α : ∑ l : Fin N, α l = (N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (N : ℂ) * w) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1; exact h1
  have hsum_re : ∑ l : Fin N, (α l).re = (N : ℝ) := by
    have h1 := congrArg Complex.re hsum_α; simpa [Complex.re_sum] using h1
  have hsum_im : ∑ l : Fin N, (α l).im = 0 := by
    have h1 := congrArg Complex.im hsum_α; simpa [Complex.im_sum] using h1
  have hsum_normSq : ∑ l : Fin N, ‖α l‖ ^ 2 = (N : ℝ) * (1 + v) := by
    have hexp : ∀ l : Fin N, ‖α l - 1‖ ^ 2 = ‖α l‖ ^ 2 - 2 * (α l).re + 1 := fun l => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp; ring
    have hv_mul : ∑ l : Fin N, ‖α l - 1‖ ^ 2 = (N : ℝ) * v := by
      dsimp [v]; field_simp [hN_pos.ne']
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_re] at hv_mul
    linarith
  have hfac_ne : ∀ l : Fin N, 1 - α l * z ≠ 0 := by
    intro l h0
    apply hBne
    unfold outerProd
    exact Finset.prod_eq_zero (Finset.mem_univ l) h0
  have hlog_eq : Real.log ‖outerProd α z‖ = ∑ l : Fin N, Real.log ‖1 - α l * z‖ := by
    unfold outerProd
    rw [norm_prod, Real.log_prod (fun l _ => norm_ne_zero_iff.mpr (hfac_ne l))]
  rw [hlog_eq]
  have hterm : ∀ l : Fin N, Real.log ‖1 - α l * z‖ ≤ -(α l * z).re + ‖α l‖ ^ 2 * ‖z‖ ^ 2 / 2 := by
    intro l
    have h1 := prop_5_1_log_factor_and_exact_J.1 1 (α l * z) (by simpa using hfac_ne l)
    simpa [norm_mul, mul_pow] using h1
  have hsum_le : ∑ l : Fin N, Real.log ‖1 - α l * z‖ ≤
      ∑ l : Fin N, (-(α l * z).re + ‖α l‖ ^ 2 * ‖z‖ ^ 2 / 2) :=
    Finset.sum_le_sum (fun l _ => hterm l)
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_le
  have hre_sum : ∑ l : Fin N, (α l * z).re = (N : ℝ) * z.re := by
    have h1 : ∑ l : Fin N, (α l * z).re = ((∑ l : Fin N, α l) * z).re := by
      rw [Finset.sum_mul, Complex.re_sum]
    rw [h1, hsum_α]; simp
  have hsq_sum : ∑ l : Fin N, ‖α l‖ ^ 2 * ‖z‖ ^ 2 / 2 = (N : ℝ) * (1 + v) * ‖z‖ ^ 2 / 2 := by
    have hrew : ∀ l : Fin N, ‖α l‖ ^ 2 * ‖z‖ ^ 2 / 2 = ‖α l‖ ^ 2 * (‖z‖ ^ 2 / 2) := fun _ => by ring
    simp_rw [hrew, ← Finset.sum_mul, hsum_normSq]; ring
  rw [hre_sum, hsq_sum] at hsum_le
  simpa [quadMajorant] using hsum_le

/-- Norm form of `outerProd_log_norm_le_quadMajorant`: holds even when `outerProd α z = 0`! -/
theorem outerProd_norm_le_exp_quadMajorant {N : ℕ} (hN : 1 ≤ N) (α : Fin N → ℂ)
    (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (z : ℂ) :
    let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
    ‖outerProd α z‖ ≤ Real.exp (quadMajorant N v z) := by
  intro v
  by_cases hB : outerProd α z = 0
  · rw [hB, norm_zero]; exact (Real.exp_pos _).le
  · have h1 := outerProd_log_norm_le_quadMajorant hN α hmean hB
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hB)).mp h1

/-- Inner product upper bound `‖E(z)‖ ≤ exp(Λ(N ‖z‖))` and `‖E(z)‖ ≤ exp(T ‖z‖)`. -/
theorem innerProd_norm_bounds {N k : ℕ} (hN : 1 ≤ N) (x : Fin k → ℂ) (hx : ∀ i, x i ≠ 0) (z : ℂ) :
    ‖innerProd x z‖ ≤ Real.exp (lambdaCount N k x ((N : ℝ) * ‖z‖)) ∧
    ‖innerProd x z‖ ≤ Real.exp ((∑ i : Fin k, ‖(x i)⁻¹‖) * ‖z‖) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : ∀ i : Fin k, ‖1 - z / x i‖ ≤ 1 + ‖z‖ / ‖x i‖ := fun i => by
    calc ‖1 - z / x i‖ ≤ ‖(1 : ℂ)‖ + ‖z / x i‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ / ‖x i‖ := by rw [norm_one, norm_div]
  constructor
  · unfold innerProd lambdaCount
    rw [norm_prod, Real.exp_sum]
    refine finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    have hpos : 0 < 1 + (N : ℝ) * ‖z‖ / ((N : ℝ) * ‖x i‖) := by positivity
    rw [Real.exp_log hpos]
    have hdiv : (N : ℝ) * ‖z‖ / ((N : ℝ) * ‖x i‖) = ‖z‖ / ‖x i‖ :=
      mul_div_mul_left ‖z‖ ‖x i‖ hN_pos.ne'
    rw [hdiv]; exact hfac i
  · unfold innerProd
    rw [norm_prod, Finset.sum_mul, Real.exp_sum]
    refine finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    have h1 := hfac i
    have h2 : 1 + ‖z‖ / ‖x i‖ = ‖(x i)⁻¹‖ * ‖z‖ + 1 := by
      rw [norm_inv, div_eq_inv_mul, mul_comm, add_comm]
    rw [h2] at h1
    exact h1.trans (Real.add_one_le_exp _)

/-- Product-minus-one bound: `‖∏_{i=1}^k (1 + a_i) - 1‖ ≤ (∑ ‖a_i‖) * exp(∑ ‖a_i‖)`. -/
lemma prod_one_add_sub_one_norm_le {ι : Type*} (S : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ S, (1 + a i)) - 1‖ ≤ (∑ i ∈ S, ‖a i‖) * Real.exp (∑ i ∈ S, ‖a i‖) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    have hsplit : (1 + a i) * (∏ j ∈ s, (1 + a j)) - 1 =
        ((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j)) := by ring
    rw [hsplit]
    have hprod_le : ‖∏ j ∈ s, (1 + a j)‖ ≤ Real.exp (∑ j ∈ s, ‖a j‖) := by
      rw [norm_prod, Real.exp_sum]
      exact finset_prod_le_prod_nonneg' s _ _ (fun _ _ => norm_nonneg _) (fun j _ =>
        (norm_add_le _ _).trans (by rw [norm_one]; linarith [Real.add_one_le_exp ‖a j‖]))
    have hexp_ge1 : 1 ≤ Real.exp ‖a i‖ := Real.one_le_exp (norm_nonneg _)
    have hsum_nn : 0 ≤ ∑ j ∈ s, ‖a j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    calc ‖((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j))‖
        ≤ ‖(∏ j ∈ s, (1 + a j)) - 1‖ + ‖a i‖ * ‖∏ j ∈ s, (1 + a j)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (∑ j ∈ s, ‖a j‖) * Real.exp (∑ j ∈ s, ‖a j‖) + ‖a i‖ * Real.exp (∑ j ∈ s, ‖a j‖) := add_le_add ih (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
      _ = (‖a i‖ + ∑ j ∈ s, ‖a j‖) * Real.exp (∑ j ∈ s, ‖a j‖) := by ring
      _ ≤ (‖a i‖ + ∑ j ∈ s, ‖a j‖) * Real.exp (‖a i‖ + ∑ j ∈ s, ‖a j‖) := by
          rw [Real.exp_add]
          have hle : Real.exp (∑ j ∈ s, ‖a j‖) ≤ Real.exp ‖a i‖ * Real.exp (∑ j ∈ s, ‖a j‖) :=
            le_mul_of_one_le_left (Real.exp_pos _).le hexp_ge1
          exact mul_le_mul_of_nonneg_left hle (add_nonneg (norm_nonneg _) hsum_nn)

/-- Exponential-minus-one bound on `ℂ`: `‖exp w - 1‖ ≤ ‖w‖ * exp ‖w‖`. -/
lemma norm_cexp_sub_one_le (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hftc : Complex.exp w - 1 = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.exp ((t : ℂ) * w))
      (f' := fun t => w * Complex.exp ((t : ℂ) * w))
      (fun t _ => by
        have ht : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w t := by
          simpa [one_mul] using (hasDerivAt_id t).ofReal_comp.mul_const w
        exact (ht.cexp).congr_deriv (by ring))
      ((continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1)
    simpa using h1.symm
  rw [hftc]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => w * Complex.exp ((t : ℂ) * w))
    (C := ‖w‖ * Real.exp ‖w‖) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Complex.norm_exp]
      have hre : ((t : ℂ) * w).re ≤ ‖w‖ := by
        calc ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
          _ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
          _ = ‖w‖ := one_mul _
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg w))
  simpa using hbound

/-- Standard Gamma-type exponential tail integrals on `[0, ∞)` (`∫₀^A e^{-c t} dt ≤ 1/c`,
    `∫₀^A t e^{-c t} dt ≤ 1/c²`). -/
lemma integral_exp_neg_le {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    (∫ t in (0 : ℝ)..A, Real.exp (-c * t)) ≤ 1 / c := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -Real.exp (-c * t) / c)
    (f' := fun t => Real.exp (-c * t))
    (fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      have h2 := ((h1.exp).fun_neg).div_const c
      refine h2.congr_deriv ?_; field_simp [hc.ne'])
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 A)
  rw [hftc]; simp only [mul_zero, Real.exp_zero]
  have hpos : 0 < Real.exp (-c * A) / c := div_pos (Real.exp_pos _) hc
  have hrew : -Real.exp (-c * A) / c - -1 / c = 1 / c - Real.exp (-c * A) / c := by ring
  linarith

lemma integral_mul_exp_neg_le {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    (∫ t in (0 : ℝ)..A, t * Real.exp (-c * t)) ≤ 1 / c ^ 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -(c * t + 1) * Real.exp (-c * t) / c ^ 2)
    (f' := fun t => t * Real.exp (-c * t))
    (fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => -(c * x + 1)) (-c) t := by
        have h1a : HasDerivAt (fun x : ℝ => c * x + 1) c t := by
          simpa using ((hasDerivAt_id t).const_mul c).add_const 1
        simpa using h1a.fun_neg
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (-c * Real.exp (-c * t)) t := by
        have h2a : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by
          simpa using (hasDerivAt_id t).const_mul (-c)
        exact h2a.exp.congr_deriv (by ring)
      have h3 := (h1.mul h2).div_const (c ^ 2)
      refine h3.congr_deriv ?_; field_simp [hc.ne']; ring)
    ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 A)
  rw [hftc]; simp only [mul_zero, zero_add, Real.exp_zero, mul_one]
  have hnn : 0 ≤ (c * A + 1) * Real.exp (-c * A) / c ^ 2 := by positivity
  have hrew : -(c * A + 1) * Real.exp (-c * A) / c ^ 2 - -1 / c ^ 2 =
      1 / c ^ 2 - (c * A + 1) * Real.exp (-c * A) / c ^ 2 := by ring
  linarith

/-- **Quantitative Holomorphic Inverse Function Theorem (Banach Contraction):**
    If `f : ℂ → ℂ` is holomorphic on `B(0, R)` (`R > 0`), `f 0 = 0`, and `‖f'(z) - 1‖ ≤ 1/2` on
    `B(0, R)`, then `f` is bi-Lipschitz and injective on `B(0, R)`, and admits a unique holomorphic
    inverse `ψ : ℂ → ℂ` on `B(0, R / 2)` satisfying:
    - `ψ 0 = 0`, `f (ψ ζ) = ζ`, `ψ (f z) = z` (for `‖f z‖ < R / 2`),
    - `‖ψ ζ‖ ≤ 2 ‖ζ‖`, `‖ψ ζ₁ - ψ ζ₂‖ ≤ 2 ‖ζ₁ - ζ₂‖`,
    - `HasDerivAt ψ ((deriv f (ψ ζ))⁻¹) ζ` and `‖deriv ψ ζ‖ ≤ 2` on `B(0, R / 2)`. -/
theorem holomorphic_quantitative_inverse {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hf0 : f 0 = 0)
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖deriv f z - 1‖ ≤ 1 / 2) :
    (∀ z₁ ∈ Metric.ball (0 : ℂ) R, ∀ z₂ ∈ Metric.ball (0 : ℂ) R,
      (1 / 2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ ∧ ‖f z₁ - f z₂‖ ≤ (3 / 2 : ℝ) * ‖z₁ - z₂‖) ∧
    ∃ ψ : ℂ → ℂ,
      ψ 0 = 0 ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 (R / 2)) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) (R / 2),
        ψ ζ ∈ Metric.ball (0 : ℂ) R ∧
        f (ψ ζ) = ζ ∧
        ‖ψ ζ‖ ≤ 2 * ‖ζ‖ ∧
        HasDerivAt ψ ((deriv f (ψ ζ))⁻¹) ζ ∧
        ‖deriv ψ ζ‖ ≤ 2) ∧
      (∀ ζ₁ ∈ Metric.ball (0 : ℂ) (R / 2), ∀ ζ₂ ∈ Metric.ball (0 : ℂ) (R / 2),
        (2 / 3 : ℝ) * ‖ζ₁ - ζ₂‖ ≤ ‖ψ ζ₁ - ψ ζ₂‖ ∧ ‖ψ ζ₁ - ψ ζ₂‖ ≤ 2 * ‖ζ₁ - ζ₂‖) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R, f z ∈ Metric.ball (0 : ℂ) (R / 2) → ψ (f z) = z) := by
  -- Contraction bound on `g(z) := f z - z`: `‖g z₁ - g z₂‖ ≤ (1 / 2) * ‖z₁ - z₂‖` on `B(0, R)`!
  let g : ℂ → ℂ := fun z => f z - z
  have hg_lip : ∀ z₁ ∈ Metric.ball (0 : ℂ) R, ∀ z₂ ∈ Metric.ball (0 : ℂ) R,
      ‖g z₁ - g z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z₂ + (t : ℂ) * (z₁ - z₂) ∈ Metric.ball (0 : ℂ) R := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hconv := (convex_ball (0 : ℂ) R) hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hrew : (1 - t) • z₂ + t • z₁ = z₂ + (t : ℂ) * (z₁ - z₂) := by
        simp only [Complex.real_smul]; push_cast; ring
      rwa [hrew] at hconv
    have hftc : g z₁ - g z₂ = ∫ t in (0 : ℝ)..1, (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) * (z₁ - z₂) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => g (z₂ + (s : ℂ) * (z₁ - z₂)))
            ((deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) * (z₁ - z₂)) t := by
        intro t ht
        have hgd : HasDerivAt g (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) (z₂ + (t : ℂ) * (z₁ - z₂)) :=
          ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hseg t ht))).hasDerivAt).sub (hasDerivAt_id _)
        have hlin : HasDerivAt (fun s : ℝ => z₂ + (s : ℂ) * (z₁ - z₂)) (z₁ - z₂) t := by
          simpa [one_mul] using ((hasDerivAt_id t).ofReal_comp.mul_const (z₁ - z₂)).const_add z₂
        refine ((hgd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin).congr_deriv ?_
        change (z₁ - z₂) * (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) =
          (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) * (z₁ - z₂)
        exact mul_comm _ _
      have hc : ContinuousOn (fun t : ℝ => (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) * (z₁ - z₂)) (Set.Icc 0 1) := by
        have hd_c : ContinuousOn (deriv f) (Metric.ball 0 R) :=
          ((hf.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
        have hmaps : MapsTo (fun t : ℝ => z₂ + (t : ℂ) * (z₁ - z₂)) (Set.Icc 0 1) (Metric.ball 0 R) :=
          fun t ht => hseg t (by rwa [Set.uIcc_of_le zero_le_one])
        exact ((hd_c.comp (by fun_prop) hmaps).sub continuousOn_const).mul continuousOn_const
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)
      simpa using h1.symm
    rw [hftc]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ => (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) * (z₁ - z₂))
      (C := (1 / 2 : ℝ) * ‖z₁ - z₂‖) (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hderiv _ (hseg t (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩)))
          (norm_nonneg _))
    simpa using hb
  have hbilip : ∀ z₁ ∈ Metric.ball (0 : ℂ) R, ∀ z₂ ∈ Metric.ball (0 : ℂ) R,
      (1 / 2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ ∧ ‖f z₁ - f z₂‖ ≤ (3 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hgl := hg_lip z₁ hz₁ z₂ hz₂
    have hid : f z₁ - f z₂ = (z₁ - z₂) + (g z₁ - g z₂) := by dsimp [g]; ring
    constructor
    · have h1 := norm_sub_norm_le (z₁ - z₂) (-(g z₁ - g z₂))
      rw [sub_neg_eq_add, norm_neg, ← hid] at h1
      linarith
    · rw [hid]
      exact (norm_add_le _ _).trans (by linarith)
  -- Existence of unique solution `f z = ζ` in `closedBall 0 (2 ‖ζ‖) ⊆ ball 0 R` for each `‖ζ‖ < R / 2`!
  have hex_inv : ∀ ζ ∈ Metric.ball (0 : ℂ) (R / 2),
      ∃ z ∈ Metric.ball (0 : ℂ) R, f z = ζ ∧ ‖z‖ ≤ 2 * ‖ζ‖ := by
    intro ζ hζ
    have hζ_lt : ‖ζ‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    let S : Set ℂ := Metric.closedBall (0 : ℂ) (2 * ‖ζ‖)
    have hS_sub : S ⊆ Metric.ball (0 : ℂ) R := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]; linarith
    -- Map `T : S → S`, `T z := ζ - g z` is `(1/2)`-contracting on complete nonempty `S`!
    let T : S → S := fun ⟨z, hz⟩ =>
      ⟨ζ - g z, by
        have hzS : z ∈ S := hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
        have hg0 : g 0 = 0 := by simp [g, hf0]
        have hgz : ‖g z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
          have := hg_lip z (hS_sub hzS) 0 (Metric.mem_ball_self hR)
          simpa [hg0] using this
        calc ‖ζ - g z‖ ≤ ‖ζ‖ + ‖g z‖ := norm_sub_le _ _
          _ ≤ ‖ζ‖ + (1 / 2 : ℝ) * ‖z‖ := by linarith
          _ ≤ 2 * ‖ζ‖ := by linarith⟩
    have hT_contr : ContractingWith (1 / 2 : NNReal) T := by
      refine ⟨by norm_num, ?_⟩
      intro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
      rw [edist_dist, edist_dist]
      have hd : dist (T ⟨z₁, hz₁⟩) (T ⟨z₂, hz₂⟩) ≤ (1 / 2 : ℝ) * dist z₁ z₂ := by
        rw [Subtype.dist_eq]
        dsimp [T]
        rw [dist_eq_norm, dist_eq_norm]
        have hrew : (ζ - g z₁) - (ζ - g z₂) = -(g z₁ - g z₂) := by ring
        rw [hrew, norm_neg]
        exact hg_lip z₁ (hS_sub hz₁) z₂ (hS_sub hz₂)
      have hnn : (1 / 2 : NNReal) * ENNReal.ofReal (dist z₁ z₂) = ENNReal.ofReal ((1 / 2 : ℝ) * dist z₁ z₂) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp
      simpa [Subtype.dist_eq, hnn] using ENNReal.ofReal_le_ofReal hd
    haveI : CompleteSpace S := (isClosed_closedBall (x := (0 : ℂ)) (ε := 2 * ‖ζ‖)).completeSpace_coe
    haveI : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
    let fix : S := hT_contr.fixedPoint T
    have hfix : T fix = fix := hT_contr.fixedPoint_isFixedPt
    have hval : ζ - g fix.1 = fix.1 := congrArg Subtype.val hfix
    have hfz : f fix.1 = ζ := by dsimp [g] at hval; linear_combination -hval
    have hfix_mem : fix.1 ∈ Metric.closedBall (0 : ℂ) (2 * ‖ζ‖) := fix.2
    have hnorm : ‖fix.1‖ ≤ 2 * ‖ζ‖ := by rwa [Metric.mem_closedBall, dist_zero_right] at hfix_mem
    exact ⟨fix.1, hS_sub fix.2, hfz, hnorm⟩
  -- Define `ψ : ℂ → ℂ` via `Classical.choose`:
  let ψ : ℂ → ℂ := fun ζ =>
    if h : ζ ∈ Metric.ball (0 : ℂ) (R / 2) then (hex_inv ζ h).choose else 0
  have hψ_spec : ∀ ζ ∈ Metric.ball (0 : ℂ) (R / 2),
      ψ ζ ∈ Metric.ball (0 : ℂ) R ∧ f (ψ ζ) = ζ ∧ ‖ψ ζ‖ ≤ 2 * ‖ζ‖ := fun ζ hζ => by
    dsimp [ψ]; rw [dif_pos hζ]; exact (hex_inv ζ hζ).choose_spec
  have hψ0 : ψ 0 = 0 := by
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (R / 2) := Metric.mem_ball_self (half_pos hR)
    have h1 := (hψ_spec 0 h0mem).2.2
    simp only [norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.mp h1
  have hψ_bilip : ∀ ζ₁ ∈ Metric.ball (0 : ℂ) (R / 2), ∀ ζ₂ ∈ Metric.ball (0 : ℂ) (R / 2),
      (2 / 3 : ℝ) * ‖ζ₁ - ζ₂‖ ≤ ‖ψ ζ₁ - ψ ζ₂‖ ∧ ‖ψ ζ₁ - ψ ζ₂‖ ≤ 2 * ‖ζ₁ - ζ₂‖ := by
    intro ζ₁ h₁ ζ₂ h₂
    have hb := hbilip (ψ ζ₁) (hψ_spec ζ₁ h₁).1 (ψ ζ₂) (hψ_spec ζ₂ h₂).1
    rw [(hψ_spec ζ₁ h₁).2.1, (hψ_spec ζ₂ h₂).2.1] at hb
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hψ_left_inv : ∀ z ∈ Metric.ball (0 : ℂ) R, f z ∈ Metric.ball (0 : ℂ) (R / 2) → ψ (f z) = z := by
    intro z hz hfz
    have hb := (hbilip (ψ (f z)) (hψ_spec (f z) hfz).1 z hz).1
    rw [(hψ_spec (f z) hfz).2.1, sub_self, norm_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  have hψ_deriv : ∀ ζ ∈ Metric.ball (0 : ℂ) (R / 2),
      HasDerivAt ψ ((deriv f (ψ ζ))⁻¹) ζ ∧ ‖deriv ψ ζ‖ ≤ 2 := by
    intro ζ hζ
    have hz_ball := (hψ_spec ζ hζ).1
    have hfz_eq := (hψ_spec ζ hζ).2.1
    have hdf := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have hdf_norm : (1 / 2 : ℝ) ≤ ‖deriv f (ψ ζ)‖ := by
      have h1 := hderiv (ψ ζ) hz_ball
      have h2 := norm_sub_norm_le (1 : ℂ) (deriv f (ψ ζ))
      rw [norm_one, norm_sub_rev] at h2
      linarith
    have hdf_ne : deriv f (ψ ζ) ≠ 0 := norm_pos_iff.mp (by linarith)
    -- `HasDerivAt ψ ((deriv f (ψ ζ))⁻¹) ζ` via difference quotient!
    have hhd : HasDerivAt ψ ((deriv f (ψ ζ))⁻¹) ζ := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hψ_cont : ContinuousAt ψ ζ := by
        rw [Metric.continuousAt_iff]
        intro η hη
        obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ζ hζ
        refine ⟨min r0 (η / 2), lt_min hr0_pos (half_pos hη), fun w hw => ?_⟩
        have hw_mem : w ∈ Metric.ball (0 : ℂ) (R / 2) := hr0_sub (lt_of_lt_of_le hw (min_le_left _ _))
        rw [dist_eq_norm] at hw ⊢
        calc ‖ψ w - ψ ζ‖ ≤ 2 * ‖w - ζ‖ := (hψ_bilip w hw_mem ζ hζ).2
          _ < η := by linarith [lt_of_lt_of_le hw (min_le_right _ _)]
      have hslope_f := hasDerivAt_iff_tendsto_slope.mp hdf
      have hψ_tendsto : Tendsto ψ (𝓝[≠] ζ) (𝓝[≠] (ψ ζ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hψ_cont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hζ), self_mem_nhdsWithin] with w hw hne
        intro heq
        have h1 := congrArg f heq
        rw [(hψ_spec w hw).2.1, hfz_eq] at h1
        exact hne h1
      have hcomp := (hslope_f.comp hψ_tendsto).inv₀ hdf_ne
      refine hcomp.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hζ), self_mem_nhdsWithin] with w hw hne
      have hne_ψ : ψ w ≠ ψ ζ := fun heq => by
        have h1 := congrArg f heq; rw [(hψ_spec w hw).2.1, hfz_eq] at h1; exact hne h1
      simp only [Function.comp_apply, slope_def_field, (hψ_spec w hw).2.1, hfz_eq, inv_div]
    refine ⟨hhd, ?_⟩
    rw [hhd.deriv, norm_inv]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨hbilip, ψ, hψ0, fun ζ hζ => (hψ_deriv ζ hζ).1.differentiableAt.differentiableWithinAt,
    fun ζ hζ => ⟨(hψ_spec ζ hζ).1, (hψ_spec ζ hζ).2.1, (hψ_spec ζ hζ).2.2, (hψ_deriv ζ hζ).1, (hψ_deriv ζ hζ).2⟩,
    hψ_bilip, hψ_left_inv⟩

/-! ### Part 2: Proposition 6.1 Analytic Core — `H = -N⁻¹ log B`, Small-Site Contour & Nonsmall Bound -/

/-- Normalized outer log-potential `H(z) = -N⁻¹ ∑_{l=1}^N log(1 - α_l z)` on `B(0, 1 / A₀)`. -/
def outerH {N : ℕ} (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  -((N : ℂ)⁻¹) * ∑ l : Fin N, Complex.log (1 - α l * z)

theorem prop_6_1_H_properties {N : ℕ} (hN : 1 ≤ N) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1)
    (hα_bdd : ∀ l, ‖α l‖ ≤ A₀) :
    let R_H : ℝ := 1 / (4 * A₀ ^ 2)
    outerH α 0 = 0 ∧
    DifferentiableOn ℂ (outerH α) (Metric.ball 0 R_H) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) R_H,
      Complex.exp (-((N : ℂ) * outerH α z)) = outerProd α z ∧
      ‖deriv (outerH α) z - 1‖ ≤ 2 * A₀ ^ 2 * ‖z‖ ∧
      ‖deriv (outerH α) z - 1‖ ≤ 1 / 2) := by
  intro R_H
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRH_pos : 0 < R_H := by dsimp [R_H]; positivity
  have hH0 : outerH α 0 = 0 := by simp [outerH]
  have hsum_α : ∑ l : Fin N, α l = (N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (N : ℂ) * w) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1; exact h1
  -- On `B(0, R_H)`, `‖α l * z‖ < 1 / 4`, so `Re(1 - α l * z) > 3/4 > 0`!
  have hsmall : ∀ z ∈ Metric.ball (0 : ℂ) R_H, ∀ l : Fin N, ‖α l * z‖ < 1 / 4 := by
    intro z hz l
    have hzR : ‖z‖ < R_H := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [norm_mul]
    calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
      _ < A₀ * (1 / (4 * A₀ ^ 2)) := mul_lt_mul_of_pos_left hzR (by positivity)
      _ = 1 / (4 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hre_pos : ∀ z ∈ Metric.ball (0 : ℂ) R_H, ∀ l : Fin N, 0 < (1 - α l * z).re := by
    intro z hz l
    have h1 := hsmall z hz l
    have h2 : (α l * z).re ≤ ‖α l * z‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hHd : ∀ z ∈ Metric.ball (0 : ℂ) R_H,
      HasDerivAt (outerH α) (((N : ℂ)⁻¹) * ∑ l : Fin N, α l / (1 - α l * z)) z := by
    intro z hz
    have hterm : ∀ l : Fin N, HasDerivAt (fun w => Complex.log (1 - α l * w))
        (-(α l) / (1 - α l * z)) z := fun l => by
      have h1 : HasDerivAt (fun w : ℂ => 1 - α l * w) (-α l) z :=
        (((hasDerivAt_id z).const_mul (α l)).const_sub (1 : ℂ)).congr_deriv (by ring)
      exact h1.clog (Or.inl (hre_pos z hz l))
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hterm l)
    have hmul := hsum_d.const_mul (-((N : ℂ)⁻¹))
    refine hmul.congr_deriv ?_
    simp_rw [neg_div, Finset.sum_neg_distrib]
    ring
  refine ⟨hH0, fun z hz => (hHd z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  have hbound2 : ‖deriv (outerH α) z - 1‖ ≤ 2 * A₀ ^ 2 * ‖z‖ := by
    rw [(hHd z hz).deriv]
    have hrew : ((N : ℂ)⁻¹) * (∑ l : Fin N, α l / (1 - α l * z)) - 1 =
        ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z) := by
      calc ((N : ℂ)⁻¹) * (∑ l : Fin N, α l / (1 - α l * z)) - 1
          = ((N : ℂ)⁻¹) * (∑ l : Fin N, α l / (1 - α l * z)) - ((N : ℂ)⁻¹) * ∑ l : Fin N, α l := by rw [hmean]
        _ = ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l / (1 - α l * z) - α l) := by rw [← mul_sub, ← Finset.sum_sub_distrib]
        _ = ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z) := by
            congr 1
            refine Finset.sum_congr rfl (fun l _ => ?_)
            have hne : 1 - α l * z ≠ 0 := fun h0 => by
              have := hre_pos z hz l; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
            field_simp [hne]; ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    have hterm_le : ∀ l : Fin N, ‖(α l ^ 2 * z) / (1 - α l * z)‖ ≤ 2 * A₀ ^ 2 * ‖z‖ := by
      intro l
      have hden : (3 / 4 : ℝ) ≤ ‖1 - α l * z‖ := by
        have h1 := hsmall z hz l
        have h2 := norm_sub_norm_le (1 : ℂ) (α l * z)
        rw [norm_one] at h2; linarith
      rw [norm_div, norm_mul, norm_pow]
      have hnum : ‖α l‖ ^ 2 * ‖z‖ ≤ A₀ ^ 2 * ‖z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hα_bdd l) 2) (norm_nonneg z)
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 3 / 4) hden
      have hnn : 0 ≤ A₀ ^ 2 * ‖z‖ := by positivity
      linarith
    calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z)‖
        ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, ‖(α l ^ 2 * z) / (1 - α l * z)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, (2 * A₀ ^ 2 * ‖z‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => hterm_le l)) (inv_nonneg.mpr hN_pos.le)
      _ = 2 * A₀ ^ 2 * ‖z‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  refine ⟨?_, hbound2, ?_⟩
  · -- `exp(-N * H z) = ∏ (1 - α l * z)`:
    unfold outerH outerProd
    have hmul : -((N : ℂ) * (-((N : ℂ)⁻¹) * ∑ l : Fin N, Complex.log (1 - α l * z))) =
        ∑ l : Fin N, Complex.log (1 - α l * z) := by
      rw [neg_mul, mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
    rw [hmul, Complex.exp_sum]
    refine Finset.prod_congr rfl (fun l _ => Complex.exp_log ?_)
    intro h0; have := hre_pos z hz l; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  · -- `‖H'(z) - 1‖ ≤ 1 / 2`:
    have hzR : ‖z‖ < R_H := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have h1 : 2 * A₀ ^ 2 * ‖z‖ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hzR.le (by positivity : (0 : ℝ) ≤ 2 * A₀ ^ 2)
      have hsimp : 2 * A₀ ^ 2 * R_H = 1 / 2 := by dsimp [R_H]; field_simp [show A₀ ≠ 0 by positivity]; ring
      linarith
    exact hbound2.trans h1

/-- Derivative of `factoredAntideriv`: `G(0) = 0` and `HasDerivAt G (B z * E z) z` everywhere on `ℂ`. -/
lemma factoredAntideriv_hasDerivAt {N k : ℕ} (α : Fin N → ℂ) (x : Fin k → ℂ) (z : ℂ) :
    factoredAntideriv α x 0 = 0 ∧
    HasDerivAt (factoredAntideriv α x) (outerProd α z * innerProd x z) z := by
  -- Realize `outerProd α * innerProd x` as a polynomial `Q : ℂ[X]`, so its antiderivative is `Q.integral`!
  let Q : ℂ[X] := (∏ l : Fin N, (1 - Polynomial.C (α l) * Polynomial.X)) *
                  (∏ i : Fin k, (1 - Polynomial.C ((x i)⁻¹) * Polynomial.X))
  have hQ_eval : ∀ w : ℂ, Q.eval w = outerProd α w * innerProd x w := fun w => by
    simp [Q, outerProd, innerProd, Polynomial.eval_prod, div_eq_inv_mul]
  -- By polynomial FTC, `factoredAntideriv α x w = Q.integral.eval w` for every `w : ℂ`!
  -- Construct polynomial antiderivative `P_ant` with `P_ant.eval 0 = 0` and `P_ant.derivative = Q`!
  let P_ant : ℂ[X] := ∑ m ∈ Finset.range (Q.natDegree + 1),
    Polynomial.C (Q.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)
  have hP0 : P_ant.eval 0 = 0 := by simp [P_ant, Polynomial.eval_finsetSum]
  have hP_deriv : ∀ w : ℂ, HasDerivAt (fun u => P_ant.eval u) (Q.eval w) w := by
    intro w
    have hd : HasDerivAt (fun u => P_ant.eval u) (P_ant.derivative.eval w) w := P_ant.hasDerivAt w
    refine hd.congr_deriv ?_
    have hder_eq : P_ant.derivative = Q := by
      dsimp [P_ant]
      rw [Polynomial.derivative_sum]
      have hterm : ∀ m ∈ Finset.range (Q.natDegree + 1),
          (Polynomial.C (Q.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)).derivative =
            Polynomial.C (Q.coeff m) * Polynomial.X ^ m := fun m _ => by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hm_ne]; simp
      rw [Finset.sum_congr rfl hterm]
      exact (Polynomial.as_sum_range_C_mul_X_pow Q).symm
    rw [hder_eq]
  have heq : ∀ w : ℂ, factoredAntideriv α x w = P_ant.eval w := by
    intro w
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => P_ant.eval ((t : ℂ) * w))
      (f' := fun t => w * outerProd α ((t : ℂ) * w) * innerProd x ((t : ℂ) * w))
      (fun t _ => by
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
          simpa [one_mul] using (hasDerivAt_id t).ofReal_comp.mul_const w
        have h1 := ((hP_deriv ((t : ℂ) * w)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h1.congr_deriv ?_
        change w * Q.eval ((t : ℂ) * w) = _
        rw [hQ_eval]; ring)
      ((by
        have hcont : Continuous (fun t : ℝ => w * outerProd α ((t : ℂ) * w) * innerProd x ((t : ℂ) * w)) := by
          unfold outerProd innerProd; fun_prop
        exact hcont.intervalIntegrable 0 1))
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hP0, sub_zero] at hftc
    exact hftc
  refine ⟨by simp [factoredAntideriv], ?_⟩
  have h1 := hP_deriv z
  rw [hQ_eval] at h1
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)

set_option maxHeartbeats 1200000 in
/-- **Proposition 6.1 Small-Site Contour Lower Bound (lines 753–755):**
    Under `a ≤ 1 / (80 A₀²)` (`a ≤ 1 / 8`), for sufficiently large `N` and small `T / N`,
    `k * log(1 + 12 a / r) ≤ a N`, every small inner site `‖x_i‖ ≤ a` with `N ‖G(x_i)‖ ≤ a` obeys
    `log((1/64) N ‖x_i‖) - ∑_{l ≠ i} log(1 + ‖x_i‖ / ‖x_l‖) ≤ N ‖x_i‖² ((1 + v)/2 - Re(x_i⁻¹))`. -/
theorem prop_6_1_small_site_log_lower {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {A₀ a r : ℝ} (hA₀ : 1 ≤ A₀) (ha0 : 0 < a) (ha_le : a ≤ 1 / (80 * A₀ ^ 2)) (hr0 : 0 < r)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (x : Fin k → ℂ) (hx_r : ∀ i, r ≤ ‖x i‖)
    (hTN : 2 * (∑ i : Fin k, ‖(x i)⁻¹‖) ≤ (N : ℝ) / 2)
    (hN_large : Real.exp (-(4 * a * (N : ℝ))) ≤ 1 / 16 ∧
      (32 * A₀ ^ 2 + 16 * (∑ i : Fin k, ‖(x i)⁻¹‖)) / (N : ℝ) ≤ 3 / 16 ∧
      4 * a * (N : ℝ) * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) ≤ 1 / 8)
    (i : Fin k) (hxi_small : ‖x i‖ ≤ a)
    (hG_bound : (N : ℝ) * ‖factoredAntideriv α x (x i)‖ ≤ a) :
    let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
    Real.log ((1 / 64 : ℝ) * (N : ℝ) * ‖x i‖) -
      ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤
      (N : ℝ) * ‖x i‖ ^ 2 * ((1 + v) / 2 - (x i)⁻¹.re) := by
  intro v
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : ∀ l : Fin k, 0 < ‖x l‖ := fun l => lt_of_lt_of_le hr0 (hx_r l)
  have hx_ne : ∀ l : Fin k, x l ≠ 0 := fun l => norm_pos_iff.mp (hx_pos l)
  have ha_eighth : a ≤ 1 / 8 := by
    have : (1 : ℝ) ≤ A₀ ^ 2 := by nlinarith
    have : 1 / (80 * A₀ ^ 2) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set R_H : ℝ := 1 / (4 * A₀ ^ 2)
  have hRH_pos : 0 < R_H := by dsimp [R_H]; positivity
  have h7a_lt : 7 * a < R_H / 2 := by
    dsimp [R_H]
    have h1 : 7 * a ≤ 7 / (80 * A₀ ^ 2) := by
      have h1a : 7 * a ≤ 7 * (1 / (80 * A₀ ^ 2)) := by linarith
      have h1b : 7 * (1 / (80 * A₀ ^ 2)) = 7 / (80 * A₀ ^ 2) := by ring
      linarith
    have h2 : 7 / (80 * A₀ ^ 2) < 1 / (8 * A₀ ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 : 1 / (4 * A₀ ^ 2) / 2 = 1 / (8 * A₀ ^ 2) := by ring
    linarith
  obtain ⟨hH0, hH_diff, hH_prop⟩ := prop_6_1_H_properties hN hA₀ α hmean hα_bdd
  obtain ⟨hH_bilip, ψ, hψ0, hψ_diff, hψ_prop, hψ_bilip, hψ_left⟩ :=
    holomorphic_quantitative_inverse hRH_pos hH_diff hH0 (fun z hz => (hH_prop z hz).2.2)
  set ζi : ℂ := outerH α (x i)
  have hxi_ball : x i ∈ Metric.ball (0 : ℂ) R_H := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hxi_small (by linarith)
  have hζi_norm : ‖ζi‖ ≤ (3 / 2 : ℝ) * a := by
    have h1 := (hH_bilip (x i) hxi_ball 0 (Metric.mem_ball_self hRH_pos)).2
    simp only [hH0, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hxi_small (by norm_num))
  have hζi_ball : ζi ∈ Metric.ball (0 : ℂ) (R_H / 2) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hψ_ζi : ψ ζi = x i := hψ_left (x i) hxi_ball hζi_ball
  -- Composite `g(ζ) := factoredAntideriv α x (ψ ζ)` on `B(0, R_H / 2)` has derivative `e^{-N ζ} E(ψ ζ) ψ'(ζ)`!
  let g : ℂ → ℂ := fun ζ => factoredAntideriv α x (ψ ζ)
  let g' : ℂ → ℂ := fun ζ => Complex.exp (-((N : ℂ) * ζ)) * innerProd x (ψ ζ) * deriv ψ ζ
  have hg_d : ∀ ζ ∈ Metric.ball (0 : ℂ) (R_H / 2), HasDerivAt g (g' ζ) ζ := by
    intro ζ hζ
    have hψ_d := (hψ_prop ζ hζ).2.2.2.1
    have hG_d := (factoredAntideriv_hasDerivAt α x (ψ ζ)).2
    have hcomp := hG_d.comp ζ hψ_d
    refine hcomp.congr_deriv ?_
    have hB_eq : outerProd α (ψ ζ) = Complex.exp (-((N : ℂ) * ζ)) := by
      have h1 := (hH_prop (ψ ζ) (hψ_prop ζ hζ).1).1
      rw [(hψ_prop ζ hζ).2.1] at h1
      exact h1.symm
    dsimp [g']
    rw [hB_eq, hψ_d.deriv]
  have hg'_cont : ContinuousOn g' (Metric.ball 0 (R_H / 2)) := by
    have hψ_d_c : ContinuousOn (deriv ψ) (Metric.ball 0 (R_H / 2)) :=
      ((hψ_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
    have hE_c : Continuous (innerProd x) := by unfold innerProd; fun_prop
    exact ((Complex.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      (hE_c.comp_continuousOn hψ_diff.continuousOn)).mul hψ_d_c
  -- 3-segment contour identity: `G(x_i) = g(ζ_i) - g(0) = I₁ + I₂ - I₃`!
  let I₁ : ℂ := ∫ t in (0 : ℝ)..(4 * a), g' (t : ℂ)
  let I₂ : ℂ := ∫ t in (0 : ℝ)..1, ζi * g' ((4 * a : ℂ) + (t : ℂ) * ζi)
  let I₃ : ℂ := ∫ t in (0 : ℝ)..(4 * a), g' (ζi + (t : ℂ))
  have hseg1 : ∀ t ∈ Set.Icc (0 : ℝ) (4 * a), (t : ℂ) ∈ Metric.ball (0 : ℂ) (R_H / 2) := by
    intro t ht; rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]; linarith [ht.2]
  have hseg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (4 * a : ℂ) + (t : ℂ) * ζi ∈ Metric.ball (0 : ℂ) (R_H / 2) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖(4 * a : ℂ) + (t : ℂ) * ζi‖ ≤ 4 * a + t * ‖ζi‖ := by
      calc ‖(4 * a : ℂ) + (t : ℂ) * ζi‖ ≤ ‖((4 * a : ℝ) : ℂ)‖ + ‖(t : ℂ) * ζi‖ := by
              simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using norm_add_le ((4 * a : ℝ) : ℂ) ((t : ℂ) * ζi)
        _ = 4 * a + t * ‖ζi‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hmul : t * ‖ζi‖ ≤ 1 * ((3 / 2 : ℝ) * a) := mul_le_mul ht.2 hζi_norm (norm_nonneg _) zero_le_one
    linarith
  have hseg3 : ∀ t ∈ Set.Icc (0 : ℝ) (4 * a), ζi + (t : ℂ) ∈ Metric.ball (0 : ℂ) (R_H / 2) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖ζi + (t : ℂ)‖ ≤ ‖ζi‖ + t := by
      calc ‖ζi + (t : ℂ)‖ ≤ ‖ζi‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ = ‖ζi‖ + t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
    linarith [ht.2]
  have hftc1 : I₁ = g ((4 * a : ℝ) : ℂ) - g 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => g (t : ℂ)) (f' := fun t => g' (t : ℂ))
      (fun t ht => by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 4 * a)] at ht
        exact (hg_d _ (hseg1 t ht)).comp_ofReal)
      ((hg'_cont.comp Complex.continuous_ofReal.continuousOn hseg1).intervalIntegrable_of_Icc (by positivity))
    simpa [I₁] using h
  have hftc2 : I₂ = g ((4 * a : ℂ) + ζi) - g ((4 * a : ℝ) : ℂ) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => g ((4 * a : ℂ) + (t : ℂ) * ζi))
      (f' := fun t => ζi * g' ((4 * a : ℂ) + (t : ℂ) * ζi))
      (fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hlin : HasDerivAt (fun s : ℝ => (4 * a : ℂ) + (s : ℂ) * ζi) ζi t := by
          simpa [one_mul] using ((hasDerivAt_id t).ofReal_comp.mul_const ζi).const_add (4 * a : ℂ)
        have h1 := ((hg_d _ (hseg2 t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h1.congr_deriv ?_; simp [smul_eq_mul, mul_comm])
      ((continuousOn_const.mul (hg'_cont.comp (by fun_prop) hseg2)).intervalIntegrable_of_Icc zero_le_one)
    simpa [I₂] using h
  have hftc3 : I₃ = g (ζi + ((4 * a : ℝ) : ℂ)) - g ζi := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => g (ζi + (t : ℂ))) (f' := fun t => g' (ζi + (t : ℂ)))
      (fun t ht => by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 4 * a)] at ht
        have hlin : HasDerivAt (fun s : ℝ => ζi + (s : ℂ)) 1 t := by
          simpa using (hasDerivAt_id t).ofReal_comp.const_add ζi
        have h1 := ((hg_d _ (hseg3 t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h1.congr_deriv ?_; simp [smul_eq_mul])
      ((hg'_cont.comp (by fun_prop) hseg3).intervalIntegrable_of_Icc (by positivity))
    simpa [I₃] using h
  have hg0 : g 0 = 0 := by simp [g, hψ0, (factoredAntideriv_hasDerivAt α x 0).1]
  have hcontour : factoredAntideriv α x (x i) = I₁ + I₂ - I₃ := by
    have h1 : g ζi = factoredAntideriv α x (x i) := by simp [g, hψ_ζi]
    have h2 : ζi + ((4 * a : ℝ) : ℂ) = (4 * a : ℂ) + ζi := by push_cast; ring
    rw [← h1, hftc1, hftc2, hftc3, hg0, h2]; ring
  set T : ℝ := ∑ l : Fin k, ‖(x l)⁻¹‖
  have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  -- Estimate 1: `‖(N : ℂ) * I₁‖ ≥ 3 / 4`!
  have hI₁_lower : (3 / 4 : ℝ) ≤ (N : ℝ) * ‖I₁‖ := by
    -- `N * I₁ = N ∫₀^{4a} e^{-Nt} dt + N ∫₀^{4a} e^{-Nt} (E(ψ(t)) ψ'(t) - 1) dt`!
    have hmain : (N : ℂ) * ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ))) =
        1 - Complex.exp (-((4 * a * (N : ℝ) : ℝ) : ℂ)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -Complex.exp (-((N : ℂ) * (t : ℂ))) / (N : ℂ))
        (f' := fun t => Complex.exp (-((N : ℂ) * (t : ℂ))))
        (fun t _ => by
          have h1 : HasDerivAt (fun s : ℝ => -((N : ℂ) * (s : ℂ))) (-(N : ℂ)) t := by
            have h1a : HasDerivAt (fun s : ℝ => (N : ℂ) * (s : ℂ)) (N : ℂ) t := by
              simpa [mul_one] using (hasDerivAt_id t).ofReal_comp.const_mul (N : ℂ)
            exact h1a.fun_neg
          have h2 := ((h1.cexp).fun_neg).div_const (N : ℂ)
          refine h2.congr_deriv ?_; field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)])
        ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).intervalIntegrable 0 (4 * a))
      rw [hftc]; simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
      have hNe : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp_eq : -((N : ℂ) * ((4 * a : ℝ) : ℂ)) = -((4 * a * (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hexp_eq]
      field_simp [hNe]; ring
    have hdiff_pt : ∀ t ∈ Set.Icc (0 : ℝ) (4 * a),
        ‖g' (t : ℂ) - Complex.exp (-((N : ℂ) * (t : ℂ)))‖ ≤
          (8 * A₀ ^ 2 + 4 * T) * t * Real.exp (-((N : ℝ) / 2) * t) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht_ball := hseg1 t ht
      have hψt_norm : ‖ψ (t : ℂ)‖ ≤ 2 * t := by
        simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using (hψ_prop (t : ℂ) ht_ball).2.2.1
      have hψ'_le2 : ‖deriv ψ (t : ℂ)‖ ≤ 2 := (hψ_prop (t : ℂ) ht_ball).2.2.2.2
      have hψ'_sub1 : ‖deriv ψ (t : ℂ) - 1‖ ≤ 8 * A₀ ^ 2 * t := by
        have hhd := (hψ_prop (t : ℂ) ht_ball).2.2.2.1
        rw [hhd.deriv]
        have hHf := (hH_prop (ψ (t : ℂ)) (hψ_prop (t : ℂ) ht_ball).1)
        have hden : (1 / 2 : ℝ) ≤ ‖deriv (outerH α) (ψ (t : ℂ))‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (deriv (outerH α) (ψ (t : ℂ)))
          rw [norm_one, norm_sub_rev] at h1; linarith [hHf.2.2]
        have hne : deriv (outerH α) (ψ (t : ℂ)) ≠ 0 := norm_pos_iff.mp (by linarith)
        have hrew : (deriv (outerH α) (ψ (t : ℂ)))⁻¹ - 1 =
            -(deriv (outerH α) (ψ (t : ℂ)) - 1) / deriv (outerH α) (ψ (t : ℂ)) := by
          field_simp [hne]; ring
        rw [hrew, norm_div, norm_neg]
        have hnum : ‖deriv (outerH α) (ψ (t : ℂ)) - 1‖ ≤ 4 * A₀ ^ 2 * t :=
          hHf.2.1.trans (by nlinarith)
        have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hden
        have hrew2 : 4 * A₀ ^ 2 * t / (1 / 2 : ℝ) = 8 * A₀ ^ 2 * t := by ring
        linarith
      have hE_sub1 : ‖innerProd x (ψ (t : ℂ)) - 1‖ ≤ 2 * T * t * Real.exp (2 * T * t) := by
        have h1 := prod_one_add_sub_one_norm_le (Finset.univ : Finset (Fin k))
          (fun l => -(ψ (t : ℂ) / x l))
        have hprod_eq : ∏ l : Fin k, (1 + -(ψ (t : ℂ) / x l)) = innerProd x (ψ (t : ℂ)) := by
          unfold innerProd; refine Finset.prod_congr rfl (fun l _ => by ring)
        have hsum_eq : ∑ l : Fin k, ‖-(ψ (t : ℂ) / x l)‖ = T * ‖ψ (t : ℂ)‖ := by
          dsimp [T]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun l _ => by rw [norm_neg, norm_div, norm_inv, div_eq_inv_mul, mul_comm])
        rw [hprod_eq, hsum_eq] at h1
        have hmul_T : T * ‖ψ (t : ℂ)‖ ≤ 2 * T * t :=
          (mul_le_mul_of_nonneg_left hψt_norm hT_nn).trans_eq (by ring)
        exact h1.trans (mul_le_mul hmul_T (Real.exp_le_exp.mpr hmul_T) (Real.exp_pos _).le (by positivity))
      have hfac : g' (t : ℂ) - Complex.exp (-((N : ℂ) * (t : ℂ))) =
          Complex.exp (-((N : ℂ) * (t : ℂ))) *
            ((innerProd x (ψ (t : ℂ)) - 1) * deriv ψ (t : ℂ) + (deriv ψ (t : ℂ) - 1)) := by
        dsimp [g']; ring
      rw [hfac, norm_mul, Complex.norm_exp]
      have hre : (-((N : ℂ) * (t : ℂ))).re = -(N : ℝ) * t := by simp
      rw [hre]
      have htri : ‖(innerProd x (ψ (t : ℂ)) - 1) * deriv ψ (t : ℂ) + (deriv ψ (t : ℂ) - 1)‖ ≤
          (4 * T * t + 8 * A₀ ^ 2 * t) * Real.exp (2 * T * t) := by
        have hexp_ge1 : 1 ≤ Real.exp (2 * T * t) := Real.one_le_exp (by positivity)
        calc ‖(innerProd x (ψ (t : ℂ)) - 1) * deriv ψ (t : ℂ) + (deriv ψ (t : ℂ) - 1)‖
            ≤ ‖innerProd x (ψ (t : ℂ)) - 1‖ * ‖deriv ψ (t : ℂ)‖ + ‖deriv ψ (t : ℂ) - 1‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ (2 * T * t * Real.exp (2 * T * t)) * 2 + 8 * A₀ ^ 2 * t := add_le_add (mul_le_mul hE_sub1 hψ'_le2 (norm_nonneg _) (by positivity)) hψ'_sub1
          _ ≤ (4 * T * t + 8 * A₀ ^ 2 * t) * Real.exp (2 * T * t) := by
              have hle1 : 8 * A₀ ^ 2 * t ≤ 8 * A₀ ^ 2 * t * Real.exp (2 * T * t) :=
                le_mul_of_one_le_right (by positivity) hexp_ge1
              linarith
      have hexp_comb : Real.exp (-(N : ℝ) * t) * Real.exp (2 * T * t) ≤ Real.exp (-((N : ℝ) / 2) * t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : 2 * T * t ≤ ((N : ℝ) / 2) * t := mul_le_mul_of_nonneg_right hTN ht0
        linarith
      calc Real.exp (-(N : ℝ) * t) * ‖(innerProd x (ψ (t : ℂ)) - 1) * deriv ψ (t : ℂ) + (deriv ψ (t : ℂ) - 1)‖
          ≤ Real.exp (-(N : ℝ) * t) * ((4 * T * t + 8 * A₀ ^ 2 * t) * Real.exp (2 * T * t)) :=
            mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
        _ = (8 * A₀ ^ 2 + 4 * T) * t * (Real.exp (-(N : ℝ) * t) * Real.exp (2 * T * t)) := by ring
        _ ≤ (8 * A₀ ^ 2 + 4 * T) * t * Real.exp (-((N : ℝ) / 2) * t) :=
            mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    have hdiff_int : ‖I₁ - ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ)))‖ ≤
        (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) ^ 2 := by
      have hi1 : IntervalIntegrable (fun t : ℝ => g' (t : ℂ)) volume 0 (4 * a) :=
        (hg'_cont.comp Complex.continuous_ofReal.continuousOn hseg1).intervalIntegrable_of_Icc (by positivity)
      have hi2 : IntervalIntegrable (fun t : ℝ => Complex.exp (-((N : ℂ) * (t : ℂ)))) volume 0 (4 * a) :=
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).intervalIntegrable 0 (4 * a)
      dsimp [I₁]
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 4 * a) (by positivity)
        (f := fun t => g' (t : ℂ) - Complex.exp (-((N : ℂ) * (t : ℂ))))
      have hi_rhs : IntervalIntegrable (fun t : ℝ => (8 * A₀ ^ 2 + 4 * T) * t * Real.exp (-((N : ℝ) / 2) * t)) volume 0 (4 * a) :=
        ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (4 * a)
      have h2 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 4 * a)
        (hi1.sub hi2).norm hi_rhs hdiff_pt
      have h3 : (∫ t in (0 : ℝ)..(4 * a), (8 * A₀ ^ 2 + 4 * T) * t * Real.exp (-((N : ℝ) / 2) * t)) =
          (8 * A₀ ^ 2 + 4 * T) * ∫ t in (0 : ℝ)..(4 * a), t * Real.exp (-((N : ℝ) / 2) * t) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun t _ => by ring)
      rw [h3] at h2
      have hgam := integral_mul_exp_neg_le (c := (N : ℝ) / 2) (A := 4 * a) (half_pos hN_pos) (by positivity)
      have hcalc : (8 * A₀ ^ 2 + 4 * T) * (1 / ((N : ℝ) / 2) ^ 2) = (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) ^ 2 := by
        field_simp [hN_pos.ne']; ring
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hgam (by positivity)).trans_eq hcalc))
    have hNI₁_sub : ‖(N : ℂ) * I₁ - 1‖ ≤ 1 / 4 := by
      have hid : (N : ℂ) * I₁ - 1 =
          (N : ℂ) * (I₁ - ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ)))) -
          Complex.exp (-((4 * a * (N : ℝ) : ℝ) : ℂ)) := by
        linear_combination hmain
      rw [hid]
      have h1 : ‖(N : ℂ) * (I₁ - ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ))))‖ ≤
          (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        have hm := mul_le_mul_of_nonneg_left hdiff_int hN_pos.le
        have hrew : (N : ℝ) * ((32 * A₀ ^ 2 + 16 * T) / (N : ℝ) ^ 2) = (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) := by
          field_simp [hN_pos.ne']
        linarith
      have h2 : ‖Complex.exp (-((4 * a * (N : ℝ) : ℝ) : ℂ))‖ = Real.exp (-(4 * a * (N : ℝ))) := by
        rw [Complex.norm_exp]; simp
      calc ‖(N : ℂ) * (I₁ - ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ)))) -
            Complex.exp (-((4 * a * (N : ℝ) : ℝ) : ℂ))‖
          ≤ ‖(N : ℂ) * (I₁ - ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ))))‖ +
            ‖Complex.exp (-((4 * a * (N : ℝ) : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ ≤ (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) + Real.exp (-(4 * a * (N : ℝ))) := by rw [h2]; linarith
        _ ≤ 3 / 16 + 1 / 16 := add_le_add hN_large.2.1 hN_large.1
        _ = 1 / 4 := by norm_num
    have hrev := norm_sub_norm_le (1 : ℂ) ((N : ℂ) * I₁)
    rw [norm_one, norm_sub_rev, norm_mul, Complex.norm_natCast] at hrev
    linarith
  -- Estimate 2: `N * ‖I₂‖ ≤ 1 / 8`!
  have hI₂_upper : (N : ℝ) * ‖I₂‖ ≤ 1 / 8 := by
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖ζi * g' ((4 * a : ℂ) + (t : ℂ) * ζi)‖ ≤
          4 * a * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hmem := hseg2 t ⟨ht.1.le, ht.2⟩
      have hnorm_ζ : ‖(4 * a : ℂ) + (t : ℂ) * ζi‖ ≤ 6 * a := by
        have htri : ‖(4 * a : ℂ) + (t : ℂ) * ζi‖ ≤ 4 * a + t * ‖ζi‖ := by
          calc ‖(4 * a : ℂ) + (t : ℂ) * ζi‖ ≤ ‖((4 * a : ℝ) : ℂ)‖ + ‖(t : ℂ) * ζi‖ := by
                  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using norm_add_le ((4 * a : ℝ) : ℂ) ((t : ℂ) * ζi)
            _ = 4 * a + t * ‖ζi‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        have hm : t * ‖ζi‖ ≤ 1 * ((3 / 2 : ℝ) * a) := mul_le_mul ht.2 hζi_norm (norm_nonneg _) zero_le_one
        linarith
      have hψ_le : ‖ψ ((4 * a : ℂ) + (t : ℂ) * ζi)‖ ≤ 12 * a :=
        (hψ_prop _ hmem).2.2.1.trans (by linarith)
      have hre_ge : 2 * a ≤ ((4 * a : ℂ) + (t : ℂ) * ζi).re := by
        have h1 : |((t : ℂ) * ζi).re| ≤ 2 * a := by
          calc |((t : ℂ) * ζi).re| ≤ ‖(t : ℂ) * ζi‖ := Complex.abs_re_le_norm _
            _ = t * ‖ζi‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
            _ ≤ 1 * ((3 / 2 : ℝ) * a) := mul_le_mul ht.2 hζi_norm (norm_nonneg _) zero_le_one
            _ ≤ 2 * a := by linarith
        have h2 : ((4 * a : ℂ) + (t : ℂ) * ζi).re = 4 * a + ((t : ℂ) * ζi).re := by simp
        rw [h2]; linarith [(abs_le.mp h1).1]
      have hexp_le : ‖Complex.exp (-((N : ℂ) * ((4 * a : ℂ) + (t : ℂ) * ζi)))‖ ≤ Real.exp (-(2 * a * (N : ℝ))) := by
        rw [Complex.norm_exp]
        have hre : (-((N : ℂ) * ((4 * a : ℂ) + (t : ℂ) * ζi))).re = -(N : ℝ) * ((4 * a : ℂ) + (t : ℂ) * ζi).re := by simp
        rw [hre]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hE_le : ‖innerProd x (ψ ((4 * a : ℂ) + (t : ℂ) * ζi))‖ ≤ (1 + 12 * a / r) ^ k := by
        unfold innerProd; rw [norm_prod]
        calc ∏ l : Fin k, ‖1 - ψ ((4 * a : ℂ) + (t : ℂ) * ζi) / x l‖
            ≤ ∏ _l : Fin k, (1 + 12 * a / r) := by
              refine finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun l _ => ?_)
              calc ‖1 - ψ ((4 * a : ℂ) + (t : ℂ) * ζi) / x l‖
                  ≤ 1 + ‖ψ ((4 * a : ℂ) + (t : ℂ) * ζi)‖ / ‖x l‖ := by
                    simpa [norm_one, norm_div] using norm_sub_le (1 : ℂ) (ψ ((4 * a : ℂ) + (t : ℂ) * ζi) / x l)
                _ ≤ 1 + 12 * a / r := add_le_add le_rfl (div_le_div₀ (by positivity) hψ_le hr0 (hx_r l))
          _ = (1 + 12 * a / r) ^ k := by simp
      have hψ'_le : ‖deriv ψ ((4 * a : ℂ) + (t : ℂ) * ζi)‖ ≤ 2 := (hψ_prop _ hmem).2.2.2.2
      dsimp [g']
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖ζi‖ * (‖Complex.exp (-((N : ℂ) * ((4 * a : ℂ) + (t : ℂ) * ζi)))‖ *
            ‖innerProd x (ψ ((4 * a : ℂ) + (t : ℂ) * ζi))‖ * ‖deriv ψ ((4 * a : ℂ) + (t : ℂ) * ζi)‖)
          ≤ ((3 / 2 : ℝ) * a) * (Real.exp (-(2 * a * (N : ℝ))) * (1 + 12 * a / r) ^ k * 2) := by
            gcongr
        _ ≤ 4 * a * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) := by
            have hnn : 0 ≤ a * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) := by positivity
            linarith
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simp only [sub_zero, abs_one, mul_one] at hb
    calc (N : ℝ) * ‖I₂‖ ≤ (N : ℝ) * (4 * a * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left hb hN_pos.le
      _ = 4 * a * (N : ℝ) * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) := by ring
      _ ≤ 1 / 8 := hN_large.2.2
  -- Estimate 3: `N * ‖I₃‖ ≤ (16 ‖B(x i)‖ / (N ‖x i‖)) * ∏_{l ≠ i} (1 + ‖x i‖ / ‖x l‖)`!
  set P_erase : ℝ := ∏ l ∈ Finset.univ.erase i, (1 + ‖x i‖ / ‖x l‖)
  have hP_pos : 0 < P_erase := Finset.prod_pos (fun l _ => by positivity)
  have hI₃_upper : (N : ℝ) * ‖I₃‖ ≤ (16 * ‖outerProd α (x i)‖ / ((N : ℝ) * ‖x i‖)) * P_erase := by
    have hB_eq : outerProd α (x i) = Complex.exp (-((N : ℂ) * ζi)) := ((hH_prop (x i) hxi_ball).1).symm
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (4 * a),
        ‖g' (ζi + (t : ℂ))‖ ≤
          ‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * t * Real.exp (-((N : ℝ) / 2) * t) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hmem := hseg3 t ht
      have hψ_diff_le : ‖ψ (ζi + (t : ℂ)) - x i‖ ≤ 2 * t := by
        rw [← hψ_ζi]
        have h1 := (hψ_bilip (ζi + (t : ℂ)) hmem ζi hζi_ball).2
        simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using h1
      have hfac_i : ‖1 - ψ (ζi + (t : ℂ)) / x i‖ ≤ 2 * t / ‖x i‖ := by
        have hrew : 1 - ψ (ζi + (t : ℂ)) / x i = -(ψ (ζi + (t : ℂ)) - x i) / x i := by
          field_simp [hx_ne i]; ring
        rw [hrew, norm_div, norm_neg]
        exact div_le_div_of_nonneg_right hψ_diff_le (hx_pos i).le
      have hfac_l : ∀ l ∈ Finset.univ.erase i,
          ‖1 - ψ (ζi + (t : ℂ)) / x l‖ ≤ (1 + ‖x i‖ / ‖x l‖) * Real.exp (2 * t * ‖(x l)⁻¹‖) := by
        intro l _
        have hrew : 1 - ψ (ζi + (t : ℂ)) / x l = (1 - x i / x l) - (ψ (ζi + (t : ℂ)) - x i) / x l := by
          field_simp [hx_ne l]; ring
        have h1 : ‖1 - x i / x l‖ ≤ 1 + ‖x i‖ / ‖x l‖ := by
          simpa [norm_one, norm_div] using norm_sub_le (1 : ℂ) (x i / x l)
        have h2 : ‖(ψ (ζi + (t : ℂ)) - x i) / x l‖ ≤ 2 * t * ‖(x l)⁻¹‖ := by
          rw [norm_div, norm_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hψ_diff_le (inv_nonneg.mpr (hx_pos l).le)
        have hbase_ge1 : 1 ≤ 1 + ‖x i‖ / ‖x l‖ := by linarith [div_nonneg (hx_pos i).le (hx_pos l).le]
        calc ‖1 - ψ (ζi + (t : ℂ)) / x l‖
            ≤ ‖1 - x i / x l‖ + ‖(ψ (ζi + (t : ℂ)) - x i) / x l‖ := by rw [hrew]; exact norm_sub_le _ _
          _ ≤ (1 + ‖x i‖ / ‖x l‖) + 2 * t * ‖(x l)⁻¹‖ := add_le_add h1 h2
          _ ≤ (1 + ‖x i‖ / ‖x l‖) * (1 + 2 * t * ‖(x l)⁻¹‖) := by
              have hnn : 0 ≤ 2 * t * ‖(x l)⁻¹‖ := by positivity
              nlinarith
          _ ≤ (1 + ‖x i‖ / ‖x l‖) * Real.exp (2 * t * ‖(x l)⁻¹‖) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * t * ‖(x l)⁻¹‖)]) (by linarith)
      have hE_le : ‖innerProd x (ψ (ζi + (t : ℂ)))‖ ≤ (2 * t / ‖x i‖) * P_erase * Real.exp (2 * T * t) := by
        unfold innerProd
        rw [norm_prod, ← Finset.mul_prod_erase Finset.univ (fun l => ‖1 - ψ (ζi + (t : ℂ)) / x l‖) (Finset.mem_univ i)]
        have hprod_rest : ∏ l ∈ Finset.univ.erase i, ‖1 - ψ (ζi + (t : ℂ)) / x l‖ ≤
            P_erase * Real.exp (2 * T * t) := by
          calc ∏ l ∈ Finset.univ.erase i, ‖1 - ψ (ζi + (t : ℂ)) / x l‖
              ≤ ∏ l ∈ Finset.univ.erase i, ((1 + ‖x i‖ / ‖x l‖) * Real.exp (2 * t * ‖(x l)⁻¹‖)) :=
                finset_prod_le_prod_nonneg' (Finset.univ.erase i) _ _ (fun _ _ => norm_nonneg _) hfac_l
            _ = P_erase * Real.exp (∑ l ∈ Finset.univ.erase i, 2 * t * ‖(x l)⁻¹‖) := by
                rw [Finset.prod_mul_distrib, Real.exp_sum]
            _ ≤ P_erase * Real.exp (2 * T * t) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hP_pos.le
                have hsum_le : ∑ l ∈ Finset.univ.erase i, 2 * t * ‖(x l)⁻¹‖ ≤ ∑ l : Fin k, 2 * t * ‖(x l)⁻¹‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ) (fun _ _ _ => by positivity)
                have hfull : ∑ l : Fin k, 2 * t * ‖(x l)⁻¹‖ = 2 * T * t := by
                  rw [← Finset.mul_sum]; dsimp [T]; ring
                linarith
        have hm := mul_le_mul hfac_i hprod_rest (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
        linarith
      have hexp_fac : ‖Complex.exp (-((N : ℂ) * (ζi + (t : ℂ))))‖ = ‖outerProd α (x i)‖ * Real.exp (-(N : ℝ) * t) := by
        have hadd : -((N : ℂ) * (ζi + (t : ℂ))) = -((N : ℂ) * ζi) + -((N : ℂ) * (t : ℂ)) := by ring
        rw [hadd, Complex.exp_add, norm_mul, ← hB_eq, Complex.norm_exp]; simp
      have hψ'_le : ‖deriv ψ (ζi + (t : ℂ))‖ ≤ 2 := (hψ_prop _ hmem).2.2.2.2
      have hexp_comb : Real.exp (-(N : ℝ) * t) * Real.exp (2 * T * t) ≤ Real.exp (-((N : ℝ) / 2) * t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : 2 * T * t ≤ ((N : ℝ) / 2) * t := mul_le_mul_of_nonneg_right hTN ht0
        linarith
      dsimp [g']
      rw [norm_mul, norm_mul, hexp_fac]
      calc (‖outerProd α (x i)‖ * Real.exp (-(N : ℝ) * t)) * ‖innerProd x (ψ (ζi + (t : ℂ)))‖ * ‖deriv ψ (ζi + (t : ℂ))‖
          ≤ (‖outerProd α (x i)‖ * Real.exp (-(N : ℝ) * t)) * ((2 * t / ‖x i‖) * P_erase * Real.exp (2 * T * t)) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE_le (by positivity)) hψ'_le (norm_nonneg _) (by positivity)
        _ = ‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * t * (Real.exp (-(N : ℝ) * t) * Real.exp (2 * T * t)) := by ring
        _ ≤ ‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * t * Real.exp (-((N : ℝ) / 2) * t) :=
            mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    have hi3 : IntervalIntegrable (fun t : ℝ => g' (ζi + (t : ℂ))) volume 0 (4 * a) :=
      (hg'_cont.comp (by fun_prop) hseg3).intervalIntegrable_of_Icc (by positivity)
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 4 * a) (by positivity)
      (f := fun t => g' (ζi + (t : ℂ)))
    have hi_rhs : IntervalIntegrable
        (fun t : ℝ => ‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * t * Real.exp (-((N : ℝ) / 2) * t))
        volume 0 (4 * a) :=
      ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (4 * a)
    have h2 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 4 * a) hi3.norm hi_rhs hpt
    have h3 : (∫ t in (0 : ℝ)..(4 * a), ‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * t * Real.exp (-((N : ℝ) / 2) * t)) =
        (‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase) * ∫ t in (0 : ℝ)..(4 * a), t * Real.exp (-((N : ℝ) / 2) * t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun t _ => by ring)
    rw [h3] at h2
    have hgam := integral_mul_exp_neg_le (c := (N : ℝ) / 2) (A := 4 * a) (half_pos hN_pos) (by positivity)
    have hI₃_le : ‖I₃‖ ≤ (‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase) * (1 / ((N : ℝ) / 2) ^ 2) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left hgam (by positivity)))
    have hmul := mul_le_mul_of_nonneg_left hI₃_le hN_pos.le
    have hcalc : (N : ℝ) * (‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * (1 / ((N : ℝ) / 2) ^ 2)) =
        (16 * ‖outerProd α (x i)‖ / ((N : ℝ) * ‖x i‖)) * P_erase := by
      field_simp [hN_pos.ne', (hx_pos i).ne']; ring
    linarith
  -- Combine `3/4 ≤ N ‖I₁‖ ≤ N ‖G(x_i)‖ + N ‖I₂‖ + N ‖I₃‖` to deduce `‖B(x_i)‖ ≥ ((1/64) N ‖x_i‖) / P_erase`!
  have htri_I1 : ‖I₁‖ ≤ ‖factoredAntideriv α x (x i)‖ + ‖I₂‖ + ‖I₃‖ := by
    have heq : I₁ = factoredAntideriv α x (x i) - I₂ + I₃ := by linear_combination -hcontour
    rw [heq]
    calc ‖factoredAntideriv α x (x i) - I₂ + I₃‖ ≤ ‖factoredAntideriv α x (x i) - I₂‖ + ‖I₃‖ := norm_add_le _ _
      _ ≤ ‖factoredAntideriv α x (x i)‖ + ‖I₂‖ + ‖I₃‖ := add_le_add (norm_sub_le _ _) le_rfl
  have hxi_pos : 0 < ‖x i‖ := hx_pos i
  have hB_lower : ((1 / 64 : ℝ) * (N : ℝ) * ‖x i‖) / P_erase ≤ ‖outerProd α (x i)‖ := by
    have hcomb : (1 / 2 : ℝ) ≤ (16 * ‖outerProd α (x i)‖ / ((N : ℝ) * ‖x i‖)) * P_erase := by
      have hmul := mul_le_mul_of_nonneg_left htri_I1 hN_pos.le
      linarith
    rw [div_le_iff₀ hP_pos]
    have h1 : (1 / 2 : ℝ) / P_erase ≤ 16 * ‖outerProd α (x i)‖ / ((N : ℝ) * ‖x i‖) :=
      (div_le_iff₀ hP_pos).mpr hcomb
    have h2 := (le_div_iff₀ (mul_pos hN_pos hxi_pos)).mp h1
    have h3 := mul_le_mul_of_nonneg_right h2 hP_pos.le
    have hrew : (1 / 2 : ℝ) / P_erase * ((N : ℝ) * ‖x i‖) * P_erase = (1 / 2 : ℝ) * ((N : ℝ) * ‖x i‖) := by
      field_simp [hP_pos.ne']
    rw [hrew] at h3
    have hgoal_rew : (1 / 64 : ℝ) * (N : ℝ) * ‖x i‖ = (1 / 64 : ℝ) * ((N : ℝ) * ‖x i‖) := by ring
    have h3_rew : 16 * ‖outerProd α (x i)‖ * P_erase = 16 * (‖outerProd α (x i)‖ * P_erase) := by ring
    rw [hgoal_rew]; rw [h3_rew] at h3
    linarith [mul_nonneg hN_pos.le hxi_pos.le]
  have hB_pos : 0 < ‖outerProd α (x i)‖ := lt_of_lt_of_le (by positivity) hB_lower
  have hB_ne : outerProd α (x i) ≠ 0 := norm_pos_iff.mp hB_pos
  have hlog_lower : Real.log ((1 / 64 : ℝ) * (N : ℝ) * ‖x i‖) -
      ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤ Real.log ‖outerProd α (x i)‖ := by
    have hlog_P : Real.log P_erase = ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) := by
      dsimp [P_erase]
      rw [Real.log_prod (fun l _ => ne_of_gt (by positivity))]
    rw [← hlog_P, ← Real.log_div (by positivity) hP_pos.ne']
    exact Real.log_le_log (by positivity) hB_lower
  have hquad := outerProd_log_norm_le_quadMajorant hN α hmean hB_ne
  dsimp only at hquad
  have hre_inv : (x i).re = ‖x i‖ ^ 2 * (x i)⁻¹.re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    field_simp [hxi_pos.ne']
  have hquad_eq : quadMajorant N v (x i) = (N : ℝ) * ‖x i‖ ^ 2 * ((1 + v) / 2 - (x i)⁻¹.re) := by
    unfold quadMajorant; rw [hre_inv]; ring
  rw [hquad_eq] at hquad
  exact hlog_lower.trans hquad

set_option maxHeartbeats 1200000 in
/-- **Proposition 6.1 Nonsmall Inner-Site Bound (line 761):**
    If `a ≤ ‖x_j‖ ≤ 1 / (1 + c₀)` (`c₀ > 0`), `v ≤ 1 / 4`, `N` is sufficiently large and `T / N`
    sufficiently small, and `N ‖G(x_j)‖ ≤ 1 / (1 + c₀)`, then `Re(x_j⁻¹) < 3 / 4`. -/
theorem prop_6_1_nonsmall_re_lt_three_quarters {N k : ℕ} (hN : 1 ≤ N)
    {A₀ a c₀ : ℝ} (hA₀ : 1 ≤ A₀) (ha0 : 0 < a) (hc₀ : 0 < c₀)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hv_le : ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ 1 / 4)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (j : Fin k) (hxj_lo : a ≤ ‖x j‖) (hxj_hi : ‖x j‖ ≤ 1 / (1 + c₀))
    (hG_bound : (N : ℝ) * ‖factoredAntideriv α x (x j)‖ ≤ 1 / (1 + c₀)) :
    let T : ℝ := ∑ i : Fin k, ‖(x i)⁻¹‖
    let t₁ : ℝ := min (1 / (4 * A₀)) (1 / 16)
    let c₁ : ℝ := a ^ 2 / 8
    (T ≤ (a ^ 2 / 16) * (N : ℝ)) →
    (Real.exp (-(3 / 4 * a ^ 2 * t₁ * (N : ℝ))) +
      (640 / a ^ 6 + 64 * T / a ^ 4) / (N : ℝ) +
      (N : ℝ) * Real.exp (-(c₁ * t₁ * (N : ℝ) / 2)) < c₀ / (2 * (1 + c₀))) →
    (x j)⁻¹.re < 3 / 4 := by
  intro T t₁ c₁ hTN hsmall_err
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have ht₁_pos : 0 < t₁ := lt_min (by positivity) (by norm_num)
  have ht₁_le1 : t₁ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hxj_le1 : ‖x j‖ ≤ 1 := hxj_hi.trans ((div_le_one (by linarith)).mpr (by linarith))
  have hxj_pos : 0 < ‖x j‖ := lt_of_lt_of_le ha0 hxj_lo
  set v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
  have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  by_contra hge
  push_neg at hge
  -- Then `Re(x j) = ‖x j‖² Re(x_j⁻¹) ≥ (3 / 4) ‖x j‖² ≥ (3 / 4) a²`!
  have hre_xj : (3 / 4 : ℝ) * ‖x j‖ ^ 2 ≤ (x j).re := by
    have hre_inv : (x j).re = ‖x j‖ ^ 2 * (x j)⁻¹.re := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]; field_simp [hxj_pos.ne']
    rw [hre_inv]; nlinarith [sq_nonneg ‖x j‖]
  have hre_xj_a : (3 / 4 : ℝ) * a ^ 2 ≤ (x j).re :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le hxj_lo 2) (by norm_num)).trans hre_xj
  -- Split `factoredAntideriv α x (x j) = ∫₀^{t₁} + ∫_{t₁}^1`!
  have hcont_all : Continuous (fun t : ℝ => x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) := by
    unfold outerProd innerProd; fun_prop
  have hsplit : factoredAntideriv α x (x j) =
      (∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) +
      (∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_all.intervalIntegrable 0 t₁) (hcont_all.intervalIntegrable t₁ 1)).symm
  -- Tail `[t₁, 1]`: on `[t₁, 1]`, `quadMajorant N v (t x_j) ≤ -c₁ N t` and `‖E(t x_j)‖ ≤ exp(T t)`!
  have htail : (N : ℝ) * ‖∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)‖ ≤
      (N : ℝ) * Real.exp (-(c₁ * t₁ * (N : ℝ) / 2)) := by
    have hpt : ∀ t ∈ Set.uIoc t₁ 1,
        ‖x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)‖ ≤
          Real.exp (-(c₁ * t₁ * (N : ℝ) / 2)) := by
      intro t ht
      rw [Set.uIoc_of_le ht₁_le1] at ht
      have ht0 : 0 ≤ t := le_trans ht₁_pos.le ht.1.le
      have hB := outerProd_norm_le_exp_quadMajorant hN α hmean ((t : ℂ) * x j)
      have hE := (innerProd_norm_bounds hN x hx_ne ((t : ℂ) * x j)).2
      have hqm : quadMajorant N v ((t : ℂ) * x j) ≤ -(c₁ * (N : ℝ) * t) := by
        unfold quadMajorant
        have hre_t : ((t : ℂ) * x j).re = t * (x j).re := by simp
        have hnorm_t : ‖(t : ℂ) * x j‖ = t * ‖x j‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        rw [hre_t, hnorm_t]
        have h1 : (1 + v) * t / 2 ≤ 5 / 8 := by nlinarith [ht.2]
        have h2 : (N : ℝ) * (1 + v) * (t * ‖x j‖) ^ 2 / 2 ≤ (5 / 8 : ℝ) * (N : ℝ) * t * ‖x j‖ ^ 2 := by
          have hrew : (N : ℝ) * (1 + v) * (t * ‖x j‖) ^ 2 / 2 = ((1 + v) * t / 2) * ((N : ℝ) * t * ‖x j‖ ^ 2) := by ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
        have h3 : (3 / 4 : ℝ) * (N : ℝ) * t * ‖x j‖ ^ 2 ≤ (N : ℝ) * (t * (x j).re) := by
          exact (mul_le_mul_of_nonneg_left hre_xj (mul_nonneg hN_pos.le ht0)).trans_eq' (by ring) |>.trans_eq (by ring)
        have ha2 : a ^ 2 ≤ ‖x j‖ ^ 2 := pow_le_pow_left₀ ha0.le hxj_lo 2
        have h4 : (a ^ 2 / 8) * (N : ℝ) * t ≤ (1 / 8 : ℝ) * (N : ℝ) * t * ‖x j‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ (1 / 8 : ℝ) * (N : ℝ) * t)).trans_eq' (by ring)
        dsimp [c₁]
        linarith
      have hT_le : T * ‖(t : ℂ) * x j‖ ≤ (c₁ / 2) * (N : ℝ) * t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        have hm : T * (t * ‖x j‖) ≤ T * t := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht0 hxj_le1) hT_nn
        have hm2 : T * t ≤ (a ^ 2 / 16 * (N : ℝ)) * t := mul_le_mul_of_nonneg_right hTN ht0
        dsimp [c₁]; linarith
      rw [norm_mul, norm_mul]
      calc ‖x j‖ * ‖outerProd α ((t : ℂ) * x j)‖ * ‖innerProd x ((t : ℂ) * x j)‖
          ≤ 1 * Real.exp (quadMajorant N v ((t : ℂ) * x j)) * Real.exp (T * ‖(t : ℂ) * x j‖) :=
            mul_le_mul (mul_le_mul hxj_le1 hB (norm_nonneg _) zero_le_one) hE (norm_nonneg _) (by positivity)
        _ = Real.exp (quadMajorant N v ((t : ℂ) * x j) + T * ‖(t : ℂ) * x j‖) := by rw [one_mul, ← Real.exp_add]
        _ ≤ Real.exp (-(c₁ * t₁ * (N : ℝ) / 2)) := by
            apply Real.exp_le_exp.mpr
            have hc1 : 0 ≤ c₁ := by dsimp [c₁]; positivity
            have hlt : c₁ * t₁ * (N : ℝ) / 2 ≤ c₁ * (N : ℝ) * t / 2 :=
              (mul_le_mul_of_nonneg_left ht.1.le (by positivity : 0 ≤ c₁ * (N : ℝ) / 2)).trans_eq' (by ring) |>.trans_eq (by ring)
            linarith
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs : |1 - t₁| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hle : ‖∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)‖ ≤
        Real.exp (-(c₁ * t₁ * (N : ℝ) / 2)) :=
      hb.trans (mul_le_of_le_one_right (Real.exp_pos _).le habs)
    exact mul_le_mul_of_nonneg_left hle hN_pos.le
  -- Main segment `[0, t₁]`: compare `x_j B(t x_j) E(t x_j)` against `x_j exp(-N t x_j)`!
  have hmain_int : (N : ℂ) * ∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)) =
      1 - Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -Complex.exp (-((N : ℂ) * (t : ℂ) * x j)) / (N : ℂ))
      (f' := fun t => x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))
      (fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => -((N : ℂ) * (s : ℂ) * x j)) (-((N : ℂ) * x j)) t := by
          have h1a : HasDerivAt (fun s : ℝ => (N : ℂ) * (s : ℂ) * x j) ((N : ℂ) * x j) t :=
            (((hasDerivAt_id t).ofReal_comp.const_mul (N : ℂ)).mul_const (x j)).congr_deriv (by simp)
          exact h1a.fun_neg
        have h2 := ((h1.cexp).fun_neg).div_const (N : ℂ)
        refine h2.congr_deriv ?_; field_simp [hN_ne])
      ((continuous_const.mul (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))).intervalIntegrable 0 t₁)
    rw [hftc]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero]
    field_simp [hN_ne]; ring
  -- Pointwise error on `[0, t₁]`: `B(t x_j) = exp(-N t x_j + R(t))` with `‖R(t)‖ ≤ N (1 + v) t² ‖x_j‖²`!
  have hsum_α : ∑ l : Fin N, α l = (N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (N : ℂ) * w) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1; exact h1
  have hsum_normSq : ∑ l : Fin N, ‖α l‖ ^ 2 = (N : ℝ) * (1 + v) := by
    have hsum_re : ∑ l : Fin N, (α l).re = (N : ℝ) := by
      have h1 := congrArg Complex.re hsum_α; simpa [Complex.re_sum] using h1
    have hexp : ∀ l : Fin N, ‖α l - 1‖ ^ 2 = ‖α l‖ ^ 2 - 2 * (α l).re + 1 := fun l => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]; simp; ring
    have hv_mul : ∑ l : Fin N, ‖α l - 1‖ ^ 2 = (N : ℝ) * v := by dsimp [v]; field_simp [hN_pos.ne']
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_re] at hv_mul
    linarith
  -- Elementary bound: for `‖w‖ ≤ 1 / 4`, `‖log(1 - w) + w‖ ≤ ‖w‖²`!
  have hlog_rem : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖Complex.log (1 - w) + w‖ ≤ ‖w‖ ^ 2 := by
    intro w hw
    have hre : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - (s : ℂ) * w).re := fun s hs => by
      have h1 : ‖(s : ℂ) * w‖ ≤ 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [hs.2, norm_nonneg w]
      have h2 := Complex.re_le_norm ((s : ℂ) * w)
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hc_int : IntervalIntegrable (fun s : ℝ => -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w)) volume 0 1 := by
      have hnum : ContinuousOn (fun s : ℝ => (s : ℂ) * w ^ 2) (Set.Icc (0 : ℝ) 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hden : ContinuousOn (fun s : ℝ => (1 : ℂ) - (s : ℂ) * w) (Set.Icc (0 : ℝ) 1) :=
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      have hc : ContinuousOn (fun s : ℝ => -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w)) (Set.Icc 0 1) :=
        ((hnum.div hden (fun s hs h0 => by
          have := hre s hs; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this)).neg).congr
          (fun _ _ => by simp only [Pi.neg_apply, Pi.div_apply, neg_div])
      exact hc.intervalIntegrable_of_Icc zero_le_one
    have hftc : Complex.log (1 - w) + w = ∫ s in (0 : ℝ)..1, -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Complex.log (1 - (s : ℂ) * w) + (s : ℂ) * w)
        (f' := fun s => -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w))
        (fun s hs => by
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hlin : HasDerivAt (fun u : ℝ => 1 - (u : ℂ) * w) (-w) s :=
            (((hasDerivAt_id s).ofReal_comp.mul_const w).const_sub (1 : ℂ)).congr_deriv (by simp)
          have hd1 := (Complex.hasDerivAt_log (Or.inl (hre s hs))).comp s hlin
          have hd2 : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w s := by
            simpa [one_mul] using (hasDerivAt_id s).ofReal_comp.mul_const w
          refine (hd1.fun_add hd2).congr_deriv ?_
          have hne : 1 - (s : ℂ) * w ≠ 0 := fun h0 => by
            have := hre s hs; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
          field_simp [hne]; ring)
        hc_int
      simpa using h1.symm
    rw [hftc]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      (f := fun s : ℝ => -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w))
    have hpt_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖-((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w)‖ ≤ (4 / 3 : ℝ) * ‖w‖ ^ 2 * s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hden : (3 / 4 : ℝ) ≤ ‖1 - (s : ℂ) * w‖ := by
        have h2 := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * w)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1] at h2
        nlinarith [hs.2, norm_nonneg w]
      rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, norm_pow]
      have hdiv := div_le_div₀ (by positivity) (le_refl (s * ‖w‖ ^ 2)) (by norm_num : (0 : ℝ) < 3 / 4) hden
      have hrew : s * ‖w‖ ^ 2 / (3 / 4 : ℝ) = (4 / 3 : ℝ) * ‖w‖ ^ 2 * s := by ring
      linarith
    have hi_rhs : IntervalIntegrable (fun s : ℝ => (4 / 3 : ℝ) * ‖w‖ ^ 2 * s) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hc_int.norm hi_rhs hpt_s
    rw [intervalIntegral.integral_const_mul] at hmono
    have hint_s : (∫ s in (0 : ℝ)..1, s) = 1 / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => u ^ 2 / 2) (f' := fun u => u)
        (fun u _ => by have h := (hasDerivAt_pow 2 u).div_const 2; convert h using 1; ring)
        (continuous_id.intervalIntegrable 0 1)
      rw [hftc]; ring
    rw [hint_s] at hmono
    linarith [sq_nonneg ‖w‖]
  -- Now bound `‖∫₀^{t₁} x_j (B(t x_j) E(t x_j) - e^{-N t x_j}) dt‖`!
  have hdiff_pt : ∀ t ∈ Set.Icc (0 : ℝ) t₁,
      ‖x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j) -
        x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j))‖ ≤
        ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht_le_t1 : t ≤ t₁ := ht.2
    have hαtx : ∀ l : Fin N, ‖α l * ((t : ℂ) * x j)‖ ≤ 1 / 4 := by
      intro l
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have htA : t ≤ 1 / (4 * A₀) := ht_le_t1.trans (min_le_left _ _)
      have h1 : A₀ * t ≤ 1 / 4 := by
        have hm := mul_le_mul_of_nonneg_left htA (by positivity : (0 : ℝ) ≤ A₀)
        have hrew : A₀ * (1 / (4 * A₀)) = 1 / 4 := by field_simp [show A₀ ≠ 0 by positivity]
        linarith
      calc ‖α l‖ * (t * ‖x j‖) ≤ A₀ * (t * 1) :=
            mul_le_mul (hα_bdd l) (mul_le_mul_of_nonneg_left hxj_le1 ht0) (by positivity) (by positivity)
        _ = A₀ * t := by ring
        _ ≤ 1 / 4 := h1
    let Rt : ℂ := ∑ l : Fin N, (Complex.log (1 - α l * ((t : ℂ) * x j)) + α l * ((t : ℂ) * x j))
    have hB_eq : outerProd α ((t : ℂ) * x j) = Complex.exp (-((N : ℂ) * (t : ℂ) * x j)) * Complex.exp Rt := by
      rw [← Complex.exp_add]
      have harg : -((N : ℂ) * (t : ℂ) * x j) + Rt = ∑ l : Fin N, Complex.log (1 - α l * ((t : ℂ) * x j)) := by
        dsimp [Rt]; rw [Finset.sum_add_distrib]
        have hsum_t : ∑ l : Fin N, α l * ((t : ℂ) * x j) = (N : ℂ) * (t : ℂ) * x j := by
          rw [← Finset.sum_mul, hsum_α]; ring
        rw [hsum_t]; ring
      rw [harg, Complex.exp_sum]
      unfold outerProd
      refine Finset.prod_congr rfl (fun l _ => (Complex.exp_log ?_).symm)
      intro h0
      have h1 := norm_sub_norm_le (1 : ℂ) (α l * ((t : ℂ) * x j))
      rw [h0, norm_zero, norm_one] at h1
      linarith [hαtx l]
    have hRt_le : ‖Rt‖ ≤ (5 / 4 : ℝ) * (N : ℝ) * t ^ 2 * ‖x j‖ ^ 2 := by
      calc ‖Rt‖ ≤ ∑ l : Fin N, ‖Complex.log (1 - α l * ((t : ℂ) * x j)) + α l * ((t : ℂ) * x j)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ l : Fin N, ‖α l * ((t : ℂ) * x j)‖ ^ 2 :=
            Finset.sum_le_sum (fun l _ => hlog_rem _ (hαtx l))
        _ = (∑ l : Fin N, ‖α l‖ ^ 2) * (t ^ 2 * ‖x j‖ ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun l _ => by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; ring)
        _ = (N : ℝ) * (1 + v) * t ^ 2 * ‖x j‖ ^ 2 := by rw [hsum_normSq]; ring
        _ ≤ (5 / 4 : ℝ) * (N : ℝ) * t ^ 2 * ‖x j‖ ^ 2 := by
            have hnn : 0 ≤ (N : ℝ) * t ^ 2 * ‖x j‖ ^ 2 := by positivity
            nlinarith [hv_le]
    have hRt_decay : ‖Rt‖ ≤ (3 / 8 : ℝ) * (N : ℝ) * t * (x j).re := by
      have ht16 : t ≤ 1 / 16 := ht_le_t1.trans (min_le_right _ _)
      have h1 : (5 / 4 : ℝ) * t * ‖x j‖ ^ 2 ≤ (3 / 8 : ℝ) * (x j).re := by
        nlinarith [hre_xj, sq_nonneg ‖x j‖]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hN_pos.le ht.1)
      linarith
    have hE_sub1 : ‖innerProd x ((t : ℂ) * x j) - 1‖ ≤ T * t * Real.exp (T * t) := by
      have h1 := prod_one_add_sub_one_norm_le (Finset.univ : Finset (Fin k))
        (fun l => -(((t : ℂ) * x j) / x l))
      have hprod_eq : ∏ l : Fin k, (1 + -(((t : ℂ) * x j) / x l)) = innerProd x ((t : ℂ) * x j) := by
        unfold innerProd; refine Finset.prod_congr rfl (fun l _ => by ring)
      have hsum_eq : ∑ l : Fin k, ‖-(((t : ℂ) * x j) / x l)‖ = T * (t * ‖x j‖) := by
        dsimp [T]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => by
          rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
            norm_inv, div_eq_inv_mul])
      rw [hprod_eq, hsum_eq] at h1
      have htx : t * ‖x j‖ ≤ t := mul_le_of_le_one_right ht.1 hxj_le1
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left htx hT_nn)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htx hT_nn)) (Real.exp_pos _).le (by positivity))
    have hE_norm : ‖innerProd x ((t : ℂ) * x j)‖ ≤ Real.exp (T * t) := by
      have h1 := (innerProd_norm_bounds hN x hx_ne ((t : ℂ) * x j)).2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.1 hxj_le1) hT_nn))
    have hfac : x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j) -
        x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)) =
        x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)) *
          ((Complex.exp Rt - 1) * innerProd x ((t : ℂ) * x j) + (innerProd x ((t : ℂ) * x j) - 1)) := by
      rw [hB_eq]; ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_exp]
    have hre_exp : (-((N : ℂ) * (t : ℂ) * x j)).re = -(N : ℝ) * t * (x j).re := by simp
    rw [hre_exp]
    have hinner_le : ‖(Complex.exp Rt - 1) * innerProd x ((t : ℂ) * x j) + (innerProd x ((t : ℂ) * x j) - 1)‖ ≤
        ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * Real.exp (‖Rt‖ + T * t) := by
      have hexp_R : 1 ≤ Real.exp ‖Rt‖ := Real.one_le_exp (norm_nonneg _)
      have hRt_le1 : ‖Rt‖ ≤ (5 / 4 : ℝ) * (N : ℝ) * t ^ 2 := by
        have : ‖x j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x j)]
        nlinarith [mul_nonneg hN_pos.le (sq_nonneg t)]
      calc ‖(Complex.exp Rt - 1) * innerProd x ((t : ℂ) * x j) + (innerProd x ((t : ℂ) * x j) - 1)‖
          ≤ ‖Complex.exp Rt - 1‖ * ‖innerProd x ((t : ℂ) * x j)‖ + ‖innerProd x ((t : ℂ) * x j) - 1‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ (‖Rt‖ * Real.exp ‖Rt‖) * Real.exp (T * t) + T * t * Real.exp (T * t) := add_le_add (mul_le_mul (norm_cexp_sub_one_le Rt) hE_norm (norm_nonneg _) (by positivity)) hE_sub1
        _ = ‖Rt‖ * Real.exp (‖Rt‖ + T * t) + T * t * Real.exp (T * t) := by rw [Real.exp_add]; ring
        _ ≤ ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2) * Real.exp (‖Rt‖ + T * t) + T * t * Real.exp (‖Rt‖ + T * t) := by
            refine add_le_add (mul_le_mul_of_nonneg_right hRt_le1 (Real.exp_pos _).le) ?_
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [norm_nonneg Rt])) (by positivity)
        _ = ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * Real.exp (‖Rt‖ + T * t) := by ring
    have hexp_comb : Real.exp (-(N : ℝ) * t * (x j).re) * Real.exp (‖Rt‖ + T * t) ≤
        Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (5 / 8 : ℝ) * (N : ℝ) * t * (x j).re ≥ (15 / 32 : ℝ) * a ^ 2 * (N : ℝ) * t :=
        (mul_le_mul_of_nonneg_left hre_xj_a (by positivity : 0 ≤ (5 / 8 : ℝ) * (N : ℝ) * t)).trans_eq' (by ring)
      have h2 : T * t ≤ (a ^ 2 / 16) * (N : ℝ) * t := mul_le_mul_of_nonneg_right hTN ht0
      have h3 : -(N : ℝ) * t * (x j).re + ‖Rt‖ ≤ -(5 / 8 : ℝ) * (N : ℝ) * t * (x j).re := by linarith [hRt_decay]
      have h4 : (15 / 32 : ℝ) * a ^ 2 * (N : ℝ) * t - (a ^ 2 / 16) * (N : ℝ) * t ≥ (a ^ 2 / 4) * (N : ℝ) * t := by
        have hnn : 0 ≤ a ^ 2 * (N : ℝ) * t := by positivity
        linarith
      linarith
    calc ‖x j‖ * Real.exp (-(N : ℝ) * t * (x j).re) *
          ‖(Complex.exp Rt - 1) * innerProd x ((t : ℂ) * x j) + (innerProd x ((t : ℂ) * x j) - 1)‖
        ≤ 1 * Real.exp (-(N : ℝ) * t * (x j).re) *
          (((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * Real.exp (‖Rt‖ + T * t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hxj_le1 (Real.exp_pos _).le) hinner_le (norm_nonneg _) (by positivity)
      _ = ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * (Real.exp (-(N : ℝ) * t * (x j).re) * Real.exp (‖Rt‖ + T * t)) := by ring
      _ ≤ ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)
  -- Integrate `t² e^{-c t} ≤ (1 / (c/2)) * t e^{-(c/2) t}` on `[0, t₁]`:
  set c2 : ℝ := a ^ 2 * (N : ℝ) / 8
  have hc2_pos : 0 < c2 := by dsimp [c2]; positivity
  have hdiff_pt2 : ∀ t ∈ Set.Icc (0 : ℝ) t₁,
      ‖x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j) -
        x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j))‖ ≤
        ((5 / 4 : ℝ) * (N : ℝ) / c2 + T) * t * Real.exp (-c2 * t) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    refine (hdiff_pt t ht).trans ?_
    have hsplit_exp : Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) = Real.exp (-c2 * t) * Real.exp (-c2 * t) := by
      rw [← Real.exp_add]; congr 1; dsimp [c2]; ring
    have hte : c2 * t * Real.exp (-c2 * t) ≤ 1 := by
      have h1 : 1 + c2 * t ≤ Real.exp (c2 * t) := by linarith [Real.add_one_le_exp (c2 * t)]
      rw [show -c2 * t = -(c2 * t) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
    have ht2_le : t ^ 2 * Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) ≤ (1 / c2) * t * Real.exp (-c2 * t) := by
      rw [hsplit_exp]
      have h1 : t * Real.exp (-c2 * t) ≤ 1 / c2 := by
        rw [le_div_iff₀ hc2_pos]; linarith
      have hm := mul_le_mul_of_nonneg_right h1 (mul_nonneg ht0 (Real.exp_pos (-c2 * t)).le)
      linarith
    have hexp_le1 : Real.exp (-c2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht0, hc2_pos])
    have ht_le : t * Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) ≤ t * Real.exp (-c2 * t) := by
      rw [hsplit_exp]
      have hm := mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg ht0 (Real.exp_pos (-c2 * t)).le)
      linarith
    have hm1 := mul_le_mul_of_nonneg_left ht2_le (by positivity : (0 : ℝ) ≤ (5 / 4 : ℝ) * (N : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left ht_le hT_nn
    have hrew1 : (5 / 4 : ℝ) * (N : ℝ) * (1 / c2 * t * Real.exp (-c2 * t)) = (5 / 4 : ℝ) * (N : ℝ) / c2 * t * Real.exp (-c2 * t) := by ring
    linarith
  have hmain_err : (N : ℝ) * ‖(∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
      (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))‖ ≤
      (640 / a ^ 6 + 64 * T / a ^ 4) / (N : ℝ) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) volume 0 t₁ :=
      hcont_all.intervalIntegrable 0 t₁
    have hi2 : IntervalIntegrable (fun t : ℝ => x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j))) volume 0 t₁ :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))).intervalIntegrable 0 t₁
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht₁_pos.le
      (f := fun t => x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j) -
        x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))
    have hi_rhs : IntervalIntegrable
        (fun t : ℝ => ((5 / 4 : ℝ) * (N : ℝ) / c2 + T) * t * Real.exp (-c2 * t)) volume 0 t₁ :=
      ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t₁
    have h2 := intervalIntegral.integral_mono_on ht₁_pos.le (hi1.sub hi2).norm hi_rhs hdiff_pt2
    have h3 : (∫ t in (0 : ℝ)..t₁, ((5 / 4 : ℝ) * (N : ℝ) / c2 + T) * t * Real.exp (-c2 * t)) =
        ((5 / 4 : ℝ) * (N : ℝ) / c2 + T) * ∫ t in (0 : ℝ)..t₁, t * Real.exp (-c2 * t) := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr (fun _ _ => by ring)
    rw [h3] at h2
    have hgam := integral_mul_exp_neg_le hc2_pos ht₁_pos.le
    have hle := h1.trans (h2.trans (mul_le_mul_of_nonneg_left hgam (by positivity)))
    have hmul := mul_le_mul_of_nonneg_left hle hN_pos.le
    have hcalc : (N : ℝ) * (((5 / 4 : ℝ) * (N : ℝ) / c2 + T) * (1 / c2 ^ 2)) =
        (640 / a ^ 6 + 64 * T / a ^ 4) / (N : ℝ) := by
      dsimp [c2]; field_simp [hN_pos.ne', ha0.ne']; ring
    linarith
  -- Combine `N * G(x_j) - 1` to contradict `N * ‖G(x_j)‖ ≤ 1 / (1 + c₀)`!
  have hNG_sub : ‖(N : ℂ) * factoredAntideriv α x (x j) - 1‖ < c₀ / (2 * (1 + c₀)) := by
    have hid : (N : ℂ) * factoredAntideriv α x (x j) - 1 =
        -Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j)) +
        (N : ℂ) * ((∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
          (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))) +
        (N : ℂ) * (∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) := by
      rw [hsplit]; linear_combination hmain_int
    rw [hid]
    have hterm1 : ‖-Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j))‖ ≤ Real.exp (-(3 / 4 * a ^ 2 * t₁ * (N : ℝ))) := by
      rw [norm_neg, Complex.norm_exp]
      have hre : (-((N : ℂ) * (t₁ : ℂ) * x j)).re = -(N : ℝ) * t₁ * (x j).re := by simp
      rw [hre]; exact Real.exp_le_exp.mpr (by nlinarith [hre_xj_a, mul_nonneg hN_pos.le ht₁_pos.le])
    have htri : ‖-Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j)) +
        (N : ℂ) * ((∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
          (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))) +
        (N : ℂ) * (∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j))‖ ≤
        ‖-Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j))‖ +
        (N : ℝ) * ‖(∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
          (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))‖ +
        (N : ℝ) * ‖∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)‖ := by
      calc _ ≤ ‖-Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j)) +
            (N : ℂ) * ((∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
              (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j))))‖ +
            ‖(N : ℂ) * (∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j))‖ := norm_add_le _ _
        _ ≤ _ := by
            have h1 := norm_add_le (-Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j)))
              ((N : ℂ) * ((∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
                (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))))
            simp only [norm_mul, Complex.norm_natCast] at h1 ⊢
            linarith
    linarith
  have hrev := norm_sub_norm_le (1 : ℂ) ((N : ℂ) * factoredAntideriv α x (x j))
  rw [norm_one, norm_sub_rev, norm_mul, Complex.norm_natCast] at hrev
  have hgap : 1 / (1 + c₀) + c₀ / (2 * (1 + c₀)) < 1 := by
    have hpos : 0 < 2 * (1 + c₀) := by linarith
    have hrew : 1 - (1 / (1 + c₀) + c₀ / (2 * (1 + c₀))) = c₀ / (2 * (1 + c₀)) := by
      field_simp [show 1 + c₀ ≠ 0 by linarith]; ring
    linarith [div_pos hc₀ hpos]
  linarith

/-! ### Part 3: Proposition 6.1 Beta-Series Secant Lower Bound & Full Contradiction Assembly -/


end DualSmale.Proofs
end
end
