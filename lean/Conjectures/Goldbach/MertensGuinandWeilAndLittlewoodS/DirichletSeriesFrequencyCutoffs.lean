import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
-- Ported from AnalyticNumberTheory.DirichletSeries.FrequencyCutoffs in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries

structure DirichletFrequency where

  exponent : ℕ → ℝ

  nonneg_zero : 0 ≤ exponent 0

  strictMono : StrictMono exponent

  tendsto_atTop : Tendsto exponent atTop atTop

namespace DirichletFrequency

instance : CoeFun DirichletFrequency (fun _ => ℕ → ℝ) := ⟨exponent⟩

variable (F : DirichletFrequency)

theorem nonneg (n : ℕ) : 0 ≤ F n :=
  F.nonneg_zero.trans (F.strictMono.monotone (Nat.zero_le n))

def count (u : ℝ) : ℕ :=
  Nat.find ((F.tendsto_atTop.eventually_gt_atTop u).exists)

theorem lt_count_iff {n : ℕ} {u : ℝ} : n < F.count u ↔ F n ≤ u := by
  rw [count, Nat.lt_find_iff]
  exact ⟨fun h => le_of_not_gt (h n le_rfl), fun h m hm => not_lt.mpr ((F.strictMono.monotone hm).trans h)⟩

theorem monotone_count : Monotone F.count := by
  intro u v huv
  by_contra! h
  exact (Nat.lt_irrefl _) ((F.lt_count_iff).2 (((F.lt_count_iff).1 h).trans huv))

theorem count_eq_succ {u : ℝ} {n : ℕ} (hl : F n ≤ u) (hr : u < F (n+1)) :
    F.count u = n+1 := by
  have h₁ := (F.lt_count_iff).2 hl
  have h₂ : ¬ n+1 < F.count u := fun h => hr.not_ge ((F.lt_count_iff).1 h)
  omega

@[simp] theorem count_exponent (n : ℕ) : F.count (F n) = n+1 :=
  F.count_eq_succ le_rfl (F.strictMono (Nat.lt_succ_self n))

def partialSum (a : ℕ → ℂ) (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * Complex.exp (-s * F n)

@[simp] theorem partialSum_succ (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    F.partialSum a s (n+1) = F.partialSum a s n + a n * Complex.exp (-s * F n) :=
  Finset.sum_range_succ _ _

def summatory (a : ℕ → ℂ) (s : ℂ) (u : ℝ) : ℂ :=
  F.partialSum a s (F.count u)

theorem measurable_summatory (a : ℕ → ℂ) (s : ℂ) : Measurable (F.summatory a s) :=
  (measurable_of_countable (F.partialSum a s)).comp F.monotone_count.measurable

def ConvergesAt (a : ℕ → ℂ) (s : ℂ) : Prop :=
  ∃ L : ℂ, Tendsto (F.partialSum a s) atTop (𝓝 L)

def sum (a : ℕ → ℂ) (s : ℂ) : ℂ := by
  classical exact if h : F.ConvergesAt a s then h.choose else 0

theorem ConvergesAt.tendsto {F : DirichletFrequency} {a : ℕ → ℂ} {s : ℂ}
    (h : F.ConvergesAt a s) : Tendsto (F.partialSum a s) atTop (𝓝 (F.sum a s)) := by
  simpa only [sum, h, ↓reduceDIte] using h.choose_spec

def abscissa (a : ℕ → ℂ) : EReal :=
  sInf (Real.toEReal '' {x : ℝ | F.ConvergesAt a x})

def logarithmic : DirichletFrequency where
  exponent n := Real.log (n+1 : ℕ)
  nonneg_zero := by simp
  strictMono := by
    intro m n h
    apply Real.log_lt_log (by positivity)
    exact_mod_cast Nat.succ_lt_succ h
  tendsto_atTop := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem logarithmic_partialSum (a : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    logarithmic.partialSum (fun n => a (n+1)) s N = dirichletPartialSum a s N := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    rw [partialSum_succ, dirichletPartialSum_succ, ih, LSeries.term_of_ne_zero (Nat.succ_ne_zero _),
      div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
    change _ + _ * Complex.exp (-s * (Real.log ((N+1 : ℕ) : ℝ) : ℂ)) = _
    rw [Complex.ofReal_log (by positivity : 0 ≤ ((N+1 : ℕ) : ℝ)), Complex.ofReal_natCast, mul_comm (-s)]

@[simp] theorem logarithmic_convergesAt (a : ℕ → ℂ) (s : ℂ) :
    logarithmic.ConvergesAt (fun n => a (n+1)) s ↔ DirichletConvergesAt a s := by
  simp only [ConvergesAt, DirichletConvergesAt, funext (logarithmic_partialSum a s)]

theorem logarithmic_sum (a : ℕ → ℂ) (s : ℂ) :
    logarithmic.sum (fun n => a (n+1)) s = dirichletSum a s := by
  by_cases h : DirichletConvergesAt a s
  · have H := ((logarithmic_convergesAt a s).2 h).tendsto
    rw [funext (logarithmic_partialSum a s)] at H
    exact tendsto_nhds_unique H h.tendsto
  · simp [sum, dirichletSum, logarithmic_convergesAt, h]

theorem logarithmic_abscissa (a : ℕ → ℂ) :
    logarithmic.abscissa (fun n => a (n+1)) = abscissaOfConvergence a := by
  simp only [abscissa, abscissaOfConvergence, logarithmic_convergesAt]

end DirichletFrequency
end AnalyticNumberTheory.DirichletSeries

end

end

section


noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable (F : DirichletFrequency) (a : ℕ → ℂ)

private lemma step_eq (s₀ z : ℂ) (n : ℕ) :
    EqOn (fun u : ℝ => F.summatory a s₀ u * Complex.exp (-z * u))
      (fun u : ℝ => F.partialSum a s₀ (n+1) * Complex.exp (-z * u))
      (Ioo (F n) (F (n+1))) := by
  intro u hu
  change F.partialSum a s₀ (F.count u) * _ = F.partialSum a s₀ (n+1) * _
  rw [F.count_eq_succ hu.1.le hu.2]

private lemma intervalIntegrable_step (s₀ z : ℂ) (n : ℕ) :
    IntervalIntegrable (fun u : ℝ => F.summatory a s₀ u * Complex.exp (-z * u))
      volume (F n) (F (n+1)) := by
  apply (intervalIntegrable_congr_uIoo (uIoo_of_le (F.strictMono.monotone (Nat.le_succ n)) ▸
    F.step_eq a s₀ z n)).mpr
  exact (by fun_prop : Continuous (fun u : ℝ => F.partialSum a s₀ (n+1) * Complex.exp (-z * u))).intervalIntegrable _ _

private lemma intervalIntegrable_initial (s₀ z : ℂ) (n : ℕ) :
    IntervalIntegrable (fun u : ℝ => F.summatory a s₀ u * Complex.exp (-z * u))
      volume (F 0) (F n) := by
  induction n with
  | zero => exact IntervalIntegrable.refl
  | succ n ih => exact ih.trans (F.intervalIntegrable_step a s₀ z n)

private lemma step_integral_to (s₀ z : ℂ) (n : ℕ) {y : ℝ} (hl : F n ≤ y) (hr : y ≤ F (n+1)) :
    z * (∫ u : ℝ in F n..y, F.summatory a s₀ u * Complex.exp (-z * u)) =
    F.partialSum a s₀ (n+1) * (Complex.exp (-z * F n) - Complex.exp (-z * y)) := by
  rw [intervalIntegral.integral_congr_Ioo_of_le hl
    ((F.step_eq a s₀ z n).mono (Ioo_subset_Ioo_right hr)), intervalIntegral.integral_const_mul]
  by_cases hz : z = 0
  · simp [hz]
  · rw [integral_exp_mul_complex (neg_ne_zero.mpr hz)]
    field_simp
    ring

private lemma exp_shift (s₀ z : ℂ) (v : ℝ) :
    Complex.exp (-(s₀+z) * v) = Complex.exp (-s₀ * v) * Complex.exp (-z * v) := by
  rw [← Complex.exp_add]
  congr 1
  ring

theorem partialSum_eq_boundary_add_integral (s₀ z : ℂ) (n : ℕ) :
    F.partialSum a (s₀+z) (n+1) =
      F.partialSum a s₀ (n+1) * Complex.exp (-z * F n) +
      z * ∫ u : ℝ in F 0..F n, F.summatory a s₀ u * Complex.exp (-z * u) := by
  induction n with
  | zero => simp only [partialSum, Nat.zero_add, Finset.sum_range_one, intervalIntegral.integral_same, mul_zero, add_zero, exp_shift, mul_assoc]
  | succ n ih =>
    rw [F.partialSum_succ a (s₀+z) (n+1), ih, F.partialSum_succ a s₀ (n+1),
      ← intervalIntegral.integral_add_adjacent_intervals (F.intervalIntegrable_initial a s₀ z n)
        (F.intervalIntegrable_step a s₀ z n), mul_add z, F.step_integral_to a s₀ z n (F.strictMono.monotone (Nat.le_succ n)) le_rfl, exp_shift]
    ring

theorem count_eq_zero_iff {u : ℝ} : F.count u = 0 ↔ u < F 0 := by
  rw [← not_le, ← F.lt_count_iff, Nat.not_lt, Nat.le_zero]

theorem tendsto_count_atTop : Tendsto F.count atTop atTop :=
  Filter.tendsto_atTop.2 fun n => (eventually_ge_atTop (F n)).mono fun _ h => (F.lt_count_iff.mpr h).le

theorem tendsto_summatory_iff (s : ℂ) (L : ℂ) :
    Tendsto (F.summatory a s) atTop (𝓝 L) ↔ Tendsto (F.partialSum a s) atTop (𝓝 L) := by
  constructor
  · intro h
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [Function.comp_def, summatory, count_exponent] using h.comp F.tendsto_atTop
  · intro h
    exact h.comp F.tendsto_count_atTop

private lemma exists_last {u : ℝ} (hu : F 0 ≤ u) :
    ∃ n, F n ≤ u ∧ u < F (n+1) := by
  have hpos := F.lt_count_iff.mpr hu
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  refine ⟨n, F.lt_count_iff.mp (by omega), lt_of_not_ge fun h => ?_⟩
  have := F.lt_count_iff.mpr h
  omega

private lemma below_first (s₀ z : ℂ) (u : ℝ) :
    EqOn (fun t : ℝ => F.summatory a s₀ t * Complex.exp (-z * t)) (fun _ => 0) (Ioo u (F 0)) := by
  intro t ht
  simp [summatory, F.count_eq_zero_iff.mpr ht.2, partialSum]

private lemma intervalIntegrable_from_first (s₀ z : ℂ) (u : ℝ) :
    IntervalIntegrable (fun t : ℝ => F.summatory a s₀ t * Complex.exp (-z * t)) volume (F 0) u := by
  by_cases hu : F 0 ≤ u
  · obtain ⟨n, hl, hr⟩ := F.exists_last hu
    exact (F.intervalIntegrable_initial a s₀ z n).trans
      ((F.intervalIntegrable_step a s₀ z n).mono_set
        (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hl hr.le)))
  · apply IntervalIntegrable.symm
    apply (intervalIntegrable_congr_uIoo (uIoo_of_le (le_of_not_ge hu) ▸
      F.below_first a s₀ z u)).mpr
    exact continuous_const.intervalIntegrable _ _

theorem intervalIntegrable_summatory_weight (s₀ z : ℂ) (x y : ℝ) :
    IntervalIntegrable (fun t : ℝ => F.summatory a s₀ t * Complex.exp (-z * t)) volume x y :=
  (F.intervalIntegrable_from_first a s₀ z x).symm.trans (F.intervalIntegrable_from_first a s₀ z y)

theorem summatory_eq_boundary_add_integral (s₀ z : ℂ) (y : ℝ) :
    F.summatory a (s₀+z) y = F.summatory a s₀ y * Complex.exp (-z*y) +
      z * ∫ t : ℝ in F 0..y, F.summatory a s₀ t * Complex.exp (-z*t) := by
  by_cases hy : F 0 ≤ y
  · obtain ⟨n, hl, hr⟩ := F.exists_last hy
    have hstep := F.step_integral_to a s₀ z n hl hr.le
    rw [summatory, summatory, F.count_eq_succ hl hr, F.partialSum_eq_boundary_add_integral,
      ← intervalIntegral.integral_add_adjacent_intervals (F.intervalIntegrable_initial a s₀ z n)
        (F.intervalIntegrable_summatory_weight a s₀ z (F n) y), mul_add, hstep]
    ring
  · have hlt := lt_of_not_ge hy
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr_Ioo_of_le hlt.le
      (F.below_first a s₀ z y)]
    simp [summatory, F.count_eq_zero_iff.mpr hlt, partialSum]

theorem summatory_sub_eq_boundary_add_integral (s₀ z : ℂ) (x y : ℝ) :
    F.summatory a (s₀+z) y - F.summatory a (s₀+z) x =
      F.summatory a s₀ y * Complex.exp (-z*y) - F.summatory a s₀ x * Complex.exp (-z*x) +
      z * ∫ t : ℝ in x..y, F.summatory a s₀ t * Complex.exp (-z*t) := by
  rw [F.summatory_eq_boundary_add_integral a s₀ z y, F.summatory_eq_boundary_add_integral a s₀ z x,
    ← intervalIntegral.integral_interval_sub_left (F.intervalIntegrable_from_first a s₀ z y)
      (F.intervalIntegrable_from_first a s₀ z x)]
  ring

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency

end

end
