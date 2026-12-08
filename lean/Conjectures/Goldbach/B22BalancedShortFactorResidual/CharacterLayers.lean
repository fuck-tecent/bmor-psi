import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Basic.Real.Basic
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.B13BilateralVaughanReduction
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Group.Integral
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Main
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Conjectures.Goldbach.ChowlaMajorArcBilinearForm
import Conjectures.Goldbach.ChowlaMinorArcDeterminantForm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! ## The frozen selector and its exact Fourier expansion -/

section

open Filter Finset MeasureTheory
open scoped Interval Topology

namespace Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

noncomputable section
open scoped Classical

abbrev Row := Σ _ : ℕ, Σ _ : ℕ, ℕ

def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊

def shortLower (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊

def shortUpper (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

def height (n : ℕ) : ℕ := 256 * shortUpper n * (Nat.log 2 (n + 2)) ^ 2

def wide (n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ shortUpper n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}

def shortFactors (n m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun a => shortLower n < a ∧ a ≤ shortUpper n ∧ cutoff n < m / a)

def mobiusFactors (n a : ℕ) : Finset ℕ :=
  a.divisors.filter (fun d => d ≤ cutoff n)

def rows (n : ℕ) : Finset Row :=
  (Finset.range (n + 1)).sigma fun m =>
    (shortFactors n m).sigma fun a => mobiusFactors n a

def weight (r : Row) : ℝ :=
  -((ArithmeticFunction.moebius r.2.2 : ℤ) : ℝ) *
    ArithmeticFunction.vonMangoldt (r.1 / r.2.1)

def comparable (n a b : ℕ) : Prop :=
  (max a b : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min a b : ℝ)

def frequency (n : ℕ) (r s : Row) : ℤ := (r.1 : ℤ) + s.1 - n

def phase (h : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((h : ℝ) * t) : ℝ) : ℂ) * Complex.I)

def kernel (s : Set ℝ) (h : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, s.indicator (phase h) t

def sumKernel (n : ℕ) (K : ℤ → ℂ) : ℂ :=
  ∑ r ∈ rows n, ∑ s ∈ rows n,
    if comparable n r.2.1 s.2.1 then (weight r : ℂ) * (weight s : ℂ) * K (frequency n r s)
    else 0

def deepValue (n : ℕ) : ℂ := sumKernel n (kernel (wide n)ᶜ)

def wideValue (n : ℕ) : ℂ := sumKernel n (kernel (wide n))

def exactValue (n : ℕ) : ℂ :=
  ∑ r ∈ rows n, ∑ s ∈ rows n,
    if comparable n r.2.1 s.2.1 ∧ r.1 + s.1 = n then (weight r : ℂ) * (weight s : ℂ)
    else 0

def VanishesEven (f : ℕ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖f n‖ ≤ e * (n : ℝ)

theorem measurableSet_wide (n : ℕ) : MeasurableSet (wide n) := by
  let region (q a : ℕ) : Set ℝ :=
    if 1 ≤ q ∧ q ≤ shortUpper n ∧ a ≤ q ∧ Nat.Coprime a q then
      {t | |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}
    else ∅
  have hr : ∀ q a, MeasurableSet (region q a) := by
    intro q a
    unfold region
    split
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact MeasurableSet.empty
  have heq : wide n = ⋃ q : ℕ, ⋃ a : ℕ, region q a := by
    ext t
    simp only [wide, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, a, h1, h2, ha, hc, ht⟩
      have h : 1 ≤ q ∧ q ≤ shortUpper n ∧ a ≤ q ∧ Nat.Coprime a q := ⟨h1, h2, ha, hc⟩
      exact ⟨q, a, by simpa only [region, ite_eq_left h, Set.mem_ofPred_eq] using ht⟩
    · rintro ⟨q, a, ht⟩
      by_cases h : 1 ≤ q ∧ q ≤ shortUpper n ∧ a ≤ q ∧ Nat.Coprime a q
      · exact ⟨q, a, h.1, h.2.1, h.2.2.1, h.2.2.2,
          by simpa only [region, ite_eq_left h, Set.mem_ofPred_eq] using ht⟩
      · simp only [region, ite_eq_right h, Set.notMem_empty] at ht
  rw [heq]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion (hr q)

theorem integral_phase (h : ℤ) :
    (∫ t in (0 : ℝ)..1, phase h t) = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst h
    simp [phase]
  · let c : ℂ := (h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      unfold c
      exact mul_ne_zero (by exact_mod_cast hh)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero)
    have hp (t : ℝ) : phase h t = Complex.exp (c * (t : ℂ)) := by
      unfold phase c
      congr 1
      push_cast
      ring
    simp_rw [hp]
    rw [integral_exp_mul_complex hc, ite_eq_right hh]
    simp [c, Complex.exp_int_mul_two_pi_mul_I]

theorem kernel_complement (h : ℤ) (s : Set ℝ) (hs : MeasurableSet s) :
    kernel sᶜ h = (if h = 0 then 1 else 0) - kernel s h := by
  have hContinuous : Continuous (phase h) := by
    unfold phase
    fun_prop
  have hi : IntervalIntegrable (phase h) volume 0 1 := hContinuous.intervalIntegrable _ _
  have hsum :
      (fun t => sᶜ.indicator (phase h) t + s.indicator (phase h) t) = phase h := by
    funext t
    by_cases ht : t ∈ s
    · simp [Set.indicator_of_mem ht, Set.indicator_of_notMem
        (show t ∉ sᶜ by simpa only [Set.mem_compl_iff, not_not] using ht)]
    · simp [Set.indicator_of_notMem ht, Set.indicator_of_mem (show t ∈ sᶜ from ht)]
  have his : IntervalIntegrable (s.indicator (phase h)) volume 0 1 :=
    ⟨hi.1.indicator hs, hi.2.indicator hs⟩
  have hic : IntervalIntegrable (sᶜ.indicator (phase h)) volume 0 1 :=
    ⟨hi.1.indicator hs.compl, hi.2.indicator hs.compl⟩
  have heq := intervalIntegral.integral_add hic his
  rw [hsum, integral_phase] at heq
  exact eq_sub_of_add_eq heq.symm

theorem deepValue_eq_exact_sub_wide (n : ℕ) :
    deepValue n = exactValue n - wideValue n := by
  unfold deepValue exactValue wideValue sumKernel
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : comparable n r.2.1 s.2.1
  · simp only [h, true_and, ite_true, kernel_complement _ _ (measurableSet_wide n)]
    rw [mul_sub]
    have heq : frequency n r s = 0 ↔ r.1 + s.1 = n := by unfold frequency; omega
    rw [if_congr heq rfl rfl]
    split_ifs <;> simp
  · simp [h]

theorem vanishesEven_sub {f g : ℕ → ℂ} (hf : VanishesEven f) (hg : VanishesEven g) :
    VanishesEven (fun n => f n - g n) := by
  intro e he
  obtain ⟨Nf, hf'⟩ := hf (e / 2) (by positivity)
  obtain ⟨Ng, hg'⟩ := hg (e / 2) (by positivity)
  refine ⟨max Nf Ng, fun n hn hnEven => ?_⟩
  calc
    ‖f n - g n‖ ≤ ‖f n‖ + ‖g n‖ := norm_sub_le _ _
    _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) :=
      (add_le_add) (hf' n ((le_max_left _ _).trans hn) hnEven)
        (hg' n ((le_max_right _ _).trans hn) hnEven)
    _ = e * (n : ℝ) := by ring

theorem deepValue_of_exact_and_wide
    (hExact : VanishesEven exactValue) (hWide : VanishesEven wideValue) :
    VanishesEven deepValue := by
  have heq : deepValue = fun n => exactValue n - wideValue n :=
    funext deepValue_eq_exact_sub_wide
  rw [heq]
  exact vanishesEven_sub hExact hWide

def logScale (n : ℕ) : ℝ := 1 + Real.log n

def logIndex (a : ℕ) : ℕ :=
  ⌊Real.log (a : ℝ) / Real.log 2⌋₊

def logWidth (n : ℕ) : ℕ :=
  ⌈logScale n ^ (3 / 50 : ℝ) / Real.log 2 + 1⌉₊

def indexBand (last width : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (last + 1)).product (Finset.range (last + 1))).filter
    (fun p => p.1 ≤ p.2 + width ∧ p.2 ≤ p.1 + width)

theorem card_indexBand_le (last width : ℕ) :
    (indexBand last width).card ≤ (last + 1) * (2 * width + 1) := by
  let imageIndex (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.2 + width - p.1)
  calc
    (indexBand last width).card ≤
        ((Finset.range (last + 1)).product (Finset.range (2 * width + 1))).card := by
      apply Finset.card_le_card_of_injOn imageIndex
      · intro p hp
        change p ∈ indexBand last width at hp
        simp only [indexBand, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hp
        change imageIndex p ∈ (Finset.range (last + 1)).product (Finset.range (2 * width + 1))
        simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, imageIndex]
        exact ⟨hp.1.1, by omega⟩
      · intro p hp q hq he
        change p ∈ indexBand last width at hp
        change q ∈ indexBand last width at hq
        simp only [indexBand, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hp hq
        have h1 := congrArg (fun t : ℕ × ℕ => t.1) he
        have h2 := congrArg (fun t : ℕ × ℕ => t.2) he
        change p.1 = q.1 at h1
        change p.2 + width - p.1 = q.2 + width - q.1 at h2
        exact Prod.ext h1 (by omega)
    _ = (last + 1) * (2 * width + 1) := by simp

theorem logIndex_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    logIndex a ≤ logIndex b := by
  unfold logIndex
  apply Nat.floor_mono
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := ha'.trans_le (by exact_mod_cast hab)
  have hl : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    (Real.log_le_log_iff ha' hb').2 (by exact_mod_cast hab)
  exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2 hl

theorem index_le_of_scale_le {n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (a : ℝ) ≤ Real.exp (logScale n ^ (3 / 50 : ℝ)) * (b : ℝ)) :
    logIndex a ≤ logIndex b + logWidth n := by
  let L : ℝ := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hd := (Real.log_le_log_iff ha' (mul_pos (Real.exp_pos _) hb')).2 h
  rw [Real.log_mul (Real.exp_pos _).ne' hb'.ne', Real.log_exp] at hd
  have hA : (logIndex a : ℝ) ≤ Real.log (a : ℝ) / L :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ha1) hL.le)
  have hB : Real.log (b : ℝ) / L < (logIndex b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hD : logScale n ^ (3 / 50 : ℝ) / L + 1 ≤ (logWidth n : ℝ) :=
    Nat.le_ceil _
  have h'' : Real.log (a : ℝ) / L ≤
      logScale n ^ (3 / 50 : ℝ) / L + Real.log (b : ℝ) / L := by
    rw [← add_div]
    exact (div_le_div_iff_of_pos_right hL).2 hd
  have hf : (logIndex a : ℝ) ≤ (logIndex b : ℝ) + (logWidth n : ℝ) := by linarith
  exact_mod_cast hf

theorem comparable_mem_indexBand {n a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (han : a ≤ n) (hbn : b ≤ n)
    (h : comparable n a b) :
    (logIndex a, logIndex b) ∈ indexBand (logIndex n) (logWidth n) := by
  have haMax : (a : ℝ) ≤ (max a b : ℝ) := by exact_mod_cast le_max_left a b
  have hbMax : (b : ℝ) ≤ (max a b : ℝ) := by exact_mod_cast le_max_right a b
  have haMin : (min a b : ℝ) ≤ (a : ℝ) := by exact_mod_cast min_le_left a b
  have hbMin : (min a b : ℝ) ≤ (b : ℝ) := by exact_mod_cast min_le_right a b
  change (max a b : ℝ) ≤ Real.exp (logScale n ^ (3 / 50 : ℝ)) * (min a b : ℝ) at h
  have hab := haMax.trans (h.trans (mul_le_mul_of_nonneg_left hbMin (Real.exp_pos _).le))
  have hba := hbMax.trans (h.trans (mul_le_mul_of_nonneg_left haMin (Real.exp_pos _).le))
  simp only [indexBand, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨Nat.lt_succ_of_le (logIndex_mono ha han), Nat.lt_succ_of_le (logIndex_mono hb hbn)⟩,
    index_le_of_scale_le ha hb hab, index_le_of_scale_le hb ha hba⟩

theorem row_short_bounds {n : ℕ} {r : Row} (hr : r ∈ rows n) :
    0 < r.2.1 ∧ r.2.1 ≤ n := by
  rcases r with ⟨m, a, d⟩
  simp only [rows, Finset.mem_sigma] at hr
  have hm : m < n + 1 := Finset.mem_range.mp hr.1
  have hmem : a ∈ m.divisors := (Finset.mem_filter.mp hr.2.1).1
  obtain ⟨hdiv, hm0⟩ := Nat.mem_divisors.mp hmem
  exact ⟨Nat.pos_of_dvd_of_pos hdiv (by omega),
    (Nat.le_of_dvd (by omega) hdiv).trans (by omega)⟩

def shortWeight (n a : ℕ) : ℝ :=
  ∑ d ∈ mobiusFactors n a, -((ArithmeticFunction.moebius d : ℤ) : ℝ)

def productWeight (n a p : ℕ) : ℝ := shortWeight n a * ArithmeticFunction.vonMangoldt p

def products (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc (shortLower n) (shortUpper n)).sigma fun a => Ioc (cutoff n) (n / a)

theorem sum_rows_with_weight (n : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ r ∈ rows n, (weight r : ℂ) * f r.1 r.2.1) =
      ∑ v ∈ products n, (productWeight n v.1 v.2 : ℂ) * f (v.1 * v.2) v.1 := by
  let s := (range (n + 1)).sigma (shortFactors n)
  have hsum :
      (∑ r ∈ rows n, (weight r : ℂ) * f r.1 r.2.1) =
        ∑ v ∈ s, (productWeight n v.2 (v.1 / v.2) : ℂ) * f v.1 v.2 := by
    simp only [rows, s, Finset.sum_sigma]
    refine sum_congr rfl fun m _ => sum_congr rfl fun a _ => ?_
    simp only [productWeight, shortWeight, weight, Complex.ofReal_mul, Complex.ofReal_sum,
      sum_mul]
  rw [hsum]
  refine Finset.sum_bij' (fun v _ => ⟨v.2, v.1 / v.2⟩) (fun v _ => ⟨v.1 * v.2, v.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, a⟩ hv
    obtain ⟨hm, ha⟩ := mem_sigma.mp hv
    obtain ⟨_, hlo, hhi, hp⟩ := mem_filter.mp ha
    have hmle : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩,
      mem_Ioc.mpr ⟨hp, Nat.div_le_div_right hmle⟩⟩
  · rintro ⟨a, p⟩ hv
    obtain ⟨ha, hp⟩ := mem_sigma.mp hv
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp ha
    obtain ⟨hplo, hphi⟩ := mem_Ioc.mp hp
    have ha₀ : 0 < a := Nat.zero_le (shortLower n) |>.trans_lt hlo
    have hp₀ : 0 < p := Nat.zero_le (cutoff n) |>.trans_lt hplo
    have hap : a * p ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le ha₀).1 hphi
    refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hap),
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right a p, (Nat.mul_pos ha₀ hp₀).ne'⟩,
        hlo, hhi, ?_⟩⟩
    simpa [Nat.mul_comm a p, Nat.mul_div_cancel _ ha₀] using hplo
  · rintro ⟨m, a⟩ hv
    have hdiv := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hv).2).1).1
    change (⟨a * (m / a), a⟩ : Σ _ : ℕ, ℕ) = ⟨m, a⟩
    rw [Nat.mul_div_cancel' hdiv]
  · rintro ⟨a, p⟩ hv
    have ha₀ : 0 < a := Nat.zero_le (shortLower n) |>.trans_lt (mem_Ioc.mp (mem_sigma.mp hv).1).1
    change (⟨a, a * p / a⟩ : Σ _ : ℕ, ℕ) = ⟨a, p⟩
    rw [Nat.mul_comm a p, Nat.mul_div_cancel _ ha₀]
  · rintro ⟨m, a⟩ hv
    have hdiv := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hv).2).1).1
    change (productWeight n a (m / a) : ℂ) * f m a =
      (productWeight n a (m / a) : ℂ) * f (a * (m / a)) a
    rw [Nat.mul_div_cancel' hdiv]

theorem sum_weighted_pairs (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ r ∈ rows n, ∑ s ∈ rows n,
      (weight r : ℂ) * (weight s : ℂ) * f r.1 r.2.1 s.1 s.2.1) =
    ∑ u ∈ products n, ∑ v ∈ products n,
      (productWeight n u.1 u.2 : ℂ) * (productWeight n v.1 v.2 : ℂ) *
        f (u.1 * u.2) u.1 (v.1 * v.2) v.1 := by
  let g (m a : ℕ) := ∑ s ∈ rows n, (weight s : ℂ) * f m a s.1 s.2.1
  calc
    _ = ∑ r ∈ rows n, (weight r : ℂ) * g r.1 r.2.1 := by
      refine sum_congr rfl fun r _ => ?_
      simp only [g, mul_sum, mul_assoc]
    _ = ∑ u ∈ products n, (productWeight n u.1 u.2 : ℂ) * g (u.1 * u.2) u.1 :=
      sum_rows_with_weight n g
    _ = _ := by
      refine sum_congr rfl fun u _ => ?_
      unfold g
      rw [sum_rows_with_weight n (fun m a => f (u.1 * u.2) u.1 m a), mul_sum]
      simp only [mul_assoc]

theorem sumKernel_eq_products (n : ℕ) (K : ℤ → ℂ) :
    sumKernel n K =
      ∑ u ∈ products n, ∑ v ∈ products n,
        if comparable n u.1 v.1 then
          (productWeight n u.1 u.2 : ℂ) * (productWeight n v.1 v.2 : ℂ) *
            K (((u.1 * u.2 : ℕ) : ℤ) + ((v.1 * v.2 : ℕ) : ℤ) - n)
        else 0 := by
  simpa only [sumKernel, frequency, mul_ite, mul_zero] using
    (sum_weighted_pairs n fun m a k b => if comparable n a b then K ((m : ℤ) + k - n) else 0)

def exactBlock (n : ℕ) (p : ℕ × ℕ) : ℂ :=
  ∑ r ∈ rows n, ∑ s ∈ rows n,
    if (comparable n r.2.1 s.2.1 ∧ r.1 + s.1 = n) ∧ (logIndex r.2.1, logIndex s.2.1) = p
    then (weight r : ℂ) * (weight s : ℂ)
    else 0

theorem exactBlock_eq_products (n : ℕ) (p : ℕ × ℕ) :
    exactBlock n p =
      ∑ u ∈ products n, ∑ v ∈ products n,
        if (comparable n u.1 v.1 ∧ u.1 * u.2 + v.1 * v.2 = n) ∧
          (logIndex u.1, logIndex v.1) = p
        then (productWeight n u.1 u.2 : ℂ) * (productWeight n v.1 v.2 : ℂ)
        else 0 := by
  simpa only [exactBlock, mul_ite, mul_zero, mul_one] using
    (sum_weighted_pairs n fun m a k b =>
      if (comparable n a b ∧ m + k = n) ∧ (logIndex a, logIndex b) = p then 1 else 0)

theorem exactValue_eq_blocks (n : ℕ) :
    exactValue n = ∑ p ∈ indexBand (logIndex n) (logWidth n), exactBlock n p := by
  unfold exactValue exactBlock
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : comparable n r.2.1 s.2.1 ∧ r.1 + s.1 = n
  · let p : ℕ × ℕ := (logIndex r.2.1, logIndex s.2.1)
    have hmem : p ∈ indexBand (logIndex n) (logWidth n) :=
      comparable_mem_indexBand (row_short_bounds hr).1 (row_short_bounds hs).1
        (row_short_bounds hr).2 (row_short_bounds hs).2 h.1
    rw [Finset.sum_eq_single p]
    · simp [h, p]
    · intro q _ hqp
      have hpq : (logIndex r.2.1, logIndex s.2.1) ≠ q := hqp.symm
      simp [hpq]
    · exact fun hp => (hp hmem).elim
  · simp [h]


theorem one_le_logScale (n : ℕ) : 1 ≤ logScale n :=
  le_add_of_nonneg_right (Real.log_natCast_nonneg n)

theorem logScale_tendsto : Tendsto logScale atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_)
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact le_add_of_nonneg_left zero_le_one

theorem card_indexBand_log_le (n : ℕ) :
    ((indexBand (logIndex n) (logWidth n)).card : ℝ) ≤
      (1 / Real.log 2 + 1) * (2 / Real.log 2 + 5) * logScale n ^ (1 + 3 / 50 : ℝ) := by
  let b : ℝ := Real.log 2
  let L : ℝ := logScale n
  let d : ℝ := 3 / 50
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hL : 1 ≤ L := one_le_logScale n
  have hpow : 1 ≤ L ^ d := Real.one_le_rpow hL (by norm_num [d])
  have hlog : Real.log (n : ℝ) ≤ L := le_add_of_nonneg_left zero_le_one
  have hidx : (logIndex n : ℝ) + 1 ≤ (1 / b + 1) * L := calc
    _ ≤ Real.log (n : ℝ) / b + 1 :=
      (add_le_add_left) (Nat.floor_le (div_nonneg (Real.log_natCast_nonneg n) hb.le)) 1
    _ ≤ L / b + L := add_le_add ((div_le_div_iff_of_pos_right hb).2 hlog) hL
    _ = _ := by ring
  have hceil : (logWidth n : ℝ) < L ^ d / b + 1 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hwidth : 2 * (logWidth n : ℝ) + 1 ≤ (2 / b + 5) * L ^ d := calc
    _ ≤ 2 * (L ^ d / b) + 5 := by linarith only [hceil]
    _ ≤ 2 * (L ^ d / b) + 5 * L ^ d :=
      (add_le_add_right) (show 5 ≤ 5 * L ^ d by linarith only [hpow]) _
    _ = _ := by ring
  have hcard : ((indexBand (logIndex n) (logWidth n)).card : ℝ) ≤
      ((logIndex n : ℝ) + 1) * (2 * (logWidth n : ℝ) + 1) := by
    exact_mod_cast card_indexBand_le (logIndex n) (logWidth n)
  calc
    _ ≤ ((logIndex n : ℝ) + 1) * (2 * (logWidth n : ℝ) + 1) := hcard
    _ ≤ ((1 / b + 1) * L) * ((2 / b + 5) * L ^ d) :=
      mul_le_mul hidx hwidth (by positivity) (by positivity)
    _ = _ := by
      change ((1 / b + 1) * L) * ((2 / b + 5) * L ^ d) =
        (1 / b + 1) * (2 / b + 5) * L ^ (1 + d)
      rw [Real.rpow_add (zero_lt_one.trans_le hL), Real.rpow_one]
      ring

theorem exactValue_of_block_bound {γ : ℝ} (hγ : 3 / 50 < γ)
    (hBlock : ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, Even n →
      ∀ p ∈ indexBand (logIndex n) (logWidth n),
        ‖exactBlock n p‖ ≤ C * (n : ℝ) * logScale n ^ (-1 - γ)) :
    VanishesEven exactValue := by
  obtain ⟨C, hC, N, hN⟩ := hBlock
  let K : ℝ := (1 / Real.log 2 + 1) * (2 / Real.log 2 + 5)
  have hK : 0 < K := by
    dsimp [K]
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    positivity
  have hlim : Tendsto (fun n : ℕ => (K * C) * logScale n ^ (-(γ - 3 / 50))) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp logScale_tendsto
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := K * C)).mul hh
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  refine ⟨max N N₁, fun n hn he => ?_⟩
  rw [exactValue_eq_blocks]
  let s := indexBand (logIndex n) (logWidth n)
  let L := logScale n
  change ‖∑ p ∈ s, exactBlock n p‖ ≤ ε * (n : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le (one_le_logScale n)
  have hcard : (s.card : ℝ) ≤ K * L ^ (1 + 3 / 50 : ℝ) := card_indexBand_log_le n
  calc
    _ ≤ ∑ p ∈ s, ‖exactBlock n p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ s, C * (n : ℝ) * L ^ (-1 - γ) :=
      sum_le_sum (hN n ((le_max_left _ _).trans hn) he)
    _ = (s.card : ℝ) * (C * (n : ℝ) * L ^ (-1 - γ)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (K * L ^ (1 + 3 / 50 : ℝ)) * (C * (n : ℝ) * L ^ (-1 - γ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (K * C) * (L ^ (1 + 3 / 50 : ℝ) * L ^ (-1 - γ)) * (n : ℝ) := by
      ring
    _ = (K * C) * L ^ (-(γ - 3 / 50)) * (n : ℝ) := by
      rw [← Real.rpow_add hL, show (1 + 3 / 50) + (-1 - γ) = -(γ - 3 / 50) by ring]
    _ ≤ ε * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (hN₁ n ((le_max_right _ _).trans hn)).le (Nat.cast_nonneg n)

theorem frozen_of_exact_and_wide (hExact : VanishesEven exactValue)
    (hWide : VanishesEven wideValue) :
    (by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)) := by
  change VanishesEven deepValue
  exact deepValue_of_exact_and_wide hExact hWide

end

end Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

end

section

namespace Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

noncomputable section
open Filter Finset
open scoped Classical Topology

-- Divisor bound from the verified ChenSparseCubicTargets module. The original proof
-- is Taskaff37cc2582121318628cf4b by racerace (7a2ea728, Apache-2.0).
private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr
-- Chebyshev transfer as in SingleNGeneral2sEnergyGrh/GallagherCore.lean.
lemma exists_prime_power_sum_le :
    ∃ C_pp : ℝ, 0 < C_pp ∧ ∀ X : ℕ,
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n ≤
        C_pp * Real.sqrt (X : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun X => ?_⟩
  have hI : Finset.Icc 1 X = Finset.Ioc 0 ⌊(X : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hpsi : Chebyshev.psi (X : ℝ) = ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi; rw [hI]
  have htheta : Chebyshev.theta (X : ℝ) =
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
    unfold Chebyshev.theta
    rw [← hI]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hsplit : ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n =
      (∑ n ∈ (Finset.Icc 1 X).filter Nat.Prime, ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n) := by
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Nat.Prime _).symm
  have hdiff : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n =
      Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
    rw [hpsi, htheta]; linarith
  rw [hdiff]
  exact (hC (X : ℝ)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.sqrt_nonneg _))
abbrev ProductRow := Σ _ : ℕ, ℕ

def physical (x : ProductRow) : ℕ := x.1 * x.2

def rowWeight (n : ℕ) (x : ProductRow) : ℂ := (productWeight n x.1 x.2 : ℂ)

theorem products_info {n : ℕ} {x : ProductRow} (hx : x ∈ products n) :
    0 < x.1 ∧ 0 < x.2 ∧ physical x ≤ n ∧ x.1 ≤ shortUpper n ∧ x.1 ≤ n ∧ x.2 ≤ n := by
  obtain ⟨ha, hp⟩ := mem_sigma.mp hx
  obtain ⟨ha₁, ha₂⟩ := mem_Ioc.mp ha
  obtain ⟨hp₁, hp₂⟩ := mem_Ioc.mp hp
  have ha₀ : 0 < x.1 := (Nat.zero_le _).trans_lt ha₁
  have hp₀ : 0 < x.2 := (Nat.zero_le _).trans_lt hp₁
  have h := (Nat.le_div_iff_mul_le ha₀).mp hp₂
  have hn : physical x ≤ n := by simpa [physical, mul_comm] using h
  have ha_le : x.1 ≤ physical x := by
    change x.1 ≤ x.1 * x.2
    have := Nat.mul_le_mul_left x.1 (show 1 ≤ x.2 by omega)
    simpa using this
  have hp_le : x.2 ≤ physical x := by
    change x.2 ≤ x.1 * x.2
    have := Nat.mul_le_mul_right x.2 (show 1 ≤ x.1 by omega)
    simpa using this
  exact ⟨ha₀, hp₀, hn, ha₂, ha_le.trans hn, hp_le.trans hn⟩

theorem card_physical_fiber_le (n m : ℕ) :
    ((products n).filter (fun v => physical v = m)).card ≤ m.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun v : ProductRow => v.1)
  · intro v hv
    change v ∈ (products n).filter (fun v => physical v = m) at hv
    obtain ⟨hprod, hmv⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha, hp, _⟩ := products_info hprod
    change v.1 ∈ m.divisors
    rw [← hmv]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos ha hp).ne'⟩
  · intro v hv w hw h
    change v ∈ (products n).filter (fun v => physical v = m) at hv
    change w ∈ (products n).filter (fun v => physical v = m) at hw
    obtain ⟨hv, hv'⟩ := mem_filter.mp hv
    obtain ⟨_, hw'⟩ := mem_filter.mp hw
    obtain ⟨ha, _⟩ := products_info hv
    cases v with
    | mk a p =>
      cases w with
      | mk b q =>
        change a = b at h
        subst b
        have hh : a * p = a * q := hv'.trans hw'.symm
        have hpq := Nat.eq_of_mul_eq_mul_left ha hh
        subst q
        rfl

theorem norm_shortWeight_le_divisors (n a : ℕ) :
    ‖shortWeight n a‖ ≤ (a.divisors.card : ℝ) := by
  calc
    ‖shortWeight n a‖ ≤ ∑ d ∈ mobiusFactors n a, ‖-((ArithmeticFunction.moebius d : ℤ) : ℝ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _d ∈ mobiusFactors n a, (1 : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      rw [norm_neg, Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_filter_le _ _

theorem norm_rowWeight_eq (n : ℕ) (v : ProductRow) :
    ‖rowWeight n v‖ = ‖shortWeight n v.1‖ * ArithmeticFunction.vonMangoldt v.2 := by
  simp only [rowWeight, productWeight, Complex.norm_real, norm_mul,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

def primeProducts (n : ℕ) : Finset ProductRow := (products n).filter (fun v => v.2.Prime)

def nonprimeProducts (n : ℕ) : Finset ProductRow := (products n).filter (fun v => ¬v.2.Prime)

theorem nonprime_mass_bound (n : ℕ) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card : ℝ) ≤ D)
    (hΛ : ∑ p ∈ (Icc 1 n).filter (fun p => ¬p.Prime), ArithmeticFunction.vonMangoldt p ≤
      C * Real.sqrt n) :
    (∑ v ∈ nonprimeProducts n, ‖rowWeight n v‖) ≤ D * C * Real.sqrt n * (shortUpper n : ℝ) := by
  have hs : nonprimeProducts n = (Ioc (shortLower n) (shortUpper n)).sigma
      fun a => (Ioc (cutoff n) (n / a)).filter (fun p => ¬p.Prime) := by
    apply Finset.ext
    intro v
    simp only [nonprimeProducts, products, mem_filter, mem_sigma, and_assoc]
  calc
    _ ≤ ∑ v ∈ nonprimeProducts n, D * ArithmeticFunction.vonMangoldt v.2 := by
      refine sum_le_sum fun v hv => ?_
      rw [norm_rowWeight_eq]
      have hi := products_info (mem_filter.mp hv).1
      exact mul_le_mul_of_nonneg_right ((norm_shortWeight_le_divisors n v.1).trans
        (hdiv v.1 hi.2.2.2.2.1 hi.1)) ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ a ∈ Ioc (shortLower n) (shortUpper n),
          D * ∑ p ∈ (Ioc (cutoff n) (n / a)).filter (fun p => ¬p.Prime),
            ArithmeticFunction.vonMangoldt p := by
      simp only [hs, sum_sigma, mul_sum]
    _ ≤ ∑ _a ∈ Ioc (shortLower n) (shortUpper n), D * (C * Real.sqrt n) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (?_ : _ ≤ C * Real.sqrt n) hD
      apply le_trans (b := ∑ p ∈ (Icc 1 n).filter (fun p => ¬p.Prime),
        ArithmeticFunction.vonMangoldt p) _ hΛ
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      refine Finset.filter_subset_filter _ ?_
      intro p hp
      obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hp
      exact mem_Icc.mpr ⟨by omega, h₂.trans (Nat.div_le_self _ _)⟩
    _ = ((Ioc (shortLower n) (shortUpper n)).card : ℝ) * (D * (C * Real.sqrt n)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (shortUpper n : ℝ) * (D * (C * Real.sqrt n)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Nat.card_Ioc]
      exact_mod_cast Nat.sub_le _ _
    _ = _ := by ring

def exactMasked (n : ℕ) (s t : Finset ProductRow) (mask : ProductRow → ProductRow → Prop) : ℂ :=
  ∑ v ∈ s, ∑ w ∈ t, if physical v + physical w = n ∧ mask v w
    then rowWeight n v * rowWeight n w else 0

theorem exactMasked_swap (n : ℕ) (s t : Finset ProductRow) (mask : ProductRow → ProductRow → Prop) :
    exactMasked n s t mask = exactMasked n t s (fun v w => mask w v) := by
  unfold exactMasked
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  rw [add_comm (physical w) (physical v), mul_comm (rowWeight n w) (rowWeight n v)]

theorem exactMasked_split_left (n : ℕ) (t : Finset ProductRow) (mask : ProductRow → ProductRow → Prop) :
    exactMasked n (products n) t mask =
      exactMasked n (primeProducts n) t mask + exactMasked n (nonprimeProducts n) t mask := by
  exact (Finset.sum_filter_add_sum_filter_not (products n) (fun v => v.2.Prime) _).symm

theorem exactMasked_split_right (n : ℕ) (s : Finset ProductRow) (mask : ProductRow → ProductRow → Prop) :
    exactMasked n s (products n) mask =
      exactMasked n s (primeProducts n) mask + exactMasked n s (nonprimeProducts n) mask := by
  rw [exactMasked_swap n s (products n), exactMasked_split_left]
  rw [← exactMasked_swap n s (primeProducts n), ← exactMasked_swap n s (nonprimeProducts n)]

theorem exactMasked_bound_by_left_mass (n : ℕ) (s t : Finset ProductRow)
    (ht : t ⊆ products n) (mask : ProductRow → ProductRow → Prop)
    {D : ℝ} (hD : 0 ≤ D) (hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card : ℝ) ≤ D) :
    ‖exactMasked n s t mask‖ ≤ (∑ v ∈ s, ‖rowWeight n v‖) * (D ^ 2 * logScale n) := by
  have hm (v : ProductRow) :
      ‖∑ w ∈ t, if physical v + physical w = n ∧ mask v w
        then rowWeight n v * rowWeight n w else 0‖ ≤ ‖rowWeight n v‖ * (D ^ 2 * logScale n) := by
    let t₁ := t.filter (fun w => physical v + physical w = n ∧ mask v w)
    have hsub : t₁ ⊆ (products n).filter (fun w => physical w = n - physical v) := by
      intro w hw
      obtain ⟨hw, he, _⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨ht hw, by omega⟩
    have hcard : (t₁.card : ℝ) ≤ D := by
      by_cases h0 : n - physical v = 0
      · have hh := (Finset.card_le_card hsub).trans (card_physical_fiber_le n (n - physical v))
        rw [h0, Nat.divisors_zero, card_empty] at hh
        have htz : t₁.card = 0 := Nat.eq_zero_of_le_zero hh
        simpa only [htz, Nat.cast_zero] using hD
      · have hNat := (Finset.card_le_card hsub).trans (card_physical_fiber_le n (n - physical v))
        have hReal : (t₁.card : ℝ) ≤ ((n - physical v).divisors.card : ℝ) := by
          exact_mod_cast hNat
        exact hReal.trans (hdiv _ (Nat.sub_le ..) (Nat.pos_of_ne_zero h0))
    rw [← sum_filter]
    calc
      _ ≤ ∑ w ∈ t₁, ‖rowWeight n v * rowWeight n w‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ t₁, ‖rowWeight n v‖ * (D * logScale n) := by
        refine sum_le_sum fun w hw => ?_
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hi := products_info (ht (mem_filter.mp hw).1)
        rw [norm_rowWeight_eq]
        refine mul_le_mul ((norm_shortWeight_le_divisors n _).trans (hdiv _ hi.2.2.2.2.1 hi.1))
          ?_ ArithmeticFunction.vonMangoldt_nonneg hD
        have hp : (0 : ℝ) < (w.2 : ℝ) := Nat.cast_pos.mpr hi.2.1
        have hn : (0 : ℝ) < (n : ℝ) := hp.trans_le (Nat.cast_le.mpr hi.2.2.2.2.2)
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (((Real.log_le_log_iff hp hn).mpr (Nat.cast_le.mpr hi.2.2.2.2.2)).trans
            (le_add_of_nonneg_left zero_le_one))
      _ = (t₁.card : ℝ) * (‖rowWeight n v‖ * (D * logScale n)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ D * (‖rowWeight n v‖ * (D * logScale n)) := by
        have := zero_le_one.trans (one_le_logScale n)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  unfold exactMasked
  exact (norm_sum_le _ _).trans ((sum_le_sum fun v _ => hm v).trans_eq (sum_mul ..).symm)

theorem exactMasked_prime_bound (n : ℕ) (mask : ProductRow → ProductRow → Prop) {D C : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card : ℝ) ≤ D)
    (hΛ : ∑ p ∈ (Icc 1 n).filter (fun p => ¬p.Prime), ArithmeticFunction.vonMangoldt p ≤
      C * Real.sqrt n) :
    ‖exactMasked n (products n) (products n) mask -
      exactMasked n (primeProducts n) (primeProducts n) mask‖ ≤
    2 * (D * C * Real.sqrt n * (shortUpper n : ℝ)) * (D ^ 2 * logScale n) := by
  have hDlog : 0 ≤ D ^ 2 * logScale n :=
    mul_nonneg (sq_nonneg D) (zero_le_one.trans (one_le_logScale n))
  have hbound (s : Finset ProductRow) (hs : s ⊆ products n) (f : ProductRow → ProductRow → Prop) :
      ‖exactMasked n (nonprimeProducts n) s f‖ ≤
        (D * C * Real.sqrt n * (shortUpper n : ℝ)) * (D ^ 2 * logScale n) :=
    (exactMasked_bound_by_left_mass n _ _ hs f hD hdiv).trans
      (mul_le_mul_of_nonneg_right (nonprime_mass_bound n hD hC hdiv hΛ) hDlog)
  rw [exactMasked_split_left, exactMasked_split_right n (primeProducts n)]
  have halgebra (x y z : ℂ) : x + y + z - x = y + z := by ring
  rw [halgebra]
  refine (norm_add_le _ _).trans ?_
  have hA := hbound (products n) Subset.rfl mask
  have hB := hbound (primeProducts n) (filter_subset _ _) (fun v w => mask w v)
  rw [← exactMasked_swap n (primeProducts n) (nonprimeProducts n)] at hB
  exact (add_le_add hB hA).trans_eq (by ring)

theorem exactMasked_prime_replacement :
    ∃ C > (0 : ℝ), ∀ n ≥ 1, ∀ mask : ProductRow → ProductRow → Prop,
      ‖exactMasked n (products n) (products n) mask -
        exactMasked n (primeProducts n) (primeProducts n) mask‖ ≤ C * (n : ℝ) ^ (11 / 12 : ℝ) := by
  obtain ⟨A, hA, hτ⟩ := card_divisors_le_rpow (show (0 : ℝ) < 1 / 72 by norm_num)
  obtain ⟨B, hB, hΛ⟩ := exists_prime_power_sum_le
  refine ⟨50 * A ^ 3 * B, by positivity, fun n hn mask => ?_⟩
  let x : ℝ := n
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  let D := A * x ^ (1 / 72 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdiv (a : ℕ) (ha : a ≤ n) (ha₀ : 0 < a) : (a.divisors.card : ℝ) ≤ D := by
    refine (hτ a ha₀.ne').trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg a)
      (show (a : ℝ) ≤ (n : ℝ) by exact_mod_cast ha) (by norm_num)) hA.le
  have hUp : (shortUpper n : ℝ) ≤ x ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hLog : logScale n ≤ 25 * x ^ (1 / 24 : ℝ) := by
    have hlog := Real.log_le_rpow_div hx₀.le (by norm_num : (0 : ℝ) < 1 / 24)
    have hone : 1 ≤ x ^ (1 / 24 : ℝ) := Real.one_le_rpow hx (by norm_num)
    change 1 + Real.log x ≤ 25 * x ^ (1 / 24 : ℝ)
    linarith only [hlog, hone]
  calc
    _ ≤ 2 * (D * B * Real.sqrt x * (shortUpper n : ℝ)) * (D ^ 2 * logScale n) :=
      exactMasked_prime_bound n mask hD hB.le hdiv (hΛ n)
    _ ≤ 2 * (D * B * Real.sqrt x * (x ^ (1 / 3 : ℝ))) * (D ^ 2 * (25 * x ^ (1 / 24 : ℝ))) := by
      have hL : 0 ≤ logScale n := zero_le_one.trans (one_le_logScale n)
      gcongr
    _ = (50 * A ^ 3 * B) * (x ^ (1 / 72 : ℝ) * x ^ (1 / 72 : ℝ) *
        x ^ (1 / 72 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 3 : ℝ) * x ^ (1 / 24 : ℝ)) := by
      unfold D
      rw [Real.sqrt_eq_rpow]
      ring
    _ = _ := by
      change _ = (50 * A ^ 3 * B) * x ^ (11 / 12 : ℝ)
      rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀,
        ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
      norm_num

def blockMask (n : ℕ) (p : ℕ × ℕ) (u v : ProductRow) : Prop :=
  comparable n u.1 v.1 ∧ (logIndex u.1, logIndex v.1) = p

def exactPrimeBlock (n : ℕ) (p : ℕ × ℕ) : ℂ :=
  exactMasked n (primeProducts n) (primeProducts n) (blockMask n p)

theorem exactBlock_eq_exactMasked (n : ℕ) (p : ℕ × ℕ) :
    exactBlock n p = exactMasked n (products n) (products n) (blockMask n p) := by
  rw [exactBlock_eq_products n p]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : physical u + physical v = n ∧ blockMask n p u v
  · simp only [physical, blockMask] at h
    simp [physical, blockMask, rowWeight, h]
  · simp only [physical, blockMask] at h
    simp [physical, blockMask, h, and_left_comm, and_assoc]

theorem exactBlock_prime_replacement :
    ∃ C > (0 : ℝ), ∀ n ≥ 1, ∀ p : ℕ × ℕ,
      ‖exactBlock n p - exactPrimeBlock n p‖ ≤ C * (n : ℝ) ^ (11 / 12 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exactMasked_prime_replacement
  exact ⟨C, hC, fun n hn p => by
    rw [exactBlock_eq_exactMasked]
    exact h n hn (blockMask n p)⟩

theorem prime_replacement_log_budget {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : γ ≤ 1) :
    (n : ℝ) ^ (11 / 12 : ℝ) * logScale n ^ (1 + γ) ≤ 625 * (n : ℝ) := by
  let x : ℝ := n
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hL : 1 ≤ logScale n := one_le_logScale n
  have hLog : logScale n ≤ 25 * x ^ (1 / 24 : ℝ) := by
    have hlog := Real.log_le_rpow_div hx₀.le (by norm_num : (0 : ℝ) < 1 / 24)
    have hone : 1 ≤ x ^ (1 / 24 : ℝ) := Real.one_le_rpow hx (by norm_num)
    change 1 + Real.log x ≤ 25 * x ^ (1 / 24 : ℝ)
    linarith only [hlog, hone]
  change x ^ (11 / 12 : ℝ) * logScale n ^ (1 + γ) ≤ 625 * x
  calc
    _ ≤ x ^ (11 / 12 : ℝ) * (logScale n) ^ (2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)
    _ ≤ x ^ (11 / 12 : ℝ) * (25 * x ^ (1 / 24 : ℝ)) ^ 2 := by
      rw [Real.rpow_two]
      gcongr
    _ = 625 * (x ^ (11 / 12 : ℝ) * (x ^ (1 / 24 : ℝ)) ^ 2) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
      norm_num

theorem exactValue_of_prime_block_bound {γ : ℝ} (hγ : 3 / 50 < γ) (hγ₁ : γ ≤ 1)
    (hBlock : ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, Even n →
      ∀ p ∈ indexBand (logIndex n) (logWidth n),
        ‖exactPrimeBlock n p‖ ≤ C * (n : ℝ) * logScale n ^ (-1 - γ)) :
    VanishesEven exactValue := by
  obtain ⟨C, hC, hError⟩ := exactBlock_prime_replacement
  obtain ⟨K, hK, N, hPrime⟩ := hBlock
  apply exactValue_of_block_bound hγ
  refine ⟨625 * C + K, by positivity, max N 1, fun n hn he p hp => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_right _ _).trans hn
  have hL₀ : 0 < logScale n := zero_lt_one.trans_le (one_le_logScale n)
  have hBudget : C * (n : ℝ) ^ (11 / 12 : ℝ) ≤
      (625 * C) * (n : ℝ) * logScale n ^ (-1 - γ) := by
    rw [show -1 - γ = -(1 + γ) by ring, Real.rpow_neg hL₀.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL₀ _)).2
    calc
      _ = C * ((n : ℝ) ^ (11 / 12 : ℝ) * logScale n ^ (1 + γ)) := by ring
      _ ≤ C * (625 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (prime_replacement_log_budget hn₁ hγ₁) hC.le
      _ = _ := by ring
  have h₁ := (hError n hn₁ p).trans hBudget
  have h₂ := hPrime n ((le_max_left _ _).trans hn) he p hp
  have hNorm : ‖exactBlock n p‖ ≤ ‖exactBlock n p - exactPrimeBlock n p‖ + ‖exactPrimeBlock n p‖ :=
    by simpa only [sub_add_cancel] using norm_add_le (exactBlock n p - exactPrimeBlock n p) (exactPrimeBlock n p)
  exact (hNorm.trans (add_le_add h₁ h₂)).trans_eq (by ring)

end

end Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

end

section

open Finset

namespace Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

noncomputable section
open scoped Classical

/-- Three residue classes suffice to extract any prescribed number of separated marks. -/
theorem exists_spaced_mark_indices (s : Finset ℕ) (k : ℕ) (h : 3 * k ≤ s.card) :
    ∃ J ⊆ s, J.card = k ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + 3 ≤ j := by
  let s₀ := s.filter (fun j => j % 3 = 0)
  let s₁ := s.filter (fun j => j % 3 = 1)
  let s₂ := s.filter (fun j => j % 3 = 2)
  have hs : s = s₀ ∪ s₁ ∪ s₂ := by
    ext i
    simp only [s₀, s₁, s₂, mem_union, mem_filter]
    have hm := Nat.mod_lt i (by decide : 0 < 3)
    constructor
    · intro hi
      have hres : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hres with h₀ | h₁ | h₂
      · exact Or.inl (Or.inl ⟨hi, h₀⟩)
      · exact Or.inl (Or.inr ⟨hi, h₁⟩)
      · exact Or.inr ⟨hi, h₂⟩
    · tauto
  have hcard : s.card ≤ s₀.card + s₁.card + s₂.card := by
    rw [hs]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hr : ∃ r : ℕ, k ≤ (s.filter (fun j => j % 3 = r)).card := by
    by_cases h₀ : k ≤ s₀.card
    · exact ⟨0, h₀⟩
    by_cases h₁ : k ≤ s₁.card
    · exact ⟨1, h₁⟩
    exact ⟨2, show k ≤ s₂.card by omega⟩
  obtain ⟨r, hr⟩ := hr
  obtain ⟨J, hJ, hJcard⟩ := Finset.exists_subset_card_eq hr
  refine ⟨J, hJ.trans (filter_subset _ _), hJcard, fun i hi j hj hij => ?_⟩
  have hi' := (mem_filter.mp (hJ hi)).2
  have hj' := (mem_filter.mp (hJ hj)).2
  omega

theorem marks_of_long_prime {p a ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (h : p < ℓ) :
    p ∣ a * ℓ ↔ p ∣ a := by
  constructor
  · intro hd
    rcases hp.dvd_mul.mp hd with ha | hq
    · exact ha
    · rcases (Nat.dvd_prime hℓ).mp hq with hr | hr
      · exact (hp.ne_one hr).elim
      · exact (h.ne hr).elim
  · exact fun ha => dvd_mul_of_dvd_left ha _

def cutoffMoebius (D v : ℕ) : ℝ :=
  ∑ d ∈ v.divisors.filter (fun d => d ≤ D), -((ArithmeticFunction.moebius d : ℤ) : ℝ)

theorem cutoffMoebius_eq_complement (D b : ℕ) (hb : b ≠ 1) :
    cutoffMoebius D b =
      ∑ d ∈ b.divisors.filter (fun d => D < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
  have hz₀ : (∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℤ)) = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
    simp [hb]
  have hz : (∑ d ∈ b.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = 0 := by
    exact_mod_cast hz₀
  have hs := Finset.sum_filter_add_sum_filter_not b.divisors (fun d => d ≤ D)
    (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
  rw [hz] at hs
  simp only [not_le] at hs
  rw [cutoffMoebius, sum_neg_distrib]
  linarith only [hs]

theorem shortWeight_eq_complement (n b : ℕ) (hb : b ≠ 1) :
    shortWeight n b =
      ∑ d ∈ b.divisors.filter (fun d => cutoff n < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) :=
  cutoffMoebius_eq_complement (cutoff n) b hb

/-- The complementary cutoff leaves a rough factor above the minimum
scale of the Chowla rectangle after bounding the smooth factor. -/
theorem complement_rough_factor_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ dₛ m : ℕ,
      (dₛ : ℝ) ≤ Real.exp (Real.log (n : ℝ) ^ (9 / 10 : ℝ)) →
      cutoff n < dₛ * m → (n : ℝ) ^ (1 / 100 : ℝ) < (m : ℝ) := by
  have ht : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (1 / 10 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually_ge_atTop (32 : ℝ), Filter.eventually_ge_atTop (2 : ℕ)]
    with n hlarge hn
  intro dₛ m hd hcut
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ := zero_lt_one.trans hn₁
  let L := Real.log (n : ℝ)
  have hL : 0 < L := Real.log_pos hn₁
  have hcombine : L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) = L := by
    rw [← Real.rpow_add hL]
    norm_num
  have hscale : L ^ (9 / 10 : ℝ) ≤ (1 / 32 : ℝ) * L := by
    have hmul := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hL.le (9 / 10 : ℝ))
    linarith only [hcombine, hmul]
  have hs : (dₛ : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) :=
    hd.trans (by rw [Real.rpow_def_of_pos hn₀]; exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hscale))
  change ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ < dₛ * m at hcut
  have hc : (n : ℝ) ^ (1 / 16 : ℝ) < (dₛ : ℝ) * m := by
    simpa only [Nat.cast_mul] using (Nat.floor_lt (by positivity)).mp hcut
  by_contra! hm
  refine (not_le_of_gt hc) ?_
  calc
    (dₛ : ℝ) * m ≤ (n : ℝ) ^ (1 / 32 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) :=
      mul_le_mul hs hm (Nat.cast_nonneg m) (by positivity)
    _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_add hn₀]
      exact Real.rpow_le_rpow_of_exponent_le hn₁.le (by norm_num)

theorem squarefree_smooth_rough_split {d : ℕ} (hd : Squarefree d) (z : ℝ) :
    ∃ dₛ m : ℕ, dₛ * m = d ∧ dₛ.Coprime m ∧
      (∀ p ∈ dₛ.primeFactors, (p : ℝ) ≤ z) ∧ (∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
  let s : Finset ℕ := d.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)
  let t : Finset ℕ := d.primeFactors.filter (fun p : ℕ => ¬(p : ℝ) ≤ z)
  let dₛ : ℕ := ∏ p ∈ s, p
  let m : ℕ := ∏ p ∈ t, p
  have he : dₛ * m = d := by
    dsimp [dₛ, m, s, t]
    rw [Finset.prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hd]
  have hₛ : dₛ.primeFactors = s :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hₘ : m.primeFactors = t :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hc : dₛ.Coprime m := Nat.coprime_of_squarefree_mul (he.symm ▸ hd)
  refine ⟨dₛ, m, he, hc, ?_, ?_⟩
  · rw [hₛ]
    exact fun p hp => (mem_filter.mp hp).2
  · rw [hₘ]
    exact fun p hp => lt_of_not_ge (mem_filter.mp hp).2

private theorem sum_coprime_divisors {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t) := by
  rw [hab.divisors_mul]
  simp only [sum_map]
  exact (sum_attach (a.divisors ×ˢ b.divisors)
    (fun p : ℕ × ℕ => f (p.1 * p.2))).trans (sum_product _ _ _)

theorem cutoffMoebius_coprime {a b D : ℕ} (hab : a.Coprime b) :
    cutoffMoebius D (a * b) =
      ∑ e ∈ a.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) * cutoffMoebius (D / e) b := by
  unfold cutoffMoebius
  rw [sum_filter, sum_coprime_divisors hab]
  refine sum_congr rfl fun e he => ?_
  have he₀ : 0 < e := Nat.pos_of_mem_divisors he
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hc : e.Coprime t :=
    (hab.coprime_dvd_left (Nat.dvd_of_mem_divisors he)).coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
  have hcut : (e * t ≤ D) ↔ t ≤ D / e := by
    rw [mul_comm, Nat.le_div_iff_mul_le he₀]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul]
  by_cases h : t ≤ D / e
  · simp [h, hcut.mpr h]
  · have h' : ¬ e * t ≤ D := fun ht => h (hcut.mp ht)
    simp [h, h']

theorem shortWeight_of_mark_product (n active rest : ℕ) (h : active.Coprime rest) :
    shortWeight n (active * rest) =
      ∑ e ∈ active.divisors,
        ((ArithmeticFunction.moebius e : ℤ) : ℝ) * cutoffMoebius (cutoff n / e) rest :=
  cutoffMoebius_coprime h

theorem productWeight_dirichlet_expansion (n a p : ℕ) :
    productWeight n a p =
      ∑ x ∈ p.divisorsAntidiagonal,
        shortWeight n a * (((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * Real.log (x.2 : ℝ)) := by
  unfold productWeight
  rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply,
    Finset.mul_sum]
  rfl

theorem choose_active_mark_class (J I : Finset ℕ) (k : ℕ) (hJ : 2 * k ≤ J.card) :
    ∃ K ⊆ J, K.card = k ∧ (K ⊆ I ∨ Disjoint K I) := by
  classical
  by_cases h : k ≤ (J ∩ I).card
  · obtain ⟨K, hK, hk⟩ := exists_subset_card_eq h
    exact ⟨K, hK.trans inter_subset_left, hk, Or.inl (hK.trans inter_subset_right)⟩
  · have hcard : k ≤ (J \ I).card := by
      have hh := card_sdiff_add_card_inter J I
      omega
    obtain ⟨K, hK, hk⟩ := exists_subset_card_eq hcard
    exact ⟨K, hK.trans sdiff_subset, hk, Or.inr
      (Finset.disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hK hi)).2)⟩

def markIndexCount (L ε : ℝ) : ℕ :=
  ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊

def shortMarkIndices (ε : ℝ) (n a : ℕ) : Finset ℕ :=
  let L := Real.log (n : ℝ)
  (Finset.range (markIndexCount L ε)).filter fun j =>
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ n ∧ p ∣ a ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))

def shortUnmarked (ε : ℝ) (k n a : ℕ) : Prop :=
  ¬∃ J ⊆ shortMarkIndices ε n a, J.card = 2 * k ∧
    ∀ i ∈ J, ∀ j ∈ J, i < j → i + 3 ≤ j

theorem shortUnmarked_card_lt {ε : ℝ} {k n a : ℕ} (h : shortUnmarked ε k n a) :
    (shortMarkIndices ε n a).card < 6 * k := by
  by_contra! hc
  apply h
  exact exists_spaced_mark_indices (shortMarkIndices ε n a) (2 * k)
    (by simpa only [← Nat.mul_assoc] using hc)

theorem activeProduct_range {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hε' : ε < 1)
    {J : Finset ℕ} (hJ : J ⊆ Finset.range (markIndexCount L ε)) (hne : J.Nonempty)
    {p : ℕ → ℕ} (hp : ∀ j ∈ J, (p j).Prime ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p j : ℝ) ∧
      (p j : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))) :
    Real.exp (L ^ (ε / 8)) < (∏ j ∈ J, (p j : ℝ)) ∧
      (∏ j ∈ J, (p j : ℝ)) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) := by
  let B := markIndexCount L ε
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : 0 ≤ 1 / 2 - ε / 4 := by linarith
  have hB : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hhalf (Real.log_nonneg hL)) hlog.le)
  have hcap : (2 : ℝ) ^ B ≤ L ^ (1 / 2 - ε / 4) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num),
      Real.rpow_def_of_pos hL₀]
    apply Real.exp_le_exp.mpr
    have hb := (le_div_iff₀ hlog).1 hB
    simpa only [mul_comm] using hb
  constructor
  · obtain ⟨j, hj⟩ := hne
    have h1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hlow : Real.exp (L ^ (ε / 8)) ≤ Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) := by
      exact Real.exp_le_exp.mpr (le_mul_of_one_le_left (by positivity) h1)
    have hp_le : (p j : ℝ) ≤ ∏ i ∈ J, (p i : ℝ) := by
      have hnat : p j ≤ ∏ i ∈ J, p i :=
        Finset.single_le_prod (fun i hi => (hp i hi).1.one_le) hj
      exact_mod_cast hnat
    exact (hlow.trans_lt (hp j hj).2.1).trans_le hp_le
  · have hgeo : ∀ b : ℕ, (∑ j ∈ Finset.range b, (2 : ℝ) ^ j) + 1 = (2 : ℝ) ^ b := by
      intro b
      induction b with
      | zero => simp
      | succ b ih =>
        rw [sum_range_succ, pow_succ]
        linarith only [ih]
    have hsum : ∑ j ∈ J, (2 : ℝ) ^ j ≤ L ^ (1 / 2 - ε / 4) := calc
      _ ≤ ∑ j ∈ Finset.range B, (2 : ℝ) ^ j :=
        sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => by positivity)
      _ ≤ (2 : ℝ) ^ B := by linarith only [hgeo B]
      _ ≤ _ := hcap
    calc
      _ ≤ ∏ j ∈ J, Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j hj => (hp j hj).2.2)
      _ = Real.exp (2 * L ^ (ε / 8) * ∑ j ∈ J, (2 : ℝ) ^ j) := by
        rw [mul_sum, Real.exp_sum]
        refine prod_congr rfl fun j _ => ?_
        congr 1
        ring
      _ ≤ Real.exp (2 * L ^ (ε / 8) * L ^ (1 / 2 - ε / 4)) := by
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hL₀, show ε / 8 + (1 / 2 - ε / 4) = 1 / 2 - ε / 8 by ring]

theorem activeDyadicChoice {x : ℕ} {lo hi : ℝ} (hx : 0 < x) (hl : lo < (x : ℝ))
    (hh : (x : ℝ) ≤ hi) :
    ∃ Y : ℕ, 1 ≤ Y ∧ x ∈ Icc Y (4 * Y) ∧ lo / 4 ≤ (Y : ℝ) ∧ (Y : ℝ) ≤ hi := by
  let Y := 2 ^ Nat.log 2 x
  have hY : 0 < Y := Nat.pow_pos (by norm_num)
  have hy₁ : Y ≤ x := Nat.pow_log_le_self 2 hx.ne'
  have hy₂ : x < 2 * Y := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    simpa [Y, pow_succ, mul_comm] using h
  have hlo : lo / 4 ≤ (Y : ℝ) := by
    have hy₂' : (x : ℝ) < 2 * (Y : ℝ) := by exact_mod_cast hy₂
    linarith only [hl, hy₂', Nat.cast_nonneg (α := ℝ) Y]
  have hhi : (Y : ℝ) ≤ hi := (by exact_mod_cast hy₁ : (Y : ℝ) ≤ (x : ℝ)).trans hh
  exact ⟨Y, hY, mem_Icc.mpr ⟨hy₁, by omega⟩, hlo, hhi⟩

theorem active_rectangle_lower_bound {H Y M N m v : ℝ} {D : ℝ}
    (hD : 0 < D) (hM : 0 ≤ M) (hv : 0 ≤ v) (hmM : m ≤ 2 * M) (hvN : v ≤ 2 * N)
    (hY : 4 * D ≤ Y) (hInterior : H / D ≤ m * v) :
    H ≤ Y * M * N := by
  have hN : 0 ≤ N := by linarith only [hv, hvN]
  calc
    _ ≤ m * v * D := (div_le_iff₀ hD).mp hInterior
    _ ≤ (2 * M) * (2 * N) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul hmM hvN hv (by positivity)) hD.le
    _ = (4 * D) * (M * N) := by ring
    _ ≤ Y * (M * N) := mul_le_mul_of_nonneg_right hY (mul_nonneg hM hN)
    _ = _ := by ring

end

end Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

end

section

open Finset

namespace Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

noncomputable section
open scoped Classical

def doubleUnmarkedPrimeBlock (unmarked : ℕ → ℕ → Prop) (n : ℕ) (p : ℕ × ℕ) : ℂ :=
  exactMasked n (primeProducts n) (primeProducts n)
    (fun a b => blockMask n p a b ∧ unmarked n a.1 ∧ unmarked n b.1)

def uniformBlockBound (r : ℝ) (F : ℕ → ℕ × ℕ → ℂ) : Prop :=
  ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, Even n →
    ∀ p ∈ indexBand (logIndex n) (logWidth n),
      ‖F n p‖ ≤ C * (n : ℝ) * logScale n ^ r

/-- These are the three estimates still needed at the original selector.
The true-prime replacement and the sum over all comparable blocks are supplied
by the existing exact reduction. -/
theorem deepValue_from_three_estimates (unmarked : ℕ → ℕ → Prop)
    (hMarked : uniformBlockBound (-2)
      (fun n p => exactPrimeBlock n p - doubleUnmarkedPrimeBlock unmarked n p))
    (hDouble : uniformBlockBound (-1 - 7 / 100) (doubleUnmarkedPrimeBlock unmarked))
    (hWide : VanishesEven wideValue) :
    VanishesEven deepValue := by
  apply deepValue_of_exact_and_wide _ hWide
  apply exactValue_of_prime_block_bound (γ := 7 / 100) (by norm_num) (by norm_num)
  obtain ⟨A, hA, N, hN⟩ := hMarked
  obtain ⟨B, hB, M, hM⟩ := hDouble
  refine ⟨A + B, add_pos hA hB, max N M, fun n hn he i hi => ?_⟩
  let d := doubleUnmarkedPrimeBlock unmarked n i
  let r : ℝ := -1 - 7 / 100
  have hnorm : ‖exactPrimeBlock n i‖ ≤ ‖exactPrimeBlock n i - d‖ + ‖d‖ := by
    simpa only [sub_add_cancel] using norm_add_le (exactPrimeBlock n i - d) d
  have hm : ‖exactPrimeBlock n i - d‖ ≤ A * (n : ℝ) * logScale n ^ r := by
    exact (hN n ((le_max_left _ _).trans hn) he i hi).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (one_le_logScale n) (by norm_num [r])) (by positivity))
  have hd : ‖d‖ ≤ B * (n : ℝ) * logScale n ^ r :=
    hM n ((le_max_right _ _).trans hn) he i hi
  exact (hnorm.trans (add_le_add hm hd)).trans_eq (by dsimp [r]; ring)

theorem deepValue_from_original_marks (ε : ℝ) (k : ℕ)
    (hMarked : uniformBlockBound (-2)
      (fun n p => exactPrimeBlock n p - doubleUnmarkedPrimeBlock (shortUnmarked ε k) n p))
    (hDouble : uniformBlockBound (-1 - 7 / 100) (doubleUnmarkedPrimeBlock (shortUnmarked ε k)))
    (hWide : VanishesEven wideValue) :
    VanishesEven deepValue :=
  deepValue_from_three_estimates (shortUnmarked ε k) hMarked hDouble hWide

end

end Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

end

/-! ## The sieve and the moments of the truncated divisor weights -/

section

open Finset

namespace B22BalancedRoughMoment

noncomputable section

def supportWeight (w : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, w p

theorem weighted_union (w : ℕ → ℝ) (s t : Finset ℕ)
    (hnz : ∀ p ∈ s ∩ t, w p ≠ 0) :
    supportWeight w (s ∪ t) =
      supportWeight w s * supportWeight w t *
        ∑ u ∈ (s ∩ t).powerset, supportWeight (fun p => (w p)⁻¹ - 1) u := by
  rw [supportWeight, supportWeight, supportWeight]
  simp only [supportWeight]
  rw [← prod_one_add, ← prod_union_inter]
  have h :
      (∏ p ∈ s ∩ t, w p) * (∏ p ∈ s ∩ t, (1 + ((w p)⁻¹ - 1))) = 1 := by
    rw [← prod_mul_distrib]
    calc
      _ = ∏ p ∈ s ∩ t, (1 : ℝ) := by
        refine prod_congr rfl fun p hp => ?_
        rw [show (1 : ℝ) + ((w p)⁻¹ - 1) = (w p)⁻¹ by ring, mul_inv_cancel₀ (hnz p hp)]
      _ = 1 := prod_const_one
  rw [mul_assoc, h, mul_one]

theorem weighted_correlation {s r : Finset ℕ} {P : ℕ → Finset ℕ} (x w : ℕ → ℝ)
    (hP : ∀ a ∈ s, P a ⊆ r) (hnz : ∀ p ∈ r, w p ≠ 0) :
    (∑ a ∈ s, ∑ b ∈ s, x a * x b * supportWeight w (P a ∪ P b)) =
      ∑ u ∈ r.powerset, supportWeight (fun p => (w p)⁻¹ - 1) u *
        (∑ a ∈ s, if u ⊆ P a then x a * supportWeight w (P a) else 0) ^ 2 := by
  classical
  let c (a : ℕ) := x a * supportWeight w (P a)
  let k (u : Finset ℕ) := supportWeight (fun p => (w p)⁻¹ - 1) u
  let f (a : ℕ) (u : Finset ℕ) := if u ⊆ P a then c a else 0
  have hpoint (a b : ℕ) (ha : a ∈ s) :
      x a * x b * supportWeight w (P a ∪ P b) =
        ∑ u ∈ r.powerset, k u * f a u * f b u := by
    rw [weighted_union w _ _ (fun p hp => hnz p (hP a ha (mem_inter.mp hp).1))]
    have hf : (r.powerset.filter fun u => u ⊆ P a ∧ u ⊆ P b) =
        (P a ∩ P b).powerset := by
      ext u
      simp only [mem_filter, mem_powerset, subset_inter_iff]
      exact ⟨And.right, fun h => ⟨h.1.trans (hP a ha), h⟩⟩
    calc
      _ = c a * c b * ∑ u ∈ (P a ∩ P b).powerset, k u := by
        dsimp [c, k]
        ring
      _ = c a * c b *
          ∑ u ∈ r.powerset, if u ⊆ P a ∧ u ⊆ P b then k u else 0 := by
        rw [← sum_filter, hf]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        by_cases h₁ : u ⊆ P a <;> by_cases h₂ : u ⊆ P b <;>
          simp [f, h₁, h₂, mul_comm, mul_left_comm, mul_assoc]
  calc
    _ = ∑ a ∈ s, ∑ b ∈ s, ∑ u ∈ r.powerset, k u * f a u * f b u := by
      exact sum_congr rfl fun a ha => sum_congr rfl fun b _ => hpoint a b ha
    _ = ∑ a ∈ s, ∑ u ∈ r.powerset, ∑ b ∈ s, k u * f a u * f b u :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ u ∈ r.powerset, ∑ a ∈ s, ∑ b ∈ s, k u * f a u * f b u := sum_comm
    _ = _ := by
      refine sum_congr rfl fun u _ => ?_
      change _ = k u * (∑ a ∈ s, f a u) ^ 2
      simp only [pow_two, sum_mul, mul_sum, mul_assoc]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm (f a u) (f b u)]

theorem primeFactors_lcm_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  classical
  have hl : Nat.lcm a b ≠ 0 := (Nat.lcm_pos ha hb).ne'
  ext p
  rw [mem_union, Nat.mem_primeFactors_of_ne_zero hl,
    Nat.mem_primeFactors_of_ne_zero ha.ne', Nat.mem_primeFactors_of_ne_zero hb.ne']
  constructor
  · rintro ⟨hp, hd⟩
    exact (hp.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul a b))).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, h.trans (Nat.dvd_lcm_left ..)⟩
    · exact ⟨hp, h.trans (Nat.dvd_lcm_right ..)⟩

/-- The finite quadratic identity for the rough Möbius cutoff. Take the input coefficient
to be the Möbius function and the local factor to be the retained sieve weight divided by the prime. -/
theorem lcm_quadratic (s r : Finset ℕ) (x w : ℕ → ℝ)
    (hs : ∀ a ∈ s, 0 < a) (hr : ∀ a ∈ s, a.primeFactors ⊆ r) (hnz : ∀ p ∈ r, w p ≠ 0) :
    (∑ a ∈ s, ∑ b ∈ s, x a * x b * supportWeight w (Nat.lcm a b).primeFactors) =
      ∑ u ∈ r.powerset, supportWeight (fun p => (w p)⁻¹ - 1) u *
        (∑ a ∈ s, if u ⊆ a.primeFactors then x a * supportWeight w a.primeFactors else 0) ^ 2 := by
  calc
    _ = ∑ a ∈ s, ∑ b ∈ s, x a * x b * supportWeight w (a.primeFactors ∪ b.primeFactors) := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      rw [primeFactors_lcm_of_pos (hs a ha) (hs b hb)]
    _ = _ := weighted_correlation x w hr hnz

theorem abs_sum_sq_le_weighted {ι : Type*} (s : Finset ι) (F w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, |F i|) ^ 2 ≤ (∑ i ∈ s, w i * (F i) ^ 2) * ∑ i ∈ s, (w i)⁻¹ := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · intro i hi
    exact mul_nonneg (hw i hi).le (sq_nonneg _)
  · intro i hi
    exact inv_nonneg.mpr (hw i hi).le
  · intro i hi
    rw [sq_abs, mul_comm (w i) ((F i) ^ 2), mul_assoc, mul_inv_cancel₀ (hw i hi).ne', mul_one]

/-- Cauchy–Schwarz combines the tilted quadratic estimate and the reciprocal weight count. -/
theorem abs_moment_of_tilt_bounds {ι : Type*} (s : Finset ι) (F : ι → ℝ) (j : ι → ℕ)
    {u X W R C₂ C₁ : ℝ} (hu : 0 < u) (hX : 0 ≤ X) (hW : 0 < W)
    (hR : 0 < R) (hC₂ : 0 ≤ C₂)
    (h₂ : ∑ i ∈ s, u ^ j i * (F i) ^ 2 ≤ C₂ * (X / W) * R ^ (2 * u - 2))
    (h₁ : ∑ i ∈ s, u⁻¹ ^ j i ≤ C₁ * (X / W) * R ^ (u⁻¹ - 1)) :
    (∑ i ∈ s, |F i|) ^ 2 ≤ (C₂ * C₁) * (X / W) ^ 2 * R ^ (2 * u + u⁻¹ - 3) := by
  have hc := abs_sum_sq_le_weighted s F (fun i => u ^ j i)
    (fun i _ => pow_pos hu _)
  calc
    _ ≤ (∑ i ∈ s, u ^ j i * (F i) ^ 2) * (∑ i ∈ s, u⁻¹ ^ j i) := by
      simpa only [inv_pow] using hc
    _ ≤ (C₂ * (X / W) * R ^ (2 * u - 2)) * (C₁ * (X / W) * R ^ (u⁻¹ - 1)) := by
      refine mul_le_mul h₂ h₁ ?_ (by positivity)
      exact sum_nonneg fun i _ => pow_nonneg (inv_nonneg.mpr hu.le) (j i)
    _ = (C₂ * C₁) * (X / W) ^ 2 * (R ^ (2 * u - 2) * R ^ (u⁻¹ - 1)) := by ring
    _ = _ := by rw [← Real.rpow_add hR, show (2 * u - 2) + (u⁻¹ - 1) = 2 * u + u⁻¹ - 3 by ring]

theorem optimal_tilt_margin :
    (7 / 100 : ℝ) < (3 - 2 * Real.sqrt 2) / 2 := by
  have ht : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : Real.sqrt (2 : ℝ) < 143 / 100 := by
    by_contra! h
    have hm := mul_le_mul h h (by norm_num) ht
    nlinarith only [hm, hsq]
  linarith only [hb]

private theorem sum_powerset_insert_split {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {p : ι} (hp : p ∉ s) (f : Finset ι → ℝ) :
    (∑ t ∈ (insert p s).powerset, f t) =
      (∑ t ∈ s.powerset, f t) + ∑ t ∈ s.powerset, f (insert p t) := by
  have hdis : Disjoint s.powerset (s.powerset.image (insert p)) := by
    refine Finset.disjoint_left.mpr fun t ht hIm => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hIm
    exact hp (Finset.mem_powerset.mp ht (Finset.mem_insert_self _ _))
  rw [Finset.powerset_insert, Finset.sum_union hdis, Finset.sum_image]
  intro x hx y hy he
  have hx' := Finset.notMem_of_mem_powerset_of_notMem hx hp
  have hy' := Finset.notMem_of_mem_powerset_of_notMem hy hp
  simpa only [Finset.erase_insert hx', Finset.erase_insert hy'] using
    congrArg (fun t : Finset ι => t.erase p) he

def weightedTrunc {ι : Type*} (w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card ≤ k then (-1 : ℝ) ^ t.card * (∏ i ∈ t, w i) else 0

def weightedLayer {ι : Type*} (w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card = k then ∏ i ∈ t, w i else 0

private theorem weightedTrunc_zero {ι : Type*} (w : ι → ℝ) (s : Finset ι) :
    weightedTrunc w s 0 = 1 := by
  unfold weightedTrunc
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · simp
  · intro t _ ht
    simp [Finset.card_eq_zero, ht]

private theorem weightedLayer_zero {ι : Type*} (w : ι → ℝ) (s : Finset ι) :
    weightedLayer w s 0 = 1 := by
  unfold weightedLayer
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · simp
  · intro t _ ht
    simp [Finset.card_eq_zero, ht]

private theorem weightedTrunc_insert_succ {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    {s : Finset ι} {p : ι} (hp : p ∉ s) (k : ℕ) :
    weightedTrunc w (insert p s) (k + 1) = weightedTrunc w s (k + 1) - w p * weightedTrunc w s k := by
  unfold weightedTrunc
  rw [sum_powerset_insert_split hp, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hpt := Finset.notMem_of_mem_powerset_of_notMem ht hp
  simp only [Finset.card_insert_of_notMem hpt, Nat.succ_le_succ_iff, Finset.prod_insert hpt, pow_succ]
  by_cases hk : t.card ≤ k
  · simp [hk]
    ring
  · simp [hk]

private theorem weightedLayer_insert_succ {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    {s : Finset ι} {p : ι} (hp : p ∉ s) (k : ℕ) :
    weightedLayer w (insert p s) (k + 1) = weightedLayer w s (k + 1) + w p * weightedLayer w s k := by
  unfold weightedLayer
  rw [sum_powerset_insert_split hp, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hpt := Finset.notMem_of_mem_powerset_of_notMem ht hp
  simp only [Finset.card_insert_of_notMem hpt, Nat.succ.injEq, Finset.prod_insert hpt]
  by_cases hk : t.card = k <;> simp [hk]

def weightedRemainder {ι : Type*} (w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * ((∏ i ∈ s, (1 - w i)) - weightedTrunc w s k)

theorem weightedRemainder_bounds {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (k : ℕ) :
    0 ≤ weightedRemainder w s k ∧ weightedRemainder w s k ≤ weightedLayer w s (k + 1) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [weightedRemainder, weightedTrunc, weightedLayer]
  | insert p s hp ih =>
    have hwp := hw p (Finset.mem_insert_self _ _)
    have hws := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hbase := ih hws k
    cases k with
    | zero =>
      have hP₀ : 0 ≤ ∏ i ∈ s, (1 - w i) :=
        Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hws i hi).2
      have hP₁ : (∏ i ∈ s, (1 - w i)) ≤ 1 :=
        Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (hws i hi).2)
          (fun i hi => sub_le_self _ (hws i hi).1)
      have hf :
          weightedRemainder w (insert p s) 0 =
            weightedRemainder w s 0 + w p * (∏ i ∈ s, (1 - w i)) := by
        simp only [weightedRemainder, weightedTrunc_zero, Finset.prod_insert hp, zero_add, pow_one]
        ring
      rw [hf, weightedLayer_insert_succ w hp 0, weightedLayer_zero, mul_one]
      exact ⟨add_nonneg hbase.1 (mul_nonneg hwp.1 hP₀),
        (add_le_add) hbase.2 (mul_le_of_le_one_right hwp.1 hP₁)⟩
    | succ k =>
      have hprev := ih hws k
      have hf : weightedRemainder w (insert p s) (k + 1) =
          weightedRemainder w s (k + 1) + w p * weightedRemainder w s k := by
        simp only [weightedRemainder, weightedTrunc_insert_succ w hp, Finset.prod_insert hp, pow_succ]
        ring
      change 0 ≤ weightedRemainder w (insert p s) (k + 1) ∧
        weightedRemainder w (insert p s) (k + 1) ≤ weightedLayer w (insert p s) ((k + 1) + 1)
      rw [hf, weightedLayer_insert_succ w hp (k + 1)]
      exact ⟨add_nonneg hbase.1 (mul_nonneg hwp.1 hprev.1),
        (add_le_add) hbase.2 (mul_le_mul_of_nonneg_left hprev.2 hwp.1)⟩

theorem weighted_bonferroni {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (k : ℕ) :
    |(∏ i ∈ s, (1 - w i)) - weightedTrunc w s k| ≤
      ∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, w i := by
  obtain ⟨h₀, h⟩ := weightedRemainder_bounds s w hw k
  have he : |weightedRemainder w s k| = |(∏ i ∈ s, (1 - w i)) - weightedTrunc w s k| := by
    simp only [weightedRemainder, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hf : weightedLayer w s (k + 1) = ∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, w i := by
    unfold weightedLayer
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [← he, abs_of_nonneg h₀, ← hf]
  exact h

def restrictedWeight (w : ℕ → ℝ) (m p : ℕ) : ℝ := if p ∣ m then w p else 0

private theorem prod_restrictedWeight (w : ℕ → ℝ) {m : ℕ} (hm : m ≠ 0)
    {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, restrictedWeight w m p) =
      if (∏ p ∈ t, p) ∣ m then ∏ p ∈ t, w p else 0 := by
  let d := ∏ p ∈ t, p
  have hdf : d.primeFactors = t := Nat.primeFactors_prod ht
  have hiff : d ∣ m ↔ ∀ p ∈ t, p ∣ m := by
    have h := Nat.prod_primeFactors_dvd_iff (n := d) hm
    rw [hdf] at h
    exact h.trans ⟨fun h p hp => (Nat.mem_primeFactors.mp (h hp)).2.1,
      fun h p hp => Nat.mem_primeFactors.mpr ⟨ht p hp, h p hp, hm⟩⟩
  change _ = if d ∣ m then _ else _
  by_cases hd : d ∣ m
  · rw [ite_eq_left hd]
    exact Finset.prod_congr rfl fun p hp => by simp [restrictedWeight, hiff.mp hd p hp]
  · rw [ite_eq_right hd]
    have hn : ¬∀ p ∈ t, p ∣ m := fun h => hd (hiff.mpr h)
    push Not at hn
    obtain ⟨p, hp, hpd⟩ := hn
    exact Finset.prod_eq_zero hp (by simp [restrictedWeight, hpd])

private theorem sum_prod_restrictedWeight (w : ℕ → ℝ) (X : ℕ) {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (∑ m ∈ Ioc 0 X, ∏ p ∈ t, restrictedWeight w m p) =
      (X / (∏ p ∈ t, p) : ℕ) * (∏ p ∈ t, w p) := by
  calc
    _ = ∑ m ∈ Ioc 0 X, if (∏ p ∈ t, p) ∣ m then ∏ p ∈ t, w p else 0 :=
      sum_congr rfl fun m hm => prod_restrictedWeight w (mem_Ioc.mp hm).1.ne' ht
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

theorem real_div_rounding (X d : ℕ) (hd : 0 < d) :
    (X / d : ℕ) ≤ (X : ℝ) / d ∧ |((X / d : ℕ) : ℝ) - (X : ℝ) / d| ≤ 1 := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmod : ((X % d : ℕ) : ℝ) + (d : ℝ) * (X / d : ℕ) = X := by
    exact_mod_cast Nat.mod_add_div X d
  have hlt : ((X % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt X hd
  have hlo : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := by
    apply (le_div_iff₀ hd').2
    nlinarith only [hmod, Nat.cast_nonneg (α := ℝ) (X % d)]
  refine ⟨hlo, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hd').2
  nlinarith only [hmod, hlt]

theorem bonferroni_from_intersections {ι σ : Type*} (S : Finset ι) (A : Finset σ)
    (b : σ → ι → ℝ) (v : ι → ℝ) (X : ℝ) (hX : 0 ≤ X) (k : ℕ)
    (hb : ∀ y ∈ A, ∀ p ∈ S, 0 ≤ b y p ∧ b y p ≤ 1)
    (hv : ∀ p ∈ S, 0 ≤ v p ∧ v p ≤ 1) (E F : Finset ι → ℝ)
    (h₀ : ∀ t ∈ S.powerset.filter (fun t => t.card ≤ k),
      |(∑ y ∈ A, ∏ p ∈ t, b y p) - X * ∏ p ∈ t, v p| ≤ E t)
    (h₁ : ∀ t ∈ S.powersetCard (k + 1),
      (∑ y ∈ A, ∏ p ∈ t, b y p) ≤ X * (∏ p ∈ t, v p) + F t) :
    |(∑ y ∈ A, ∏ p ∈ S, (1 - b y p)) - X * ∏ p ∈ S, (1 - v p)| ≤
      2 * X * (∑ t ∈ S.powersetCard (k + 1), ∏ p ∈ t, v p) +
        (∑ t ∈ S.powerset.filter (fun t => t.card ≤ k), E t) +
        ∑ t ∈ S.powersetCard (k + 1), F t := by
  let T := S.powerset.filter (fun t => t.card ≤ k)
  let U := S.powersetCard (k + 1)
  let D := ∑ t ∈ U, ∏ p ∈ t, v p
  let W (y : σ) := ∏ p ∈ S, (1 - b y p)
  have htail :
      |(∑ y ∈ A, W y) - ∑ y ∈ A, weightedTrunc (b y) S k| ≤ X * D + ∑ t ∈ U, F t := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ y ∈ A, |W y - weightedTrunc (b y) S k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ A, ∑ t ∈ U, ∏ p ∈ t, b y p :=
        sum_le_sum fun y hy => weighted_bonferroni S _ (hb y hy) k
      _ = ∑ t ∈ U, ∑ y ∈ A, ∏ p ∈ t, b y p := sum_comm
      _ ≤ ∑ t ∈ U, (X * (∏ p ∈ t, v p) + F t) := sum_le_sum h₁
      _ = _ := by rw [sum_add_distrib, ← mul_sum]
  have hmain :
      |(∑ y ∈ A, weightedTrunc (b y) S k) - X * weightedTrunc v S k| ≤ ∑ t ∈ T, E t := by
    simp only [weightedTrunc, ← sum_filter]
    change |(∑ y ∈ A, ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, b y p) -
      X * ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, v p| ≤ _
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
    rw [← mul_sum, mul_comm X, mul_assoc, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa only [mul_comm (∏ p ∈ t, v p) X] using h₀ t ht
  have hmodel : |X * weightedTrunc v S k - X * ∏ p ∈ S, (1 - v p)| ≤ X * D := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hX, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (weighted_bonferroni S v hv k) hX
  calc
    _ ≤ |(∑ y ∈ A, W y) - ∑ y ∈ A, weightedTrunc (b y) S k| +
      |(∑ y ∈ A, weightedTrunc (b y) S k) - X * ∏ p ∈ S, (1 - v p)| := abs_sub_le _ _ _
    _ ≤ (X * D + ∑ t ∈ U, F t) + (∑ t ∈ T, E t) + X * D := by
      have hh := (abs_sub_le (∑ y ∈ A, weightedTrunc (b y) S k)
        (X * weightedTrunc v S k) _).trans (add_le_add hmain hmodel)
      linarith only [htail, hh]
    _ = _ := by ring

theorem rough_count_bonferroni (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1) (X k : ℕ) :
    |(∑ m ∈ Ioc 0 X, ∏ p ∈ S, (1 - restrictedWeight w m p)) -
        (X : ℝ) * ∏ p ∈ S, (1 - w p / p)| ≤
      2 * (X : ℝ) * (∑ t ∈ S.powersetCard (k + 1), ∏ p ∈ t, w p / p) +
        ((S.powerset.filter (fun t => t.card ≤ k)).card : ℝ) := by
  let E := ∑ t ∈ S.powersetCard (k + 1), ∏ p ∈ t, w p / p
  let F (m : ℕ) := ∏ p ∈ S, (1 - restrictedWeight w m p)
  let T := S.powerset.filter (fun t => t.card ≤ k)
  let v (p : ℕ) := w p / p
  have hval {t : Finset ℕ} (ht : t ⊆ S) :
      0 < (∏ p ∈ t, p) ∧ 0 ≤ (∏ p ∈ t, w p) ∧ (∏ p ∈ t, w p) ≤ 1 :=
    ⟨Finset.prod_pos fun p hp => (hS p (ht hp)).pos,
      Finset.prod_nonneg fun p hp => (hw p (ht hp)).1,
      Finset.prod_le_one₀ (fun p hp => (hw p (ht hp)).1) (fun p hp => (hw p (ht hp)).2)⟩
  have hV {t : Finset ℕ} : (∏ p ∈ t, v p) = (∏ p ∈ t, w p) / ((∏ p ∈ t, p) : ℕ) := by
    simp only [v, Finset.prod_div_distrib, Nat.cast_prod]
  have hlocal (m : ℕ) (p : ℕ) (hp : p ∈ S) :
      0 ≤ restrictedWeight w m p ∧ restrictedWeight w m p ≤ 1 := by
    by_cases h : p ∣ m <;> simp [restrictedWeight, h, (hw p hp).1, (hw p hp).2]
  have htail :
      |(∑ m ∈ Ioc 0 X, F m) - ∑ m ∈ Ioc 0 X, weightedTrunc (restrictedWeight w m) S k| ≤ (X : ℝ) * E := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ m ∈ Ioc 0 X, |F m - weightedTrunc (restrictedWeight w m) S k| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Ioc 0 X, ∑ t ∈ S.powersetCard (k + 1), ∏ p ∈ t, restrictedWeight w m p :=
        sum_le_sum fun m _ => weighted_bonferroni S _ (hlocal m) k
      _ = ∑ t ∈ S.powersetCard (k + 1),
        ((X / (∏ p ∈ t, p) : ℕ) : ℝ) * ∏ p ∈ t, w p := by
        rw [sum_comm]
        exact sum_congr rfl fun t ht => sum_prod_restrictedWeight w X
          (fun p hp => hS p ((mem_powersetCard.mp ht).1 hp))
      _ ≤ ∑ t ∈ S.powersetCard (k + 1), (X : ℝ) * ∏ p ∈ t, v p := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨hd, hn, _⟩ := hval (mem_powersetCard.mp ht).1
        rw [hV]
        exact (mul_le_mul_of_nonneg_right (real_div_rounding X _ hd).1 hn).trans_eq (by ring)
      _ = _ := (mul_sum ..).symm
  have hv (p : ℕ) (hp : p ∈ S) : 0 ≤ v p ∧ v p ≤ 1 := by
    have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr (hS p hp).pos
    exact ⟨div_nonneg (hw p hp).1 hpos.le,
      (div_le_one hpos).mpr ((hw p hp).2.trans (by exact_mod_cast (hS p hp).one_le))⟩
  have hmain :
      |(∑ m ∈ Ioc 0 X, weightedTrunc (restrictedWeight w m) S k) -
          (X : ℝ) * weightedTrunc v S k| ≤ (T.card : ℝ) := by
    simp only [weightedTrunc, ← Finset.sum_filter]
    change |(∑ m ∈ Ioc 0 X, ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, restrictedWeight w m p) -
      (X : ℝ) * ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, v p| ≤ _
    have hsum :
        (∑ m ∈ Ioc 0 X, ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, restrictedWeight w m p) =
        ∑ t ∈ T, (-1 : ℝ) ^ t.card *
          (((X / (∏ p ∈ t, p) : ℕ) : ℝ) * ∏ p ∈ t, w p) := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      rw [← mul_sum, sum_prod_restrictedWeight w X
        (fun p hp => hS p (mem_powerset.mp (mem_filter.mp ht).1 hp))]
    rw [hsum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ T, (1 : ℝ) := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨hd, hn, hle⟩ := hval (mem_powerset.mp (mem_filter.mp ht).1)
        rw [hV]
        have hrewrite :
            (-1 : ℝ) ^ t.card * (((X / (∏ p ∈ t, p) : ℕ) : ℝ) * ∏ p ∈ t, w p) -
              (X : ℝ) * ((-1 : ℝ) ^ t.card * ((∏ p ∈ t, w p) / ((∏ p ∈ t, p) : ℕ))) =
            (-1 : ℝ) ^ t.card * ((∏ p ∈ t, w p) *
                (((X / (∏ p ∈ t, p) : ℕ) : ℝ) - (X : ℝ) / ((∏ p ∈ t, p) : ℕ))) := by ring
        rw [hrewrite, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_nonneg hn]
        exact (mul_le_mul_of_nonneg_left (real_div_rounding X _ hd).2 hn).trans
          (by simpa only [mul_one] using hle)
      _ = _ := by simp
  have hmodel : |(X : ℝ) * weightedTrunc v S k - (X : ℝ) * ∏ p ∈ S, (1 - v p)| ≤ (X : ℝ) * E := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg X), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (weighted_bonferroni S v hv k) (Nat.cast_nonneg X)
  change |(∑ m ∈ Ioc 0 X, F m) - (X : ℝ) * ∏ p ∈ S, (1 - v p)| ≤
    2 * (X : ℝ) * E + (T.card : ℝ)
  have hlast :
      |(∑ m ∈ Ioc 0 X, weightedTrunc (restrictedWeight w m) S k) -
          (X : ℝ) * ∏ p ∈ S, (1 - v p)| ≤ (T.card : ℝ) + (X : ℝ) * E :=
    (abs_sub_le _ ((X : ℝ) * weightedTrunc v S k) _).trans (add_le_add hmain hmodel)
  exact ((abs_sub_le _ (∑ m ∈ Ioc 0 X, weightedTrunc (restrictedWeight w m) S k) _).trans
    (add_le_add htail hlast)).trans_eq (by ring)

private theorem binomial_linear_le (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (k : ℕ) :
    A ^ (k + 1) + (k + 1 : ℕ) * B * A ^ k ≤ (A + B) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hterm : 0 ≤ (k + 1 : ℕ) * B ^ 2 * A ^ k := by positivity
    calc
      _ ≤ (A ^ (k + 1) + (k + 1 : ℕ) * B * A ^ k) * (A + B) := by
        have he :
            (A ^ (k + 1) + (k + 1 : ℕ) * B * A ^ k) * (A + B) =
              (A ^ ((k + 1) + 1) + ((k + 1) + 1 : ℕ) * B * A ^ (k + 1)) +
                (k + 1 : ℕ) * B ^ 2 * A ^ k := by
          push_cast
          simp only [pow_succ]
          ring
        rw [he]
        exact le_add_of_nonneg_right hterm
      _ ≤ (A + B) ^ (k + 1) * (A + B) := mul_le_mul_of_nonneg_right ih (add_nonneg hA hB)
      _ = _ := (pow_succ _ _).symm

theorem factorial_layer_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℝ) * weightedLayer w s k ≤ (∑ p ∈ s, w p) ^ k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [weightedLayer_zero]
    | succ k => simp [weightedLayer]
  | insert p s hp ih =>
    cases k with
    | zero => simp [weightedLayer_zero]
    | succ k =>
      let A := ∑ i ∈ s, w i
      have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
      have hwp : 0 ≤ w p := hw p (mem_insert_self _ _)
      have hA : 0 ≤ A := sum_nonneg hws
      rw [weightedLayer_insert_succ w hp k, sum_insert hp]
      calc
        _ = ((k + 1).factorial : ℝ) * weightedLayer w s (k + 1) +
            ((k + 1 : ℕ) * w p) * ((k.factorial : ℝ) * weightedLayer w s k) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring
        _ ≤ A ^ (k + 1) + ((k + 1 : ℕ) * w p) * A ^ k :=
          (add_le_add) (ih hws (k + 1))
            (mul_le_mul_of_nonneg_left (ih hws k) (by positivity))
        _ ≤ (A + w p) ^ (k + 1) := binomial_linear_le A (w p) hA hwp k
        _ = _ := by rw [add_comm]

theorem powersetCard_weight_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (k : ℕ) :
    (∑ t ∈ s.powersetCard k, ∏ p ∈ t, w p) ≤ (∑ p ∈ s, w p) ^ k / k.factorial := by
  have hE : weightedLayer w s k = ∑ t ∈ s.powersetCard k, ∏ p ∈ t, w p := by
    unfold weightedLayer
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [← hE]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).2
  rw [mul_comm]
  exact factorial_layer_bound s w hw k

/-- Taking an even first omitted order gives a simple uniform factorial tail. -/
theorem factorial_even_tail {x : ℝ} {r : ℕ} (hr : 0 < r) (hx : x ^ 2 ≤ (r : ℝ) / 2) :
    x ^ (2 * r) / ((2 * r).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ r := by
  have hfac : r ^ r ≤ (2 * r).factorial := by
    have h := Nat.factorial_mul_pow_sub_le_factorial (show r ≤ 2 * r by omega)
    have hdiff : 2 * r - r = r := by omega
    rw [hdiff] at h
    exact (Nat.le_mul_of_pos_left (r ^ r) (Nat.factorial_pos r)).trans h
  have hf : (r : ℝ) ^ r ≤ ((2 * r).factorial : ℝ) := by exact_mod_cast hfac
  have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrp : 0 < (r : ℝ) ^ r := pow_pos hr₀ _
  rw [pow_mul]
  calc
    _ ≤ ((r : ℝ) / 2) ^ r / ((2 * r).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hx _) (by positivity)
    _ ≤ ((r : ℝ) / 2) ^ r / (r : ℝ) ^ r :=
      div_le_div_of_nonneg_left (by positivity) hrp hf
    _ = _ := by rw [← div_pow]; congr 1; field_simp

theorem rough_count_bonferroni_tail (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1) (X k : ℕ) :
    |(∑ m ∈ Ioc 0 X, ∏ p ∈ S, (1 - restrictedWeight w m p)) -
        (X : ℝ) * ∏ p ∈ S, (1 - w p / p)| ≤
      2 * (X : ℝ) * ((∑ p ∈ S, w p / p) ^ (k + 1) / (k + 1).factorial) +
        ((S.powerset.filter (fun t => t.card ≤ k)).card : ℝ) := by
  refine (rough_count_bonferroni S w hS hw X k).trans ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact powersetCard_weight_bound S (fun p => w p / p)
    (fun p hp => div_nonneg (hw p hp).1 (Nat.cast_nonneg _)) (k + 1)

end

end B22BalancedRoughMoment

end

section

open Finset

namespace B22BalancedAffineSieve

theorem divide_short_steps {a b n p q : ℕ} (ha : 0 < a) (h : a * p + b * q = n) :
    let g := a.gcd b
    g ∣ n ∧ (a / g) * p + (b / g) * q = n / g := by
  dsimp only
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ha' : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hn : g * ((a / g) * p + (b / g) * q) = n := by rw [mul_add, ← mul_assoc, ← mul_assoc, ha', hb', h]
  have hd : g ∣ n := ⟨_, hn.symm⟩
  refine ⟨hd, Nat.eq_of_mul_eq_mul_left hg ?_⟩
  rw [hn, Nat.mul_div_cancel' hd]

/-- Every solution of the reduced original equation lies on its affine integer line. -/
theorem affine_line {a b x y n p q : ℤ} (hxy : a * x + b * y = n)
    (hb : b ≠ 0) (hcop : Int.gcd b a = 1) :
    a * p + b * q = n ↔ ∃ t : ℤ, p = x + b * t ∧ q = y - a * t := by
  constructor
  · intro hpq
    have hd : b ∣ a * (p - x) := ⟨y - q, by linear_combination hpq - hxy⟩
    obtain ⟨t, ht⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hd hcop
    have hp : p = x + b * t := by linarith only [ht]
    refine ⟨t, hp, mul_left_cancel₀ hb ?_⟩
    rw [hp] at hpq
    linear_combination hpq - hxy
  · rintro ⟨t, hp, hq⟩
    rw [hp, hq]
    linear_combination hxy

theorem two_linear_roots {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {a b x y : K} (ha : a ≠ 0) (hb : b ≠ 0) (hn : a * x + b * y ≠ 0) :
    (Finset.univ.filter (fun t : K => x + b * t = 0 ∨ y - a * t = 0)).card = 2 := by
  have hleft (t : K) : x + b * t = 0 ↔ t = -x / b := by
    rw [eq_div_iff hb]
    constructor <;> intro h <;> linear_combination h
  have hright (t : K) : y - a * t = 0 ↔ t = y / a := by
    rw [eq_div_iff ha]
    constructor <;> intro h <;> linear_combination -h
  have hne : -x / b ≠ y / a := by
    intro h
    apply hn
    field_simp at h
    linear_combination -h
  have he :
      Finset.univ.filter (fun t : K => x + b * t = 0 ∨ y - a * t = 0) =
        {-x / b, y / a} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hleft, hright]
  rw [he, card_insert_of_notMem (by simpa using hne), card_singleton]

/-- For a prime away from the short steps and target the two original forms
exclude exactly two classes on their affine integer line. -/
theorem two_linear_roots_mod_prime {p : ℕ} [Fact p.Prime] {a b x y n : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hn : ¬ (p : ℤ) ∣ n)
    (he : a * x + b * y = n) :
    (Finset.univ.filter (fun t : ZMod p => (x : ZMod p) + (b : ZMod p) * t = 0 ∨
      (y : ZMod p) - (a : ZMod p) * t = 0)).card = 2 := by
  have hcast : (a : ZMod p) * (x : ZMod p) + (b : ZMod p) * (y : ZMod p) = (n : ZMod p) := by
    simpa only [Int.cast_add, Int.cast_mul] using congrArg (fun m : ℤ => (m : ZMod p)) he
  exact two_linear_roots
    (fun h => ha ((CharP.intCast_eq_zero_iff (ZMod p) p a).1 h))
    (fun h => hb ((CharP.intCast_eq_zero_iff (ZMod p) p b).1 h))
    (fun h => hn ((CharP.intCast_eq_zero_iff (ZMod p) p n).1 (hcast.symm.trans h)))

def affineHit (a b x y : ℤ) {d : ℕ} (t : ZMod d) : Prop :=
  ((x : ZMod d) + (b : ZMod d) * t) * ((y : ZMod d) - (a : ZMod d) * t) = 0

instance (a b x y : ℤ) (d : ℕ) : DecidablePred (affineHit a b x y (d := d)) :=
  fun t => inferInstanceAs (Decidable
    (((x : ZMod d) + (b : ZMod d) * t) * ((y : ZMod d) - (a : ZMod d) * t) = 0))

theorem primes_avoid_affineHit {a b x y : ℤ} {j p q d : ℕ} [Fact d.Prime]
    (hp : p.Prime) (hq : q.Prime) (hdp : d < p) (hdq : d < q)
    (hx : x + b * (j : ℤ) = p) (hy : y - a * (j : ℤ) = q) :
    ¬affineHit a b x y (j : ZMod d) := by
  have hx' : (x : ZMod d) + (b : ZMod d) * (j : ZMod d) = (p : ZMod d) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun m : ℤ => (m : ZMod d)) hx
  have hy' : (y : ZMod d) - (a : ZMod d) * (j : ZMod d) = (q : ZMod d) := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun m : ℤ => (m : ZMod d)) hy
  have hd : d.Prime := Fact.out
  have hnot (r : ℕ) (hr : r.Prime) (h : d < r) : (r : ZMod d) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdr
    rcases (Nat.dvd_prime hr).mp hdr with h₁ | h₂
    · exact hd.ne_one h₁
    · exact h.ne h₂
  unfold affineHit
  rw [hx', hy']
  exact mul_ne_zero (hnot p hp hdp) (hnot q hq hdq)

noncomputable def affineRootCount (a b x y : ℤ) (d : ℕ) : ℕ :=
  Nat.card {t : ZMod d // affineHit a b x y t}

/-- The CRT argument is adapted from the finite Goldbach sieve in
`CentralSieveUpper`. It applies to the original affine forms before combining primes. -/
private theorem affineHit_crt (a b x y : ℤ) {d e : ℕ} (h : d.Coprime e) (t : ZMod (d * e)) :
    affineHit a b x y t ↔
      affineHit a b x y (ZMod.chineseRemainder h t).1 ∧
      affineHit a b x y (ZMod.chineseRemainder h t).2 := by
  let c := ZMod.chineseRemainder h
  unfold affineHit
  have he := c.injective.eq_iff
    (a := ((x : ZMod (d * e)) + (b : ZMod (d * e)) * t) *
      ((y : ZMod (d * e)) - (a : ZMod (d * e)) * t)) (b := 0)
  simpa only [map_mul, map_add, map_sub, map_intCast, map_zero, Prod.mk_zero_zero,
    Prod.mul_def, Prod.add_def, Prod.sub_def, Prod.fst_intCast, Prod.snd_intCast,
    Prod.mk.injEq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, c] using he.symm

theorem affineRootCount_mul (a b x y : ℤ) {d e : ℕ} (h : d.Coprime e) :
    affineRootCount a b x y (d * e) = affineRootCount a b x y d * affineRootCount a b x y e := by
  let c := ZMod.chineseRemainder h
  have he : {t : ZMod (d * e) // affineHit a b x y t} ≃
      {t : ZMod d // affineHit a b x y t} × {t : ZMod e // affineHit a b x y t} :=
    (Equiv.subtypeEquiv c.toEquiv (affineHit_crt a b x y h)).trans Equiv.subtypeProdEquivProd
  unfold affineRootCount
  rw [Nat.card_congr he, Nat.card_prod]

@[simp] theorem affineRootCount_one (a b x y : ℤ) : affineRootCount a b x y 1 = 1 := by
  have he : {t : ZMod 1 // affineHit a b x y t} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)
  unfold affineRootCount
  rw [Nat.card_congr he, Nat.card_zmod]

theorem affineRootCount_two_power (a b x y n : ℤ) (hline : a * x + b * y = n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ n) :
    affineRootCount a b x y (∏ p ∈ S, p) = 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      obtain ⟨hpp, ha, hb, hn⟩ := hS p (Finset.mem_insert_self p S)
      have hsub (q : ℕ) (hq : q ∈ S) := hS q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ S, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hpp (hsub q hq).1).mpr (fun h => hp (h ▸ hq))
      let : Fact p.Prime := ⟨hpp⟩
      have hroot : affineRootCount a b x y p = 2 := by
        unfold affineRootCount
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        simpa only [affineHit, mul_eq_zero] using two_linear_roots_mod_prime ha hb hn hline
      rw [prod_insert hp, affineRootCount_mul a b x y hcop, hroot, ih hsub,
        card_insert_of_notMem hp, pow_succ, mul_comm]

private theorem affineHit_prod_nat (a b x y : ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (t : ℕ) :
    affineHit a b x y (t : ZMod (∏ p ∈ S, p)) ↔ ∀ p ∈ S, affineHit a b x y (t : ZMod p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [prod_empty, Finset.notMem_empty, false_implies, implies_true, iff_true]
      exact Subsingleton.elim _ _
  | @insert p S hp ih =>
      have hsub (q : ℕ) (hq : q ∈ S) := hS q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ S, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes (hS p (Finset.mem_insert_self p S)) (hsub q hq)).mpr
          (fun h => hp (h ▸ hq))
      rw [prod_insert hp, affineHit_crt a b x y hcop]
      simp only [map_natCast, Prod.fst_natCast, Prod.snd_natCast, ih hsub, Finset.forall_mem_insert]

/-- The full interval intersection count has one rounding error per root of
the original affine forms modulo the product of the sieve primes. -/
theorem affine_intersection_count (a b x y n : ℤ) (hline : a * x + b * y = n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ n)
    (m N : ℕ) :
    |(((Ico m (m + N)).filter (fun t => ∀ p ∈ S, affineHit a b x y (t : ZMod p))).card : ℝ) -
      (N : ℝ) * ∏ p ∈ S, (2 / (p : ℝ))| ≤ (2 : ℝ) ^ S.card := by
  let d := ∏ p ∈ S, p
  have hpr (p : ℕ) (hp : p ∈ S) := (hS p hp).1
  let : NeZero d := ⟨(prod_pos fun p hp => (hpr p hp).pos).ne'⟩
  have h := OAI.Problem337.zmod_predicate_Ico_discrepancy d (affineHit a b x y) m N
  have heq : (Finset.univ.filter (affineHit a b x y (d := d))).card = 2 ^ S.card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact affineRootCount_two_power a b x y n hline S hS
  rw [heq, Nat.cast_pow, Nat.cast_ofNat] at h
  simp only [d, affineHit_prod_nat a b x y S hpr] at h
  simpa only [prod_div_distrib, prod_const, Nat.cast_prod, mul_div_assoc] using h

/-- Turning each local hit into a zero-one weight preserves the finite sieve sum. -/
private theorem product_hit {α : Type*} (T : Finset α) (P : α → Prop) [DecidablePred P] :
    (∏ p ∈ T, if P p then (1 : ℝ) else 0) = if ∀ p ∈ T, P p then 1 else 0 := by
  classical
  by_cases h : ∀ p ∈ T, P p
  · rw [ite_eq_left h]
    exact prod_eq_one fun p hp => ite_eq_left (h p hp)
  · rw [ite_eq_right h]
    have he := h
    push Not at he
    obtain ⟨p, hp, hn⟩ := he
    exact prod_eq_zero hp (ite_eq_right hn)

/-- A sieve with two bad residues per prime. The integer error for a CRT
intersection is one per residue, hence at most two to the cardinality. -/
theorem two_residue_tail {η : Type*} (A : Finset η) (S : Finset ℕ)
    (bad : η → ℕ → Prop) [DecidableRel bad] (X : ℝ) (hX : 0 ≤ X)
    (hS : ∀ p ∈ S, 2 ≤ p) (k : ℕ)
    (hcount : ∀ t ⊆ S,
      |((A.filter (fun y => ∀ p ∈ t, bad y p)).card : ℝ) -
        X * ∏ p ∈ t, (2 / (p : ℝ))| ≤ (2 : ℝ) ^ t.card) :
    |((A.filter (fun y => ∀ p ∈ S, ¬bad y p)).card : ℝ) -
      X * ∏ p ∈ S, (1 - 2 / (p : ℝ))| ≤
      2 * X * (((∑ p ∈ S, 2 / (p : ℝ)) ^ (k + 1)) / (k + 1).factorial) +
        (∑ t ∈ S.powerset.filter (fun t => t.card ≤ k), (2 : ℝ) ^ t.card) +
        ∑ t ∈ S.powersetCard (k + 1), (2 : ℝ) ^ t.card := by
  let hit (y : η) (p : ℕ) : ℝ := if bad y p then 1 else 0
  let v (p : ℕ) : ℝ := 2 / p
  let error (t : Finset ℕ) : ℝ := (2 : ℝ) ^ t.card
  have hhit (y : η) (p : ℕ) : 0 ≤ hit y p ∧ hit y p ≤ 1 := by
    by_cases h : bad y p <;> simp [hit, h]
  have hv (p : ℕ) (hp : p ∈ S) : 0 ≤ v p ∧ v p ≤ 1 := by
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    have hpos : (0 : ℝ) < p := by linarith only [hp₂]
    exact ⟨by positivity, (div_le_one hpos).2 hp₂⟩
  have hprod (t : Finset ℕ) :
      (∑ y ∈ A, ∏ p ∈ t, hit y p) = ((A.filter (fun y => ∀ p ∈ t, bad y p)).card : ℝ) := by
    simp_rw [hit, product_hit]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hsift :
      (∑ y ∈ A, ∏ p ∈ S, (1 - hit y p)) = ((A.filter (fun y => ∀ p ∈ S, ¬bad y p)).card : ℝ) := by
    have hloc (y : η) (p : ℕ) : 1 - hit y p = if ¬bad y p then 1 else 0 := by
      by_cases h : bad y p <;> simp [hit, h]
    simp_rw [hloc, product_hit]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h₀ (t : Finset ℕ) (ht : t ∈ S.powerset.filter (fun t => t.card ≤ k)) :
      |(∑ y ∈ A, ∏ p ∈ t, hit y p) - X * ∏ p ∈ t, v p| ≤ error t := by
    rw [hprod]
    exact hcount t (mem_powerset.mp (mem_filter.mp ht).1)
  have h₁ (t : Finset ℕ) (ht : t ∈ S.powersetCard (k + 1)) :
      (∑ y ∈ A, ∏ p ∈ t, hit y p) ≤ X * (∏ p ∈ t, v p) + error t := by
    rw [hprod]
    have hh : ((A.filter (fun y => ∀ p ∈ t, bad y p)).card : ℝ) - X * ∏ p ∈ t, v p ≤ error t :=
      (le_abs_self _).trans (hcount t (mem_powersetCard.mp ht).1)
    linarith only [hh]
  have h := B22BalancedRoughMoment.bonferroni_from_intersections S A hit v X hX k
    (fun y _ p _ => hhit y p) hv error error h₀ h₁
  rw [hsift] at h
  refine h.trans ?_
  have htail := B22BalancedRoughMoment.powersetCard_weight_bound S v (fun p hp => (hv p hp).1) (k + 1)
  gcongr

theorem affine_sieve_interval (a b x y n : ℤ) (hline : a * x + b * y = n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ n)
    (m N k : ℕ) :
    (((Ico m (m + N)).filter (fun t => ∀ p ∈ S, ¬affineHit a b x y (t : ZMod p))).card : ℝ) ≤
      (N : ℝ) * (∏ p ∈ S, (1 - 2 / (p : ℝ))) +
        (2 * (N : ℝ) * (((∑ p ∈ S, 2 / (p : ℝ)) ^ (k + 1)) / (k + 1).factorial) +
          (∑ t ∈ S.powerset.filter (fun t => t.card ≤ k), (2 : ℝ) ^ t.card) +
          ∑ t ∈ S.powersetCard (k + 1), (2 : ℝ) ^ t.card) := by
  have h₀ := two_residue_tail (Ico m (m + N)) S (fun t p => affineHit a b x y (t : ZMod p))
    N (Nat.cast_nonneg _) (fun p hp => (hS p hp).1.two_le) k (fun t ht =>
      affine_intersection_count a b x y n hline t (fun p hp => hS p (ht hp)) m N)
  have h₁ := (le_abs_self _).trans h₀
  linarith only [h₁]

theorem two_residue_euler_upper (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, (1 - 2 / (p : ℝ))) ≤ Real.exp (-(∑ p ∈ S, 2 / (p : ℝ))) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun p hp => ?_) (fun p _ => Real.one_sub_le_exp_neg (2 / (p : ℝ)))
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
  have hp₀ : (0 : ℝ) < p := by linarith
  exact sub_nonneg.mpr ((div_le_one hp₀).2 h₂)

end B22BalancedAffineSieve

end

section

open Finset

namespace B22BalancedExactBlocks

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

noncomputable section

open scoped Classical

def leftMarkedBlock (unmarked : ℕ → ℕ → Prop) (n : ℕ) (i : ℕ × ℕ) : ℂ :=
  exactMasked n (primeProducts n) (primeProducts n)
    (fun a b => blockMask n i a b ∧ ¬ unmarked n a.1)

def rightMarkedBlock (unmarked : ℕ → ℕ → Prop) (n : ℕ) (i : ℕ × ℕ) : ℂ :=
  exactMasked n (primeProducts n) (primeProducts n)
    (fun a b => blockMask n i a b ∧ unmarked n a.1 ∧ ¬ unmarked n b.1)

theorem marked_deletion_exact (unmarked : ℕ → ℕ → Prop) (n : ℕ) (i : ℕ × ℕ) :
    exactPrimeBlock n i - doubleUnmarkedPrimeBlock unmarked n i =
      leftMarkedBlock unmarked n i + rightMarkedBlock unmarked n i := by
  unfold exactPrimeBlock doubleUnmarkedPrimeBlock leftMarkedBlock rightMarkedBlock exactMasked
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hp : physical a + physical b = n <;> by_cases hb : blockMask n i a b <;>
    by_cases hu : unmarked n a.1 <;> by_cases hv : unmarked n b.1 <;>
    simp [hp,hb,hu,hv]

theorem depth_from_two_marked_deletions (unmarked : ℕ → ℕ → Prop)
    (hLeft : uniformBlockBound (-2) (leftMarkedBlock unmarked))
    (hRight : uniformBlockBound (-2) (rightMarkedBlock unmarked))
    (hDouble : uniformBlockBound (-1-7/100) (doubleUnmarkedPrimeBlock unmarked))
    (hWide : VanishesEven wideValue) : VanishesEven deepValue := by
  apply deepValue_from_three_estimates unmarked _ hDouble hWide
  obtain ⟨C,hC,N,hN⟩ := hLeft
  obtain ⟨D,hD,M,hM⟩ := hRight
  refine ⟨C+D,add_pos hC hD,max N M,fun n hn he p hp => ?_⟩
  change ‖exactPrimeBlock n p - doubleUnmarkedPrimeBlock unmarked n p‖ ≤ _
  rw [marked_deletion_exact]
  calc
    _ ≤ ‖leftMarkedBlock unmarked n p‖ + ‖rightMarkedBlock unmarked n p‖ := norm_add_le _ _
    _ ≤ C*(n:ℝ)*logScale n ^ (-2:ℝ) + D*(n:ℝ)*logScale n ^ (-2:ℝ) :=
      (add_le_add) (hN n ((le_max_left _ _).trans hn) he p hp)
        (hM n ((le_max_right _ _).trans hn) he p hp)
    _ = _ := by ring

def primeFibre (n a : ℕ) : Finset ℕ :=
  (Ioc (cutoff n) (n/a)).filter Nat.Prime

def unmarkedShorts (unmarked : ℕ → ℕ → Prop) (n i : ℕ) : Finset ℕ :=
  (Ioc (shortLower n) (shortUpper n)).filter (fun a => logIndex a = i ∧ unmarked n a)

def primeLineWeight (n a b : ℕ) : ℝ :=
  ∑ p ∈ primeFibre n a, ∑ l ∈ primeFibre n b,
    if a*p+b*l=n then Real.log (p:ℝ)*Real.log (l:ℝ) else 0

theorem primeLineWeight_nonneg (n a b : ℕ) : 0 ≤ primeLineWeight n a b := by
  unfold primeLineWeight
  refine sum_nonneg fun p hp => sum_nonneg fun l hl => ?_
  split_ifs
  · have hp' : (1:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
    have hl' : (1:ℝ) ≤ l := by exact_mod_cast (mem_filter.mp hl).2.one_le
    exact mul_nonneg (Real.log_nonneg hp') (Real.log_nonneg hl')
  · exact le_rfl

theorem primeLine_eq_zero_of_gcd_not_dvd {n a b : ℕ} (h : ¬ a.gcd b ∣ n) :
    primeLineWeight n a b = 0 := by
  unfold primeLineWeight
  apply sum_eq_zero fun p _ => sum_eq_zero fun l _ => ?_
  have hn : ¬ a*p+b*l=n := fun he => h (he ▸ dvd_add
    ((Nat.gcd_dvd_left a b).trans (dvd_mul_right a p))
    ((Nat.gcd_dvd_right a b).trans (dvd_mul_right b l)))
  simp [hn]

private theorem primeRows_eq_sigma (n : ℕ) :
    primeProducts n = (Ioc (shortLower n) (shortUpper n)).sigma (primeFibre n) := by
  ext v
  simp only [primeProducts,products,primeFibre,mem_filter,mem_sigma,and_assoc]

set_option maxHeartbeats 1000000 in
/-- The sharp block is bounded by the absolute short weights times the
two-prime counts on the original affine rows. -/
theorem double_unmarked_le_affine (unmarked : ℕ → ℕ → Prop) (n : ℕ) (i : ℕ × ℕ) :
    ‖doubleUnmarkedPrimeBlock unmarked n i‖ ≤
      ∑ a ∈ unmarkedShorts unmarked n i.1, ∑ b ∈ unmarkedShorts unmarked n i.2,
        ‖shortWeight n a‖ * ‖shortWeight n b‖ * primeLineWeight n a b := by
  unfold doubleUnmarkedPrimeBlock exactMasked
  rw [primeRows_eq_sigma]
  simp only [Finset.sum_sigma]
  let S := Ioc (shortLower n) (shortUpper n)
  let F (a p b l : ℕ) : ℝ :=
    if (logIndex a = i.1 ∧ unmarked n a) ∧ (logIndex b = i.2 ∧ unmarked n b) then
      if a*p+b*l=n then ‖shortWeight n a‖ * ‖shortWeight n b‖ *
        (Real.log (p:ℝ)*Real.log (l:ℝ)) else 0
    else 0
  have hF (a p b l : ℕ) (hp : p ∈ primeFibre n a) (hl : l ∈ primeFibre n b) :
      ‖if physical (⟨a,p⟩ : ProductRow) + physical (⟨b,l⟩ : ProductRow) = n ∧
          (blockMask n i ⟨a,p⟩ ⟨b,l⟩ ∧ unmarked n a ∧ unmarked n b)
        then rowWeight n ⟨a,p⟩ * rowWeight n ⟨b,l⟩ else 0‖ ≤ F a p b l := by
    have hp' := (mem_filter.mp hp).2
    have hl' := (mem_filter.mp hl).2
    have hlogp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
    have hlogl : 0 ≤ Real.log (l:ℝ) := Real.log_nonneg (by exact_mod_cast hl'.one_le)
    by_cases h : physical (⟨a,p⟩ : ProductRow) + physical (⟨b,l⟩ : ProductRow) = n ∧
        (blockMask n i ⟨a,p⟩ ⟨b,l⟩ ∧ unmarked n a ∧ unmarked n b)
    · have hab := h.2.1.2
      have hEq : a*p+b*l=n := h.1
      have hi₁ : logIndex a = i.1 := congrArg Prod.fst hab
      have hi₂ : logIndex b = i.2 := congrArg Prod.snd hab
      rw [ite_eq_left h, norm_mul, norm_rowWeight_eq, norm_rowWeight_eq,
        ArithmeticFunction.vonMangoldt_apply_prime hp', ArithmeticFunction.vonMangoldt_apply_prime hl']
      simp only [F, hi₁, hi₂, h.2.2.1, h.2.2.2, hEq, and_self, ite_true]
      ring_nf
      exact le_rfl
    · rw [ite_eq_right h, norm_zero]
      unfold F
      split_ifs <;> positivity
  calc
    _ ≤ ∑ a ∈ S, ∑ p ∈ primeFibre n a, ∑ b ∈ S, ∑ l ∈ primeFibre n b, F a p b l := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
      convert! hF a p b l hp hl using 1
      by_cases h : physical (⟨a,p⟩ : ProductRow) + physical (⟨b,l⟩ : ProductRow) = n ∧
        (blockMask n i ⟨a,p⟩ ⟨b,l⟩ ∧ unmarked n a ∧ unmarked n b) <;> simp [h]
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ p ∈ primeFibre n a, ∑ l ∈ primeFibre n b, F a p b l := by
      refine sum_congr rfl fun a _ => sum_comm
    _ = _ := by
      unfold unmarkedShorts primeLineWeight
      simp only [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : logIndex a = i.1 ∧ unmarked n a
      · rw [ite_eq_left ha]
        refine sum_congr rfl fun b _ => ?_
        by_cases hb : logIndex b = i.2 ∧ unmarked n b
        · simp only [F,ha,hb,and_self,ite_true]
          rw [mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun l _ => ?_
          split_ifs <;> simp
        · simp [F,hb]
      · simp [F,ha]

end
end B22BalancedExactBlocks

end

section

open Finset

namespace B22BalancedCharacterLayers

open B13BilateralVaughanReductionProof
open BombieriVinogradov.LargeSieve
open DyadicMixedB4RamanujanCharacters DyadicMixedB4CharacterFactorBound DyadicMixedB4DualCharacter

noncomputable section

local instance (r : ℕ) : Fintype (ZMod r)ˣ := Fintype.ofFinite _

/-- Character expansion at a unit numerator after dividing a physical gcd. -/
theorem additive_at_units {r : ℕ} [NeZero r] (a c p : (ZMod r)ˣ) :
    ZMod.stdAddChar ((a : ZMod r) * (c : ZMod r) * (p : ZMod r)) =
      (∑ χ : DirichletCharacter ℂ r, gaussSum χ⁻¹ ZMod.stdAddChar *
        χ (a : ZMod r) * χ (c : ZMod r) * χ (p : ZMod r)) / (r.totient : ℂ) := by
  rw [unit_character_expansion (fun x => ZMod.stdAddChar
    ((a : ZMod r) * (x : ZMod r) * (p : ZMod r))) c]
  congr 1
  refine sum_congr rfl fun χ _ => ?_
  rw [unit_twisted_gauss]
  ring

def shortCharacterRow {ι : Type*} {r : ℕ} (s : Finset ι) (a : ι → (ZMod r)ˣ)
    (w : ι → ℂ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ i ∈ s, w i * χ (a i : ZMod r)

def shortFibre {ι : Type*} {r : ℕ} (s : Finset ι) (a : ι → (ZMod r)ˣ)
    (w : ι → ℂ) (z : (ZMod r)ˣ) : ℂ :=
  ∑ i ∈ s.filter (fun i => a i = z), w i

theorem shortCharacterRow_eq {ι : Type*} {r : ℕ} (s : Finset ι)
    (a : ι → (ZMod r)ˣ) (w : ι → ℂ) (χ : DirichletCharacter ℂ r) :
    shortCharacterRow s a w χ = unitCharacterSum (shortFibre s a w) χ := by
  classical
  unfold shortCharacterRow unitCharacterSum shortFibre
  rw [← sum_fiberwise s a (fun i => w i * χ (a i : ZMod r))]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

/-- Repeated residues cost only the largest short-fibre cardinality. -/
theorem short_fibre_energy {ι : Type*} {r M : ℕ} [NeZero r] (s : Finset ι)
    (a : ι → (ZMod r)ˣ) (w : ι → ℂ)
    (hM : ∀ z, (s.filter (fun i => a i = z)).card ≤ M) :
    (∑ χ : DirichletCharacter ℂ r, ‖shortCharacterRow s a w χ‖ ^ 2) ≤
      (r.totient : ℝ) * ((M : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2) := by
  classical
  simp_rw [shortCharacterRow_eq, characterParseval_normSq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ z : (ZMod r)ˣ, (M : ℝ) * ∑ i ∈ s.filter (fun i => a i = z), ‖w i‖ ^ 2 := by
      refine sum_le_sum fun z _ => ?_
      unfold shortFibre
      let t := s.filter (fun i => a i = z)
      have hc := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) (fun i => ‖w i‖)
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
      refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le t w) 2).trans hc).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM z)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, sum_fiberwise]

theorem standardGauss_sq_le {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) :
    ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 ≤ (r : ℝ) := by
  have h := norm_dirichlet_gauss_standard χ⁻¹
  have hm : ((χ⁻¹).conductor : ℝ) ≤ r := by
    exact_mod_cast (Nat.le_of_dvd (NeZero.pos r) (χ⁻¹).conductor_dvd_level)
  exact (pow_le_pow_left₀ (norm_nonneg _) (h.trans (Real.sqrt_le_sqrt hm)) 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg _))

/-- The entire reduced numerator energy, with the long character error already bounded. -/
theorem reduced_energy {ι : Type*} {r M : ℕ} [NeZero r] (s : Finset ι)
    (a : ι → (ZMod r)ˣ) (w : ι → ℂ) (E : DirichletCharacter ℂ r → ℂ)
    {P : ℝ} (hP : 0 ≤ P) (hE : ∀ χ, ‖E χ‖ ^ 2 ≤ P)
    (hM : ∀ z, (s.filter (fun i => a i = z)).card ≤ M) :
    (∑ c : ZMod r, ‖∑ χ : DirichletCharacter ℂ r,
      (gaussSum χ⁻¹ ZMod.stdAddChar * shortCharacterRow s a w χ * E χ /
        (r.totient : ℂ)) * χ c‖ ^ 2) ≤
      (r : ℝ) * P * ((M : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2) := by
  classical
  let G (χ : DirichletCharacter ℂ r) :=
    gaussSum χ⁻¹ ZMod.stdAddChar * shortCharacterRow s a w χ * E χ / (r.totient : ℂ)
  have hφ : 0 < (r.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  change (∑ c : ZMod r, ‖∑ χ : DirichletCharacter ℂ r, G χ * χ c‖ ^ 2) ≤ _
  rw [dual_parseval (Finset.univ : Finset (DirichletCharacter ℂ r)) G]
  have hb (χ : DirichletCharacter ℂ r) :
      ‖G χ‖ ^ 2 ≤ ((r : ℝ) * P / (r.totient : ℝ)^2) *
        ‖shortCharacterRow s a w χ‖ ^ 2 := by
    unfold G
    simp only [norm_div, norm_mul, Complex.norm_natCast, div_pow, mul_pow]
    rw [show (r : ℝ) * P / (r.totient : ℝ)^2 * ‖shortCharacterRow s a w χ‖ ^ 2 =
      ((r : ℝ) * ‖shortCharacterRow s a w χ‖ ^ 2 * P) / (r.totient : ℝ)^2 by ring]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (standardGauss_sq_le χ) (sq_nonneg _))
      (hE χ) (sq_nonneg _) (by positivity)
  calc
    _ ≤ (r.totient : ℝ) * (((r : ℝ) * P / (r.totient : ℝ)^2) *
      ∑ χ : DirichletCharacter ℂ r, ‖shortCharacterRow s a w χ‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hφ.le
      rw [Finset.mul_sum]
      exact sum_le_sum fun χ _ => hb χ
    _ ≤ (r.totient : ℝ) * (((r : ℝ) * P / (r.totient : ℝ)^2) *
      ((r.totient : ℝ) * ((M : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2))) := by
      gcongr
      exact short_fibre_energy s a w hM
    _ = _ := by field_simp

end
end B22BalancedCharacterLayers

end
