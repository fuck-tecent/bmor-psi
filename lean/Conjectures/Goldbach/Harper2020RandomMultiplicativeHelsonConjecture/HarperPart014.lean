import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart001
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart005
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart006
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart008
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart012
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart013
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.Floor

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.NumberTheory.CosinePrimeSumExplicit -/
section HarperUnit79
namespace RMF

noncomputable def mertensSecondConst : ℝ :=
  |Mertens.M| + (Real.log 4 + 6 + Mertens.E₁) / Real.log 2

theorem sum_prime_div_eq_log_log_explicit {x : ℝ} (hx : 2 ≤ x) :
    |∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - Real.log (Real.log x)|
      ≤ mertensSecondConst := by
  rw [Mertens.sum_prime_div_eq]
  calc
    _ = |Mertens.M + Mertens.E₂p x| := by ring_nf
    _ ≤ |Mertens.M| + (Real.log 4 + 6 + Mertens.E₁) / Real.log x := by
        grw [abs_add_le, Mertens.E₂p.abs_le hx]
    _ ≤ _ := by
        unfold mertensSecondConst
        gcongr
        have : 0 < Real.log 4 := by apply Real.log_pos; norm_num
        linarith [Mertens.E₁.nonneg]

noncomputable def primesBelowInvLogLogConst : ℝ := |mertensSecondConst| + 1

theorem exists_abs_sum_primesBelow_inv_sub_log_log_le_explicit :
    primesBelowInvLogLogConst > 0 ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ p ∈ Nat.primesBelow (N + 1), ((p : ℝ))⁻¹ - Real.log (Real.log N)|
        ≤ primesBelowInvLogLogConst := by
  unfold primesBelowInvLogLogConst
  set C := mertensSecondConst with hCdef
  have h : ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C :=
    fun x hx => sum_prime_div_eq_log_log_explicit hx
  refine ⟨by positivity, fun N hN => ?_⟩
  have hx : (2:ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hres := h (N : ℝ) hx
  rw [Nat.floor_natCast, ← primesBelow_succ_eq_filter_Ioc] at hres
  simp only [one_div] at hres
  exact hres.trans (by linarith [le_abs_self C])

end RMF
end HarperUnit79

/- Source: RMF.Reduction.Steps -/
section HarperUnit80
open MeasureTheory Filter Set
open scoped Real

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
lemma randomSum_eq_partialSum (f : Ω → ArithmeticFunction ℂ) (x : ℝ) (ω : Ω) :
    randomSum f x ω = partialSum f ⌊x⌋₊ ω := rfl

lemma one_le_sqrt_of_one_le {x : ℝ} (hx : 1 ≤ x) : (1 : ℝ) ≤ Real.sqrt x := by
  nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ x), Real.sqrt_nonneg x]

lemma measurable_normalisedSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) (x : ℝ) : Measurable fun ω => normalisedSum f x ω :=
  (Finset.measurable_sum _ fun n _ => hf.measurable_apply n).div_const _

lemma norm_normalisedSum_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) {x : ℝ} (hx : 1 ≤ x) :
    ∀ᵐ ω ∂μ, ‖normalisedSum f x ω‖ ≤ x := by
  have hbdd : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ∀ᵐ ω ∂μ, ‖f ω n‖ ≤ 1 := by
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1
      omega
    filter_upwards [hf.norm_apply hn0] with ω hω
    exact hω.le
  have hsx : (1 : ℝ) ≤ Real.sqrt x := one_le_sqrt_of_one_le hx
  filter_upwards [norm_partialSum_le hbdd] with ω hω
  have hnorm : ‖normalisedSum f x ω‖ = ‖partialSum f ⌊x⌋₊ ω‖ / Real.sqrt x := by
    rw [normalisedSum, randomSum_eq_partialSum, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg x)]
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  rw [hnorm, div_le_iff₀ (by linarith : (0 : ℝ) < Real.sqrt x)]
  nlinarith

theorem integral_rpow_le_integral_rough_sum {f : Ω → ArithmeticFunction ℂ} {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : IsSteinhausPrimeValues X μ)
    (hf : f = fun ω => compMultExtension fun p => X p ω) {y : ℕ}
    {x q : ℝ} (hx : 1 ≤ x) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
      ≤ ∫ ω, (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m},
          (m : ℝ)⁻¹ * ‖smoothSum f y (x / m) ω‖ ^ 2) ^ q ∂μ := by
  have hrmf : IsSteinhausRMF f μ := isSteinhausRMF_iff_exists.2 ⟨X, hX, hf⟩
  have hle := smoothAlgebra_le hX y
  haveI : SigmaFinite (μ.trim hle) := (isFiniteMeasure_trim hle).toSigmaFinite
  refine le_trans (integral_rpow_norm_le_integral_condExp_rpow hle
    (measurable_normalisedSum hrmf x) (norm_normalisedSum_le hrmf hx) hq0 hq1) (le_of_eq ?_)
  refine integral_congr_ae ?_
  filter_upwards [condExp_normSq_normalisedSum hX hf (y := y) hx] with ω hω
  rw [hω]

theorem integral_normSq_smoothSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsSteinhausRMF f μ) (y : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ ω, ‖smoothSum f y t ω‖ ^ 2 ∂μ) = (smoothCount y t : ℝ) / t := by
  have hs : ∀ n ∈ {n ∈ Finset.Icc 1 ⌊t⌋₊ | n ∈ Nat.smoothNumbers (y + 1)}, n ≠ 0 := by
    intro n hn
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
    omega
  have hnorm : ∀ ω : Ω, ‖smoothSum f y t ω‖ ^ 2
      = ‖∑ n ∈ {n ∈ Finset.Icc 1 ⌊t⌋₊ | n ∈ Nat.smoothNumbers (y + 1)}, f ω n‖ ^ 2 / t := by
    intro ω
    rw [smoothSum, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg t), div_pow, Real.sq_sqrt ht.le]
  simp_rw [hnorm]
  rw [integral_div, integral_normSq_sum_of_orthogonality hf hs, smoothCount]

noncomputable def roughTerm (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (x : ℝ) (ω : Ω) (m : ℕ) :
    ℝ := (m : ℝ)⁻¹ * ‖smoothSum f y (x / m) ω‖ ^ 2

omit [MeasurableSpace Ω] in
lemma roughTerm_nonneg (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (x : ℝ) (ω : Ω) (m : ℕ) :
    0 ≤ roughTerm f y x ω m := by
  rw [roughTerm]
  positivity

omit [MeasurableSpace Ω] in

lemma rpow_rough_sum_le_add {f : Ω → ArithmeticFunction ℂ} {y : ℕ} {x q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) (ω : Ω) :
    (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m}, roughTerm f y x ω m) ^ q
      ≤ (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ m ≤ N}, roughTerm f y x ω m) ^ q
        + (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ¬ m ≤ N}, roughTerm f y x ω m) ^ q := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ({m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m}) (fun m => m ≤ N) (roughTerm f y x ω)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hnn1 : 0 ≤ ∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ m ≤ N}, roughTerm f y x ω m :=
    Finset.sum_nonneg fun m _ => roughTerm_nonneg _ _ _ _ _
  have hnn2 : 0 ≤ ∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ¬ m ≤ N},
      roughTerm f y x ω m :=
    Finset.sum_nonneg fun m _ => roughTerm_nonneg _ _ _ _ _
  rw [← hsplit]
  exact Real.rpow_add_le_add_rpow hnn1 hnn2 hq0 hq1

lemma measurable_smoothSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (y : ℕ) (t : ℝ) : Measurable fun ω => smoothSum f y t ω :=
  (Finset.measurable_sum _ fun n _ => hf.measurable_apply n).div_const _

lemma norm_smoothSum_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (y : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂μ, ‖smoothSum f y t ω‖ ≤ t := by
  have hbdd : ∀ n ∈ Finset.Icc 1 ⌊t⌋₊, ∀ᵐ ω ∂μ, ‖f ω n‖ ≤ 1 :=
    fun n _ => hf.ae_norm_le_one n
  have hsx : (1 : ℝ) ≤ Real.sqrt t := one_le_sqrt_of_one_le ht
  filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 ⌊t⌋₊)).2 hbdd] with ω hω
  set s : Finset ℕ := {n ∈ Finset.Icc 1 ⌊t⌋₊ | n ∈ Nat.smoothNumbers (y + 1)} with hs
  have hsub : s ⊆ Finset.Icc 1 ⌊t⌋₊ := Finset.filter_subset _ _
  have hcard : (s.card : ℝ) ≤ (⌊t⌋₊ : ℝ) := by
    have h : s.card ≤ ⌊t⌋₊ := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    exact_mod_cast h
  have hsum : ‖∑ n ∈ s, f ω n‖ ≤ (s.card : ℝ) := by
    calc ‖∑ n ∈ s, f ω n‖ ≤ ∑ n ∈ s, ‖f ω n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ s, (1 : ℝ) := Finset.sum_le_sum fun n hn => hω n (hsub hn)
      _ = (s.card : ℝ) := by simp
  have hnorm : ‖smoothSum f y t ω‖ = ‖∑ n ∈ s, f ω n‖ / Real.sqrt t := by
    rw [smoothSum, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg t)]
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  rw [hnorm, div_le_iff₀ (by linarith : (0 : ℝ) < Real.sqrt t)]
  nlinarith

lemma integrable_normSq_smoothSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hf : IsBoundedRMF f μ) (y : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun ω => ‖smoothSum f y t ω‖ ^ 2) μ := by
  have hm0 : Measurable fun ω => ‖smoothSum f y t ω‖ := (measurable_smoothSum hf y t).norm
  have hms : Measurable fun ω => ‖smoothSum f y t ω‖ ^ 2 := by fun_prop
  have hb : ∀ᵐ ω ∂μ, ‖‖smoothSum f y t ω‖ ^ 2‖ ≤ t ^ 2 := by
    filter_upwards [norm_smoothSum_le hf y ht] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  exact (memLp_top_of_bound hms.aestronglyMeasurable (t ^ 2) hb).integrable le_top

lemma integrable_roughTerm {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hf : IsBoundedRMF f μ) (y : ℕ) {x : ℝ} {m : ℕ}
    (ht : 1 ≤ x / m) : Integrable (fun ω => roughTerm f y x ω m) μ :=
  (integrable_normSq_smoothSum hf y ht).const_mul _

theorem integral_sum_roughTerm {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsSteinhausRMF f μ) (y : ℕ) {x : ℝ} (hx : 0 < x)
    {s : Finset ℕ} (hs : ∀ m ∈ s, 0 < m ∧ 1 ≤ x / m) :
    (∫ ω, ∑ m ∈ s, roughTerm f y x ω m ∂μ) = ∑ m ∈ s, (smoothCount y (x / m) : ℝ) / x := by
  rw [integral_finsetSum _ fun m hm => integrable_roughTerm hf.isBoundedRMF y (hs m hm).2]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hm0, hmt⟩ := hs m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  simp_rw [roughTerm]
  rw [integral_const_mul, integral_normSq_smoothSum hf y (by linarith : (0 : ℝ) < x / m)]
  field_simp

lemma sum_rpow_sub_one_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (β - 1) ≤ 1 + (N : ℝ) ^ β / β := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num [Real.zero_rpow hβ0.ne']
  have hanti : AntitoneOn (fun u : ℝ => u ^ (β - 1)) (Set.Icc ((1 : ℕ) : ℝ) (N : ℝ)) := by
    intro u hu v hv huv
    have hu0 : (0 : ℝ) < u := by
      have h := hu.1
      norm_num at h
      linarith
    exact Real.rpow_le_rpow_of_nonpos hu0 huv (by linarith)
  have hsum := AntitoneOn.sum_le_integral_Ico (f := fun u : ℝ => u ^ (β - 1))
    (a := 1) (b := N) hN hanti
  have hint : ∫ u in (1 : ℝ)..(N : ℝ), u ^ (β - 1) = ((N : ℝ) ^ β - 1) / β := by
    rw [integral_rpow (Or.inl (by linarith))]
    norm_num
  have hshift : ∑ i ∈ Finset.Ico 1 N, ((i + 1 : ℕ) : ℝ) ^ (β - 1)
      = ∑ m ∈ Finset.Ico 2 (N + 1), (m : ℝ) ^ (β - 1) := by
    simpa using Finset.sum_Ico_add' (fun m : ℕ => ((m : ℝ)) ^ (β - 1)) 1 N 1
  have hbot : ∑ m ∈ Finset.Ico 1 (N + 1), (m : ℝ) ^ (β - 1)
      = 1 + ∑ m ∈ Finset.Ico 2 (N + 1), (m : ℝ) ^ (β - 1) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    norm_num
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext m
    simp
  rw [hIcc, hbot, ← hshift]
  have hle : ∑ i ∈ Finset.Ico 1 N, ((i + 1 : ℕ) : ℝ) ^ (β - 1) ≤ ((N : ℝ) ^ β - 1) / β := by
    calc ∑ i ∈ Finset.Ico 1 N, ((i + 1 : ℕ) : ℝ) ^ (β - 1)
        ≤ ∫ u in (1 : ℝ)..(N : ℝ), u ^ (β - 1) := by exact_mod_cast hsum
      _ = ((N : ℝ) ^ β - 1) / β := hint
  have hmono : ((N : ℝ) ^ β - 1) / β ≤ (N : ℝ) ^ β / β :=
    (div_le_div_iff_of_pos_right hβ0).2 (by linarith)
  linarith

lemma inv_mul_exp_neg_log_div {c L x : ℝ} (hx : 0 < x) (hL : 0 < L) {m : ℕ} (hm : 0 < m) :
    (m : ℝ)⁻¹ * Real.exp (-c * Real.log (x / m) / L)
      = Real.exp (-c * Real.log x / L) * (m : ℝ) ^ (c / L - 1) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsplit : -c * Real.log (x / m) / L
      = -c * Real.log x / L + Real.log m * (c / L) := by
    rw [Real.log_div hx.ne' hmR.ne']
    field_simp
    ring
  rw [hsplit, Real.exp_add, ← Real.rpow_def_of_pos hmR, Real.rpow_sub hmR, Real.rpow_one]
  field_simp

lemma smoothCount_div_le {A c C : ℝ}
    (hR : ∀ (y : ℕ) (x : ℝ), 2 ≤ y → 2 ≤ x →
      (smoothCount y x : ℝ) ≤ C * x * Real.log y ^ A * Real.exp (-c * Real.log x / Real.log y))
    {y : ℕ} {x : ℝ} {m : ℕ} (hy : 2 ≤ y) (hm : 0 < m) (hxm : 2 ≤ x / m) :
    (smoothCount y (x / m) : ℝ) / x
      ≤ C * Real.log y ^ A * ((m : ℝ)⁻¹ * Real.exp (-c * Real.log (x / m) / Real.log y)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : (0 : ℝ) < x := by
    have h1 : (0 : ℝ) < x / m := by linarith
    have h2 : x = x / m * m := by field_simp
    rw [h2]
    exact mul_pos h1 hmR
  have h := hR y (x / m) hy hxm
  rw [div_le_iff₀ hx]
  calc (smoothCount y (x / m) : ℝ)
      ≤ C * (x / m) * Real.log y ^ A * Real.exp (-c * Real.log (x / m) / Real.log y) := h
    _ = C * Real.log y ^ A * ((m : ℝ)⁻¹ * Real.exp (-c * Real.log (x / m) / Real.log y)) * x := by
        field_simp

theorem sum_smoothCount_div_le {A c C : ℝ}
    (hR : ∀ (y : ℕ) (x : ℝ), 2 ≤ y → 2 ≤ x →
      (smoothCount y x : ℝ) ≤ C * x * Real.log y ^ A * Real.exp (-c * Real.log x / Real.log y))
    (hC : 0 ≤ C) {y : ℕ} (hy : 2 ≤ y) {x : ℝ} (hx : 0 < x) {N : ℕ} {s : Finset ℕ}
    (hsub : s ⊆ Finset.Icc 1 N) (hsm : ∀ m ∈ s, 0 < m ∧ 2 ≤ x / m)
    (hβ0 : 0 < c / Real.log y) (hβ1 : c / Real.log y ≤ 1) :
    ∑ m ∈ s, (smoothCount y (x / m) : ℝ) / x
      ≤ C * Real.log y ^ A * Real.exp (-c * Real.log x / Real.log y)
        * (1 + (N : ℝ) ^ (c / Real.log y) / (c / Real.log y)) := by
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hL : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hLA : (0 : ℝ) ≤ Real.log y ^ A := Real.rpow_nonneg hL.le _
  have hfac : (0 : ℝ) ≤ C * Real.log y ^ A * Real.exp (-c * Real.log x / Real.log y) := by
    positivity
  calc ∑ m ∈ s, (smoothCount y (x / m) : ℝ) / x
      ≤ ∑ m ∈ s, C * Real.log y ^ A
          * ((m : ℝ)⁻¹ * Real.exp (-c * Real.log (x / m) / Real.log y)) :=
        Finset.sum_le_sum fun m hm =>
          smoothCount_div_le hR hy (hsm m hm).1 (hsm m hm).2
    _ = ∑ m ∈ s, C * Real.log y ^ A * Real.exp (-c * Real.log x / Real.log y)
          * (m : ℝ) ^ (c / Real.log y - 1) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [inv_mul_exp_neg_log_div hx hL (hsm m hm).1]
        ring
    _ = C * Real.log y ^ A * Real.exp (-c * Real.log x / Real.log y)
          * ∑ m ∈ s, (m : ℝ) ^ (c / Real.log y - 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * Real.log y ^ A * Real.exp (-c * Real.log x / Real.log y)
          * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (c / Real.log y - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hfac
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
    _ ≤ C * Real.log y ^ A * Real.exp (-c * Real.log x / Real.log y)
          * (1 + (N : ℝ) ^ (c / Real.log y) / (c / Real.log y)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_sub_one_le hβ0 hβ1 N) hfac

lemma floor_div_eq_iff {x : ℝ} {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hx : 0 ≤ x) :
    ⌊x / m⌋₊ = r ↔ x / ((r : ℝ) + 1) < m ∧ (m : ℝ) ≤ x / r := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hcm : (r : ℝ) * m = (m : ℝ) * r := mul_comm _ _
  have hcm1 : ((r : ℝ) + 1) * m = (m : ℝ) * ((r : ℝ) + 1) := mul_comm _ _
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rintro ⟨h1, h2⟩
    rw [le_div_iff₀ hmR] at h1
    rw [div_lt_iff₀ hmR] at h2
    exact ⟨by rw [div_lt_iff₀ hr1]; linarith, by rw [le_div_iff₀ hrR]; linarith⟩
  · rintro ⟨h1, h2⟩
    rw [div_lt_iff₀ hr1] at h1
    rw [le_div_iff₀ hrR] at h2
    exact ⟨by rw [le_div_iff₀ hmR]; linarith, by rw [div_lt_iff₀ hmR]; linarith⟩

lemma card_fibre_add_roughCount_le {y : ℕ} {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 0 < r) :
    ({m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ⌊x / m⌋₊ = r}).card
        + roughCount y (x / ((r : ℝ) + 1))
      ≤ roughCount y (x / r) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hmono : x / ((r : ℝ) + 1) ≤ x / r := by
    apply div_le_div_of_nonneg_left hx hrR
    linarith
  have hfloor : ⌊x / ((r : ℝ) + 1)⌋₊ ≤ ⌊x / r⌋₊ := Nat.floor_le_floor hmono
  set A : Finset ℕ := {n ∈ Finset.Icc 1 ⌊x / r⌋₊ | IsRough y n} with hA
  set B : Finset ℕ := {n ∈ Finset.Icc 1 ⌊x / ((r : ℝ) + 1)⌋₊ | IsRough y n} with hB
  have hBA : B ⊆ A := by
    intro n hn
    rw [hB, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [hA, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn.1.1, hn.1.2.trans hfloor⟩, hn.2⟩
  have hsub : {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ⌊x / m⌋₊ = r} ⊆ A \ B := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, _⟩, hrough, hfl⟩ := hm
    have hm0 : 0 < m := hm1
    have hiff := (floor_div_eq_iff hm0 hr hx).1 hfl
    refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
    · rw [hA, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm1, Nat.le_floor hiff.2⟩, hrough⟩
    · rw [hB, Finset.mem_filter]
      rintro ⟨hmem, -⟩
      rw [Finset.mem_Icc] at hmem
      have := (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ x / ((r : ℝ) + 1))).1 hmem.2
      linarith [hiff.1]
  calc ({m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ⌊x / m⌋₊ = r}).card + B.card
      ≤ (A \ B).card + B.card := by
        exact Nat.add_le_add_right (Finset.card_le_card hsub) _
    _ = A.card := Finset.card_sdiff_add_card_eq_card hBA

noncomputable def smoothPartial (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (t : ℝ) (ω : Ω) : ℂ :=
  ∑ n ∈ {n ∈ Finset.Icc 1 ⌊t⌋₊ | n ∈ Nat.smoothNumbers (y + 1)}, f ω n

omit [MeasurableSpace Ω] in
lemma smoothSum_eq_smoothPartial_div (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (t : ℝ) (ω : Ω) :
    smoothSum f y t ω = smoothPartial f y t ω / (Real.sqrt t : ℂ) := rfl

omit [MeasurableSpace Ω] in
lemma smoothPartial_congr (f : Ω → ArithmeticFunction ℂ) (y : ℕ) {s t : ℝ}
    (h : ⌊s⌋₊ = ⌊t⌋₊) (ω : Ω) : smoothPartial f y s ω = smoothPartial f y t ω := by
  rw [smoothPartial, smoothPartial, h]

omit [MeasurableSpace Ω] in

lemma integral_normSq_smoothPartial_unit {f : Ω → ArithmeticFunction ℂ} (y : ℕ) {r : ℕ}
    (hr : 0 < r) (ω : Ω) :
    (∫ t in (r : ℝ)..((r : ℝ) + 1), ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2)
      = ‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / ((r : ℝ) * ((r : ℝ) + 1)) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hfl : ⌊(r : ℝ)⌋₊ = r := Nat.floor_natCast r
  
  have hnotmem : (0 : ℝ) ∉ Set.uIcc (r : ℝ) ((r : ℝ) + 1) := by
    rw [Set.uIcc_of_le (by linarith : (r : ℝ) ≤ (r : ℝ) + 1)]
    simp only [Set.mem_Icc, not_and, not_le]
    intro h0
    linarith
  have hae : ∀ᵐ t : ℝ, t ∈ Set.uIoc (r : ℝ) ((r : ℝ) + 1) →
      ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2 = ‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / t ^ 2 := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.2
      (MeasureTheory.measure_singleton ((r : ℝ) + 1))] with t ht htI
    have hmem : t ∈ Set.Ioc (r : ℝ) ((r : ℝ) + 1) := by
      rwa [Set.uIoc_of_le (by linarith)] at htI
    have hne : t ≠ (r : ℝ) + 1 := ht
    have hflt : ⌊t⌋₊ = r := by
      rw [Nat.floor_eq_iff (by linarith [hmem.1])]
      exact ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne⟩
    rw [smoothPartial_congr f y (hflt.trans hfl.symm) ω]
  rw [intervalIntegral.integral_congr_ae hae]
  have hzp : ∀ t : ℝ, ‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / t ^ 2
      = ‖smoothPartial f y (r : ℝ) ω‖ ^ 2 * t ^ (-2 : ℤ) := by
    intro t
    rw [zpow_neg, zpow_two, ← pow_two]
    ring
  simp_rw [hzp]
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hnotmem⟩)]
  have h1 : ((r : ℝ) + 1) ≠ 0 := by linarith
  have h2 : (r : ℝ) ≠ 0 := by linarith
  norm_num
  field_simp
  ring

omit [MeasurableSpace Ω] in

lemma measurable_smoothPartial (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (ω : Ω) :
    Measurable fun t : ℝ => smoothPartial f y t ω := by
  have h : (fun t : ℝ => smoothPartial f y t ω)
      = (fun n : ℕ => ∑ k ∈ {k ∈ Finset.Icc 1 n | k ∈ Nat.smoothNumbers (y + 1)}, f ω k)
        ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
  rw [h]
  exact measurable_from_top.comp Nat.measurable_floor

omit [MeasurableSpace Ω] in
lemma norm_smoothPartial_le (f : Ω → ArithmeticFunction ℂ) (y : ℕ) {t b : ℝ} (htb : t ≤ b)
    (ω : Ω) : ‖smoothPartial f y t ω‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, ‖f ω n‖ := by
  have hsub : {n ∈ Finset.Icc 1 ⌊t⌋₊ | n ∈ Nat.smoothNumbers (y + 1)}
      ⊆ Finset.Icc 1 ⌊b⌋₊ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    exact ⟨hn.1.1, hn.1.2.trans (Nat.floor_le_floor htb)⟩
  calc ‖smoothPartial f y t ω‖
      ≤ ∑ n ∈ {n ∈ Finset.Icc 1 ⌊t⌋₊ | n ∈ Nat.smoothNumbers (y + 1)}, ‖f ω n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, ‖f ω n‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _

omit [MeasurableSpace Ω] in

lemma intervalIntegrable_normSq_smoothPartial (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (ω : Ω)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2)
      MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hms : Measurable fun t : ℝ => ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2 := by
    have := (measurable_smoothPartial f y ω).norm
    fun_prop
  refine (MeasureTheory.memLp_top_of_bound hms.aestronglyMeasurable
    ((∑ n ∈ Finset.Icc 1 ⌊b⌋₊, ‖f ω n‖) ^ 2 / a ^ 2) ?_).integrable le_top
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
  have h1 : ‖smoothPartial f y t ω‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, ‖f ω n‖ :=
    norm_smoothPartial_le f y ht.2 ω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  exact ht.1.le

omit [MeasurableSpace Ω] in

lemma sum_normSq_div_sq_le {f : Ω → ArithmeticFunction ℂ} (y : ℕ) (R : ℕ) (ω : Ω) :
    ∑ r ∈ Finset.Icc 1 R, ‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / (r : ℝ) ^ 2
      ≤ 2 * ∫ t in (1 : ℝ)..((R : ℝ) + 1), ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2 := by
  have hadj : ∑ k ∈ Finset.range R,
      (∫ t in ((k : ℝ) + 1)..((k : ℝ) + 1 + 1), ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2)
      = ∫ t in (1 : ℝ)..((R : ℝ) + 1), ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2 := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) + 1) (n := R)
      (f := fun t : ℝ => ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2)
      (fun k _ => intervalIntegrable_normSq_smoothPartial f y ω
        (by positivity) (by push_cast; linarith))
    simpa using h
  rw [← hadj, Finset.mul_sum]
  have hIcc : Finset.Icc 1 R = (Finset.range R).image (· + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  have hinj : ∀ a ∈ Finset.range R, ∀ b ∈ Finset.range R, a + 1 = b + 1 → a = b := by
    intro a _ b _ h
    omega
  rw [hIcc, Finset.sum_image hinj]
  refine Finset.sum_le_sum fun k _ => ?_
  have hkey := integral_normSq_smoothPartial_unit (f := f) y (Nat.succ_pos k) ω
  push_cast at hkey ⊢
  rw [hkey]
  have hk0 : (0 : ℝ) ≤ ‖smoothPartial f y ((k : ℝ) + 1) ω‖ ^ 2 := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : (0 : ℝ)
      ≤ ‖smoothPartial f y ((k : ℝ) + 1) ω‖ ^ 2 * ((k : ℝ) + 1) * (k : ℝ) := by positivity
  nlinarith [hprod]

omit [MeasurableSpace Ω] in

lemma roughTerm_eq_normSq_smoothPartial (f : Ω → ArithmeticFunction ℂ) (y : ℕ) {x : ℝ}
    {m : ℕ} (hm : 0 < m) (hx : 0 < x) (ω : Ω) :
    roughTerm f y x ω m = ‖smoothPartial f y (x / m) ω‖ ^ 2 / x := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : (0 : ℝ) < x / m := by positivity
  have hnorm : ‖smoothSum f y (x / m) ω‖ ^ 2
      = ‖smoothPartial f y (x / m) ω‖ ^ 2 / (x / m) := by
    rw [smoothSum_eq_smoothPartial_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hq.le]
  rw [roughTerm, hnorm]
  field_simp

omit [MeasurableSpace Ω] in

lemma sum_roughTerm_fiberwise {f : Ω → ArithmeticFunction ℂ} (y : ℕ) {x : ℝ} (hx : 0 < x)
    {s : Finset ℕ} (hs0 : ∀ m ∈ s, 0 < m) {R : ℕ}
    (hmaps : ∀ m ∈ s, ⌊x / (m : ℝ)⌋₊ ∈ Finset.Icc 1 R) (ω : Ω) :
    ∑ m ∈ s, roughTerm f y x ω m
      = ∑ r ∈ Finset.Icc 1 R,
          ((s.filter (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r)).card : ℝ)
            * (‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / x) := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun m => roughTerm f y x ω m)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hconst : ∀ m ∈ s.filter (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r),
      roughTerm f y x ω m = ‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / x := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rw [roughTerm_eq_normSq_smoothPartial f y (hs0 m hm.1) hx ω,
      smoothPartial_congr f y (hm.2.trans (Nat.floor_natCast r).symm) ω]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

omit [MeasurableSpace Ω] in
lemma sum_smoothCoeff (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (u : ℝ) (ω : Ω) :
    ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, smoothCoeff f y ω n = smoothPartial f y u ω := by
  rw [smoothPartial, Finset.sum_filter]
  rfl

lemma summable_norm_smoothCoeff_div_sqrt {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (y : ℕ) :
    ∀ᵐ ω ∂μ, Summable fun n : ℕ => ‖smoothCoeff f y ω n‖ / Real.sqrt n := by
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, ‖f ω n‖ ≤ 1 := by
    rw [MeasureTheory.ae_all_iff]
    exact hf.ae_norm_le_one
  filter_upwards [hall] with ω hω
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_smoothIndicator_div_sqrt y)
  rw [smoothCoeff]
  split_ifs with hmem
  · exact div_le_div_of_nonneg_right (hω n) (Real.sqrt_nonneg _)
  · simp

theorem integral_normSq_smoothPartial_eq {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (y : ℕ) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun u : ℝ => ‖smoothPartial f y u ω‖ ^ 2 / u ^ 2) (Ioi (0 : ℝ))
      ∧ (∫ u in Ioi (0 : ℝ), ‖smoothPartial f y u ω‖ ^ 2 / u ^ 2)
        = (2 * π)⁻¹ * ∫ t : ℝ, ‖dirichletSeries (smoothCoeff f y ω) (1 / 2 + t * Complex.I)
            / (1 / 2 + t * Complex.I)‖ ^ 2 := by
  filter_upwards [summable_norm_smoothCoeff_div_sqrt hf y] with ω hω
  simpa only [sum_smoothCoeff] using integral_normSq_partialSum_eq (smoothCoeff f y ω) hω

omit [MeasurableSpace Ω] in

lemma integral_unit_le_integral_Ioi {f : Ω → ArithmeticFunction ℂ} (y : ℕ) (R : ℕ) (ω : Ω)
    (hint : IntegrableOn (fun u : ℝ => ‖smoothPartial f y u ω‖ ^ 2 / u ^ 2) (Ioi (0 : ℝ))) :
    (∫ t in (1 : ℝ)..((R : ℝ) + 1), ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2)
      ≤ ∫ t in Ioi (0 : ℝ), ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2 := by
  have hle : (1 : ℝ) ≤ (R : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) R
    linarith
  have hsub : Set.Ioc (1 : ℝ) ((R : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by norm_num))
  rw [intervalIntegral.integral_of_le hle]
  refine MeasureTheory.setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall (fun _ hx => hsub hx))
  filter_upwards with u using by positivity

lemma card_fibre_le_of_sieve {Cs : ℝ}
    (hS : ∀ (y : ℕ) (x H : ℝ), 2 ≤ y → 0 < x → 0 < H → (y : ℝ) ≤ H →
      5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ H →
      (roughCount y (x + H) : ℝ) - (roughCount y x : ℝ) ≤ Cs * H / Real.log y)
    {y : ℕ} (hy : 2 ≤ y) {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 0 < r)
    (hxr : 2 ≤ x / ((r : ℝ) + 1)) (hH : 2 ≤ x / r - x / ((r : ℝ) + 1))
    (hyH : (y : ℝ) ≤ x / r - x / ((r : ℝ) + 1))
    (habs : 5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ x / r - x / ((r : ℝ) + 1)) :
    (({m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ⌊x / (m : ℝ)⌋₊ = r}).card : ℝ)
      ≤ Cs * (x / r - x / ((r : ℝ) + 1)) / Real.log y := by
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hcast : (({m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ⌊x / (m : ℝ)⌋₊ = r}).card : ℝ)
      + (roughCount y (x / ((r : ℝ) + 1)) : ℝ) ≤ (roughCount y (x / r) : ℝ) := by
    exact_mod_cast card_fibre_add_roughCount_le (y := y) hx hr
  have hsieve := hS y (x / ((r : ℝ) + 1)) (x / r - x / ((r : ℝ) + 1)) hy
    (by linarith) (by linarith) hyH habs
  rw [show x / ((r : ℝ) + 1) + (x / r - x / ((r : ℝ) + 1)) = x / r by ring] at hsieve
  linarith

omit [MeasurableSpace Ω] in
lemma sum_roughTerm_large_le {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hS : ∀ (y : ℕ) (x H : ℝ), 2 ≤ y → 0 < x → 0 < H → (y : ℝ) ≤ H →
      5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ H →
      (roughCount y (x + H) : ℝ) - (roughCount y x : ℝ) ≤ Cs * H / Real.log y)
    {f : Ω → ArithmeticFunction ℂ} {y : ℕ} (hy : 2 ≤ y) {x : ℝ} (hx : 0 < x) {R : ℕ}
    {s : Finset ℕ} (hs0 : ∀ m ∈ s, 0 < m)
    (hmaps : ∀ m ∈ s, ⌊x / (m : ℝ)⌋₊ ∈ Finset.Icc 1 R)
    (hsieveOK : ∀ r ∈ Finset.Icc 1 R, 2 ≤ x / ((r : ℝ) + 1) ∧
      2 ≤ x / r - x / ((r : ℝ) + 1) ∧ (y : ℝ) ≤ x / r - x / ((r : ℝ) + 1) ∧
      5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ x / r - x / ((r : ℝ) + 1))
    (hfib : ∀ r ∈ Finset.Icc 1 R,
      s.filter (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r)
        ⊆ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ⌊x / (m : ℝ)⌋₊ = r})
    (ω : Ω) :
    ∑ m ∈ s, roughTerm f y x ω m
      ≤ (2 * Cs / Real.log y)
          * ∫ t in (1 : ℝ)..((R : ℝ) + 1), ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2 := by
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hL : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  rw [sum_roughTerm_fiberwise y hx hs0 hmaps ω]
  have hterm : ∀ r ∈ Finset.Icc 1 R,
      ((s.filter (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r)).card : ℝ)
          * (‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / x)
        ≤ Cs / Real.log y * (‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / (r : ℝ) ^ 2) := by
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := hsieveOK r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
    have hcard : ((s.filter (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r)).card : ℝ)
        ≤ Cs * (x / r - x / ((r : ℝ) + 1)) / Real.log y := by
      refine le_trans ?_ (card_fibre_le_of_sieve hS hy hx.le (by omega) h1 h2 h3 h4)
      exact_mod_cast Finset.card_le_card (hfib r hr)
    have hA : (0 : ℝ) ≤ ‖smoothPartial f y (r : ℝ) ω‖ ^ 2 := by positivity
    have hr0 : (r : ℝ) ≠ 0 := hrR.ne'
    have hr10 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hx0 : x ≠ 0 := hx.ne'
    have hL0 : Real.log y ≠ 0 := hL.ne'
    calc ((s.filter (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r)).card : ℝ)
            * (‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / x)
        ≤ Cs * (x / r - x / ((r : ℝ) + 1)) / Real.log y
            * (‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / x) := by
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Cs / Real.log y * ‖smoothPartial f y (r : ℝ) ω‖ ^ 2
            * (1 / ((r : ℝ) * ((r : ℝ) + 1))) := by
          field_simp
          ring
      _ ≤ Cs / Real.log y * (‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / (r : ℝ) ^ 2) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hA, hrR]
  calc ∑ r ∈ Finset.Icc 1 R,
        ((s.filter (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r)).card : ℝ)
          * (‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / x)
      ≤ ∑ r ∈ Finset.Icc 1 R,
          Cs / Real.log y * (‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / (r : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = Cs / Real.log y
          * ∑ r ∈ Finset.Icc 1 R, ‖smoothPartial f y (r : ℝ) ω‖ ^ 2 / (r : ℝ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Cs / Real.log y
          * (2 * ∫ t in (1 : ℝ)..((R : ℝ) + 1), ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2) := by
        exact mul_le_mul_of_nonneg_left (sum_normSq_div_sq_le y R ω) (by positivity)
    _ = (2 * Cs / Real.log y)
          * ∫ t in (1 : ℝ)..((R : ℝ) + 1), ‖smoothPartial f y t ω‖ ^ 2 / t ^ 2 := by ring

lemma sum_roughTerm_le_ae {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (y : ℕ) {x : ℝ} (hx : 1 ≤ x) {s : Finset ℕ}
    (hs : ∀ m ∈ s, 0 < m ∧ 1 ≤ x / m) :
    ∀ᵐ ω ∂μ, ∑ m ∈ s, roughTerm f y x ω m ≤ x ^ 2 * s.card := by
  have hall : ∀ᵐ ω ∂μ, ∀ m ∈ s, ‖smoothSum f y (x / m) ω‖ ≤ x / m := by
    rw [Filter.eventually_all_finset]
    intro m hm
    exact norm_smoothSum_le hf y (hs m hm).2
  filter_upwards [hall] with ω hω
  calc ∑ m ∈ s, roughTerm f y x ω m ≤ ∑ _m ∈ s, x ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        obtain ⟨hm0, hmx⟩ := hs m hm
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        have hb := hω m hm
        have hnn : (0 : ℝ) ≤ ‖smoothSum f y (x / m) ω‖ := norm_nonneg _
        have hsq : ‖smoothSum f y (x / m) ω‖ ^ 2 ≤ (x / m) ^ 2 :=
          pow_le_pow_left₀ hnn hb 2
        have hxm : x / m ≤ x := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        rw [roughTerm]
        have : (m : ℝ)⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]
          right
          exact hmR
        nlinarith [sq_nonneg (x / m), hsq, hxm, hnn]
    _ = x ^ 2 * s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma integrable_rpow_sum_roughTerm {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) (y : ℕ) {x : ℝ} (hx : 1 ≤ x)
    {s : Finset ℕ} (hs : ∀ m ∈ s, 0 < m ∧ 1 ≤ x / m) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun ω => (∑ m ∈ s, roughTerm f y x ω m) ^ q) μ := by
  have hms : Measurable fun ω => (∑ m ∈ s, roughTerm f y x ω m) ^ q := by
    have h1 : ∀ m : ℕ, Measurable fun ω => roughTerm f y x ω m := by
      intro m
      have := (measurable_smoothSum hf y (x / m)).norm
      unfold roughTerm
      fun_prop
    have h2 : Measurable fun ω => ∑ m ∈ s, roughTerm f y x ω m :=
      Finset.measurable_sum _ fun m _ => h1 m
    fun_prop
  refine (MeasureTheory.memLp_top_of_bound hms.aestronglyMeasurable
    ((x ^ 2 * s.card) ^ q) ?_).integrable le_top
  filter_upwards [sum_roughTerm_le_ae hf y hx hs] with ω hω
  have hnn : (0 : ℝ) ≤ ∑ m ∈ s, roughTerm f y x ω m :=
    Finset.sum_nonneg fun m _ => roughTerm_nonneg _ _ _ _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn q)]
  exact Real.rpow_le_rpow hnn hω hq

omit [MeasurableSpace Ω] in

lemma sum_roughTerm_large_le_Ioi {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hS : ∀ (y : ℕ) (x H : ℝ), 2 ≤ y → 0 < x → 0 < H → (y : ℝ) ≤ H →
      5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ H →
      (roughCount y (x + H) : ℝ) - (roughCount y x : ℝ) ≤ Cs * H / Real.log y)
    {f : Ω → ArithmeticFunction ℂ} {y : ℕ} (hy : 2 ≤ y) {x : ℝ} (hx : 0 < x) {R : ℕ}
    {s : Finset ℕ} (hs0 : ∀ m ∈ s, 0 < m)
    (hmaps : ∀ m ∈ s, ⌊x / (m : ℝ)⌋₊ ∈ Finset.Icc 1 R)
    (hsieveOK : ∀ r ∈ Finset.Icc 1 R, 2 ≤ x / ((r : ℝ) + 1) ∧
      2 ≤ x / r - x / ((r : ℝ) + 1) ∧ (y : ℝ) ≤ x / r - x / ((r : ℝ) + 1) ∧
      5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ x / r - x / ((r : ℝ) + 1))
    (hfib : ∀ r ∈ Finset.Icc 1 R,
      s.filter (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r)
        ⊆ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ⌊x / (m : ℝ)⌋₊ = r})
    (ω : Ω)
    (hint : IntegrableOn (fun u : ℝ => ‖smoothPartial f y u ω‖ ^ 2 / u ^ 2) (Ioi (0 : ℝ))) :
    ∑ m ∈ s, roughTerm f y x ω m
      ≤ (2 * Cs / Real.log y) * ∫ u in Ioi (0 : ℝ), ‖smoothPartial f y u ω‖ ^ 2 / u ^ 2 := by
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hL : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  refine le_trans (sum_roughTerm_large_le hCs hS hy hx hs0 hmaps hsieveOK hfib ω) ?_
  exact mul_le_mul_of_nonneg_left (integral_unit_le_integral_Ioi y R ω hint) (by positivity)

lemma integral_Ioi_eq_eulerLineIntegral {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) {y : ℕ} (hy : 2 ≤ y)
    (hdir : ∀ᵐ ω ∂μ, ∀ z : ℂ, 0 < z.re →
      dirichletSeries (smoothCoeff f y ω) z = randomEulerProduct f (y + 1) z ω)
    :
    ∀ᵐ ω ∂μ, (∫ u in Ioi (0 : ℝ), ‖smoothPartial f y u ω‖ ^ 2 / u ^ 2)
      = (2 * π)⁻¹ * Real.log y * eulerLineIntegral f (y : ℝ) ω := by
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hL : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  filter_upwards [integral_normSq_smoothPartial_eq hf y, hdir] with ω h1 h2
  have hcongr : ∀ t : ℝ,
      ‖dirichletSeries (smoothCoeff f y ω) (1 / 2 + t * Complex.I)
          / (1 / 2 + t * Complex.I)‖ ^ 2
        = ‖randomEulerProduct f (y + 1) (1 / 2 + t * Complex.I) ω
            / (1 / 2 + t * Complex.I)‖ ^ 2 := by
    intro t
    rw [h2 _ (by simp)]
  rw [h1.2]
  simp_rw [hcongr]
  rw [eulerLineIntegral, Nat.floor_natCast,
    show (((1 / 2 : ℝ) : ℂ)) = 1 / 2 by push_cast; ring]
  
  generalize (∫ t : ℝ, ‖randomEulerProduct f (y + 1) (1 / 2 + (t : ℂ) * Complex.I) ω
    / (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) = I
  field_simp

lemma sum_roughTerm_large_le_euler {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hS : ∀ (y : ℕ) (x H : ℝ), 2 ≤ y → 0 < x → 0 < H → (y : ℝ) ≤ H →
      5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ H →
      (roughCount y (x + H) : ℝ) - (roughCount y x : ℝ) ≤ Cs * H / Real.log y)
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsBoundedRMF f μ)
    {y : ℕ} (hy : 2 ≤ y)
    (hdir : ∀ᵐ ω ∂μ, ∀ z : ℂ, 0 < z.re →
      dirichletSeries (smoothCoeff f y ω) z = randomEulerProduct f (y + 1) z ω)
    {x : ℝ} (hx : 0 < x) {R : ℕ} {s : Finset ℕ}
    (hs0 : ∀ m ∈ s, 0 < m) (hmaps : ∀ m ∈ s, ⌊x / (m : ℝ)⌋₊ ∈ Finset.Icc 1 R)
    (hsieveOK : ∀ r ∈ Finset.Icc 1 R, 2 ≤ x / ((r : ℝ) + 1) ∧
      2 ≤ x / r - x / ((r : ℝ) + 1) ∧ (y : ℝ) ≤ x / r - x / ((r : ℝ) + 1) ∧
      5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ x / r - x / ((r : ℝ) + 1))
    (hfib : ∀ r ∈ Finset.Icc 1 R,
      s.filter (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r)
        ⊆ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ⌊x / (m : ℝ)⌋₊ = r}) :
    ∀ᵐ ω ∂μ, ∑ m ∈ s, roughTerm f y x ω m
      ≤ (Cs / π) * eulerLineIntegral f (y : ℝ) ω := by
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hL : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  filter_upwards [integral_normSq_smoothPartial_eq hf y,
    integral_Ioi_eq_eulerLineIntegral hf hy hdir] with ω h1 h2
  have hchain := sum_roughTerm_large_le_Ioi hCs hS hy hx hs0 hmaps hsieveOK hfib ω h1.1
  rw [h2] at hchain
  refine hchain.trans (le_of_eq ?_)
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp

lemma integral_rpow_sum_small_le {A cR CR : ℝ}
    (hR : ∀ (y : ℕ) (x : ℝ), 2 ≤ y → 2 ≤ x →
      (smoothCount y x : ℝ)
        ≤ CR * x * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y))
    (hCR : 0 ≤ CR) {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hf : IsSteinhausRMF f μ) {y : ℕ} (hy : 2 ≤ y) {x q : ℝ} (hx : 1 ≤ x)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {N : ℕ} {s : Finset ℕ} (hsub : s ⊆ Finset.Icc 1 N)
    (hsm : ∀ m ∈ s, 0 < m ∧ 2 ≤ x / m)
    (hβ0 : 0 < cR / Real.log y) (hβ1 : cR / Real.log y ≤ 1) :
    ∫ ω, (∑ m ∈ s, roughTerm f y x ω m) ^ q ∂μ
      ≤ (CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
          * (1 + (N : ℝ) ^ (cR / Real.log y) / (cR / Real.log y))) ^ q := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hsm1 : ∀ m ∈ s, 0 < m ∧ 1 ≤ x / m := fun m hm => ⟨(hsm m hm).1, by linarith [(hsm m hm).2]⟩
  have hnn : ∀ᵐ ω ∂μ, (∑ m ∈ s, roughTerm f y x ω m) ∈ Set.Ici (0 : ℝ) :=
    Filter.Eventually.of_forall fun ω =>
      Set.mem_Ici.2 (Finset.sum_nonneg fun m _ => roughTerm_nonneg _ _ _ _ _)
  have hint : Integrable (fun ω => ∑ m ∈ s, roughTerm f y x ω m) μ :=
    integrable_finsetSum _ fun m hm => integrable_roughTerm hf.isBoundedRMF y (hsm1 m hm).2
  have hintq := integrable_rpow_sum_roughTerm hf.isBoundedRMF y hx hsm1 hq0
  calc ∫ ω, (∑ m ∈ s, roughTerm f y x ω m) ^ q ∂μ
      ≤ (∫ ω, ∑ m ∈ s, roughTerm f y x ω m ∂μ) ^ q :=
        integral_rpow_le_rpow_integral hq0 hq1 hnn hint hintq
    _ = (∑ m ∈ s, (smoothCount y (x / m) : ℝ) / x) ^ q := by
        rw [integral_sum_roughTerm hf y hx0 hsm1]
    _ ≤ (CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
          * (1 + (N : ℝ) ^ (cR / Real.log y) / (cR / Real.log y))) ^ q := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun m hm => ?_)
          (sum_smoothCount_div_le hR hCR hy hx0 hsub hsm hβ0 hβ1) hq0
        positivity

lemma rough_mem_facts {x : ℝ} (hx : 1 ≤ x) {P : ℕ → Prop} [DecidablePred P]
    {m : ℕ} (hm : m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | P m}) : 0 < m ∧ 1 ≤ x / m := by
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1.1
  refine ⟨hm.1.1, ?_⟩
  have h1 : (m : ℝ) ≤ x :=
    le_trans (by exact_mod_cast hm.1.2) (Nat.floor_le (by linarith))
  rw [le_div_iff₀ hm0]
  linarith

lemma integral_rpow_split {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) (y : ℕ) {x q : ℝ} (hx : 1 ≤ x)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) :
    ∫ ω, (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m}, roughTerm f y x ω m) ^ q ∂μ
      ≤ (∫ ω, (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ m ≤ N},
            roughTerm f y x ω m) ^ q ∂μ)
        + ∫ ω, (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ¬ m ≤ N},
            roughTerm f y x ω m) ^ q ∂μ := by
  have hA := integrable_rpow_sum_roughTerm hf y hx
    (fun m hm => rough_mem_facts (P := fun m => IsRough y m) hx hm) hq0
  have hS := integrable_rpow_sum_roughTerm hf y hx
    (fun m hm => rough_mem_facts (P := fun m => IsRough y m ∧ m ≤ N) hx hm) hq0
  have hL := integrable_rpow_sum_roughTerm hf y hx
    (fun m hm => rough_mem_facts (P := fun m => IsRough y m ∧ ¬ m ≤ N) hx hm) hq0
  rw [← integral_add hS hL]
  exact integral_mono hA (hS.add hL) fun ω => rpow_rough_sum_le_add hq0 hq1 N ω

theorem reduction_core {A cR CR Cs : ℝ}
    (hR : ∀ (y : ℕ) (x : ℝ), 2 ≤ y → 2 ≤ x →
      (smoothCount y x : ℝ)
        ≤ CR * x * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y))
    (hCR : 0 ≤ CR)
    (hS : ∀ (y : ℕ) (x H : ℝ), 2 ≤ y → 0 < x → 0 < H → (y : ℝ) ≤ H →
      5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ H →
      (roughCount y (x + H) : ℝ) - (roughCount y x : ℝ) ≤ Cs * H / Real.log y)
    (hCs : 0 ≤ Cs)
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsSteinhausRMF f μ)
    {y : ℕ} (hy : 2 ≤ y) {x q : ℝ} (hx : 1 ≤ x) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {N R : ℕ}
    (hsmall2 : ∀ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ m ≤ N}, 2 ≤ x / m)
    (hsmallsub : {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ m ≤ N} ⊆ Finset.Icc 1 N)
    (hmaps : ∀ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ¬ m ≤ N},
      ⌊x / (m : ℝ)⌋₊ ∈ Finset.Icc 1 R)
    (hsieveOK : ∀ r ∈ Finset.Icc 1 R, 2 ≤ x / ((r : ℝ) + 1) ∧
      2 ≤ x / r - x / ((r : ℝ) + 1) ∧ (y : ℝ) ≤ x / r - x / ((r : ℝ) + 1) ∧
      5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ x / r - x / ((r : ℝ) + 1))
    (hfib : ∀ r ∈ Finset.Icc 1 R,
      {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ¬ m ≤ N}.filter
          (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r)
        ⊆ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ⌊x / (m : ℝ)⌋₊ = r})
    (hβ0 : 0 < cR / Real.log y) (hβ1 : cR / Real.log y ≤ 1) :
    ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
      ≤ (CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
            * (1 + (N : ℝ) ^ (cR / Real.log y) / (cR / Real.log y))) ^ q
        + (Cs / π) ^ q * ∫ ω, eulerLineIntegral f (y : ℝ) ω ^ q ∂μ := by
  obtain ⟨X, hX, hfX⟩ := hf.exists_primeValues
  haveI : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hfr : IsSteinhausRMF f μ := isSteinhausRMF_iff_exists.2 ⟨X, hX, hfX⟩
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hx0 : (0 : ℝ) < x := by linarith
  have hCsπ : (0 : ℝ) ≤ Cs / π := by positivity
  
  have hlarge : ∫ ω, (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ¬ m ≤ N},
        roughTerm f y x ω m) ^ q ∂μ
      ≤ (Cs / π) ^ q * ∫ ω, eulerLineIntegral f (y : ℝ) ω ^ q ∂μ := by
    have hfun : (fun ω => ((Cs / π) * eulerLineIntegral f (y : ℝ) ω) ^ q)
        = fun ω => (Cs / π) ^ q * eulerLineIntegral f (y : ℝ) ω ^ q := by
      funext ω
      exact Real.mul_rpow hCsπ (eulerLineIntegral_nonneg hyR ω)
    have hint : Integrable (fun ω => ((Cs / π) * eulerLineIntegral f (y : ℝ) ω) ^ q) μ := by
      rw [hfun]
      exact (integrable_eulerLineIntegral_rpow hfr (y := (y : ℝ)) hyR hq0).const_mul _
    have hbd := sum_roughTerm_large_le_euler hCs hS hfr.isBoundedRMF hy
      (dirichletSeries_smoothCoeff_eq hfr y) hx0
      (fun m hm => (rough_mem_facts (P := fun m => IsRough y m ∧ ¬ m ≤ N) hx hm).1)
      hmaps hsieveOK hfib
    calc ∫ ω, (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ¬ m ≤ N},
            roughTerm f y x ω m) ^ q ∂μ
        ≤ ∫ ω, ((Cs / π) * eulerLineIntegral f (y : ℝ) ω) ^ q ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
            Real.rpow_nonneg (Finset.sum_nonneg fun m _ => roughTerm_nonneg _ _ _ _ _) q)
            hint ?_
          filter_upwards [hbd] with ω hω
          exact Real.rpow_le_rpow
            (Finset.sum_nonneg fun m _ => roughTerm_nonneg _ _ _ _ _) hω hq0
      _ = (Cs / π) ^ q * ∫ ω, eulerLineIntegral f (y : ℝ) ω ^ q ∂μ := by
          rw [hfun, integral_const_mul]
  calc ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
      ≤ ∫ ω, (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m},
          roughTerm f y x ω m) ^ q ∂μ :=
        integral_rpow_le_integral_rough_sum hX hfX (y := y) hx hq0 hq1
    _ ≤ (∫ ω, (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ m ≤ N},
            roughTerm f y x ω m) ^ q ∂μ)
          + ∫ ω, (∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ¬ m ≤ N},
            roughTerm f y x ω m) ^ q ∂μ :=
        integral_rpow_split hfr.isBoundedRMF y hx hq0 hq1 N
    _ ≤ (CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
            * (1 + (N : ℝ) ^ (cR / Real.log y) / (cR / Real.log y))) ^ q
          + (Cs / π) ^ q * ∫ ω, eulerLineIntegral f (y : ℝ) ω ^ q ∂μ :=
        by exact add_le_add (integral_rpow_sum_small_le hR hCR hfr hy hx hq0 hq1 hsmallsub
          (fun m hm => ⟨(rough_mem_facts (P := fun m => IsRough y m ∧ m ≤ N) hx hm).1,
            hsmall2 m hm⟩) hβ0 hβ1) hlarge

lemma sieve_conditions {x y : ℝ} (hx : 64 ≤ x) (hy2 : 2 ≤ y) (hyx : 2 * y ≤ Real.sqrt x)
    (habs : 5 * y * (1 + Real.log y) ^ 3 * Real.log y ≤ Real.sqrt x / 2)
    {r : ℕ} (hr1 : 1 ≤ r) (hrs : (r : ℝ) ≤ x ^ (1 / 4 : ℝ)) :
    2 ≤ x / ((r : ℝ) + 1) ∧ 2 ≤ x / r - x / ((r : ℝ) + 1)
      ∧ y ≤ x / r - x / ((r : ℝ) + 1)
      ∧ 5 * y * (1 + Real.log y) ^ 3 * Real.log y ≤ x / r - x / ((r : ℝ) + 1) := by
  have hx0 : (0 : ℝ) < x := by linarith
  set s : ℝ := x ^ (1 / 4 : ℝ) with hsdef
  have hs0 : (0 : ℝ) < s := Real.rpow_pos_of_pos hx0 _
  have hs4 : s ^ 4 = x := by
    rw [hsdef, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx0.le]
    norm_num
  have hs2 : s ^ 2 = Real.sqrt x := by
    rw [← hs4, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sqrt_sq (by positivity)]
  have hsge : (2 : ℝ) ≤ s := by nlinarith [hs4, hs0, hx]
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hdiff : x / r - x / ((r : ℝ) + 1) = x / ((r : ℝ) * ((r : ℝ) + 1)) := by
    field_simp
    ring
  have hys2 : y ≤ s ^ 2 / 2 := by
    rw [hs2]
    linarith
  have hrs1 : (r : ℝ) + 1 ≤ s + 1 := by linarith
  have hprod : (r : ℝ) * ((r : ℝ) + 1) ≤ s * (s + 1) :=
    mul_le_mul hrs hrs1 (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hr1pos, ← hs4]
    nlinarith [hrs1, hsge, hs0]
  · rw [hdiff, le_div_iff₀ (by positivity), ← hs4]
    nlinarith [hprod, hsge, hs0]
  · rw [hdiff, le_div_iff₀ (by positivity), ← hs4]
    have h1 : y * ((r : ℝ) * ((r : ℝ) + 1)) ≤ s ^ 2 / 2 * (s * (s + 1)) :=
      mul_le_mul hys2 hprod (by positivity) (by positivity)
    nlinarith [h1, hsge, hs0]
  · refine le_trans habs ?_
    rw [hdiff, le_div_iff₀ (by positivity)]
    have h1 : Real.sqrt x / 2 * ((r : ℝ) * ((r : ℝ) + 1)) ≤ s ^ 2 / 2 * (s * (s + 1)) :=
      mul_le_mul (le_of_eq (by rw [hs2])) hprod (by positivity) (by positivity)
    nlinarith [h1, hsge, hs0, hs4]

lemma rpow_three_quarter_mul_quarter {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
  rw [← Real.rpow_add' hx (by norm_num)]
  norm_num

lemma two_le_rpow_quarter {x : ℝ} (hx : 16 ≤ x) : 2 ≤ x ^ (1 / 4 : ℝ) := by
  have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := h16.symm
    _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)

lemma two_le_div_of_le_split {x : ℝ} (hx : 16 ≤ x) {m : ℕ} (hm0 : 0 < m)
    (hm : m ≤ ⌊x ^ (3 / 4 : ℝ)⌋₊) : 2 ≤ x / m := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hq0 : (0 : ℝ) < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmle : (m : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
    le_trans (by exact_mod_cast hm) (Nat.floor_le hq0.le)
  rw [le_div_iff₀ hmR]
  calc (2 : ℝ) * m ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
        exact mul_le_mul (two_le_rpow_quarter hx) hmle hmR.le (by positivity)
    _ = x := by rw [mul_comm, rpow_three_quarter_mul_quarter hx0.le]

lemma floor_div_mem_of_split {x : ℝ} (hx : 16 ≤ x) {m : ℕ} (hm0 : 0 < m)
    (hmx : 1 ≤ x / m) (hm : ¬ m ≤ ⌊x ^ (3 / 4 : ℝ)⌋₊) :
    ⌊x / (m : ℝ)⌋₊ ∈ Finset.Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hq0 : (0 : ℝ) < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [Finset.mem_Icc]
  refine ⟨Nat.le_floor (by exact_mod_cast hmx), ?_⟩
  
  have hgt : x ^ (3 / 4 : ℝ) < m := by
    have := Nat.lt_floor_add_one (x ^ (3 / 4 : ℝ))
    have hle : ⌊x ^ (3 / 4 : ℝ)⌋₊ + 1 ≤ m := by omega
    calc x ^ (3 / 4 : ℝ) < (⌊x ^ (3 / 4 : ℝ)⌋₊ : ℝ) + 1 := this
      _ ≤ (m : ℝ) := by exact_mod_cast hle
  have hdiv : x / m ≤ x ^ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ hmR]
    calc x = x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
          rw [mul_comm, rpow_three_quarter_mul_quarter hx0.le]
      _ ≤ x ^ (1 / 4 : ℝ) * m := by
          exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
  exact Nat.floor_le_floor hdiv

lemma rankin_term_le {A cR CR : ℝ} (hcR : 0 < cR) (hCR : 0 < CR)
    {x : ℝ} (hx : 16 ≤ x) {y : ℕ} (hy : Real.exp 1 ≤ (y : ℝ)) :
    CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
        * (1 + (⌊x ^ (3 / 4 : ℝ)⌋₊ : ℝ) ^ (cR / Real.log y) / (cR / Real.log y))
      ≤ (CR + CR / cR) * Real.log y ^ (A + 1)
          * Real.exp (-(cR / 4) * Real.log x / Real.log y) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : (0 : ℝ) < (y : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hLy : (1 : ℝ) ≤ Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hy
  have hLy0 : (0 : ℝ) < Real.log y := by linarith
  have hLy0' : Real.log y ≠ 0 := hLy0.ne'
  have hcR' : cR ≠ 0 := hcR.ne'
  have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hβ : (0 : ℝ) < cR / Real.log y := by positivity
  have hq0 : (0 : ℝ) < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hexp : Real.exp (-cR * Real.log x / Real.log y)
      * Real.exp (3 * cR / 4 * (Real.log x / Real.log y))
      = Real.exp (-(cR / 4) * Real.log x / Real.log y) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hNle : ((⌊x ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ^ (cR / Real.log y)
      ≤ Real.exp (3 * cR / 4 * (Real.log x / Real.log y)) := by
    calc ((⌊x ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ^ (cR / Real.log y)
        ≤ (x ^ (3 / 4 : ℝ)) ^ (cR / Real.log y) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hq0.le) hβ.le
      _ = Real.exp (3 * cR / 4 * (Real.log x / Real.log y)) := by
          rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]
          congr 1
          field_simp
  have hmono : Real.exp (-cR * Real.log x / Real.log y)
      ≤ Real.exp (-(cR / 4) * Real.log x / Real.log y) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ hLy0 hLy0]
    nlinarith [mul_pos hlx hLy0, hcR]
  have hpow : Real.log y ^ A ≤ Real.log y ^ (A + 1) :=
    Real.rpow_le_rpow_of_exponent_le hLy (by linarith)
  have hApos : (0 : ℝ) < Real.log y ^ A := Real.rpow_pos_of_pos hLy0 _
  rw [mul_add, mul_one]
  have hterm1 : CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
      ≤ CR * Real.log y ^ (A + 1) * Real.exp (-(cR / 4) * Real.log x / Real.log y) := by
    gcongr
  have hterm2 : CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
        * (((⌊x ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ^ (cR / Real.log y) / (cR / Real.log y))
      ≤ CR / cR * Real.log y ^ (A + 1)
          * Real.exp (-(cR / 4) * Real.log x / Real.log y) := by
    have hstep : CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
          * (((⌊x ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ^ (cR / Real.log y) / (cR / Real.log y))
        ≤ CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
          * (Real.exp (3 * cR / 4 * (Real.log x / Real.log y)) / (cR / Real.log y)) := by
      gcongr
    refine hstep.trans (le_of_eq ?_)
    rw [Real.rpow_add hLy0, Real.rpow_one, ← hexp]
    field_simp
  linarith

theorem reduction_upper_of_core {P : (Ω → ArithmeticFunction ℂ) → Measure Ω → Prop}
    (Hcore :
  ∀ {A cR CR Cs : ℝ}
      (_ : ∀ (y : ℕ) (x : ℝ), 2 ≤ y → 2 ≤ x →
        (smoothCount y x : ℝ)
          ≤ CR * x * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y))
      (_ : 0 ≤ CR)
      (_ : ∀ (y : ℕ) (x H : ℝ), 2 ≤ y → 0 < x → 0 < H → (y : ℝ) ≤ H →
        5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ H →
        (roughCount y (x + H) : ℝ) - (roughCount y x : ℝ) ≤ Cs * H / Real.log y)
      (_ : 0 ≤ Cs)
      {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (_ : P f μ)
      {y : ℕ} (_ : 2 ≤ y) {x q : ℝ} (_ : 1 ≤ x) (_ : 0 ≤ q) (_ : q ≤ 1) {N R : ℕ}
      (_ : ∀ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ m ≤ N}, 2 ≤ x / m)
      (_ : {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ m ≤ N} ⊆ Finset.Icc 1 N)
      (_ : ∀ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ¬ m ≤ N},
        ⌊x / (m : ℝ)⌋₊ ∈ Finset.Icc 1 R)
      (_ : ∀ r ∈ Finset.Icc 1 R, 2 ≤ x / ((r : ℝ) + 1) ∧
        2 ≤ x / r - x / ((r : ℝ) + 1) ∧ (y : ℝ) ≤ x / r - x / ((r : ℝ) + 1) ∧
        5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ x / r - x / ((r : ℝ) + 1))
      (_ : ∀ r ∈ Finset.Icc 1 R,
        {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ¬ m ≤ N}.filter
            (fun m : ℕ => ⌊x / (m : ℝ)⌋₊ = r)
          ⊆ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m ∧ ⌊x / (m : ℝ)⌋₊ = r})
      (_ : 0 < cR / Real.log y) (_ : cR / Real.log y ≤ 1),
      ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
        ≤ (CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
              * (1 + (N : ℝ) ^ (cR / Real.log y) / (cR / Real.log y))) ^ q
          + (Cs / π) ^ q * ∫ ω, eulerLineIntegral f (y : ℝ) ω ^ q ∂μ) :
    ∃ (C K c : ℝ) (y₀ : ℕ), 0 < C ∧ 0 ≤ K ∧ 0 < c ∧ 2 ≤ y₀ ∧
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), P f μ →
        ∀ (x : ℝ) (y : ℕ) (q : ℝ), y₀ ≤ y →
          5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ Real.sqrt x / 2 → 0 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * ∫ ω, eulerLineIntegral f (y : ℝ) ω ^ q ∂μ
              + C * (Real.log y ^ K * Real.exp (-c * Real.log x / Real.log y)) ^ q := by
  obtain ⟨A, cR, CR, hA, hcR, hCR, hRank⟩ := exists_smoothCount_le
  obtain ⟨Cs, hCs, hSieve⟩ := exists_roughCount_sub_le
  refine ⟨max 1 (max (CR + CR / cR) (Cs / π)), A + 1, cR / 4, max 4 ⌈Real.exp cR⌉₊,
    lt_of_lt_of_le one_pos (le_max_left _ _), by linarith, by positivity,
    le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro f μ hf x y q hy0 habs hq0 hq1
  have hy4 : 4 ≤ y := le_trans (le_max_left _ _) hy0
  have hyR : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy4
  have hy2N : 2 ≤ y := by omega
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by linarith
  have hexp1 : Real.exp 1 ≤ (y : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hLy1 : (1 : ℝ) ≤ Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hexp1

  have hcube : (8 : ℝ) ≤ (1 + Real.log y) ^ 3 * Real.log y := by
    have h2 : (2 : ℝ) ≤ 1 + Real.log y := by linarith
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 3) hLy1
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ (1 + Real.log y) ^ 3)
    norm_num at h
    linarith
  have hyx : 2 * (y : ℝ) ≤ Real.sqrt x := by
    have h := mul_le_mul_of_nonneg_left hcube (show (0 : ℝ) ≤ 5 * (y : ℝ) by linarith)
    linarith [habs, h]
  have hexpc : Real.exp cR ≤ (y : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right 4 _) hy0)
  have hLy : cR ≤ Real.log y := by
    rw [← Real.log_exp cR]
    exact Real.log_le_log (Real.exp_pos _) hexpc
  have hLy0 : (0 : ℝ) < Real.log y := lt_of_lt_of_le hcR hLy
  have hx64 : (64 : ℝ) ≤ x := by
    have h8 : (8 : ℝ) ≤ Real.sqrt x := by linarith
    have hx0 : (0 : ℝ) ≤ x := by
      by_contra hneg
      push Not at hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at h8
      linarith
    nlinarith [Real.sq_sqrt hx0, Real.sqrt_nonneg x]
  have hx16 : (16 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hβ0 : (0 : ℝ) < cR / Real.log y := by positivity
  have hβ1 : cR / Real.log y ≤ 1 := (div_le_one hLy0).2 hLy
  have hcore := Hcore hRank hCR.le hSieve hCs.le hf hy2N hx1 hq0 hq1
    (N := ⌊x ^ (3 / 4 : ℝ)⌋₊) (R := ⌊x ^ (1 / 4 : ℝ)⌋₊)
    (fun m hm => two_le_div_of_le_split hx16
      (rough_mem_facts (P := fun m => IsRough y m ∧ m ≤ ⌊x ^ (3 / 4 : ℝ)⌋₊) hx1 hm).1
      (by rw [Finset.mem_filter] at hm; exact hm.2.2))
    (by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_Icc]
      exact ⟨hm.1.1, hm.2.2⟩)
    (fun m hm => floor_div_mem_of_split hx16
      (rough_mem_facts (P := fun m => IsRough y m ∧ ¬ m ≤ ⌊x ^ (3 / 4 : ℝ)⌋₊) hx1 hm).1
      (rough_mem_facts (P := fun m => IsRough y m ∧ ¬ m ≤ ⌊x ^ (3 / 4 : ℝ)⌋₊) hx1 hm).2
      (by rw [Finset.mem_filter] at hm; exact hm.2.2))
    (fun r hr => by
      rw [Finset.mem_Icc] at hr
      exact sieve_conditions hx64 hy2 hyx habs hr.1
        (le_trans (by exact_mod_cast hr.2)
          (Nat.floor_le (Real.rpow_pos_of_pos (by linarith) _).le)))
    (fun r _ m hm => by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm.1.1.1, hm.1.1.2⟩, hm.1.2.1, hm.2⟩)
    hβ0 hβ1
  
  set Z : ℝ := Real.log y ^ (A + 1) * Real.exp (-(cR / 4) * Real.log x / Real.log y) with hZ
  have hZ0 : (0 : ℝ) < Z := by
    rw [hZ]
    exact mul_pos (Real.rpow_pos_of_pos hLy0 _) (Real.exp_pos _)
  have hRT0 : (0 : ℝ) ≤ CR * Real.log y ^ A
      * Real.exp (-cR * Real.log x / Real.log y)
      * (1 + (⌊x ^ (3 / 4 : ℝ)⌋₊ : ℝ) ^ (cR / Real.log y) / (cR / Real.log y)) := by
    have h1 : (0 : ℝ) < Real.log y ^ A := Real.rpow_pos_of_pos hLy0 _
    have h2 : (0 : ℝ) ≤ (⌊x ^ (3 / 4 : ℝ)⌋₊ : ℝ) ^ (cR / Real.log y) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  have hEint : (0 : ℝ) ≤ ∫ ω, eulerLineIntegral f (y : ℝ) ω ^ q ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (eulerLineIntegral_nonneg hy2 ω) _
  have hsmallq : (CR * Real.log y ^ A * Real.exp (-cR * Real.log x / Real.log y)
      * (1 + (⌊x ^ (3 / 4 : ℝ)⌋₊ : ℝ) ^ (cR / Real.log y) / (cR / Real.log y))) ^ q
      ≤ max 1 (max (CR + CR / cR) (Cs / π)) * Z ^ q := by
    have hrk := rankin_term_le (A := A) hcR hCR hx16 (y := y) hexp1
    calc _ ≤ ((CR + CR / cR) * Z) ^ q := by
          refine Real.rpow_le_rpow hRT0 ?_ hq0
          rw [hZ]
          linarith [hrk]
      _ = (CR + CR / cR) ^ q * Z ^ q := Real.mul_rpow (by positivity) hZ0.le
      _ ≤ max 1 (max (CR + CR / cR) (Cs / π)) * Z ^ q := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hZ0.le _)
          exact le_trans (rpow_le_max_one (by positivity) hq0 hq1)
            (max_le_max_left 1 (le_max_left _ _))
  have hlargeq : (Cs / π) ^ q * ∫ ω, eulerLineIntegral f (y : ℝ) ω ^ q ∂μ
      ≤ max 1 (max (CR + CR / cR) (Cs / π)) * ∫ ω, eulerLineIntegral f (y : ℝ) ω ^ q ∂μ := by
    refine mul_le_mul_of_nonneg_right ?_ hEint
    exact le_trans (rpow_le_max_one (by positivity) hq0 hq1)
      (max_le_max_left 1 (le_max_right _ _))
  linarith

end RMF
end HarperUnit80

/- Source: RMF.Reduction.Smoothing -/
section HarperUnit81
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

lemma normSq_sub_min_le_normSq_add (a b : ℂ) :
    1 / 4 * ‖a‖ ^ 2 - min (‖b‖ ^ 2) (1 / 4 * ‖a‖ ^ 2) ≤ ‖a + b‖ ^ 2 := by
  rcases le_or_gt (1 / 4 * ‖a‖ ^ 2) (‖b‖ ^ 2) with h | h
  · rw [min_eq_right h, sub_self]
    positivity
  · rw [min_eq_left h.le]
    have h1 : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
      have h2 := norm_add_le (a + b) (-b)
      simpa using h2
    have hb : ‖b‖ < ‖a‖ / 2 := by
      nlinarith [norm_nonneg a, norm_nonneg b]
    nlinarith [h1, hb, norm_nonneg a, norm_nonneg b, norm_nonneg (a + b)]

lemma window_length {p X : ℝ} (hp : 0 < p) (hX : 0 < X) :
    p * (1 + 1 / X) - p = p / X := by
  field_simp
  ring

lemma setIntegral_const_window {A : ℝ} {p X : ℝ} (hp : 0 < p) (hX : 0 < X) :
    X / p * ∫ _t in Set.Ioc p (p * (1 + 1 / X)), A = A := by
  have hle : p ≤ p * (1 + 1 / X) := by
    have : (0 : ℝ) ≤ p * (1 / X) := by positivity
    nlinarith
  have hmax : max (p / X) 0 = p / X := max_eq_left (by positivity)
  rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, window_length hp hX, hmax]
  field_simp

omit [MeasurableSpace Ω] in

lemma norm_randomSum_le_of_le (f : Ω → ArithmeticFunction ℂ) {t b : ℝ} (htb : t ≤ b) (ω : Ω) :
    ‖randomSum f t ω‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, ‖f ω n‖ := by
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · exact Finset.Icc_subset_Icc_right (Nat.floor_mono htb)
  · exact fun n _ _ => norm_nonneg _

omit [MeasurableSpace Ω] in

lemma measurable_randomSum_div (f : Ω → ArithmeticFunction ℂ) (x : ℝ) (ω : Ω) :
    Measurable fun t : ℝ => randomSum f (x / t) ω := by
  unfold randomSum
  exact (measurable_from_top (f := fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f ω n)).comp
    (Nat.measurable_floor.comp (measurable_const.div measurable_id))

noncomputable def discrepancy (f : Ω → ArithmeticFunction ℂ) (x p : ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  min (‖randomSum f (x / p) ω - randomSum f (x / t) ω‖ ^ 2)
    (1 / 4 * ‖randomSum f (x / t) ω‖ ^ 2)

omit [MeasurableSpace Ω] in

lemma discrepancy_nonneg (f : Ω → ArithmeticFunction ℂ) (x p : ℝ) (ω : Ω) (t : ℝ) :
    0 ≤ discrepancy f x p ω t :=
  le_min (by positivity) (by positivity)

omit [MeasurableSpace Ω] in

lemma discrepancy_le_block (f : Ω → ArithmeticFunction ℂ) (x p : ℝ) (ω : Ω) (t : ℝ) :
    discrepancy f x p ω t ≤ ‖randomSum f (x / p) ω - randomSum f (x / t) ω‖ ^ 2 :=
  min_le_left _ _

omit [MeasurableSpace Ω] in

lemma discrepancy_le_quarter (f : Ω → ArithmeticFunction ℂ) (x p : ℝ) (ω : Ω) (t : ℝ) :
    discrepancy f x p ω t ≤ 1 / 4 * ‖randomSum f (x / t) ω‖ ^ 2 :=
  min_le_right _ _

omit [MeasurableSpace Ω] in

theorem smoothing_bound {f : Ω → ArithmeticFunction ℂ} {x X p : ℝ} (hx : 0 ≤ x) (hX : 0 < X)
    (hp : 0 < p) (ω : Ω) :
    1 / 4 * (X / p * ∫ t in Set.Ioc p (p * (1 + 1 / X)), ‖randomSum f (x / t) ω‖ ^ 2)
        - X / p * ∫ t in Set.Ioc p (p * (1 + 1 / X)), discrepancy f x p ω t
      ≤ ‖randomSum f (x / p) ω‖ ^ 2 := by
  simp only [discrepancy]
  have hle : p ≤ p * (1 + 1 / X) := by
    have h : (0 : ℝ) ≤ p * (1 / X) := by positivity
    nlinarith
  have hXp : (0 : ℝ) < X / p := by positivity
  set K : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x / p⌋₊, ‖f ω n‖ with hKdef
  have hK0 : (0 : ℝ) ≤ K := Finset.sum_nonneg fun n _ => norm_nonneg _
  
  have hbound : ∀ t ∈ Set.Ioc p (p * (1 + 1 / X)), ‖randomSum f (x / t) ω‖ ≤ K := by
    intro t ht
    have hdiv : x / t ≤ x / p := by
      gcongr
      exact ht.1.le
    exact norm_randomSum_le_of_le f hdiv ω
  
  have hm1 : Measurable fun t : ℝ => ‖randomSum f (x / t) ω‖ ^ 2 :=
    ((measurable_randomSum_div f x ω).norm).pow_const 2
  have hm2 : Measurable fun t : ℝ =>
      min (‖randomSum f (x / p) ω - randomSum f (x / t) ω‖ ^ 2)
        (1 / 4 * ‖randomSum f (x / t) ω‖ ^ 2) :=
    (((measurable_const.sub (measurable_randomSum_div f x ω)).norm).pow_const 2).min
      (hm1.const_mul _)
  
  have hI1 : IntegrableOn (fun t : ℝ => ‖randomSum f (x / t) ω‖ ^ 2)
      (Set.Ioc p (p * (1 + 1 / X))) := by
    refine Measure.integrableOn_of_bounded (M := K ^ 2) measure_Ioc_lt_top.ne
      hm1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound t ht) 2
  have hI2 : IntegrableOn (fun t : ℝ =>
      min (‖randomSum f (x / p) ω - randomSum f (x / t) ω‖ ^ 2)
        (1 / 4 * ‖randomSum f (x / t) ω‖ ^ 2)) (Set.Ioc p (p * (1 + 1 / X))) := by
    refine Measure.integrableOn_of_bounded (M := 1 / 4 * K ^ 2) measure_Ioc_lt_top.ne
      hm2.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnn : (0 : ℝ) ≤ min (‖randomSum f (x / p) ω - randomSum f (x / t) ω‖ ^ 2)
        (1 / 4 * ‖randomSum f (x / t) ω‖ ^ 2) := le_min (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    refine le_trans (min_le_right _ _) ?_
    have := pow_le_pow_left₀ (norm_nonneg (randomSum f (x / t) ω)) (hbound t ht) 2
    linarith
  
  have hpt : ∀ t ∈ Set.Ioc p (p * (1 + 1 / X)),
      1 / 4 * ‖randomSum f (x / t) ω‖ ^ 2
        - min (‖randomSum f (x / p) ω - randomSum f (x / t) ω‖ ^ 2)
            (1 / 4 * ‖randomSum f (x / t) ω‖ ^ 2)
      ≤ ‖randomSum f (x / p) ω‖ ^ 2 := by
    intro t _
    have h := normSq_sub_min_le_normSq_add (randomSum f (x / t) ω)
      (randomSum f (x / p) ω - randomSum f (x / t) ω)
    rwa [add_sub_cancel] at h
  
  have hmono := setIntegral_mono_on ((hI1.const_mul (1 / 4)).sub hI2)
    (integrableOn_const (by simp)) measurableSet_Ioc hpt
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub (hI1.const_mul (1 / 4)) hI2, integral_const_mul] at hmono
  have hfinal := mul_le_mul_of_nonneg_left hmono hXp.le
  rw [setIntegral_const_window hp hX] at hfinal
  have heq : X / p * (1 / 4 * (∫ t in Set.Ioc p (p * (1 + 1 / X)), ‖randomSum f (x / t) ω‖ ^ 2)
      - ∫ t in Set.Ioc p (p * (1 + 1 / X)),
          min (‖randomSum f (x / p) ω - randomSum f (x / t) ω‖ ^ 2)
            (1 / 4 * ‖randomSum f (x / t) ω‖ ^ 2))
      = 1 / 4 * (X / p * ∫ t in Set.Ioc p (p * (1 + 1 / X)), ‖randomSum f (x / t) ω‖ ^ 2)
        - X / p * ∫ t in Set.Ioc p (p * (1 + 1 / X)),
            min (‖randomSum f (x / p) ω - randomSum f (x / t) ω‖ ^ 2)
              (1 / 4 * ‖randomSum f (x / t) ω‖ ^ 2) := by ring
  rw [heq] at hfinal
  exact hfinal

lemma measurable_randomSum_uncurry {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) :
    Measurable fun p : Ω × ℝ => randomSum f p.2 p.1 := by
  have h1 : Measurable fun p : ℕ × Ω => ∑ n ∈ Finset.Icc 1 p.1, f p.2 n :=
    measurable_from_prod_countable_right fun N =>
      (Finset.measurable_sum (Finset.Icc 1 N) fun n _ => hf.measurable_apply n :
        Measurable fun y : Ω => ∑ n ∈ Finset.Icc 1 N, f y n)
  exact h1.comp ((Nat.measurable_floor.comp measurable_snd).prodMk measurable_fst)

theorem integral_normSq_finsetSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) {s : Finset ℕ} (hs : ∀ n ∈ s, n ≠ 0) :
    (∫ ω, ‖∑ n ∈ s, f ω n‖ ^ 2 ∂μ) ≤ s.card :=
  hf.integral_normSq_sum_le s hs

omit [MeasurableSpace Ω] in

lemma randomSum_sub_eq (f : Ω → ArithmeticFunction ℂ) {a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    randomSum f b ω - randomSum f a ω = ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f ω n := by
  have hsub : Finset.Icc 1 ⌊a⌋₊ ⊆ Finset.Icc 1 ⌊b⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono hab)
  have hsdiff : Finset.Icc 1 ⌊b⌋₊ \ Finset.Icc 1 ⌊a⌋₊ = Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [randomSum, randomSum, ← Finset.sum_sdiff_eq_sub hsub, hsdiff]

theorem integral_normSq_randomSum_sub {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) {a b : ℝ} (hab : a ≤ b) :
    (∫ ω, ‖randomSum f b ω - randomSum f a ω‖ ^ 2 ∂μ) ≤ (⌊b⌋₊ : ℝ) - ⌊a⌋₊ := by
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hcongr : (∫ ω, ‖randomSum f b ω - randomSum f a ω‖ ^ 2 ∂μ)
      = ∫ ω, ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f ω n‖ ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      simp only
      rw [randomSum_sub_eq f hab ω])
  rw [hcongr]
  refine le_trans (integral_normSq_finsetSum hf (fun n hn => by
    have := (Finset.mem_Ioc.1 hn).1; omega)) ?_
  rw [Nat.card_Ioc]
  push_cast [hfl]
  ring_nf
  rfl

lemma floor_sub_floor_le {x X p t : ℝ} (hx : 0 ≤ x) (hX : 0 < X) (hp : 0 < p)
    (ht1 : p ≤ t) (ht2 : t ≤ p * (1 + 1 / X)) :
    (⌊x / p⌋₊ : ℝ) - ⌊x / t⌋₊ ≤ x / (p * X) + 1 := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hp ht1
  have h1 : (⌊x / p⌋₊ : ℝ) ≤ x / p := Nat.floor_le (by positivity)
  have h2 : x / t - 1 < (⌊x / t⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (x / t)
    linarith
  
  have hexp : p * (1 + 1 / X) = p + p / X := by field_simp
  have htp : t - p ≤ p / X := by
    rw [hexp] at ht2
    linarith
  have hkey : x / p - x / t ≤ x / (p * X) := by
    have heq : x / p - x / t = x * (t - p) / (p * t) := by field_simp
    rw [heq]
    calc x * (t - p) / (p * t) ≤ x * (p / X) / (p * t) := by gcongr
      _ ≤ x * (p / X) / (p * p) := by gcongr
      _ = x / (p * X) := by field_simp
  linarith

lemma ae_norm_randomSum_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (b : ℝ) :
    ∀ᵐ ω ∂μ, ∀ a : ℝ, a ≤ b → ‖randomSum f a ω‖ ≤ (⌊b⌋₊ : ℝ) := by
  have hall : ∀ n ∈ Finset.Icc 1 ⌊b⌋₊, ∀ᵐ ω ∂μ, ‖f ω n‖ ≤ 1 :=
    fun n _ => hf.ae_norm_le_one n
  filter_upwards [(Filter.eventually_all_finset _).2 hall] with ω hω a hab
  refine le_trans (norm_randomSum_le_of_le f hab ω) ?_
  refine le_trans (Finset.sum_le_sum fun n hn => hω n hn) ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  simp

lemma IsBoundedRMF.measurable_randomSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (b : ℝ) : Measurable fun ω => randomSum f b ω :=
  Finset.measurable_sum _ fun n _ => hf.measurable_apply n

set_option maxHeartbeats 800000 in

lemma measurable_randomSum_div_uncurry {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (x : ℝ) :
    Measurable fun z : Ω × ℝ => randomSum f (x / z.2) z.1 :=
by
  let g : Ω × ℝ → Ω × ℝ := fun z => (z.1, x / z.2)
  have hg : Measurable g := measurable_fst.prodMk (measurable_const.div measurable_snd)
  exact (measurable_randomSum_uncurry hf).comp hg

lemma measurable_normSq_block {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (x p : ℝ) :
    Measurable fun z : Ω × ℝ =>
      ‖randomSum f (x / p) z.1 - randomSum f (x / z.2) z.1‖ ^ 2 :=
  ((((hf.measurable_randomSum (x / p)).comp measurable_fst).sub
    (measurable_randomSum_div_uncurry hf x)).norm).pow_const 2

lemma measurable_discrepancy {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (x p : ℝ) :
    Measurable fun z : Ω × ℝ => discrepancy f x p z.1 z.2 := by
  simp only [discrepancy]
  exact (measurable_normSq_block hf x p).min
    (((measurable_randomSum_div_uncurry hf x).norm.pow_const 2).const_mul (1 / 4 : ℝ))

lemma integrable_normSq_randomSum_sub {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun ω => ‖randomSum f b ω - randomSum f a ω‖ ^ 2) μ := by
  refine Integrable.mono' (integrable_const (4 * (⌊b⌋₊ : ℝ) ^ 2))
    ((((hf.measurable_randomSum b).sub
      (hf.measurable_randomSum a)).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_norm_randomSum_le hf b] with ω hω
  have h1 := hω b le_rfl
  have h2 := hω a hab
  have h3 : ‖randomSum f b ω - randomSum f a ω‖ ≤ 2 * (⌊b⌋₊ : ℝ) :=
    le_trans (norm_sub_le _ _) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (randomSum f b ω - randomSum f a ω)]

lemma integrable_discrepancy_slice {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x p t : ℝ} (hx : 0 ≤ x) (hp : 0 < p)
    (ht : p ≤ t) : Integrable (fun ω => discrepancy f x p ω t) μ := by
  have hdiv : x / t ≤ x / p := by gcongr
  have hm : Measurable fun ω => discrepancy f x p ω t := by
    simp only [discrepancy]
    exact (((hf.measurable_randomSum (x / p)).sub
      (hf.measurable_randomSum (x / t))).norm.pow_const 2).min
      (((hf.measurable_randomSum (x / t)).norm.pow_const 2).const_mul (1 / 4 : ℝ))
  refine Integrable.mono' (integrable_normSq_randomSum_sub hf hdiv) hm.aestronglyMeasurable ?_
  · filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (discrepancy_nonneg f x p ω t)]
    exact discrepancy_le_block f x p ω t

lemma integrable_discrepancy {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x X p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    Integrable (Function.uncurry (discrepancy f x p))
      (μ.prod (volume.restrict (Set.Ioc p (p * (1 + 1 / X))))) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc p (p * (1 + 1 / X)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine integrableOn_univ.1 (Measure.integrableOn_of_bounded
    (M := 1 / 4 * (⌊x / p⌋₊ : ℝ) ^ 2) (measure_ne_top _ _)
    (measurable_discrepancy hf x p).aestronglyMeasurable ?_)
  rw [Measure.restrict_univ]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (measurable_discrepancy hf x p).norm measurable_const)).2 ?_
  filter_upwards [ae_norm_randomSum_le hf (x / p)] with ω hω
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hpt : p ≤ t := ht.1.le
  have hdiv : x / t ≤ x / p := by gcongr
  have hnorm := hω (x / t) hdiv
  rw [Real.norm_eq_abs, abs_of_nonneg (discrepancy_nonneg f x p ω t)]
  refine le_trans (discrepancy_le_quarter f x p ω t) ?_
  have := pow_le_pow_left₀ (norm_nonneg (randomSum f (x / t) ω)) hnorm 2
  linarith

theorem integral_discrepancy_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x X p : ℝ} (hx : 0 ≤ x) (hX : 0 < X)
    (hp : 0 < p) :
    (∫ ω, X / p * (∫ t in Set.Ioc p (p * (1 + 1 / X)), discrepancy f x p ω t) ∂μ)
      ≤ x / (p * X) + 1 := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc p (p * (1 + 1 / X)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hInt := integrable_discrepancy (X := X) hf hx hp
  rw [integral_const_mul, integral_integral_swap hInt]
  have hbound : ∀ t ∈ Set.Ioc p (p * (1 + 1 / X)),
      (∫ ω, discrepancy f x p ω t ∂μ) ≤ x / (p * X) + 1 := by
    intro t ht
    have hpt : p ≤ t := ht.1.le
    have hdiv : x / t ≤ x / p := by gcongr
    have hle : (∫ ω, discrepancy f x p ω t ∂μ)
        ≤ ∫ ω, ‖randomSum f (x / p) ω - randomSum f (x / t) ω‖ ^ 2 ∂μ :=
      integral_mono_ae (integrable_discrepancy_slice hf hx hp hpt)
        (integrable_normSq_randomSum_sub hf hdiv)
        (Filter.Eventually.of_forall fun ω => discrepancy_le_block f x p ω t)
    refine le_trans (le_trans hle (integral_normSq_randomSum_sub hf hdiv)) ?_
    exact floor_sub_floor_le hx hX hp hpt ht.2
  have hconst : X / p * ∫ _t in Set.Ioc p (p * (1 + 1 / X)), (x / (p * X) + 1)
      = x / (p * X) + 1 := setIntegral_const_window hp hX
  rw [← hconst]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_on hInt.integral_prod_right (integrableOn_const (by simp))
    measurableSet_Ioc hbound

lemma integrable_log_mul_window_discrepancy {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x X : ℝ} (hx : 0 ≤ x) {p : ℕ}
    (hp : (0 : ℝ) < p) :
    Integrable (fun ω => Real.log p *
      (X / p * ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / X)),
        discrepancy f x p ω t)) μ :=
  (((integrable_discrepancy (X := X) hf hx hp).integral_prod_left).const_mul _).const_mul _

theorem integral_sum_discrepancy_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x X : ℝ} (hx : 1 ≤ x) (hX : 0 < X)
    {S : Finset ℕ} (hS : S ⊆ {p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime}) :
    (∫ ω, ∑ p ∈ S, Real.log p *
        (X / p * ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / X)),
          discrepancy f x p ω t) ∂μ)
      ≤ x * (Real.log x + Real.log 4 + 4) / X + Real.log 4 * x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hpos : ∀ p ∈ S, (0 : ℝ) < p := fun p hp => by
    exact_mod_cast (Finset.mem_filter.1 (hS hp)).2.pos
  rw [integral_finsetSum _ fun p hp =>
    integrable_log_mul_window_discrepancy hf hx0 (hpos p hp)]
  refine le_trans (Finset.sum_le_sum ?_) (sum_log_prime_mul_smoothing_le hx hX hS)
  intro p hp
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_discrepancy_le hf hx0 hX (hpos p hp))
    (Real.log_natCast_nonneg p)

lemma log_four_lt : Real.log 4 < 1.4 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

lemma discrepancy_budget_le {x : ℝ} (hx : Real.exp 1 ≤ x) :
    x * (Real.log x + Real.log 4 + 4) / Real.log x + Real.log 4 * x ≤ 8 * x := by
  have hx1 : (1 : ℝ) ≤ x := by
    have := Real.exp_one_gt_d9
    linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : (1 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have h40 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h4 := log_four_lt
  have hdiv : x * (Real.log x + Real.log 4 + 4) / Real.log x
      ≤ x + x * (Real.log 4 + 4) := by
    rw [div_le_iff₀ hLpos]
    nlinarith [mul_nonneg (mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ Real.log 4 + 4))
      (by linarith : (0 : ℝ) ≤ Real.log x - 1)]
  nlinarith

theorem integral_sum_discrepancy_le_log {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsBoundedRMF f μ) {x : ℝ} (hx : Real.exp 1 ≤ x)
    {S : Finset ℕ} (hS : S ⊆ {p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime}) :
    (∫ ω, ∑ p ∈ S, Real.log p *
        (Real.log x / p * ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)),
          discrepancy f x p ω t) ∂μ)
      ≤ 8 * x := by
  have hx1 : (1 : ℝ) ≤ x := by
    have := Real.exp_one_gt_d9
    linarith
  have hLpos : (0 : ℝ) < Real.log x := by
    have hL : (1 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).2 hx
    linarith
  exact le_trans (integral_sum_discrepancy_le hf hx1 hLpos hS) (discrepancy_budget_le hx)

end RMF
end HarperUnit81

/- Source: RMF.EulerProduct.TwoPoint -/
section HarperUnit82
open Finset MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

theorem exists_local_two_point_expansion :
    ∃ C > 0, ∀ (w₁ w₂ : ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 5 → ‖w₁‖ ≤ δ → ‖w₂‖ ≤ δ →
      |(∫ z, ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2 ∂steinhausLaw)
        - (1 + ‖w₁ + w₂‖ ^ 2)| ≤ C * δ ^ 3 := by
  obtain ⟨C, hC, h⟩ :=
    exists_local_expansion_prod_steinhausLaw (Q := 1) (by norm_num) (Finset.univ : Finset Bool)
  refine ⟨C, hC, fun w₁ w₂ δ hδ0 hδ5 hw₁ hw₂ => ?_⟩
  have key := h (fun _ => (1 : ℝ)) (fun b => cond b w₂ w₁) δ
    (fun b _ => by norm_num) hδ0 hδ5 (fun b _ => by cases b <;> simp [hw₁, hw₂])
  have hprod : ∀ z : ℂ,
      (∏ b : Bool, ‖(1 - z * cond b w₂ w₁)⁻¹‖ ^ (2 * (1 : ℝ)))
        = ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2 := by
    intro z
    rw [Fintype.prod_bool]
    simp only [cond_true, cond_false]
    rw [show (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_natCast]
    ring
  have hsum : ‖∑ b : Bool, (((1 : ℝ) : ℂ)) * cond b w₂ w₁‖ ^ 2 = ‖w₁ + w₂‖ ^ 2 := by
    rw [Fintype.sum_bool]
    simp only [cond_true, cond_false, Complex.ofReal_one, one_mul]
    rw [add_comm]
  simp only [hprod, hsum] at key
  exact key

lemma aestronglyMeasurable_local_two_point {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    AEStronglyMeasurable
      (fun z : ℂ => ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2) steinhausLaw := by
  have hcast : ∀ w z : ℂ, ‖(1 - z * w)⁻¹‖ ^ (2 : ℝ) = ‖(1 - z * w)⁻¹‖ ^ 2 := fun w z => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact ((aestronglyMeasurable_localIntegrand h₁ 2).congr
      (Filter.Eventually.of_forall (hcast w₁))).mul
    ((aestronglyMeasurable_localIntegrand h₂ 2).congr
      (Filter.Eventually.of_forall (hcast w₂)))

lemma ae_local_two_point_bounds {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    ∀ᵐ z ∂steinhausLaw,
      ((1 + ‖w₁‖)⁻¹) ^ 2 * ((1 + ‖w₂‖)⁻¹) ^ 2
          ≤ ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2
        ∧ ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2
          ≤ ((1 - ‖w₁‖)⁻¹) ^ 2 * ((1 - ‖w₂‖)⁻¹) ^ 2 := by
  filter_upwards [ae_norm_one_sub_mul_bounds w₁, ae_norm_one_sub_mul_bounds w₂]
    with z ⟨hge₁, hle₁⟩ ⟨hge₂, hle₂⟩
  have hp₁ : (0 : ℝ) < 1 - ‖w₁‖ := by linarith
  have hp₂ : (0 : ℝ) < 1 - ‖w₂‖ := by linarith
  have hn₁ : (0 : ℝ) < ‖1 - z * w₁‖ := lt_of_lt_of_le hp₁ hge₁
  have hn₂ : (0 : ℝ) < ‖1 - z * w₂‖ := lt_of_lt_of_le hp₂ hge₂
  simp only [norm_inv]
  exact ⟨mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hn₁ hle₁) 2)
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hn₂ hle₂) 2) (by positivity) (by positivity),
    mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hp₁ hge₁) 2)
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hp₂ hge₂) 2) (by positivity) (by positivity)⟩

lemma integrable_local_two_point {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    Integrable (fun z : ℂ => ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2) steinhausLaw :=
  integrable_of_norm_le_steinhausLaw (aestronglyMeasurable_local_two_point h₁ h₂)
    (((1 - ‖w₁‖)⁻¹) ^ 2 * ((1 - ‖w₂‖)⁻¹) ^ 2) <| by
    filter_upwards [ae_local_two_point_bounds h₁ h₂] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hz.2

theorem integral_local_two_point_pos {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    0 < ∫ z, ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2 ∂steinhausLaw := by
  have hmono := integral_mono_ae
    (integrable_const (((1 + ‖w₁‖)⁻¹) ^ 2 * ((1 + ‖w₂‖)⁻¹) ^ 2))
    (integrable_local_two_point h₁ h₂)
    (by filter_upwards [ae_local_two_point_bounds h₁ h₂] with z hz using hz.1)
  have hconst : (∫ _z : ℂ, ((1 + ‖w₁‖)⁻¹) ^ 2 * ((1 + ‖w₂‖)⁻¹) ^ 2 ∂steinhausLaw)
      = ((1 + ‖w₁‖)⁻¹) ^ 2 * ((1 + ‖w₂‖)⁻¹) ^ 2 := by simp
  rw [hconst] at hmono
  exact lt_of_lt_of_le (by positivity) hmono

lemma norm_sq_add_prime_cpow_neg (p : Nat.Primes) {s : ℂ} {σ t : ℝ} (hres : s.re = 1 / 2 + σ) :
    ‖((p : ℕ) : ℂ) ^ (-s) + ((p : ℕ) : ℂ) ^ (-(s + (t : ℂ) * Complex.I))‖ ^ 2
      = (2 + 2 * Real.cos (t * Real.log ((p : ℕ) : ℝ))) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
  have hp0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
  
  have hnorm : ∀ u : ℂ, u.re = 1 / 2 + σ →
      ‖((p : ℕ) : ℂ) ^ (-u)‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
    intro u hu
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re, hu,
      ← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-(1 / 2 + σ))) 2, ← Real.rpow_mul hp0]
    congr 1
    push_cast
    ring
  have hre₂ : (s + (t : ℂ) * Complex.I).re = 1 / 2 + σ := by simp [hres]
  have him : s.im - (s + (t : ℂ) * Complex.I).im = -t := by simp
  have hcross := re_natCast_cpow_neg_mul_conj (p := (p : ℕ)) p.2.pos s (s + (t : ℂ) * Complex.I)
  rw [hres, hre₂, him, neg_mul, Real.cos_neg,
    show -(1 / 2 + σ + (1 / 2 + σ)) = -1 - 2 * σ by ring] at hcross
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  simp only [Complex.normSq_eq_norm_sq]
  rw [hnorm s hres, hnorm _ hre₂, hcross]
  ring

lemma norm_prime_cpow_neg_le_of_le (p : Nat.Primes) {x y σ : ℝ} (hx : 0 < x)
    (hxp : x ≤ ((p : ℕ) : ℝ)) (hpy : ((p : ℕ) : ℝ) ≤ y)
    (hσ : -(1 / Real.log y) ≤ σ) :
    ‖((p : ℕ) : ℂ) ^ (-((1 / 2 + σ : ℝ) : ℂ))‖ ≤ Real.exp 1 * x ^ (-(1 / 2 : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  have hlogp : 0 ≤ Real.log ((p : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlogy : 0 < Real.log y := lt_of_lt_of_le (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) (le_trans hp2 hpy))
  
  have htilt : ((p : ℕ) : ℝ) ^ (-σ) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hp0]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log ((p : ℕ) : ℝ) * (-σ) ≤ Real.log ((p : ℕ) : ℝ) * (1 / Real.log y) :=
      mul_le_mul_of_nonneg_left (by linarith) hlogp
    have h2 : Real.log ((p : ℕ) : ℝ) * (1 / Real.log y) ≤ 1 := by
      rw [mul_one_div, div_le_one hlogy]
      exact Real.log_le_log hp0 hpy
    linarith
  
  have hbase : ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hx hxp (by norm_num)
  rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re, Complex.ofReal_re,
    show -(1 / 2 + σ) = -(1 / 2 : ℝ) + -σ by ring, Real.rpow_add hp0]
  exact mul_le_mul hbase htilt (Real.rpow_nonneg hp0.le _)
    (Real.rpow_nonneg hx.le _) |>.trans_eq (by ring)

lemma rpow_neg_half_le_of_le {x : ℝ} (hx : 400 ≤ x) : x ^ (-(1 / 2 : ℝ)) ≤ 1 / 20 := by
  have hxr : x ^ (-(1 / 2 : ℝ)) ≤ (400 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)
  rwa [show (400 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 20 from by
    rw [Real.rpow_neg (by norm_num), show (400 : ℝ) = 20 ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast (20 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    norm_num] at hxr

lemma norm_prime_cpow_neg_le_const (p : Nat.Primes) {x y σ : ℝ} (hx : 400 ≤ x)
    (hxp : x ≤ ((p : ℕ) : ℝ)) (hpy : ((p : ℕ) : ℝ) ≤ y)
    (hσ : -(1 / Real.log y) ≤ σ) :
    ‖((p : ℕ) : ℂ) ^ (-((1 / 2 + σ : ℝ) : ℂ))‖ ≤ 0.136 := by
  have hx0 : (0 : ℝ) < x := by linarith
  refine (norm_prime_cpow_neg_le_of_le p hx0 hxp hpy hσ).trans ?_
  have hxr := rpow_neg_half_le_of_le hx
  have hx2 : (0 : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]

lemma localMoment_two_point_bounds {w₁ w₂ : ℂ} {δ : ℝ} (hδ : δ < 1)
    (h₁ : ‖w₁‖ ≤ δ) (h₂ : ‖w₂‖ ≤ δ) :
    ((1 + δ)⁻¹) ^ 4 ≤ (∫ z, ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2 ∂steinhausLaw)
      ∧ (∫ z, ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2 ∂steinhausLaw) ≤ ((1 - δ)⁻¹) ^ 4 := by
  have hδ0 : (0 : ℝ) ≤ δ := le_trans (norm_nonneg _) h₁
  have hn₁ : ‖w₁‖ < 1 := lt_of_le_of_lt h₁ hδ
  have hn₂ : ‖w₂‖ < 1 := lt_of_le_of_lt h₂ hδ
  have hae := ae_local_two_point_bounds hn₁ hn₂
  constructor
  · have hlow := integral_mono_ae
      (integrable_const (((1 + ‖w₁‖)⁻¹) ^ 2 * ((1 + ‖w₂‖)⁻¹) ^ 2))
      (integrable_local_two_point hn₁ hn₂)
      (by filter_upwards [hae] with z hz using hz.1)
    have hconst : (∫ _z : ℂ, ((1 + ‖w₁‖)⁻¹) ^ 2 * ((1 + ‖w₂‖)⁻¹) ^ 2 ∂steinhausLaw)
        = ((1 + ‖w₁‖)⁻¹) ^ 2 * ((1 + ‖w₂‖)⁻¹) ^ 2 := by simp
    rw [hconst] at hlow
    refine le_trans ?_ hlow
    have e₁ : ((1 + δ)⁻¹) ^ 2 ≤ ((1 + ‖w₁‖)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) 2
    have e₂ : ((1 + δ)⁻¹) ^ 2 ≤ ((1 + ‖w₂‖)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) 2
    calc ((1 + δ)⁻¹) ^ 4 = ((1 + δ)⁻¹) ^ 2 * ((1 + δ)⁻¹) ^ 2 := by ring
      _ ≤ ((1 + ‖w₁‖)⁻¹) ^ 2 * ((1 + ‖w₂‖)⁻¹) ^ 2 :=
          mul_le_mul e₁ e₂ (by positivity) (by positivity)
  · have hup := integral_mono_ae (integrable_local_two_point hn₁ hn₂)
      (integrable_const (((1 - ‖w₁‖)⁻¹) ^ 2 * ((1 - ‖w₂‖)⁻¹) ^ 2))
      (by filter_upwards [hae] with z hz using hz.2)
    have hconst : (∫ _z : ℂ, ((1 - ‖w₁‖)⁻¹) ^ 2 * ((1 - ‖w₂‖)⁻¹) ^ 2 ∂steinhausLaw)
        = ((1 - ‖w₁‖)⁻¹) ^ 2 * ((1 - ‖w₂‖)⁻¹) ^ 2 := by simp
    rw [hconst] at hup
    refine hup.trans ?_
    have e₁ : ((1 - ‖w₁‖)⁻¹) ^ 2 ≤ ((1 - δ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) (by linarith)) 2
    have e₂ : ((1 - ‖w₂‖)⁻¹) ^ 2 ≤ ((1 - δ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) (by linarith)) 2
    calc ((1 - ‖w₁‖)⁻¹) ^ 2 * ((1 - ‖w₂‖)⁻¹) ^ 2
        ≤ ((1 - δ)⁻¹) ^ 2 * ((1 - δ)⁻¹) ^ 2 := mul_le_mul e₁ e₂ (by positivity) (by positivity)
      _ = ((1 - δ)⁻¹) ^ 4 := by ring

lemma abs_log_sub_sub_one_le {A c : ℝ} (hc : 0 < c) (h : |A - 1| ≤ 1 - c) :
    |Real.log A - (A - 1)| ≤ |A - 1| ^ 2 / c := by
  have habs : |1 - A| = |A - 1| := abs_sub_comm 1 A
  have hlt : |1 - A| < 1 := by rw [habs]; linarith
  have key := Real.abs_log_sub_add_sum_range_le hlt 1
  simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one,
    sub_sub_cancel, Nat.reduceAdd, habs] at key
  rw [show Real.log A - (A - 1) = 1 - A + Real.log A by ring]
  refine key.trans ?_
  gcongr
  linarith [abs_nonneg (A - 1), sq_nonneg |A - 1|]

lemma abs_log_sub_main_le {A M C₀ δ : ℝ} (hC₀ : 0 < C₀) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 0.136)
    (hM0 : 0 ≤ M) (hM4 : M ≤ 4 * δ ^ 2) (hE : |A - (1 + M)| ≤ C₀ * δ ^ 3)
    (hAlow : 0.55 ≤ A) (hAup : A ≤ 1.85) :
    |Real.log A - M| ≤ (7 * (4 + C₀) ^ 2 + C₀) * δ ^ 3 := by
  have hAabs : |A - 1| ≤ 1 - 0.15 := by
    rw [abs_le]
    constructor <;> linarith
  have hlog := abs_log_sub_sub_one_le (by norm_num : (0 : ℝ) < 0.15) hAabs
  have hδ3 : δ ^ 3 ≤ δ ^ 2 := by nlinarith
  have hA1 : |A - 1| ≤ (4 + C₀) * δ ^ 2 := by
    have hsplit : |A - 1| ≤ |A - (1 + M)| + |M| := by
      rw [show A - 1 = (A - (1 + M)) + M by ring]
      exact abs_add_le _ _
    rw [abs_of_nonneg hM0] at hsplit
    nlinarith [mul_le_mul_of_nonneg_left hδ3 hC₀.le]
  have hsq : |A - 1| ^ 2 ≤ ((4 + C₀) * δ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA1 2
  have hd4 : δ ^ 4 ≤ 0.136 * δ ^ 3 := by nlinarith [pow_nonneg hδ0 3]
  have hEM : |A - 1 - M| ≤ C₀ * δ ^ 3 := by
    rw [show A - 1 - M = A - (1 + M) by ring]
    exact hE
  have hsum : |Real.log A - M| ≤ |Real.log A - (A - 1)| + |A - 1 - M| := by
    rw [show Real.log A - M = (Real.log A - (A - 1)) + (A - 1 - M) by ring]
    exact abs_add_le _ _
  have hdiv : |A - 1| ^ 2 / 0.15 ≤ 7 * (4 + C₀) ^ 2 * δ ^ 3 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.15)]
    nlinarith [hsq, mul_le_mul_of_nonneg_left hd4 (sq_nonneg (4 + C₀)), pow_nonneg hδ0 3]
  linarith

theorem exists_abs_log_local_two_point_sub_le :
    ∃ C > 0, ∀ (w₁ w₂ : ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ 0.136 → ‖w₁‖ ≤ δ → ‖w₂‖ ≤ δ →
      |Real.log (∫ z, ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2 ∂steinhausLaw)
          - ‖w₁ + w₂‖ ^ 2| ≤ C * δ ^ 3 := by
  obtain ⟨C₀, hC₀, hexp⟩ := exists_local_two_point_expansion
  refine ⟨7 * (4 + C₀) ^ 2 + C₀, by positivity, fun w₁ w₂ δ hδ0 hδ h₁ h₂ => ?_⟩
  have hδ1 : δ < 1 := by linarith
  obtain ⟨hlow, hup⟩ := localMoment_two_point_bounds hδ1 h₁ h₂
  refine abs_log_sub_main_le hC₀ hδ0 hδ (by positivity) ?_
    (hexp w₁ w₂ δ hδ0 (by linarith) h₁ h₂) ?_ ?_
  · calc ‖w₁ + w₂‖ ^ 2 ≤ (2 * δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by linarith)) 2
      _ = 4 * δ ^ 2 := by ring
  · refine le_trans ?_ hlow
    have hmono : (1 + δ) ^ 4 ≤ (1.136 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    rw [inv_pow]
    calc (0.55 : ℝ) ≤ ((1.136 : ℝ) ^ 4)⁻¹ := by norm_num
      _ ≤ ((1 + δ) ^ 4)⁻¹ := inv_anti₀ (by positivity) hmono
  · refine hup.trans ?_
    have hmono : (0.864 : ℝ) ^ 4 ≤ (1 - δ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [inv_pow]
    calc ((1 - δ) ^ 4)⁻¹ ≤ ((0.864 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) hmono
      _ ≤ 1.85 := by norm_num

noncomputable def localTwoPointMoment (p : ℕ) (σ t : ℝ) : ℝ :=
  ∫ z, ‖(1 - z * (p : ℂ) ^ (-((1 / 2 + σ : ℝ) : ℂ)))⁻¹‖ ^ 2
    * ‖(1 - z * (p : ℂ) ^ (-(((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2 ∂steinhausLaw

lemma norm_weights_eq {p : ℕ} (hp : p.Prime) {σ t x y : ℝ} (hx : 400 ≤ x)
    (hxp : x ≤ (p : ℝ)) (hpy : (p : ℝ) ≤ y) (hσ : -(1 / Real.log y) ≤ σ) :
    ‖(p : ℂ) ^ (-((1 / 2 + σ : ℝ) : ℂ))‖ = (p : ℝ) ^ (-(1 / 2 + σ))
      ∧ ‖(p : ℂ) ^ (-(((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = (p : ℝ) ^ (-(1 / 2 + σ))
      ∧ (p : ℝ) ^ (-(1 / 2 + σ)) ≤ 0.136 := by
  have hnorm : ∀ u : ℂ, u.re = 1 / 2 + σ → ‖(p : ℂ) ^ (-u)‖ = (p : ℝ) ^ (-(1 / 2 + σ)) := by
    intro u hu
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, hu]
  have h₁ := hnorm _ (by simp : (((1 / 2 + σ : ℝ) : ℂ)).re = 1 / 2 + σ)
  refine ⟨h₁, hnorm _ (by simp), ?_⟩
  rw [← h₁]
  exact norm_prime_cpow_neg_le_const ⟨p, hp⟩ hx hxp hpy hσ

lemma localTwoPointMoment_pos {p : ℕ} (hp : p.Prime) {σ t x y : ℝ} (hx : 400 ≤ x)
    (hxp : x ≤ (p : ℝ)) (hpy : (p : ℝ) ≤ y) (hσ : -(1 / Real.log y) ≤ σ) :
    0 < localTwoPointMoment p σ t := by
  obtain ⟨h₁, h₂, hsmall⟩ := norm_weights_eq (t := t) hp hx hxp hpy hσ
  exact integral_local_two_point_pos (by rw [h₁]; linarith) (by rw [h₂]; linarith)

theorem exists_abs_log_localTwoPointMoment_sub_le :
    ∃ C > 0, ∀ (p : ℕ), p.Prime → ∀ σ t x y : ℝ, 400 ≤ x → x ≤ (p : ℝ) → (p : ℝ) ≤ y →
      -(1 / Real.log y) ≤ σ →
      |Real.log (localTwoPointMoment p σ t)
          - (2 + 2 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)|
        ≤ C * (p : ℝ) ^ (-(3 / 2) - 3 * σ) := by
  obtain ⟨C, hC, h⟩ := exists_abs_log_local_two_point_sub_le
  refine ⟨C, hC, fun p hp σ t x y hx hxp hpy hσ => ?_⟩
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  obtain ⟨h₁, h₂, hsmall⟩ := norm_weights_eq (t := t) hp hx hxp hpy hσ
  have key := h _ _ _ (Real.rpow_nonneg hp0.le _) hsmall h₁.le h₂.le
  rw [norm_sq_add_prime_cpow_neg ⟨p, hp⟩ (by simp : (((1 / 2 + σ : ℝ) : ℂ)).re = 1 / 2 + σ)]
    at key
  have hcube : ((p : ℝ) ^ (-(1 / 2 + σ))) ^ 3 = (p : ℝ) ^ (-(3 / 2) - 3 * σ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 + σ))) 3, ← Real.rpow_mul hp0.le]
    congr 1
    push_cast
    ring
  rwa [hcube] at key

theorem exists_abs_log_prod_localTwoPointMoment_le :
    ∃ C > 0, ∀ σ t x y : ℝ, 400 ≤ x → x ≤ y → -(1 / Real.log y) ≤ σ →
      |Real.log (∏ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, localTwoPointMoment p σ t)
          - ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
              (2 + 2 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)|
        ≤ C / (Real.sqrt x * Real.log x) := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_abs_log_localTwoPointMoment_sub_le
  refine ⟨C₁ * (Real.exp 3 * (8 * Real.log 4)), by positivity, fun σ t x y hx hxy hσ => ?_⟩
  have hy0 : (0 : ℝ) ≤ y := by linarith
  
  have hrange : ∀ q ∈ {q ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ | Nat.Prime q},
      Nat.Prime q ∧ x ≤ (q : ℝ) ∧ (q : ℝ) ≤ y := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    refine ⟨hq.2, ?_, ?_⟩
    · have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq.1.1
      linarith
    · exact le_trans (by exact_mod_cast hq.1.2) (Nat.floor_le hy0)
  refine le_trans (abs_log_prod_sub_sum_le (C := C₁)
    (b := fun q => (q : ℝ) ^ (-(3 / 2) - 3 * σ)) (fun q hq => ?_) (fun q hq => ?_)) ?_
  · obtain ⟨hqp, hxq, hqy⟩ := hrange q hq
    exact localTwoPointMoment_pos hqp hx hxq hqy hσ
  · obtain ⟨hqp, hxq, hqy⟩ := hrange q hq
    exact hloc q hqp σ t x y hx hxq hqy hσ
  · calc C₁ * ∑ q ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime q, (q : ℝ) ^ (-(3 / 2) - 3 * σ)
        ≤ C₁ * (Real.exp 3 * (8 * Real.log 4 / (Real.sqrt x * Real.log x))) :=
          mul_le_mul_of_nonneg_left (sum_prime_Ioc_rpow_cube_le' (by linarith) hxy hσ) hC₁.le
      _ = C₁ * (Real.exp 3 * (8 * Real.log 4)) / (Real.sqrt x * Real.log x) := by ring

theorem integral_norm_randomEulerProductIco_sq_mul_sq_compMult {X : ℕ → Ω → ℂ}
    {ν : Measure ℂ} {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    (y₀ y₁ : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y₁ s₁ ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y₁ s₂ ω‖ ^ 2 ∂μ)
      = ∏ p ∈ primesIco y₀ y₁,
          ∫ z, ‖(1 - z * (p : ℂ) ^ (-s₁))⁻¹‖ ^ 2 * ‖(1 - z * (p : ℂ) ^ (-s₂))⁻¹‖ ^ 2 ∂ν := by
  have hae : ∀ᵐ ω ∂μ,
      ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y₁ s₁ ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y₁ s₂ ω‖ ^ 2
        = ∏ p ∈ primesIco y₀ y₁, ‖(1 - X p ω * (p : ℂ) ^ (-s₁))⁻¹‖ ^ 2
            * ‖(1 - X p ω * (p : ℂ) ^ (-s₂))⁻¹‖ ^ 2 := by
    filter_upwards [ae_forall_norm_le_one_primesIco hX hν y₀ y₁] with ω hω
    rw [randomEulerProductIco_compMult_eq hs₁ hω, randomEulerProductIco_compMult_eq hs₂ hω,
      norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hmeas : ∀ p ∈ primesIco y₀ y₁, AEStronglyMeasurable
      (fun z : ℂ => ‖(1 - z * (p : ℂ) ^ (-s₁))⁻¹‖ ^ 2
        * ‖(1 - z * (p : ℂ) ^ (-s₂))⁻¹‖ ^ 2) ν := by
    intro p _
    fun_prop
  rw [integral_congr_ae hae,
    hX.integral_prod (fun _ hp => prime_of_mem_primesIco hp)
      (fun p z => ‖(1 - z * (p : ℂ) ^ (-s₁))⁻¹‖ ^ 2 * ‖(1 - z * (p : ℂ) ^ (-s₂))⁻¹‖ ^ 2) hmeas]

theorem IsSteinhausRMF.integral_norm_randomEulerProductIco_sq_mul_sq
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsSteinhausRMF f μ) (y₀ y₁ : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    (∫ ω, ‖randomEulerProductIco f y₀ y₁ s₁ ω‖ ^ 2
        * ‖randomEulerProductIco f y₀ y₁ s₂ ω‖ ^ 2 ∂μ)
      = ∏ p ∈ primesIco y₀ y₁,
          ∫ z, ‖(1 - z * (p : ℂ) ^ (-s₁))⁻¹‖ ^ 2 * ‖(1 - z * (p : ℂ) ^ (-s₂))⁻¹‖ ^ 2
            ∂steinhausLaw := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  exact integral_norm_randomEulerProductIco_sq_mul_sq_compMult hX norm_le_one_steinhausLaw
    y₀ y₁ hs₁ hs₂

lemma half_add_pos {x y σ : ℝ} (hx : 400 ≤ x) (hxy : x ≤ y) (hσ : -(1 / Real.log y) ≤ σ) :
    0 < 1 / 2 + σ := by
  have hy400 : (400 : ℝ) ≤ y := le_trans hx hxy
  have hexp2 : Real.exp 2 < 400 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have hlogy : (2 : ℝ) < Real.log y :=
    lt_of_lt_of_le ((Real.lt_log_iff_exp_lt (by norm_num)).2 hexp2)
      (Real.log_le_log (by norm_num) hy400)
  have hpos : (0 : ℝ) < Real.log y := by linarith
  have hinv : (0 : ℝ) < 1 / Real.log y := by positivity
  have hid : 1 / Real.log y * Real.log y = 1 := by field_simp
  nlinarith [mul_pos hinv (by linarith : (0 : ℝ) < Real.log y - 2), hid]

theorem exists_abs_log_integral_two_point_le :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ σ t x y : ℝ, 400 ≤ x → x ≤ y → -(1 / Real.log y) ≤ σ →
      |Real.log (∫ ω,
            ‖randomEulerProductIco f (⌊x⌋₊ + 1) (⌊y⌋₊ + 1) ((1 / 2 + σ : ℝ) : ℂ) ω‖ ^ 2
              * ‖randomEulerProductIco f (⌊x⌋₊ + 1) (⌊y⌋₊ + 1)
                  (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ)
          - ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
              (2 + 2 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)|
        ≤ C / (Real.sqrt x * Real.log x) := by
  obtain ⟨C, hC, h⟩ := exists_abs_log_prod_localTwoPointMoment_le
  refine ⟨C, hC, fun f μ hf σ t x y hx hxy hσ => ?_⟩
  have hre : (0 : ℝ) < 1 / 2 + σ := half_add_pos hx hxy hσ
  have hre₁ : 0 < (((1 / 2 + σ : ℝ) : ℂ)).re := by simpa using hre
  have hre₂ : 0 < ((((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using hre
  rw [hf.integral_norm_randomEulerProductIco_sq_mul_sq _ _ hre₁ hre₂,
    ← filter_prime_Ioc_eq_primesIco]
  simpa only [localTwoPointMoment] using h σ t x y hx hxy hσ

end RMF
end HarperUnit82
