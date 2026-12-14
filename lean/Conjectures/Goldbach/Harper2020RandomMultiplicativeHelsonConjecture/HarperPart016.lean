import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart004
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart005
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart014
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.Symmetrisation -/
section HarperUnit84
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def flipSign (y p : ℕ) : ℂ := if p ≤ y then 1 else -1

lemma norm_flipSign (y p : ℕ) : ‖flipSign y p‖ = 1 := by
  rw [flipSign]
  split <;> simp

lemma card_large_primeFactors_le {y n : ℕ} (hn2 : n < (y + 1) ^ 2) :
    ({p ∈ n.primeFactors | y < p} : Finset ℕ).card ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨p, hp, p', hp', hne⟩ := Finset.one_lt_card.1 hc
  rw [Finset.mem_filter] at hp hp'
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
  have hpp' : p'.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.1 hp.1).2.2
  have hcop : Nat.Coprime p p' := (Nat.coprime_primes hpp hpp').2 hne
  have hdvd : p * p' ∣ n :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp.1)
      (Nat.dvd_of_mem_primeFactors hp'.1)
  have hle : p * p' ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  have h1 : y + 1 ≤ p := hp.2
  have h2 : y + 1 ≤ p' := hp'.2
  nlinarith [hle, h1, h2, hn2]

lemma factorization_large_eq_one {y n : ℕ} (hn2 : n < (y + 1) ^ 2)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hpy : y < p) : n.factorization p = 1 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.1 hp).2.2
  have h1 : 1 ≤ n.factorization p :=
    (Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp))
  by_contra hne
  have h2 : 2 ≤ n.factorization p := by omega
  have hdvd : p ^ 2 ∣ n := dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd n p)
  have hle : p ^ 2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  have h3 : y + 1 ≤ p := hpy
  nlinarith [hle, h3, hn2]

lemma smoothNumbers_iff_filter_empty {y n : ℕ} (hn : n ≠ 0) :
    n ∈ Nat.smoothNumbers (y + 1) ↔ ({p ∈ n.primeFactors | y < p} : Finset ℕ) = ∅ := by
  rw [Nat.mem_smoothNumbers', Finset.filter_eq_empty_iff]
  constructor
  · intro h p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have := h p hpp (Nat.dvd_of_mem_primeFactors hp)
    omega
  · intro h p hpp hpd
    have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpd, hn⟩
    have := h hp
    omega

lemma compMultExtension_flipSign {x : ℕ → ℂ} {y n : ℕ} (hn : n ≠ 0) (hn2 : n < (y + 1) ^ 2) :
    compMultExtension (fun p => flipSign y p * x p) n
      = (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℂ) else -1) * compMultExtension x n := by
  rw [compMultExtension_apply_of_ne_zero _ hn, compMultExtension_apply_of_ne_zero _ hn,
    Finsupp.prod, Finsupp.prod, Nat.support_factorization]
  have hsplit : ∀ p ∈ n.primeFactors,
      (flipSign y p * x p) ^ n.factorization p
        = flipSign y p ^ n.factorization p * x p ^ n.factorization p :=
    fun p _ => mul_pow _ _ _
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
  congr 1
  
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => y < p)]
  have hsmall : (∏ p ∈ {p ∈ n.primeFactors | ¬ y < p}, flipSign y p ^ n.factorization p)
      = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [flipSign, if_pos (by omega), one_pow]
  have hlarge : (∏ p ∈ {p ∈ n.primeFactors | y < p}, flipSign y p ^ n.factorization p)
      = ∏ _p ∈ {p ∈ n.primeFactors | y < p}, (-1 : ℂ) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [flipSign, if_neg (by omega), factorization_large_eq_one hn2 hp.1 hp.2, pow_one]
  rw [hsmall, hlarge, mul_one, Finset.prod_const]
  rcases Finset.eq_empty_or_nonempty ({p ∈ n.primeFactors | y < p} : Finset ℕ) with he | hne
  · rw [he, if_pos ((smoothNumbers_iff_filter_empty hn).2 he)]
    simp
  · have hcard : ({p ∈ n.primeFactors | y < p} : Finset ℕ).card = 1 := by
      have h1 := card_large_primeFactors_le (y := y) hn2
      have h2 := Finset.card_pos.2 hne
      omega
    rw [hcard, if_neg (fun hs => hne.ne_empty ((smoothNumbers_iff_filter_empty hn).1 hs))]
    simp

lemma squarefreeExtension_flipSign {x : ℕ → ℂ} {y n : ℕ} (hn : n ≠ 0) (hn2 : n < (y + 1) ^ 2) :
    squarefreeExtension (fun p => flipSign y p * x p) n
      = (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℂ) else -1) * squarefreeExtension x n := by
  by_cases hsf : Squarefree n
  · rw [squarefreeExtension_apply_of_squarefree _ hsf,
      squarefreeExtension_apply_of_squarefree _ hsf, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => y < p)]
    have hsmall : (∏ p ∈ {p ∈ n.primeFactors | ¬ y < p}, flipSign y p) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      rw [Finset.mem_filter] at hp
      rw [flipSign, if_pos (by omega)]
    have hlarge : (∏ p ∈ {p ∈ n.primeFactors | y < p}, flipSign y p)
        = ∏ _p ∈ {p ∈ n.primeFactors | y < p}, (-1 : ℂ) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      rw [flipSign, if_neg (by omega)]
    rw [hsmall, hlarge, mul_one, Finset.prod_const]
    rcases Finset.eq_empty_or_nonempty ({p ∈ n.primeFactors | y < p} : Finset ℕ) with he | hne
    · rw [he, if_pos ((smoothNumbers_iff_filter_empty hn).2 he)]
      simp
    · have hcard : ({p ∈ n.primeFactors | y < p} : Finset ℕ).card = 1 := by
        have h1 := card_large_primeFactors_le (y := y) hn2
        have h2 := Finset.card_pos.2 hne
        omega
      rw [hcard, if_neg (fun hs => hne.ne_empty ((smoothNumbers_iff_filter_empty hn).1 hs))]
      simp
  · rw [squarefreeExtension_apply_of_not_squarefree _ hsf,
      squarefreeExtension_apply_of_not_squarefree _ hsf, mul_zero]

omit [MeasurableSpace Ω] in
lemma randomSum_flipSignOf {ext : (ℕ → ℂ) → ArithmeticFunction ℂ} {X : ℕ → Ω → ℂ}
    {x : ℝ} {y : ℕ}
    (hsign : ∀ (v : ℕ → ℂ) (n : ℕ), n ≠ 0 → n < (y + 1) ^ 2 →
      ext (fun p => flipSign y p * v p) n
        = (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℂ) else -1) * ext v n)
    (hxy : ⌊x⌋₊ < (y + 1) ^ 2) (ω : Ω) :
    randomSum (fun ω => ext fun p => flipSign y p * X p ω) x ω
      = 2 * smoothPartial (fun ω => ext fun p => X p ω) y x ω
        - randomSum (fun ω => ext fun p => X p ω) x ω := by
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ext (fun p => flipSign y p * X p ω) n
        = (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℂ) else -1)
            * ext (fun p => X p ω) n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact hsign _ _ (by omega) (by omega)
  rw [randomSum, randomSum, smoothPartial, Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊)
    (fun n => n ∈ Nat.smoothNumbers (y + 1))
    (fun n => ext (fun p => X p ω) n)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊)
    (fun n => n ∈ Nat.smoothNumbers (y + 1))
    (fun n => (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℂ) else -1)
      * ext (fun p => X p ω) n)]
  have hyes : (∑ n ∈ {n ∈ Finset.Icc 1 ⌊x⌋₊ | n ∈ Nat.smoothNumbers (y + 1)},
        (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℂ) else -1)
          * ext (fun p => X p ω) n)
      = ∑ n ∈ {n ∈ Finset.Icc 1 ⌊x⌋₊ | n ∈ Nat.smoothNumbers (y + 1)},
          ext (fun p => X p ω) n :=
    Finset.sum_congr rfl fun n hn => by
      rw [if_pos (Finset.mem_filter.1 hn).2, one_mul]
  have hno : (∑ n ∈ {n ∈ Finset.Icc 1 ⌊x⌋₊ | ¬ n ∈ Nat.smoothNumbers (y + 1)},
        (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℂ) else -1)
          * ext (fun p => X p ω) n)
      = -∑ n ∈ {n ∈ Finset.Icc 1 ⌊x⌋₊ | ¬ n ∈ Nat.smoothNumbers (y + 1)},
          ext (fun p => X p ω) n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n hn => by
      rw [if_neg (Finset.mem_filter.1 hn).2]
      ring
  rw [hyes, hno]
  ring

lemma norm_rpow_le_avg {u v : ℂ} {r : ℝ} (hr : 1 ≤ r) :
    ‖u‖ ^ r ≤ (‖u + v‖ ^ r + ‖u - v‖ ^ r) / 2 := by
  have hmid : ‖u‖ ≤ (‖u + v‖ + ‖u - v‖) / 2 := by
    have h2 : ‖(2 : ℂ) * u‖ ≤ ‖u + v‖ + ‖u - v‖ := by
      have : (2 : ℂ) * u = (u + v) + (u - v) := by ring
      rw [this]
      exact norm_add_le _ _
    rw [norm_mul] at h2
    simp only [Complex.norm_ofNat] at h2
    linarith
  have hcvx := (convexOn_rpow hr).2 (Set.mem_Ici.2 (norm_nonneg (u + v)))
    (Set.mem_Ici.2 (norm_nonneg (u - v))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcvx
  calc ‖u‖ ^ r ≤ ((‖u + v‖ + ‖u - v‖) / 2) ^ r :=
        Real.rpow_le_rpow (norm_nonneg _) hmid (by linarith)
    _ = (1 / 2 * ‖u + v‖ + 1 / 2 * ‖u - v‖) ^ r := by ring_nf
    _ ≤ 1 / 2 * ‖u + v‖ ^ r + 1 / 2 * ‖u - v‖ ^ r := hcvx
    _ = (‖u + v‖ ^ r + ‖u - v‖ ^ r) / 2 := by ring

noncomputable def sumFunctionalOf (ext : (ℕ → ℂ) → ArithmeticFunction ℂ) (x r : ℝ)
    (v : Nat.Primes → ℂ) : ℝ :=
  ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ext (primeExtend v) n‖ ^ r

lemma measurable_sumFunctionalOf {ext : (ℕ → ℂ) → ArithmeticFunction ℂ}
    (hmeas : ∀ n : ℕ, Measurable fun v : Nat.Primes → ℂ => ext (primeExtend v) n) (x r : ℝ) :
    Measurable (sumFunctionalOf ext x r) := by
  unfold sumFunctionalOf
  exact ((Finset.measurable_sum _ fun n _ => hmeas n).norm).pow_const r

lemma sumFunctionalOf_apply {ext : (ℕ → ℂ) → ArithmeticFunction ℂ}
    (hcongr : ∀ {v w : ℕ → ℂ}, (∀ p, p.Prime → v p = w p) → ext v = ext w)
    (g : ℕ → ℂ) (x r : ℝ) :
    sumFunctionalOf ext x r (fun p : Nat.Primes => g (p : ℕ))
      = ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ext g n‖ ^ r := by
  unfold sumFunctionalOf
  rw [hcongr (v := primeExtend fun p : Nat.Primes => g (p : ℕ)) (w := g)
    fun p hp => primeExtend_apply _ hp]

lemma measurable_compMultExtension_primeExtend (n : ℕ) :
    Measurable fun v : Nat.Primes → ℂ => compMultExtension (primeExtend v) n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [compMultExtension_apply_of_ne_zero _ hn, Finsupp.prod, Nat.support_factorization]
    exact Finset.measurable_prod _ fun p _ => (measurable_primeExtend p).pow_const _

lemma norm_randomSum_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (x : ℝ) :
    ∀ᵐ ω ∂μ, ‖randomSum f x ω‖ ≤ ⌊x⌋₊ := by
  have hall : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ∀ᵐ ω ∂μ, ‖f ω n‖ ≤ 1 :=
    fun n _ => hf.ae_norm_le_one n
  filter_upwards [(Filter.eventually_all_finset _).2 hall] with ω hω
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun n hn => hω n hn) ?_
  simp

lemma measurable_randomSum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (x : ℝ) :
    Measurable fun ω => randomSum f x ω :=
  Finset.measurable_sum _ fun n _ => hf.measurable_apply n

lemma ae_norm_smoothPartial_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (y : ℕ) (x : ℝ) :
    ∀ᵐ ω ∂μ, ‖smoothPartial f y x ω‖ ≤ ⌊x⌋₊ := by
  have hall : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ∀ᵐ ω ∂μ, ‖f ω n‖ ≤ 1 :=
    fun n _ => hf.ae_norm_le_one n
  filter_upwards [(Filter.eventually_all_finset _).2 hall] with ω hω
  rw [smoothPartial]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun n hn => ?_) ?_
  · exact hω n (Finset.mem_filter.1 hn).1
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : ({n ∈ Finset.Icc 1 ⌊x⌋₊ | n ∈ Nat.smoothNumbers (y + 1)} : Finset ℕ).card
        ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.Icc 1 ⌊x⌋₊).card = ⌊x⌋₊ := by simp
    rw [h2] at h1
    exact_mod_cast h1

theorem integral_rough_leOf {ext : (ℕ → ℂ) → ArithmeticFunction ℂ} {X : ℕ → Ω → ℂ}
    {ν : Measure ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsIIDPrimeValues X ν μ) {x : ℝ} {y : ℕ}
    (hc : ∀ p : ℕ, 0 < p → Measure.map (fun z : ℂ => flipSign y p * z) ν = ν)
    (hsign : ∀ (v : ℕ → ℂ) (n : ℕ), n ≠ 0 → n < (y + 1) ^ 2 →
      ext (fun p => flipSign y p * v p) n
        = (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℂ) else -1) * ext v n)
    (hbd : ∀ Y : ℕ → Ω → ℂ, IsIIDPrimeValues Y ν μ →
      IsBoundedRMF (fun ω => ext fun p => Y p ω) μ)
    (hmeasExt : ∀ n : ℕ, Measurable fun v : Nat.Primes → ℂ => ext (primeExtend v) n)
    (hcongr : ∀ {v w : ℕ → ℂ}, (∀ p, p.Prime → v p = w p) → ext v = ext w)
    (hxy : ⌊x⌋₊ < (y + 1) ^ 2) {q : ℝ} (hq : 1 ≤ 2 * q) :
    (∫ ω, ‖randomSum (fun ω => ext fun p => X p ω) x ω
        - smoothPartial (fun ω => ext fun p => X p ω) y x ω‖ ^ (2 * q) ∂μ)
      ≤ ∫ ω, ‖randomSum (fun ω => ext fun p => X p ω) x ω‖ ^ (2 * q) ∂μ := by
  have hq0 : (0 : ℝ) < 2 * q := by linarith
  set X' : ℕ → Ω → ℂ := fun p ω => flipSign y p * X p ω with hX'def
  have hX' : IsIIDPrimeValues X' ν μ := hX.mul_const hc
  
  have hAB : ∀ ω, randomSum (fun ω => ext fun p => X p ω) x ω
        - smoothPartial (fun ω => ext fun p => X p ω) y x ω
        - smoothPartial (fun ω => ext fun p => X p ω) y x ω
      = -randomSum (fun ω => ext fun p => X' p ω) x ω := by
    intro ω
    rw [hX'def, randomSum_flipSignOf hsign hxy ω]
    ring
  
  have hpt : ∀ ω, ‖randomSum (fun ω => ext fun p => X p ω) x ω
        - smoothPartial (fun ω => ext fun p => X p ω) y x ω‖ ^ (2 * q)
      ≤ (‖randomSum (fun ω => ext fun p => X p ω) x ω‖ ^ (2 * q)
          + ‖randomSum (fun ω => ext fun p => X' p ω) x ω‖ ^ (2 * q)) / 2 := by
    intro ω
    have h := norm_rpow_le_avg
      (u := randomSum (fun ω => ext fun p => X p ω) x ω
        - smoothPartial (fun ω => ext fun p => X p ω) y x ω)
      (v := smoothPartial (fun ω => ext fun p => X p ω) y x ω) hq
    rw [sub_add_cancel, hAB ω, norm_neg] at h
    exact h
  
  have hb : ∀ (Y : ℕ → Ω → ℂ), IsIIDPrimeValues Y ν μ →
      Integrable (fun ω => ‖randomSum (fun ω => ext fun p => Y p ω) x ω‖
        ^ (2 * q)) μ := by
    intro Y hY
    refine (memLp_top_of_bound
      (((measurable_randomSum (hbd Y hY) x).norm.pow_const (2 * q)).aestronglyMeasurable)
      ((⌊x⌋₊ : ℝ) ^ (2 * q)) ?_).integrable le_top
    filter_upwards [norm_randomSum_le (hbd Y hY) x] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hω hq0.le
  have hI1 := hb X hX
  have hI2 := hb X' hX'
  
  have hlaw : (∫ ω, ‖randomSum (fun ω => ext fun p => X' p ω) x ω‖ ^ (2 * q) ∂μ)
      = ∫ ω, ‖randomSum (fun ω => ext fun p => X p ω) x ω‖ ^ (2 * q) ∂μ := by
    have h := hX.integral_comp_mul_const (c := flipSign y) hc
      (measurable_sumFunctionalOf hmeasExt x (2 * q))
    have hL : ∀ ω : Ω, sumFunctionalOf ext x (2 * q)
        (fun p : Nat.Primes => flipSign y (p : ℕ) * X (p : ℕ) ω)
        = ‖randomSum (fun ω => ext fun p => X' p ω) x ω‖ ^ (2 * q) :=
      fun ω => sumFunctionalOf_apply hcongr (fun n => flipSign y n * X n ω) x (2 * q)
    have hR : ∀ ω : Ω, sumFunctionalOf ext x (2 * q) (fun p : Nat.Primes => X (p : ℕ) ω)
        = ‖randomSum (fun ω => ext fun p => X p ω) x ω‖ ^ (2 * q) :=
      fun ω => sumFunctionalOf_apply hcongr (fun n => X n ω) x (2 * q)
    rw [integral_congr_ae (Filter.Eventually.of_forall hL),
      integral_congr_ae (Filter.Eventually.of_forall hR)] at h
    exact h
  
  have hmono : (∫ ω, ‖randomSum (fun ω => ext fun p => X p ω) x ω
        - smoothPartial (fun ω => ext fun p => X p ω) y x ω‖ ^ (2 * q) ∂μ)
      ≤ ∫ ω, (‖randomSum (fun ω => ext fun p => X p ω) x ω‖ ^ (2 * q)
          + ‖randomSum (fun ω => ext fun p => X' p ω) x ω‖ ^ (2 * q)) / 2 ∂μ := by
    refine integral_mono ?_ (((hI1.add hI2).div_const 2)) hpt
    refine (memLp_top_of_bound ?_ ((2 * ⌊x⌋₊ : ℝ) ^ (2 * q)) ?_).integrable le_top
    · exact (((measurable_randomSum (hbd X hX) x).sub
        (Finset.measurable_sum _ fun n _ => (hbd X hX).measurable_apply n)).norm.pow_const
        (2 * q)).aestronglyMeasurable
    · filter_upwards [norm_randomSum_le (hbd X hX) x,
      ae_norm_smoothPartial_le (hbd X hX) y x] with ω h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq0.le
      exact le_trans (norm_sub_le _ _) (by linarith)
  rw [integral_div, integral_add hI1 hI2, hlaw] at hmono
  linarith

lemma norm_sub_rpow_le_add {u v : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖u - v‖ ^ r ≤ ‖u‖ ^ r + ‖v‖ ^ r :=
  le_trans (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le u v) hr0)
    (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hr0 hr1)

theorem integral_rough_le_of_le_oneOf {ext : (ℕ → ℂ) → ArithmeticFunction ℂ}
    {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsIIDPrimeValues X ν μ) {x : ℝ} {y : ℕ}
    (hc : ∀ p : ℕ, 0 < p → Measure.map (fun z : ℂ => flipSign y p * z) ν = ν)
    (hsign : ∀ (v : ℕ → ℂ) (n : ℕ), n ≠ 0 → n < (y + 1) ^ 2 →
      ext (fun p => flipSign y p * v p) n
        = (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℂ) else -1) * ext v n)
    (hbd : ∀ Y : ℕ → Ω → ℂ, IsIIDPrimeValues Y ν μ →
      IsBoundedRMF (fun ω => ext fun p => Y p ω) μ)
    (hmeasExt : ∀ n : ℕ, Measurable fun v : Nat.Primes → ℂ => ext (primeExtend v) n)
    (hcongr : ∀ {v w : ℕ → ℂ}, (∀ p, p.Prime → v p = w p) → ext v = ext w)
    (hxy : ⌊x⌋₊ < (y + 1) ^ 2) {q : ℝ} (hq0 : 0 < q) (hq1 : 2 * q ≤ 1) :
    (∫ ω, ‖randomSum (fun ω => ext fun p => X p ω) x ω
        - smoothPartial (fun ω => ext fun p => X p ω) y x ω‖ ^ (2 * q) ∂μ)
      ≤ 2 ^ (1 - 2 * q)
          * ∫ ω, ‖randomSum (fun ω => ext fun p => X p ω) x ω‖ ^ (2 * q) ∂μ := by
  have hr0 : (0 : ℝ) ≤ 2 * q := by linarith
  set X' : ℕ → Ω → ℂ := fun p ω => flipSign y p * X p ω with hX'def
  have hX' : IsIIDPrimeValues X' ν μ := hX.mul_const hc
  
  have hA : ∀ ω, randomSum (fun ω => ext fun p => X p ω) x ω
        - smoothPartial (fun ω => ext fun p => X p ω) y x ω
      = (randomSum (fun ω => ext fun p => X p ω) x ω
          - randomSum (fun ω => ext fun p => X' p ω) x ω) / 2 := by
    intro ω
    rw [hX'def, randomSum_flipSignOf hsign hxy ω]
    ring
  
  have hpt : ∀ ω, ‖randomSum (fun ω => ext fun p => X p ω) x ω
        - smoothPartial (fun ω => ext fun p => X p ω) y x ω‖ ^ (2 * q)
      ≤ ((2 : ℝ) ^ (2 * q))⁻¹ * (‖randomSum (fun ω => ext fun p => X p ω) x ω‖ ^ (2 * q)
          + ‖randomSum (fun ω => ext fun p => X' p ω) x ω‖ ^ (2 * q)) := by
    intro ω
    rw [hA ω, norm_div, show ‖(2 : ℂ)‖ = 2 by simp,
      Real.div_rpow (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_sub_rpow_le_add hr0 hq1)
      (inv_nonneg.2 (Real.rpow_nonneg (by norm_num) _))
  
  have hb : ∀ (Y : ℕ → Ω → ℂ), IsIIDPrimeValues Y ν μ →
      Integrable (fun ω => ‖randomSum (fun ω => ext fun p => Y p ω) x ω‖
        ^ (2 * q)) μ := by
    intro Y hY
    refine (memLp_top_of_bound
      (((measurable_randomSum (hbd Y hY) x).norm.pow_const (2 * q)).aestronglyMeasurable)
      ((⌊x⌋₊ : ℝ) ^ (2 * q)) ?_).integrable le_top
    filter_upwards [norm_randomSum_le (hbd Y hY) x] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hω hr0
  have hI1 := hb X hX
  have hI2 := hb X' hX'
  
  have hlaw : (∫ ω, ‖randomSum (fun ω => ext fun p => X' p ω) x ω‖ ^ (2 * q) ∂μ)
      = ∫ ω, ‖randomSum (fun ω => ext fun p => X p ω) x ω‖ ^ (2 * q) ∂μ := by
    have h := hX.integral_comp_mul_const (c := flipSign y) hc
      (measurable_sumFunctionalOf hmeasExt x (2 * q))
    have hL : ∀ ω : Ω, sumFunctionalOf ext x (2 * q)
        (fun p : Nat.Primes => flipSign y (p : ℕ) * X (p : ℕ) ω)
        = ‖randomSum (fun ω => ext fun p => X' p ω) x ω‖ ^ (2 * q) :=
      fun ω => sumFunctionalOf_apply hcongr (fun n => flipSign y n * X n ω) x (2 * q)
    have hR : ∀ ω : Ω, sumFunctionalOf ext x (2 * q) (fun p : Nat.Primes => X (p : ℕ) ω)
        = ‖randomSum (fun ω => ext fun p => X p ω) x ω‖ ^ (2 * q) :=
      fun ω => sumFunctionalOf_apply hcongr (fun n => X n ω) x (2 * q)
    rw [integral_congr_ae (Filter.Eventually.of_forall hL),
      integral_congr_ae (Filter.Eventually.of_forall hR)] at h
    exact h
  
  have hmono : (∫ ω, ‖randomSum (fun ω => ext fun p => X p ω) x ω
        - smoothPartial (fun ω => ext fun p => X p ω) y x ω‖ ^ (2 * q) ∂μ)
      ≤ ∫ ω, ((2 : ℝ) ^ (2 * q))⁻¹ * (‖randomSum (fun ω => ext fun p => X p ω) x ω‖ ^ (2 * q)
          + ‖randomSum (fun ω => ext fun p => X' p ω) x ω‖ ^ (2 * q)) ∂μ := by
    refine integral_mono ?_ ((hI1.add hI2).const_mul _) hpt
    refine (memLp_top_of_bound ?_ ((2 * ⌊x⌋₊ : ℝ) ^ (2 * q)) ?_).integrable le_top
    · exact (((measurable_randomSum (hbd X hX) x).sub
        (Finset.measurable_sum _ fun n _ => (hbd X hX).measurable_apply n)).norm.pow_const
        (2 * q)).aestronglyMeasurable
    · filter_upwards [norm_randomSum_le (hbd X hX) x,
      ae_norm_smoothPartial_le (hbd X hX) y x] with ω h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr0
      exact le_trans (norm_sub_le _ _) (by linarith)
  rw [integral_const_mul, integral_add hI1 hI2, hlaw] at hmono
  have h2 : (2 : ℝ) ^ (1 - 2 * q) = ((2 : ℝ) ^ (2 * q))⁻¹ * 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]
    ring
  rw [h2]
  linarith

lemma prime_of_isRough_of_lt {y m : ℕ} (hm1 : m ≠ 1) (hm0 : m ≠ 0) (hrough : IsRough y m)
    (hlt : m < (y + 1) ^ 2) : m.Prime ∧ y < m := by
  have hmin : (Nat.minFac m).Prime := Nat.minFac_prime hm1
  have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
  have hminy : y < Nat.minFac m := (isRough_iff.1 hrough) _ hmin hdvd
  
  set c : ℕ := m / Nat.minFac m with hcdef
  have hmc : Nat.minFac m * c = m := Nat.mul_div_cancel' hdvd
  have hcdvd : c ∣ m := ⟨Nat.minFac m, ((mul_comm c (Nat.minFac m)).trans hmc).symm⟩
  have hcrough : IsRough y c := hrough.of_dvd hcdvd
  rcases eq_or_ne c 1 with hc1 | hc1
  · rw [hc1, mul_one] at hmc
    exact ⟨hmc ▸ hmin, hmc ▸ hminy⟩
  · exfalso
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmc
      exact hm0 hmc.symm
    have hcmin : (Nat.minFac c).Prime := Nat.minFac_prime hc1
    have hcy : y < Nat.minFac c := (isRough_iff.1 hcrough) _ hcmin (Nat.minFac_dvd c)
    have hcge : y + 1 ≤ c := le_trans hcy (Nat.minFac_le (Nat.pos_of_ne_zero hc0))
    have hmge : y + 1 ≤ Nat.minFac m := hminy
    nlinarith [hmc, hcge, hmge, hlt]

omit [MeasurableSpace Ω] in

theorem randomSum_sub_smoothPartial_eq {f : Ω → ArithmeticFunction ℂ} {x : ℝ} {y : ℕ}
    (hx : 1 ≤ x) (hxy : ⌊x⌋₊ < (y + 1) ^ 2) {ω : Ω} (hmul : (f ω).IsMultiplicative) :
    randomSum f x ω - smoothPartial f y x ω
      = ∑ p ∈ {p ∈ Finset.Icc 1 ⌊x⌋₊ | p.Prime ∧ y < p}, f ω p * randomSum f (x / p) ω := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxlt : x < ((y : ℝ) + 1) ^ 2 := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (((y + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hxy
    push_cast at h2
    linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  
  have hsplit := sum_Icc_eq_sum_rough_smooth (f := f) y hx0 hmul
  
  have hmem1 : (1 : ℕ) ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m} :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_refl 1, hfl1⟩, isRough_one y⟩
  have hone : (∑ k ∈ {k ∈ Finset.Icc 1 ⌊x / (1 : ℕ)⌋₊ | k ∈ Nat.smoothNumbers (y + 1)},
      f ω 1 * f ω k) = smoothPartial f y x ω := by
    rw [smoothPartial]
    simp only [Nat.cast_one, div_one, hmul.map_one, one_mul]
  
  have hset : ({m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m}).erase 1
      = {p ∈ Finset.Icc 1 ⌊x⌋₊ | p.Prime ∧ y < p} := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm1, ⟨hm1', hm2⟩, hrough⟩
      have hmlt : m < (y + 1) ^ 2 := lt_of_le_of_lt hm2 hxy
      exact ⟨⟨hm1', hm2⟩, prime_of_isRough_of_lt hm1 (by omega) hrough hmlt⟩
    · rintro ⟨⟨hm1', hm2⟩, hprime, hy⟩
      refine ⟨hprime.ne_one, ⟨hm1', hm2⟩, isRough_iff.2 fun q hq hqd => ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).1 hqd]
  
  have hinner : ∀ p ∈ {p ∈ Finset.Icc 1 ⌊x⌋₊ | p.Prime ∧ y < p},
      {k ∈ Finset.Icc 1 ⌊x / (p : ℕ)⌋₊ | k ∈ Nat.smoothNumbers (y + 1)}
        = Finset.Icc 1 ⌊x / (p : ℕ)⌋₊ := by
    intro p hp
    obtain ⟨hpIcc, hprime, hpy⟩ := Finset.mem_filter.1 hp
    have hpR : ((y : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast hpy
    have hp0 : (0 : ℝ) < p := by linarith [Nat.cast_nonneg (α := ℝ) y]
    refine Finset.filter_true_of_mem fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    have hkR : (k : ℝ) ≤ x / p := le_trans (by exact_mod_cast hk2) (Nat.floor_le (by positivity))
    have hky : (k : ℝ) < (y : ℝ) + 1 := by
      rw [le_div_iff₀ hp0] at hkR
      nlinarith
    have hkyN : k ≤ y := by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hky)
    refine Nat.mem_smoothNumbers'.2 fun q hq hqd => ?_
    exact lt_of_le_of_lt (le_trans (Nat.le_of_dvd (by omega) hqd) hkyN) (by omega)
  
  rw [randomSum, hsplit, ← Finset.add_sum_erase _ _ hmem1, hone, hset]
  rw [Finset.sum_congr rfl fun p hp => by rw [hinner p hp, ← Finset.mul_sum]]
  simp only [randomSum]
  ring

end RMF
end HarperUnit84

/- Source: RMF.Reduction.Lower -/
section HarperUnit85
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def chaosShift (f : Ω → ArithmeticFunction ℂ) (y σ : ℝ) (ω : Ω) : ℝ :=
  (Real.log y)⁻¹ * ∫ t in (-(1 : ℝ) / 2)..(1 / 2 : ℝ),
    ‖randomEulerProduct f (⌊y⌋₊ + 1) (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2

noncomputable def meanSquareIntegral (f : Ω → ArithmeticFunction ℂ) (x : ℝ) (ω : Ω) : ℝ :=
  (Real.log x)⁻¹ * ∫ z in (1 : ℝ)..Real.sqrt x, ‖randomSum f z ω‖ ^ 2 / z ^ 2

omit [MeasurableSpace Ω] in

lemma chaosShift_eqOf {F : Ω → ArithmeticFunction ℂ} {y δ : ℝ} {ω : Ω} :
    chaosShift F y δ ω
      = (Real.log y)⁻¹ * ∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ),
          lineSqOf (1 / 2 + δ) F (⌊y⌋₊ + 1) ω t := by
  rw [chaosShift, intervalIntegral.integral_of_le (by norm_num)]
  rfl

omit [MeasurableSpace Ω] in

lemma chaosShift_eq {X : ℕ → Ω → ℂ} {y δ : ℝ} {ω : Ω} :
    chaosShift (fun ω => compMultExtension fun p => X p ω) y δ ω
      = (Real.log y)⁻¹ * ∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ),
          lineSq (1 / 2 + δ) X (⌊y⌋₊ + 1) ω t :=
  chaosShift_eqOf

lemma rpow_sub_le_sub_rpow {a b q : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    a ^ q - b ^ q ≤ (a - b) ^ q := by
  have hsub : (0 : ℝ) ≤ a - b := by linarith
  have h := Real.rpow_add_le_add_rpow hsub hb hq0 hq1
  rw [sub_add_cancel] at h
  linarith

lemma summable_coeffWeight_of_half {a : ℕ → ℂ} {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    (ha : Summable fun n : ℕ => ‖a n‖ / Real.sqrt n) :
    Summable (coeffWeight σ a) := by
  refine Summable.of_nonneg_of_le (fun n => coeffWeight_nonneg σ a n) (fun n => ?_) ha
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coeffWeight, Real.zero_rpow (by linarith : σ ≠ 0)]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hs0 : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
    have h : Real.sqrt n ≤ (n : ℝ) ^ σ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hσ
    rw [coeffWeight]
    gcongr

noncomputable def smoothTailIntegral (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (σ : ℝ) (ω : Ω) :
    ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ)

omit [MeasurableSpace Ω] in
lemma smoothTailIntegral_nonneg (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (σ : ℝ) (ω : Ω) :
    0 ≤ smoothTailIntegral f y σ ω :=
  setIntegral_nonneg measurableSet_Ioi fun _z hz =>
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hz) _)

theorem smoothTailIntegral_eq_line {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (y : ℕ)
    (hdir : ∀ᵐ ω ∂μ, ∀ z : ℂ, 0 < z.re →
      dirichletSeries (smoothCoeff f y ω) z = randomEulerProduct f (y + 1) z ω)
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ∀ᵐ ω ∂μ, smoothTailIntegral f y σ ω
      = (2 * Real.pi)⁻¹ * ∫ t : ℝ,
          ‖randomEulerProduct f (y + 1) ((σ : ℂ) + (t : ℂ) * Complex.I) ω
            / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  filter_upwards [summable_norm_smoothCoeff_div_sqrt hf y, hdir] with ω hsum heuler
  have hσ0 : (0 : ℝ) < σ := by linarith
  have haw : Summable (coeffWeight σ (smoothCoeff f y ω)) :=
    summable_coeffWeight_of_half hσ hsum
  have hkey := integral_normSq_partialSum_eq_line σ (smoothCoeff f y ω) hσ0 haw
  rw [smoothTailIntegral]
  simp_rw [← sum_smoothCoeff f y]
  rw [hkey]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  rw [← heuler ((σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ0)]
  rfl

omit [MeasurableSpace Ω] in

lemma smoothPartial_eq_zero {f : Ω → ArithmeticFunction ℂ} {y : ℕ} {z : ℝ} (hz : z < 1)
    (ω : Ω) : smoothPartial f y z ω = 0 := by
  rw [smoothPartial, Nat.floor_eq_zero.2 hz]
  simp

omit [MeasurableSpace Ω] in

lemma smoothPartial_eq_randomSum {f : Ω → ArithmeticFunction ℂ} {x z : ℝ} (hx : 1 ≤ x)
    (hz : z ≤ Real.sqrt x) (ω : Ω) :
    smoothPartial f ⌊x⌋₊ z ω = randomSum f z ω := by
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs0 : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs1 : (1 : ℝ) ≤ Real.sqrt x := by nlinarith
  have hsx : Real.sqrt x ≤ x := by nlinarith
  have hfl : ⌊z⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (le_trans hz hsx)
  rw [smoothPartial, randomSum]
  refine Finset.sum_congr (Finset.filter_true_of_mem fun m hm => ?_) (fun _ _ => rfl)
  rw [Finset.mem_Icc] at hm
  refine Nat.mem_smoothNumbers'.2 (fun p _ hpd => ?_)
  have hpm : p ≤ m := Nat.le_of_dvd (by omega) hpd
  omega

omit [MeasurableSpace Ω] in

lemma smoothTail_integrand_le {f : Ω → ArithmeticFunction ℂ} {x z σ : ℝ} (hx : 1 ≤ x)
    (hσ : 1 / 2 ≤ σ) (hz1 : 1 ≤ z) (hzx : z ≤ Real.sqrt x) (ω : Ω) :
    ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2 / z ^ (1 + 2 * σ)
      ≤ ‖randomSum f z ω‖ ^ 2 / z ^ 2 := by
  have hz0 : (0 : ℝ) < z := by linarith
  have h2 : z ^ (2 : ℝ) = z ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast z 2]
    norm_num
  rw [smoothPartial_eq_randomSum hx hzx ω, ← h2]
  gcongr
  linarith

omit [MeasurableSpace Ω] in

lemma damping_integrand_le {f : Ω → ArithmeticFunction ℂ} {x z V : ℝ} (hx : Real.exp 1 ≤ x)
    (hV : 0 ≤ V) (hz : Real.sqrt x ≤ z) (ω : Ω) :
    ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2 / z ^ (1 + 2 * (1 / 2 + 4 * V / Real.log x))
      ≤ Real.exp (-(2 * V))
        * (‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2 / z ^ (1 + 2 * (1 / 2 + 2 * V / Real.log x))) := by
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hlog : (0 : ℝ) < Real.log x := Real.log_pos hx1
  have hsx : (1 : ℝ) ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hx1.le
  have hz1 : (1 : ℝ) ≤ z := le_trans hsx hz
  have hz0 : (0 : ℝ) < z := by linarith
  
  have hsqrt : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
    ring_nf
  have hkey : Real.exp (2 * V) ≤ z ^ (4 * V / Real.log x) := by
    calc Real.exp (2 * V) = Real.sqrt x ^ (4 * V / Real.log x) := by
          rw [hsqrt, ← Real.exp_mul]
          congr 1
          field_simp
          ring
      _ ≤ z ^ (4 * V / Real.log x) :=
          Real.rpow_le_rpow (by linarith) hz (by positivity)
  have hnum : (0 : ℝ) ≤ ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2 := sq_nonneg _
  have hsplit : z ^ (1 + 2 * (1 / 2 + 4 * V / Real.log x))
      = z ^ (1 + 2 * (1 / 2 + 2 * V / Real.log x)) * z ^ (4 * V / Real.log x) := by
    rw [← Real.rpow_add hz0]
    congr 1
    ring
  have hA : (0 : ℝ) < z ^ (1 + 2 * (1 / 2 + 2 * V / Real.log x)) := Real.rpow_pos_of_pos hz0 _
  have hQ : (0 : ℝ) ≤ ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
      / z ^ (1 + 2 * (1 / 2 + 2 * V / Real.log x)) := div_nonneg hnum hA.le
  rw [hsplit, ← div_div, Real.exp_neg, inv_mul_eq_div]
  gcongr

lemma integrableOn_smoothTail {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) (y : ℕ) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ∀ᵐ ω ∂μ, IntegrableOn
      (fun z => ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ)) (Set.Ioi (0 : ℝ)) := by
  filter_upwards [summable_norm_smoothCoeff_div_sqrt hf y] with ω hsum
  have hσ0 : (0 : ℝ) < σ := by linarith
  have h := integrableOn_normSq_partialSum σ (smoothCoeff f y ω) hσ0
    (summable_coeffWeight_of_half hσ hsum)
  simpa only [sum_smoothCoeff] using h

omit [MeasurableSpace Ω] in

lemma setIntegral_Ioc_zero_one {f : Ω → ArithmeticFunction ℂ} {y : ℕ} {σ : ℝ} {ω : Ω} :
    ∫ z in Set.Ioc (0 : ℝ) 1, ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ) = 0 := by
  rw [← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  rw [smoothPartial_eq_zero hz.2 ω]
  simp

omit [MeasurableSpace Ω] in

lemma smoothTailIntegral_split {f : Ω → ArithmeticFunction ℂ} {y : ℕ} {σ b : ℝ} {ω : Ω}
    (hb : 1 ≤ b)
    (hint : IntegrableOn (fun z => ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ))
      (Set.Ioi (0 : ℝ))) :
    smoothTailIntegral f y σ ω
      = (∫ z in Set.Ioc (1 : ℝ) b, ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ))
        + ∫ z in Set.Ioi b, ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ) := by
  have hI1 : IntegrableOn (fun z => ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ))
      (Set.Ioc (0 : ℝ) 1) := hint.mono_set fun z hz => hz.1
  have hI2 : IntegrableOn (fun z => ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ))
      (Set.Ioi (1 : ℝ)) := hint.mono_set fun z hz => Set.mem_Ioi.2 (lt_trans zero_lt_one hz)
  have hI3 : IntegrableOn (fun z => ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ))
      (Set.Ioc (1 : ℝ) b) := hI2.mono_set fun z hz => hz.1
  have hI4 : IntegrableOn (fun z => ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ))
      (Set.Ioi b) := hI2.mono_set fun z hz => lt_of_le_of_lt hb hz
  have h1 : smoothTailIntegral f y σ ω
      = ∫ z in Set.Ioi (1 : ℝ), ‖smoothPartial f y z ω‖ ^ 2 / z ^ (1 + 2 * σ) := by
    rw [smoothTailIntegral, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hI1 hI2,
      setIntegral_Ioc_zero_one, zero_add]
  rw [h1, ← Set.Ioc_union_Ioi_eq_Ioi hb,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hI3 hI4]

noncomputable def farTail (f : Ω → ArithmeticFunction ℂ) (x σ : ℝ) (ω : Ω) : ℝ :=
  ∫ z in Set.Ioi (Real.sqrt x), ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2 / z ^ (1 + 2 * σ)

omit [MeasurableSpace Ω] in
lemma farTail_nonneg (f : Ω → ArithmeticFunction ℂ) (x σ : ℝ) (ω : Ω) :
    0 ≤ farTail f x σ ω :=
  setIntegral_nonneg measurableSet_Ioi fun _z hz =>
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_trans (Real.sqrt_nonneg x) hz.le) _)

omit [MeasurableSpace Ω] in

lemma smoothTail_sub_le_meanSquare {f : Ω → ArithmeticFunction ℂ} {x V : ℝ}
    (hx : Real.exp 1 ≤ x) (hV : 0 ≤ V) {ω : Ω}
    (h4 : IntegrableOn (fun z => ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
      / z ^ (1 + 2 * (1 / 2 + 4 * V / Real.log x))) (Set.Ioi (0 : ℝ)))
    (h2 : IntegrableOn (fun z => ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
      / z ^ (1 + 2 * (1 / 2 + 2 * V / Real.log x))) (Set.Ioi (0 : ℝ)))
    (hhalf : IntegrableOn (fun z => ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
      / z ^ (1 + 2 * (1 / 2 : ℝ))) (Set.Ioi (0 : ℝ))) :
    farTail f x (1 / 2 + 4 * V / Real.log x) ω
          ≤ smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω
        ∧ farTail f x (1 / 2 + 4 * V / Real.log x) ω
          ≤ Real.exp (-(2 * V)) * smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 2 * V / Real.log x) ω
        ∧ smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω
            - farTail f x (1 / 2 + 4 * V / Real.log x) ω
          ≤ Real.log x * meanSquareIntegral f x ω := by
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hlog : (0 : ℝ) < Real.log x := Real.log_pos hx1
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs0 : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsx : (1 : ℝ) ≤ Real.sqrt x := by nlinarith
  have hσ : (1 : ℝ) / 2 ≤ 1 / 2 + 4 * V / Real.log x := by
    have hnn : (0 : ℝ) ≤ 4 * V / Real.log x := by positivity
    linarith
  
  have hms : IntegrableOn (fun z => ‖randomSum f z ω‖ ^ 2 / z ^ 2)
      (Set.Ioc (1 : ℝ) (Real.sqrt x)) := by
    refine (hhalf.mono_set fun (z : ℝ) (hz : z ∈ Set.Ioc (1:ℝ) (Real.sqrt x)) => Set.mem_Ioi.2 (lt_trans zero_lt_one hz.1)).congr_fun
      (fun z hz => ?_) measurableSet_Ioc
    simp only
    rw [smoothPartial_eq_randomSum hx1.le hz.2 ω,
      show (1 : ℝ) + 2 * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  
  have hM1 : (∫ z in Set.Ioc (1 : ℝ) (Real.sqrt x), ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
        / z ^ (1 + 2 * (1 / 2 + 4 * V / Real.log x)))
      ≤ ∫ z in Set.Ioc (1 : ℝ) (Real.sqrt x), ‖randomSum f z ω‖ ^ 2 / z ^ 2 :=
    setIntegral_mono_on (h4.mono_set fun (z : ℝ) (hz : z ∈ Set.Ioc (1:ℝ) (Real.sqrt x)) => Set.mem_Ioi.2 (lt_trans zero_lt_one hz.1))
      hms measurableSet_Ioc
      fun z hz => smoothTail_integrand_le hx1.le hσ hz.1.le hz.2 ω
  
  have hM3 : (∫ z in Set.Ioi (Real.sqrt x), ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
        / z ^ (1 + 2 * (1 / 2 + 4 * V / Real.log x)))
      ≤ Real.exp (-(2 * V)) * ∫ z in Set.Ioi (Real.sqrt x), ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
        / z ^ (1 + 2 * (1 / 2 + 2 * V / Real.log x)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (h4.mono_set fun (z : ℝ) (hz : z ∈ Set.Ioi (Real.sqrt x)) => Set.mem_Ioi.2 (lt_of_lt_of_le zero_lt_one (le_trans hsx hz.le)))
      ((h2.mono_set fun (z : ℝ) (hz : z ∈ Set.Ioi (Real.sqrt x)) =>
        Set.mem_Ioi.2 (lt_of_lt_of_le zero_lt_one (le_trans hsx hz.le))).const_mul _)
      measurableSet_Ioi fun z hz => damping_integrand_le hx hV hz.le ω
  
  have hnear : (0 : ℝ) ≤ ∫ z in Set.Ioc (1 : ℝ) (Real.sqrt x),
      ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2 / z ^ (1 + 2 * (1 / 2 + 2 * V / Real.log x)) :=
    setIntegral_nonneg measurableSet_Ioc fun z hz =>
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [hz.1]) _)
  have hE : (0 : ℝ) < Real.exp (-(2 * V)) := Real.exp_pos _
  
  have hmean : Real.log x * meanSquareIntegral f x ω
      = ∫ z in Set.Ioc (1 : ℝ) (Real.sqrt x), ‖randomSum f z ω‖ ^ 2 / z ^ 2 := by
    rw [meanSquareIntegral, ← mul_assoc, mul_inv_cancel₀ hlog.ne', one_mul,
      intervalIntegral.integral_of_le hsx]
  have hnear4 : (0 : ℝ) ≤ ∫ z in Set.Ioc (1 : ℝ) (Real.sqrt x),
      ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2 / z ^ (1 + 2 * (1 / 2 + 4 * V / Real.log x)) :=
    setIntegral_nonneg measurableSet_Ioc fun z hz =>
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [hz.1]) _)
  rw [hmean, farTail]
  refine ⟨?_, ?_, ?_⟩
  · rw [smoothTailIntegral_split hsx h4]
    linarith
  · rw [smoothTailIntegral_split hsx h2]
    nlinarith [hM3, hnear, hE]
  · rw [smoothTailIntegral_split hsx h4]
    linarith

omit [MeasurableSpace Ω] in

lemma rpow_smoothTail_sub_le {f : Ω → ArithmeticFunction ℂ} {x V q : ℝ}
    (hx : Real.exp 1 ≤ x) (hV : 0 ≤ V) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ω : Ω}
    (h4 : IntegrableOn (fun z => ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
      / z ^ (1 + 2 * (1 / 2 + 4 * V / Real.log x))) (Set.Ioi (0 : ℝ)))
    (h2 : IntegrableOn (fun z => ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
      / z ^ (1 + 2 * (1 / 2 + 2 * V / Real.log x))) (Set.Ioi (0 : ℝ)))
    (hhalf : IntegrableOn (fun z => ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
      / z ^ (1 + 2 * (1 / 2 : ℝ))) (Set.Ioi (0 : ℝ))) :
    smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω ^ q
        - Real.exp (-(2 * V * q))
            * smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 2 * V / Real.log x) ω ^ q
      ≤ (Real.log x * meanSquareIntegral f x ω) ^ q := by
  obtain ⟨hRT, hRD, hAM⟩ := smoothTail_sub_le_meanSquare hx hV h4 h2 hhalf
  have hR0 : 0 ≤ farTail f x (1 / 2 + 4 * V / Real.log x) ω := farTail_nonneg f x _ ω
  have hA0 : (0 : ℝ) ≤ smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω
      - farTail f x (1 / 2 + 4 * V / Real.log x) ω := by linarith
  have hD0 : (0 : ℝ) ≤ Real.exp (-(2 * V))
      * smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 2 * V / Real.log x) ω := le_trans hR0 hRD
  
  have hstep1 : (smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω
        - farTail f x (1 / 2 + 4 * V / Real.log x) ω) ^ q
      ≤ (Real.log x * meanSquareIntegral f x ω) ^ q := Real.rpow_le_rpow hA0 hAM hq0
  
  have hstep2 : smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω ^ q
        - farTail f x (1 / 2 + 4 * V / Real.log x) ω ^ q
      ≤ (smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω
          - farTail f x (1 / 2 + 4 * V / Real.log x) ω) ^ q :=
    rpow_sub_le_sub_rpow hR0 hRT hq0 hq1
  
  have hstep3 : farTail f x (1 / 2 + 4 * V / Real.log x) ω ^ q
      ≤ Real.exp (-(2 * V * q))
        * smoothTailIntegral f ⌊x⌋₊ (1 / 2 + 2 * V / Real.log x) ω ^ q := by
    refine le_trans (Real.rpow_le_rpow hR0 hRD hq0) (le_of_eq ?_)
    rw [Real.mul_rpow (Real.exp_pos _).le (smoothTailIntegral_nonneg f ⌊x⌋₊ _ ω),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    ring_nf
  linarith

set_option maxHeartbeats 800000 in

lemma measurable_meanSquareIntegral {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsBoundedRMF f μ) {x : ℝ} (hx : 1 ≤ x) :
    Measurable fun ω => meanSquareIntegral f x ω := by
  have hsx : (1 : ℝ) ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).2 (by simpa using hx)
  have hm : Measurable (fun p : Ω × ℝ => randomSum f p.2 p.1) := measurable_randomSum_uncurry hf
  have hd : Measurable (fun p : Ω × ℝ => p.2 ^ (2 : ℕ)) :=
    (measurable_snd : Measurable (Prod.snd : Ω × ℝ → ℝ)).pow_const (2 : ℕ)
  have hj : Measurable (fun p : Ω × ℝ => ‖randomSum f p.2 p.1‖ ^ (2 : ℕ) / p.2 ^ (2 : ℕ)) :=
    (hm.norm.pow_const (2 : ℕ)).div hd
  have hint := hj.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Set.Ioc (1:ℝ) (Real.sqrt x)))
  simpa only [meanSquareIntegral, intervalIntegral.integral_of_le hsx] using
    hint.measurable.const_mul ((Real.log x)⁻¹)

omit [MeasurableSpace Ω] in

lemma meanSquare_le_smoothTail {f : Ω → ArithmeticFunction ℂ} {x : ℝ} (hx : Real.exp 1 ≤ x)
    {ω : Ω}
    (hhalf : IntegrableOn (fun z => ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2
      / z ^ (1 + 2 * (1 / 2 : ℝ))) (Set.Ioi (0 : ℝ))) :
    Real.log x * meanSquareIntegral f x ω ≤ smoothTailIntegral f ⌊x⌋₊ (1 / 2) ω := by
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hlog : (0 : ℝ) < Real.log x := Real.log_pos hx1
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs0 : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsx : (1 : ℝ) ≤ Real.sqrt x := by nlinarith
  have hmean : Real.log x * meanSquareIntegral f x ω
      = ∫ z in Set.Ioc (1 : ℝ) (Real.sqrt x), ‖randomSum f z ω‖ ^ 2 / z ^ 2 := by
    rw [meanSquareIntegral, ← mul_assoc, mul_inv_cancel₀ hlog.ne', one_mul,
      intervalIntegral.integral_of_le hsx]
  have hcongr : (∫ z in Set.Ioc (1 : ℝ) (Real.sqrt x), ‖randomSum f z ω‖ ^ 2 / z ^ 2)
      = ∫ z in Set.Ioc (1 : ℝ) (Real.sqrt x),
          ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2 / z ^ (1 + 2 * (1 / 2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    rw [smoothPartial_eq_randomSum hx1.le hz.2 ω,
      show (1 : ℝ) + 2 * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hfar : (0 : ℝ) ≤ ∫ z in Set.Ioi (Real.sqrt x),
      ‖smoothPartial f ⌊x⌋₊ z ω‖ ^ 2 / z ^ (1 + 2 * (1 / 2 : ℝ)) :=
    setIntegral_nonneg measurableSet_Ioi fun _z hz =>
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_trans hs0 hz.le) _)
  rw [hmean, hcongr, smoothTailIntegral_split hsx hhalf]
  linarith

lemma smoothTailIntegral_le {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ∀ᵐ ω ∂μ, smoothTailIntegral (fun ω => compMultExtension fun p => X p ω) y σ ω
      ≤ (2 * Real.pi)⁻¹ * (8 * eulerBound (y + 1) ^ 2 * ∑' n : ℤ, shiftWeight 1 n) := by
  haveI := hX.isProbabilityMeasure
  filter_upwards [smoothTailIntegral_eq_line (IsSteinhausRMF.isBoundedRMF hX.isSteinhausRMF) y
      (dirichletSeries_smoothCoeff_eq hX.isSteinhausRMF y) hσ,
    ae_forall_norm_le_one hX norm_le_one_steinhausLaw (y + 1)] with ω heq hω
  rw [heq]
  exact mul_le_mul_of_nonneg_left (integral_lineDivSq_le σ hσ hω) (by positivity)

lemma integrable_smoothTail_rpow {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {σ q : ℝ} (hσ : 1 / 2 ≤ σ) (hq : 0 ≤ q) :
    Integrable
      (fun ω => smoothTailIntegral (fun ω => compMultExtension fun p => X p ω) y σ ω ^ q) μ := by
  haveI := hX.isProbabilityMeasure
  have hmeas : AEStronglyMeasurable
      (fun ω => smoothTailIntegral (fun ω => compMultExtension fun p => X p ω) y σ ω ^ q) μ := by
    have h1 := (measurable_lineFunctional σ (y + 1)).comp
      (measurable_pi_lambda fun p : Nat.Primes => hX.measurable (p : ℕ) p.2)
    have hmap : Measurable fun ω =>
        ((2 * Real.pi)⁻¹ * lineFunctional σ (y + 1)
          (fun p : Nat.Primes => X (p : ℕ) ω)) ^ q := by fun_prop
    refine hmap.aestronglyMeasurable.congr ?_
    filter_upwards [smoothTailIntegral_eq_line (IsSteinhausRMF.isBoundedRMF hX.isSteinhausRMF) y
      (dirichletSeries_smoothCoeff_eq hX.isSteinhausRMF y) hσ,
      ae_forall_norm_le_one hX norm_le_one_steinhausLaw (y + 1)] with ω heq hω
    rw [heq, lineFunctional_eq σ hσ hω]
    rfl
  set B : ℝ := (2 * Real.pi)⁻¹ * (8 * eulerBound (y + 1) ^ 2 * ∑' n : ℤ, shiftWeight 1 n)
    with hBdef
  refine (memLp_top_of_bound hmeas (B ^ q) ?_).integrable le_top
  filter_upwards [smoothTailIntegral_le hX y hσ] with ω hb
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (smoothTailIntegral_nonneg _ _ _ _) q)]
  exact Real.rpow_le_rpow (smoothTailIntegral_nonneg _ _ _ _) hb hq

omit [MeasurableSpace Ω] in

lemma chaosShift_window_eq {X : ℕ → Ω → ℂ} {N : ℕ} {δ : ℝ} {ω : Ω} (hδ : 0 ≤ δ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    (∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ), lineSq (1 / 2 + δ) X N ω t)
      = unitFunctional (1 / 2 + δ) N
          (fun p => shiftConst (-(1 : ℝ) / 2) (p : ℕ) * X (p : ℕ) ω) := by
  have h := window_eq_unitFunctional (1 / 2 + δ) (by linarith) (-(1 : ℝ) / 2) hω
  rw [show (-(1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) by norm_num] at h
  exact h

omit [MeasurableSpace Ω] in

lemma chaosShift_window_le {X : ℕ → Ω → ℂ} {N : ℕ} {δ : ℝ} {ω : Ω} (hδ : 0 ≤ δ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    (∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ), lineSq (1 / 2 + δ) X N ω t)
      ≤ eulerBound N ^ 2 := by
  have h := window_le (1 / 2 + δ) (by linarith) hω (-(1 : ℝ) / 2)
  rw [show (-(1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) by norm_num] at h
  exact h

omit [MeasurableSpace Ω] in
lemma chaosShift_nonnegOf {F : Ω → ArithmeticFunction ℂ} {y δ : ℝ}
    (hy : 0 ≤ (Real.log y)⁻¹) (ω : Ω) :
    0 ≤ chaosShift F y δ ω := by
  rw [chaosShift_eqOf]
  exact mul_nonneg hy (integral_lineSqOf_nonneg _ _ _)

omit [MeasurableSpace Ω] in

lemma chaosShift_nonneg {X : ℕ → Ω → ℂ} {y δ : ℝ} (hy : 0 ≤ (Real.log y)⁻¹) (ω : Ω) :
    0 ≤ chaosShift (fun ω => compMultExtension fun p => X p ω) y δ ω :=
  chaosShift_nonnegOf hy ω

lemma integrable_chaosShift_rpow {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) {y δ q : ℝ} (hy : 0 ≤ (Real.log y)⁻¹) (hδ : 0 ≤ δ)
    (hq : 0 ≤ q) :
    Integrable
      (fun ω => chaosShift (fun ω => compMultExtension fun p => X p ω) y δ ω ^ q) μ := by
  haveI := hX.isProbabilityMeasure
  have hae := ae_forall_norm_le_one hX norm_le_one_steinhausLaw (⌊y⌋₊ + 1)
  have hmeas : AEStronglyMeasurable
      (fun ω => chaosShift (fun ω => compMultExtension fun p => X p ω) y δ ω ^ q) μ := by
    have h1 := (measurable_unitFunctional (1 / 2 + δ) (⌊y⌋₊ + 1)).comp
      (measurable_pi_lambda fun p : Nat.Primes =>
        (hX.measurable (p : ℕ) p.2).const_mul (shiftConst (-(1 : ℝ) / 2) (p : ℕ)))
    have hmap : Measurable fun ω =>
        ((Real.log y)⁻¹ * unitFunctional (1 / 2 + δ) (⌊y⌋₊ + 1)
          (fun p : Nat.Primes => shiftConst (-(1 : ℝ) / 2) (p : ℕ) * X (p : ℕ) ω)) ^ q := by
      fun_prop
    refine hmap.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω hω
    rw [chaosShift_eq, chaosShift_window_eq hδ hω]
  refine (memLp_top_of_bound hmeas
    (((Real.log y)⁻¹ * eulerBound (⌊y⌋₊ + 1) ^ 2) ^ q) ?_).integrable le_top
  filter_upwards [hae] with ω hω
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (chaosShift_nonneg hy ω) q)]
  refine Real.rpow_le_rpow (chaosShift_nonneg hy ω) ?_ hq
  rw [chaosShift_eq]
  exact mul_le_mul_of_nonneg_left (chaosShift_window_le hδ hω) hy

lemma integrable_meanSquare_rpow {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) {x q : ℝ} (hx : Real.exp 1 ≤ x) (hq : 0 ≤ q) :
    Integrable
      (fun ω => meanSquareIntegral (fun ω => compMultExtension fun p => X p ω) x ω ^ q) μ := by
  haveI := hX.isProbabilityMeasure
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hlog : (0 : ℝ) < Real.log x := Real.log_pos hx1
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs0 : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsx : (1 : ℝ) ≤ Real.sqrt x := by nlinarith
  set B : ℝ := (2 * Real.pi)⁻¹ * (8 * eulerBound (⌊x⌋₊ + 1) ^ 2 * ∑' n : ℤ, shiftWeight 1 n)
    with hBdef
  have hnn : ∀ ω, 0 ≤ meanSquareIntegral (fun ω => compMultExtension fun p => X p ω) x ω := by
    intro ω
    refine mul_nonneg (by positivity) ?_
    rw [intervalIntegral.integral_of_le hsx]
    exact setIntegral_nonneg measurableSet_Ioc fun _z hz =>
      div_nonneg (sq_nonneg _) (by positivity)
  refine (memLp_top_of_bound
    ((measurable_meanSquareIntegral (IsSteinhausRMF.isBoundedRMF hX.isSteinhausRMF)
      hx1.le).pow_const q).aestronglyMeasurable
    (((Real.log x)⁻¹ * B) ^ q) ?_).integrable le_top
  filter_upwards [integrableOn_smoothTail (IsSteinhausRMF.isBoundedRMF hX.isSteinhausRMF)
      ⌊x⌋₊ (le_refl (1 / 2 : ℝ)),
    smoothTailIntegral_le hX ⌊x⌋₊ (le_refl (1 / 2 : ℝ))] with ω hint hb
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hnn ω) q)]
  refine Real.rpow_le_rpow (hnn ω) ?_ hq
  have hkey := meanSquare_le_smoothTail (f := fun ω => compMultExtension fun p => X p ω) hx hint
  rw [le_inv_mul_iff₀ hlog]
  linarith

lemma smoothTail_ge_chaosShift {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) {x δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hlog : 0 < Real.log x) :
    ∀ᵐ ω ∂μ, (2 * Real.pi)⁻¹ * (4 / 5) * (Real.log x
        * chaosShift (fun ω => compMultExtension fun p => X p ω) x δ ω)
      ≤ smoothTailIntegral (fun ω => compMultExtension fun p => X p ω) ⌊x⌋₊ (1 / 2 + δ) ω := by
  haveI := hX.isProbabilityMeasure
  filter_upwards [smoothTailIntegral_eq_line (IsSteinhausRMF.isBoundedRMF hX.isSteinhausRMF) ⌊x⌋₊
      (dirichletSeries_smoothCoeff_eq hX.isSteinhausRMF ⌊x⌋₊) (by linarith : 1 / 2 ≤ 1 / 2 + δ),
    ae_forall_norm_le_one hX norm_le_one_steinhausLaw (⌊x⌋₊ + 1)] with ω heq hω
  have hw := integral_lineDivSq_ge (1 / 2 + δ) (by linarith) (by linarith) hω
    (X := X) (N := ⌊x⌋₊ + 1) (ω := ω)
  rw [heq, chaosShift_eq]
  have hcancel : (2 * Real.pi)⁻¹ * (4 / 5) * (Real.log x * ((Real.log x)⁻¹
        * ∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ), lineSq (1 / 2 + δ) X (⌊x⌋₊ + 1) ω t))
      = (2 * Real.pi)⁻¹ * ((4 / 5)
          * ∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ),
              lineSq (1 / 2 + δ) X (⌊x⌋₊ + 1) ω t) := by
    field_simp
  rw [hcancel]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

lemma integral_rpow_smoothTail_le {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) {x δ q : ℝ} (hδ0 : 0 ≤ δ) (hq0 : 1 / 2 < q)
    (hq1 : q ≤ 1) (hlog : 0 < Real.log x) :
    (∫ ω, smoothTailIntegral (fun ω => compMultExtension fun p => X p ω) ⌊x⌋₊
        (1 / 2 + δ) ω ^ q ∂μ)
      ≤ 8 * (∑' n : ℤ, shiftWeight q n) * ((2 * Real.pi)⁻¹ * Real.log x) ^ q
        * ∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) x δ ω ^ q ∂μ := by
  haveI := hX.isProbabilityMeasure
  have hσ : (1 : ℝ) / 2 ≤ 1 / 2 + δ := by linarith
  have hc : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hwnn : (0 : ℝ) ≤ 8 * ∑' n : ℤ, shiftWeight q n := by
    have h0 : (0 : ℝ) ≤ ∑' n : ℤ, shiftWeight q n :=
      tsum_nonneg fun n => shiftWeight_nonneg q n
    linarith
  
  have hL : (∫ ω, smoothTailIntegral (fun ω => compMultExtension fun p => X p ω) ⌊x⌋₊
        (1 / 2 + δ) ω ^ q ∂μ)
      = ∫ ω, ((2 * Real.pi)⁻¹
          * ∫ t : ℝ, lineDivSq (1 / 2 + δ) X (⌊x⌋₊ + 1) ω t) ^ q ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [smoothTailIntegral_eq_line (IsSteinhausRMF.isBoundedRMF hX.isSteinhausRMF) ⌊x⌋₊
      (dirichletSeries_smoothCoeff_eq hX.isSteinhausRMF ⌊x⌋₊) hσ] with ω heq
    rw [heq]
    rfl
  
  have hstep2 : (∫ ω, ((2 * Real.pi)⁻¹
        * ∫ h in Set.Ioc (0 : ℝ) 1, lineSq (1 / 2 + δ) X (⌊x⌋₊ + 1) ω h) ^ q ∂μ)
      = ((2 * Real.pi)⁻¹) ^ q
        * ∫ ω, (∫ h in Set.Ioc (0 : ℝ) 1, lineSq (1 / 2 + δ) X (⌊x⌋₊ + 1) ω h) ^ q ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      Real.mul_rpow hc (integral_lineSq_nonneg _ _ _))
  
  have hW := integral_rpow_window_eq (1 / 2 + δ) hσ hX (⌊x⌋₊ + 1) (-(1 : ℝ) / 2) q
  rw [show (-(1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) by norm_num] at hW
  have hstep3 : (∫ ω, (∫ h in Set.Ioc (0 : ℝ) 1, lineSq (1 / 2 + δ) X (⌊x⌋₊ + 1) ω h) ^ q ∂μ)
      = ∫ ω, (∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ),
          lineSq (1 / 2 + δ) X (⌊x⌋₊ + 1) ω t) ^ q ∂μ := by
    simp only [lineSq]
    exact hW.symm
  
  have hstep4 : (∫ ω, (∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ),
        lineSq (1 / 2 + δ) X (⌊x⌋₊ + 1) ω t) ^ q ∂μ)
      = (Real.log x) ^ q
        * ∫ ω, chaosShift (fun ω => compMultExtension fun p => X p ω) x δ ω ^ q ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [chaosShift_eq,
      Real.mul_rpow (by positivity) (integral_lineSq_nonneg _ _ _), ← mul_assoc,
      ← Real.mul_rpow hlog.le (by positivity), mul_inv_cancel₀ hlog.ne', Real.one_rpow, one_mul]
  have hP := integral_rpow_line_le (1 / 2 + δ) hσ hX (⌊x⌋₊ + 1) hc hq0 hq1
  rw [hL]
  refine le_trans hP ?_
  rw [hstep2, hstep3, hstep4, Real.mul_rpow hc hlog.le]
  exact le_of_eq (by ring)

omit [MeasurableSpace Ω] in
lemma meanSquareIntegral_nonneg {f : Ω → ArithmeticFunction ℂ} {x : ℝ} (hx : 1 ≤ x) (ω : Ω) :
    0 ≤ meanSquareIntegral f x ω := by
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs0 : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsx : (1 : ℝ) ≤ Real.sqrt x := by nlinarith
  refine mul_nonneg (inv_nonneg.2 (Real.log_nonneg hx)) ?_
  rw [intervalIntegral.integral_of_le hsx]
  exact setIntegral_nonneg measurableSet_Ioc fun _z hz =>
    div_nonneg (sq_nonneg _) (by positivity)

noncomputable def meanSquareChaosLower : ℝ := (2 * Real.pi)⁻¹ * (4 / 5)

noncomputable def meanSquareChaosUpper : ℝ := 8 * ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n

theorem meanSquare_ge_chaosShift_named :
    ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ x q V : ℝ, Real.exp 1 ≤ x → 2 / 3 ≤ q → q ≤ 1 → 0 ≤ V →
        4 * V / Real.log x ≤ 1 / 2 →
        meanSquareChaosLower * (∫ ω, chaosShift f x (4 * V / Real.log x) ω ^ q ∂μ)
            - meanSquareChaosUpper * Real.exp (-(2 * V * q))
                * ∫ ω, chaosShift f x (2 * V / Real.log x) ω ^ q ∂μ
          ≤ ∫ ω, meanSquareIntegral f x ω ^ q ∂μ := by
  rw [meanSquareChaosLower, meanSquareChaosUpper]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbase : (0 : ℝ) < (2 * Real.pi)⁻¹ * (4 / 5) := by positivity
  have hinv1 : (2 * Real.pi)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right; linarith
  have hbase1 : (2 * Real.pi)⁻¹ * (4 / 5) ≤ 1 := by nlinarith [hbase.le]
  have hw23 : (0 : ℝ) < 8 * ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n := by
    have h0 : (0 : ℝ) < ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n :=
      (summable_shiftWeight (by norm_num)).tsum_pos
        (fun n => shiftWeight_nonneg _ n) 0 (shiftWeight_pos _ 0)
    linarith
  intro f μ hf x q V hx hq23 hq1 hV hV1
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  haveI := hX.isProbabilityMeasure
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hlog : (0 : ℝ) < Real.log x := Real.log_pos hx1
  have hq0 : (0 : ℝ) < q := by linarith
  have hδ0 : (0 : ℝ) ≤ 4 * V / Real.log x := by positivity
  have hδ'0 : (0 : ℝ) ≤ 2 * V / Real.log x := by positivity
  have hδ'1 : 2 * V / Real.log x ≤ 1 / 2 := by
    have heq : 2 * V / Real.log x = 1 / 2 * (4 * V / Real.log x) := by ring
    rw [heq]; nlinarith
  set F : Ω → ArithmeticFunction ℂ := fun ω => compMultExtension fun p => X p ω with hFdef
  set L4 : ℝ := Real.log x ^ q with hL4def
  set P : ℝ := ∫ ω, chaosShift F x (4 * V / Real.log x) ω ^ q ∂μ with hPdef
  set P' : ℝ := ∫ ω, chaosShift F x (2 * V / Real.log x) ω ^ q ∂μ with hP'def
  set M : ℝ := ∫ ω, meanSquareIntegral F x ω ^ q ∂μ with hMdef
  have hL40 : (0 : ℝ) < L4 := Real.rpow_pos_of_pos hlog q
  have hP0 : (0 : ℝ) ≤ P :=
    integral_nonneg fun ω => Real.rpow_nonneg
      (chaosShift_nonneg (inv_nonneg.2 hlog.le) ω) q
  have hP'0 : (0 : ℝ) ≤ P' :=
    integral_nonneg fun ω => Real.rpow_nonneg
      (chaosShift_nonneg (inv_nonneg.2 hlog.le) ω) q
  
  have hIT4 : Integrable
      (fun ω => smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω ^ q) μ :=
    integrable_smoothTail_rpow hX ⌊x⌋₊ (by linarith) hq0.le
  have hIT2 : Integrable
      (fun ω => smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 2 * V / Real.log x) ω ^ q) μ :=
    integrable_smoothTail_rpow hX ⌊x⌋₊ (by linarith) hq0.le
  have hIM : Integrable (fun ω => meanSquareIntegral F x ω ^ q) μ :=
    integrable_meanSquare_rpow hX hx hq0.le
  
  have hchain : (∫ ω, smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω ^ q ∂μ)
        - Real.exp (-(2 * V * q))
            * ∫ ω, smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 2 * V / Real.log x) ω ^ q ∂μ
      ≤ L4 * M := by
    have hRHS : (∫ ω, (Real.log x * meanSquareIntegral F x ω) ^ q ∂μ) = L4 * M := by
      rw [hL4def, hMdef, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        Real.mul_rpow hlog.le (meanSquareIntegral_nonneg hx1.le ω))
    have hIR : Integrable (fun ω => (Real.log x * meanSquareIntegral F x ω) ^ q) μ := by
      refine (hIM.const_mul (Real.log x ^ q)).congr ?_
      exact Filter.Eventually.of_forall fun ω =>
        (Real.mul_rpow hlog.le (meanSquareIntegral_nonneg hx1.le ω)).symm
    have hmono : (∫ ω, (smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω ^ q
          - Real.exp (-(2 * V * q))
              * smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 2 * V / Real.log x) ω ^ q) ∂μ)
        ≤ ∫ ω, (Real.log x * meanSquareIntegral F x ω) ^ q ∂μ := by
      refine integral_mono_ae (hIT4.sub (hIT2.const_mul _)) hIR ?_
      filter_upwards [integrableOn_smoothTail (IsSteinhausRMF.isBoundedRMF hX.isSteinhausRMF) ⌊x⌋₊
          (show (1 : ℝ) / 2 ≤ 1 / 2 + 4 * V / Real.log x by linarith),
        integrableOn_smoothTail (IsSteinhausRMF.isBoundedRMF hX.isSteinhausRMF) ⌊x⌋₊
          (show (1 : ℝ) / 2 ≤ 1 / 2 + 2 * V / Real.log x by linarith),
        integrableOn_smoothTail (IsSteinhausRMF.isBoundedRMF hX.isSteinhausRMF) ⌊x⌋₊
          (le_refl (1 / 2 : ℝ))]
        with ω i4 i2 ih
      exact rpow_smoothTail_sub_le hx hV hq0.le hq1 i4 i2 ih
    rw [integral_sub hIT4 (hIT2.const_mul _), integral_const_mul, hRHS] at hmono
    exact hmono
  
  have hi : ((2 * Real.pi)⁻¹ * (4 / 5)) ^ q * (L4 * P)
      ≤ ∫ ω, smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω ^ q ∂μ := by
    have hexp : ((2 * Real.pi)⁻¹ * (4 / 5)) ^ q * (L4 * P)
        = ∫ ω, ((2 * Real.pi)⁻¹ * (4 / 5)
            * (Real.log x * chaosShift F x (4 * V / Real.log x) ω)) ^ q ∂μ := by
      rw [hL4def, hPdef, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only
      rw [Real.mul_rpow hbase.le
          (mul_nonneg hlog.le (chaosShift_nonneg (inv_nonneg.2 hlog.le) ω)),
        Real.mul_rpow hlog.le (chaosShift_nonneg (inv_nonneg.2 hlog.le) ω)]
    rw [hexp]
    refine integral_mono_ae ?_ hIT4 ?_
    · exact ((integrable_chaosShift_rpow hX (inv_nonneg.2 hlog.le) hδ0 hq0.le).const_mul
        (((2 * Real.pi)⁻¹ * (4 / 5)) ^ q * Real.log x ^ q)).congr
        (Filter.Eventually.of_forall fun ω => by
          simp only
          rw [Real.mul_rpow hbase.le
              (mul_nonneg hlog.le (chaosShift_nonneg (inv_nonneg.2 hlog.le) ω)),
            Real.mul_rpow hlog.le (chaosShift_nonneg (inv_nonneg.2 hlog.le) ω)]
          ring)
    · filter_upwards [smoothTail_ge_chaosShift hX hδ0 hV1 hlog] with ω hb
      exact Real.rpow_le_rpow
        (mul_nonneg hbase.le (mul_nonneg hlog.le
          (chaosShift_nonneg (inv_nonneg.2 hlog.le) ω))) hb hq0.le
  
  have hii : (∫ ω, smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 2 * V / Real.log x) ω ^ q ∂μ)
      ≤ 8 * (∑' n : ℤ, shiftWeight q n) * ((2 * Real.pi)⁻¹) ^ q * (L4 * P') := by
    have h := integral_rpow_smoothTail_le hX hδ'0 (by linarith) hq1 hlog
    rw [Real.mul_rpow (by positivity) hlog.le] at h
    calc (∫ ω, smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 2 * V / Real.log x) ω ^ q ∂μ)
        ≤ 8 * (∑' n : ℤ, shiftWeight q n) * (((2 * Real.pi)⁻¹) ^ q * Real.log x ^ q) * P' := h
      _ = 8 * (∑' n : ℤ, shiftWeight q n) * ((2 * Real.pi)⁻¹) ^ q * (L4 * P') := by
          rw [hL4def]; ring
  
  have hcq : (2 * Real.pi)⁻¹ * (4 / 5) ≤ ((2 * Real.pi)⁻¹ * (4 / 5)) ^ q := by
    have h := Real.rpow_le_rpow_of_exponent_ge hbase hbase1 hq1
    rwa [Real.rpow_one] at h
  have hCq : 8 * (∑' n : ℤ, shiftWeight q n) * ((2 * Real.pi)⁻¹) ^ q
      ≤ 8 * ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n := by
    have h1 : (∑' n : ℤ, shiftWeight q n) ≤ ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n :=
      tsum_shiftWeight_le (by norm_num) hq23
    have h2 : ((2 * Real.pi)⁻¹) ^ q ≤ 1 := Real.rpow_le_one (by positivity) hinv1 hq0.le
    have h3 : (0 : ℝ) ≤ ∑' n : ℤ, shiftWeight q n :=
      tsum_nonneg fun n => shiftWeight_nonneg q n
    have h4 : (0 : ℝ) ≤ ((2 * Real.pi)⁻¹) ^ q := Real.rpow_nonneg (by positivity) q
    nlinarith
  
  have hE : (0 : ℝ) < Real.exp (-(2 * V * q)) := Real.exp_pos _
  have hfinal : L4 * ((2 * Real.pi)⁻¹ * (4 / 5) * P
      - (8 * ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n) * Real.exp (-(2 * V * q)) * P')
      ≤ L4 * M := by
    refine le_trans ?_ hchain
    have hlow : L4 * ((2 * Real.pi)⁻¹ * (4 / 5) * P)
        ≤ ∫ ω, smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 4 * V / Real.log x) ω ^ q ∂μ := by
      refine le_trans ?_ hi
      have : L4 * ((2 * Real.pi)⁻¹ * (4 / 5) * P)
          ≤ L4 * (((2 * Real.pi)⁻¹ * (4 / 5)) ^ q * P) := by
        refine mul_le_mul_of_nonneg_left ?_ hL40.le
        exact mul_le_mul_of_nonneg_right hcq hP0
      nlinarith [this]
    have hup : Real.exp (-(2 * V * q))
        * ∫ ω, smoothTailIntegral F ⌊x⌋₊ (1 / 2 + 2 * V / Real.log x) ω ^ q ∂μ
        ≤ L4 * ((8 * ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n) * Real.exp (-(2 * V * q)) * P') := by
      have h := mul_le_mul_of_nonneg_left hii hE.le
      have h2 : Real.exp (-(2 * V * q))
          * (8 * (∑' n : ℤ, shiftWeight q n) * ((2 * Real.pi)⁻¹) ^ q * (L4 * P'))
          ≤ L4 * ((8 * ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n)
              * Real.exp (-(2 * V * q)) * P') := by
        have hLP : (0 : ℝ) ≤ L4 * P' := mul_nonneg hL40.le hP'0
        nlinarith [mul_le_mul_of_nonneg_right hCq (mul_nonneg hE.le hLP)]
      linarith
    linarith
  have := le_of_mul_le_mul_left hfinal hL40
  linarith

theorem meanSquare_ge_chaosShift :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
        ∀ x q V : ℝ, Real.exp 1 ≤ x → 2 / 3 ≤ q → q ≤ 1 → 0 ≤ V →
          4 * V / Real.log x ≤ 1 / 2 →
          c * (∫ ω, chaosShift f x (4 * V / Real.log x) ω ^ q ∂μ)
              - C * Real.exp (-(2 * V * q))
                  * ∫ ω, chaosShift f x (2 * V / Real.log x) ω ^ q ∂μ
            ≤ ∫ ω, meanSquareIntegral f x ω ^ q ∂μ := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbase : (0 : ℝ) < (2 * Real.pi)⁻¹ * (4 / 5) := by positivity
  have hinv1 : (2 * Real.pi)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right; linarith
  have hbase1 : (2 * Real.pi)⁻¹ * (4 / 5) ≤ 1 := by nlinarith [hbase.le]
  have hw23 : (0 : ℝ) < 8 * ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n := by
    have h0 : (0 : ℝ) < ∑' n : ℤ, shiftWeight (2 / 3 : ℝ) n :=
      (summable_shiftWeight (by norm_num)).tsum_pos
        (fun n => shiftWeight_nonneg _ n) 0 (shiftWeight_pos _ 0)
    linarith
  exact ⟨meanSquareChaosLower, meanSquareChaosUpper, hbase, hw23,
    meanSquare_ge_chaosShift_named⟩

end RMF
end HarperUnit85

/- Source: RMF.Reduction.WindowSum -/
section HarperUnit86
open MeasureTheory

namespace RMF

variable {Ω : Type*}

lemma image_div_Ioc {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a ≤ b) :
    (fun t => x / t) '' Set.Ioc a b = Set.Ico (x / b) (x / a) := by
  have hb : (0 : ℝ) < b := lt_of_lt_of_le ha hab
  ext z
  simp only [Set.mem_image, Set.mem_Ioc, Set.mem_Ico]
  constructor
  · rintro ⟨t, ⟨hat, htb⟩, rfl⟩
    have ht0 : (0 : ℝ) < t := lt_trans ha hat
    refine ⟨?_, ?_⟩
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ ht0 htb) hx.le
    · have hgap : x / a - x / t = x * (t - a) / (a * t) := by field_simp
      have hpos : (0 : ℝ) < x * (t - a) / (a * t) :=
        div_pos (by nlinarith) (by positivity)
      linarith
  · rintro ⟨h1, h2⟩
    have hz0 : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) h1
    refine ⟨x / z, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hz0]
      rw [lt_div_iff₀ ha] at h2
      linarith
    · rw [div_le_iff₀ hz0]
      rw [div_le_iff₀ hb] at h1
      linarith
    · field_simp

lemma setIntegral_comp_div {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a ≤ b) (G : ℝ → ℝ) :
    (∫ t in Set.Ioc a b, G (x / t)) = x * ∫ z in Set.Ioc (x / b) (x / a), G z / z ^ 2 := by
  have hb : (0 : ℝ) < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ t ∈ Set.Ioc a b,
      HasDerivWithinAt (fun t => x / t) (-(x / t ^ 2)) (Set.Ioc a b) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans ha ht.1)
    have h := (hasDerivAt_inv ht0).const_mul x
    have he : x * -(t ^ 2)⁻¹ = -(x / t ^ 2) := by field_simp
    rw [he] at h
    have h2 : (fun u : ℝ => x * u⁻¹) = fun u : ℝ => x / u := by
      funext u
      rw [div_eq_mul_inv]
    rw [h2] at h
    exact h.hasDerivWithinAt
  have hinj : Set.InjOn (fun t => x / t) (Set.Ioc a b) := by
    intro u hu v hv huv
    have hu0 : (0 : ℝ) < u := lt_trans ha hu.1
    have hv0 : (0 : ℝ) < v := lt_trans ha hv.1
    simp only at huv
    field_simp at huv
    linarith
  have hmain := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioc hderiv hinj (fun z => x * (G z / z ^ 2))
  rw [image_div_Ioc hx ha hab] at hmain
  have hrhs : (∫ t in Set.Ioc a b, |-(x / t ^ 2)| • (x * (G (x / t) / (x / t) ^ 2)))
      = ∫ t in Set.Ioc a b, G (x / t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans ha ht.1
    rw [smul_eq_mul, abs_neg, abs_of_nonneg (by positivity)]
    field_simp
  rw [hrhs, MeasureTheory.integral_Ico_eq_integral_Ioc, integral_const_mul] at hmain
  exact hmain.symm

lemma norm_randomSum_div_le (f : Ω → ArithmeticFunction ℂ) {x t : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t)
    (ω : Ω) : ‖randomSum f (x / t) ω‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f ω n‖ := by
  have h : x / t ≤ x := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact norm_randomSum_le_of_le f h ω

lemma integrableOn_normSq_randomSum_div (f : Ω → ArithmeticFunction ℂ) {x c d : ℝ} (hx : 0 ≤ x)
    (hc : 1 ≤ c) (ω : Ω) :
    IntegrableOn (fun t => ‖randomSum f (x / t) ω‖ ^ 2) (Set.Ioc c d) := by
  refine Measure.integrableOn_of_bounded (M := (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f ω n‖) ^ 2)
    measure_Ioc_lt_top.ne
    ((measurable_randomSum_div f x ω).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_randomSum_div_le f hx (le_trans hc ht.1.le) ω) 2

theorem half_setIntegral_le_window_sumOf :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ G : ℝ → ℝ, (∀ t, 0 ≤ G t) →
      (∀ c d : ℝ, 1 ≤ c → IntegrableOn G (Set.Ioc c d)) →
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
        (∀ p : ℕ, p.Prime → Real.sqrt x < p → (p : ℝ) ≤ x → p ∈ S) →
        1 / 2 * (∫ t in Set.Ioc (Real.sqrt x * (1 + 1 / Real.log x)) x, G t)
          ≤ ∑ p ∈ S, Real.log p * (Real.log x / p
              * ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)), G t) := by
  obtain ⟨x₀, hw⟩ := window_weight_ge
  refine ⟨max x₀ 4, fun x hx G hG0 hGi S hSp hS => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hXpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  set r : ℝ := 1 + 1 / Real.log x with hrdef
  have hr0 : (0 : ℝ) < r := by
    have : (0 : ℝ) < 1 / Real.log x := by positivity
    linarith
  have hr1 : (1 : ℝ) < r := by
    have : (0 : ℝ) < 1 / Real.log x := by positivity
    linarith
  have hsq1 : (1 : ℝ) ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq0 : (0 : ℝ) < Real.sqrt x := by linarith
  set a : ℝ := Real.sqrt x * r with hadef
  have hsqa : Real.sqrt x < a := by nlinarith
  have ha1 : (1 : ℝ) ≤ a := by linarith
  set c : ℕ → ℝ := fun p => Real.log p * (Real.log x / p) with hcdef
  have hc0 : ∀ p : ℕ, 0 ≤ c p := by
    intro p
    rw [hcdef]
    exact mul_nonneg (Real.log_natCast_nonneg p) (by positivity)
  
  have hIG : IntegrableOn G (Set.Ioc a x) := hGi a x ha1
  have hIind : ∀ p : ℕ, IntegrableOn (Set.indicator (Set.Ioc (p : ℝ) ((p : ℝ) * r)) G)
      (Set.Ioc a x) := fun p => hIG.indicator measurableSet_Ioc
  
  have hstep1 : ∀ p ∈ S, (∫ t in Set.Ioc a x,
      Set.indicator (Set.Ioc (p : ℝ) ((p : ℝ) * r)) G t)
      ≤ ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * r), G t := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hSp p hp).two_le
    rw [setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_mono_set (hGi p (p * r) (by linarith))
      (Filter.Eventually.of_forall hG0) ?_
    exact Filter.Eventually.of_forall (fun _ hx => hx.2)
  
  have hstep2 : (∫ t in Set.Ioc a x, ∑ p ∈ S, c p *
      Set.indicator (Set.Ioc (p : ℝ) ((p : ℝ) * r)) G t)
      = ∑ p ∈ S, c p * ∫ t in Set.Ioc a x,
          Set.indicator (Set.Ioc (p : ℝ) ((p : ℝ) * r)) G t := by
    rw [integral_finsetSum _ fun p _ => (hIind p).const_mul (c p)]
    exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _
  
  have hstep3 : ∀ t ∈ Set.Ioc a x, 1 / 2 * G t ≤ ∑ p ∈ S, c p *
      Set.indicator (Set.Ioc (p : ℝ) ((p : ℝ) * r)) G t := by
    intro t ht
    have hat : a < t := ht.1
    have htx : t ≤ x := ht.2
    have hsqt : Real.sqrt x ≤ t := le_of_lt (lt_trans hsqa hat)
    
    set W : Finset ℕ := S.filter (fun q : ℕ => (q : ℝ) < t ∧ t ≤ (q : ℝ) * r) with hWdef
    have hmem : ∀ p : ℕ, p.Prime → (p : ℝ) < t → t ≤ (p : ℝ) * r → p ∈ W := by
      intro p hprime hpt htp
      rw [hWdef]
      refine Finset.mem_filter.2 ⟨hS p hprime ?_ (le_of_lt (lt_of_lt_of_le hpt htx)), hpt, htp⟩
      nlinarith
    have hweight := hw x t hxx₀ hsqt htx W hmem
    
    have hcollapse : (∑ p ∈ S, c p *
        Set.indicator (Set.Ioc (p : ℝ) ((p : ℝ) * r)) G t) = (∑ p ∈ W, c p) * G t := by
      rw [Finset.sum_mul, hWdef, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : (p : ℝ) < t ∧ t ≤ (p : ℝ) * r
      · rw [if_pos hp, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hp.1, hp.2⟩)]
      · rw [if_neg hp, Set.indicator_of_notMem (fun hm => hp (Set.mem_Ioc.1 hm)), mul_zero]
    rw [hcollapse]
    have hcsum : (1 : ℝ) / 2 ≤ ∑ p ∈ W, c p := by
      refine le_trans hweight (le_of_eq ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [hcdef]; ring
    nlinarith [hG0 t]
  
  have hI2 : IntegrableOn (fun t => ∑ p ∈ S, c p *
      Set.indicator (Set.Ioc (p : ℝ) ((p : ℝ) * r)) G t) (Set.Ioc a x) :=
    integrable_finsetSum _ fun p _ => (hIind p).const_mul (c p)
  calc 1 / 2 * (∫ t in Set.Ioc a x, G t)
      = ∫ t in Set.Ioc a x, 1 / 2 * G t := (integral_const_mul _ _).symm
    _ ≤ ∫ t in Set.Ioc a x, ∑ p ∈ S, c p *
          Set.indicator (Set.Ioc (p : ℝ) ((p : ℝ) * r)) G t :=
        setIntegral_mono_on (hIG.const_mul _) hI2 measurableSet_Ioc hstep3
    _ = ∑ p ∈ S, c p * ∫ t in Set.Ioc a x,
          Set.indicator (Set.Ioc (p : ℝ) ((p : ℝ) * r)) G t := hstep2
    _ ≤ ∑ p ∈ S, c p * ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * r), G t :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hstep1 p hp) (hc0 p)
    _ = ∑ p ∈ S, Real.log p * (Real.log x / p
          * ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * r), G t) :=
        Finset.sum_congr rfl fun p _ => by rw [hcdef]; ring

theorem half_setIntegral_le_window_sum :
    ∃ x₀ : ℝ, ∀ (f : Ω → ArithmeticFunction ℂ) (ω : Ω) (x : ℝ), x₀ ≤ x →
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
        (∀ p : ℕ, p.Prime → Real.sqrt x < p → (p : ℝ) ≤ x → p ∈ S) →
        1 / 2 * (∫ t in Set.Ioc (Real.sqrt x * (1 + 1 / Real.log x)) x,
            ‖randomSum f (x / t) ω‖ ^ 2)
          ≤ ∑ p ∈ S, Real.log p * (Real.log x / p
              * ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)),
                  ‖randomSum f (x / t) ω‖ ^ 2) := by
  obtain ⟨x₀, h⟩ := half_setIntegral_le_window_sumOf
  exact ⟨max x₀ 0, fun f ω x hx S hSp hS =>
    h x (le_trans (le_max_left _ _) hx) _ (fun t => by positivity)
      (fun c d hc => integrableOn_normSq_randomSum_div f (le_trans (le_max_right _ _) hx) hc ω)
      S hSp hS⟩

theorem half_meanSquare_le_window_sum :
    ∃ x₀ : ℝ, ∀ (f : Ω → ArithmeticFunction ℂ) (ω : Ω) (x : ℝ), x₀ ≤ x →
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
        (∀ p : ℕ, p.Prime → Real.sqrt x < p → (p : ℝ) ≤ x → p ∈ S) →
        1 / 2 * (x * ∫ z in Set.Ioc 1 (Real.sqrt x / (1 + 1 / Real.log x)),
            ‖randomSum f z ω‖ ^ 2 / z ^ 2)
          ≤ ∑ p ∈ S, Real.log p * (Real.log x / p
              * ∫ t in Set.Ioc (p : ℝ) ((p : ℝ) * (1 + 1 / Real.log x)),
                  ‖randomSum f (x / t) ω‖ ^ 2) := by
  obtain ⟨x₀, hswap⟩ := half_setIntegral_le_window_sum (Ω := Ω)
  refine ⟨max x₀ 4, fun f ω x hx S hSp hS => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hXpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hX1 : (1 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    nlinarith [Real.exp_one_lt_d9]
  set r : ℝ := 1 + 1 / Real.log x with hrdef
  have hr0 : (0 : ℝ) < r := by
    have : (0 : ℝ) < 1 / Real.log x := by positivity
    linarith
  have hr2 : r ≤ 2 := by
    have h : 1 / Real.log x ≤ 1 := by
      rw [div_le_one hXpos]
      linarith
    linarith
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hsq2 : (2 : ℝ) ≤ Real.sqrt x := by
    have h4 : Real.sqrt 4 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h4
  have hsq0 : (0 : ℝ) < Real.sqrt x := by linarith
  have ha0 : (0 : ℝ) < Real.sqrt x * r := by positivity
  have hax : Real.sqrt x * r ≤ x := by nlinarith
  have h1 : x / x = 1 := div_self (ne_of_gt hx0)
  have h2 : x / (Real.sqrt x * r) = Real.sqrt x / r := by
    field_simp
    nlinarith
  have hsubst : (∫ t in Set.Ioc (Real.sqrt x * r) x, ‖randomSum f (x / t) ω‖ ^ 2)
      = x * ∫ z in Set.Ioc 1 (Real.sqrt x / r), ‖randomSum f z ω‖ ^ 2 / z ^ 2 := by
    have h := setIntegral_comp_div hx0 ha0 hax (fun z => ‖randomSum f z ω‖ ^ 2)
    rw [h1, h2] at h
    exact h
  rw [← hsubst]
  exact hswap f ω x hxx₀ S hSp hS

end RMF
end HarperUnit86

/- Source: RMF.EulerProduct.TwoPointClosed -/
section HarperUnit87
open MeasureTheory Complex ComplexConjugate Metric Real

namespace RMF

lemma integral_steinhausLaw_eq_circleAverage_complex {g : ℂ → ℂ} (hg : Measurable g) :
    ∫ z, g z ∂steinhausLaw = circleAverage g 0 1 := by
  have hmap : ∀ θ : ℝ, circleMap 0 1 θ = circleAngle θ := by
    intro θ; simp [circleMap, circleAngle]
  have hper : Function.Periodic (fun θ : ℝ => g (circleAngle θ)) (2 * π) := by
    intro θ
    simp only [circleAngle]
    rw [show ((θ + 2 * π : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + 2 * π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at hshift
  rw [steinhausLaw, integral_smul_measure,
    integral_map measurable_circleAngle.aemeasurable hg.aestronglyMeasurable,
    toReal_steinhaus_const, ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    hshift, circleAverage]
  simp only [hmap]

lemma one_sub_mul_ne_zero_of_norm_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) :
    1 - z * w ≠ 0 := by
  intro h
  have h1 : z * w = 1 := by linear_combination -h
  have hlt : ‖z * w‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ = ‖w‖ := one_mul _
      _ < 1 := hw
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

lemma norm_inv_one_sub_mul_le {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) :
    ‖(1 - z * w)⁻¹‖ ≤ (1 - ‖w‖)⁻¹ := by
  have hpos : 0 < 1 - ‖w‖ := by linarith
  have hlow : 1 - ‖w‖ ≤ ‖1 - z * w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z * w)
    rw [norm_one, norm_mul, hz, one_mul] at h
    exact h
  rw [norm_inv]
  exact inv_anti₀ hpos hlow

lemma measurable_inv_one_sub_mul (w : ℂ) : Measurable fun z : ℂ => (1 - z * w)⁻¹ :=
  (measurable_const.sub (measurable_id.mul measurable_const)).inv

lemma integrable_inv_one_sub_mul {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (fun z : ℂ => (1 - z * w)⁻¹) steinhausLaw := by
  refine (integrable_const ((1 - ‖w‖)⁻¹)).mono'
    (measurable_inv_one_sub_mul w).aestronglyMeasurable ?_
  filter_upwards [norm_eq_one_steinhausLaw] with z hz
  exact norm_inv_one_sub_mul_le hz hw

lemma differentiableOn_inv_one_sub_mul {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (fun z : ℂ => (1 - z * w)⁻¹) (closedBall 0 1) := by
  intro z hz
  have hz1 : ‖z‖ ≤ 1 := by simpa using hz
  have hd : DifferentiableAt ℂ (fun z : ℂ => 1 - z * w) z := by fun_prop
  exact (hd.inv (one_sub_mul_ne_zero_of_norm_le hz1 hw)).differentiableWithinAt

lemma integral_inv_one_sub_mul_steinhausLaw {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ z, (1 - z * w)⁻¹ ∂steinhausLaw = 1 := by
  rw [integral_steinhausLaw_eq_circleAverage_complex (measurable_inv_one_sub_mul w)]
  have hcl : DiffContOnCl ℂ (fun z : ℂ => (1 - z * w)⁻¹) (ball (0 : ℂ) |1|) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [abs_one, closure_ball (0 : ℂ) one_ne_zero]
    exact differentiableOn_inv_one_sub_mul hw
  rw [hcl.circleAverage]
  simp

lemma integral_inv_mul_inv_steinhausLaw {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    ∫ z, (1 - z * w₁)⁻¹ * (1 - z * w₂)⁻¹ ∂steinhausLaw = 1 := by
  rw [integral_steinhausLaw_eq_circleAverage_complex
    (show Measurable fun z : ℂ => (1 - z * w₁)⁻¹ * (1 - z * w₂)⁻¹ from
      (measurable_inv_one_sub_mul w₁).mul (measurable_inv_one_sub_mul w₂))]
  have hcl : DiffContOnCl ℂ (fun z : ℂ => (1 - z * w₁)⁻¹ * (1 - z * w₂)⁻¹)
      (ball (0 : ℂ) |1|) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [abs_one, closure_ball (0 : ℂ) one_ne_zero]
    exact (differentiableOn_inv_one_sub_mul h₁).mul (differentiableOn_inv_one_sub_mul h₂)
  rw [hcl.circleAverage]
  simp

lemma one_sub_sq_norm_mul_sq_norm_inv {a : ℂ} (ha : a ≠ 1) :
    (1 - ‖a‖ ^ 2) * ‖(1 - a)⁻¹‖ ^ 2 = 2 * ((1 - a)⁻¹).re - 1 := by
  have hu : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hN : Complex.normSq (1 - a) ≠ 0 := (Complex.normSq_eq_zero (z := 1 - a)).not.2 hu
  have key : 1 - Complex.normSq a = 2 * (1 - a).re - Complex.normSq (1 - a) := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  rw [norm_inv, inv_pow, Complex.sq_norm, Complex.sq_norm, Complex.inv_re, key]
  field_simp

lemma inv_one_sub_mul_inv_one_sub {a b : ℂ} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a * b ≠ 1) :
    (1 - a)⁻¹ * (1 - b)⁻¹ = (1 - a * b)⁻¹ * ((1 - a)⁻¹ + (1 - b)⁻¹ - 1) := by
  have h1 : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have h2 : (1 - b) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  have h3 : (1 - a * b) ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  field_simp
  ring

lemma ne_one_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) : a ≠ 1 := by
  rintro rfl
  simp at ha

lemma integral_inv_mul_conj_inv_steinhausLaw {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    ∫ z, (1 - z * w₁)⁻¹ * conj (1 - z * w₂)⁻¹ ∂steinhausLaw = (1 - w₁ * conj w₂)⁻¹ := by
  have hv : ‖w₁ * conj w₂‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg w₁, norm_nonneg w₂]
  have hae : ∀ᵐ z ∂steinhausLaw, (1 - z * w₁)⁻¹ * conj (1 - z * w₂)⁻¹
      = (1 - w₁ * conj w₂)⁻¹ * ((1 - z * w₁)⁻¹ + conj (1 - z * w₂)⁻¹ - 1) := by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    have hzw₁ : ‖z * w₁‖ < 1 := by rw [norm_mul, hz, one_mul]; exact h₁
    have hzw₂ : ‖conj (z * w₂)‖ < 1 := by rw [Complex.norm_conj, norm_mul, hz, one_mul]; exact h₂
    have hprod : z * w₁ * conj (z * w₂) = w₁ * conj w₂ := by
      have hzz : z * conj z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
        norm_num
      rw [map_mul]
      linear_combination (w₁ * conj w₂) * hzz
    have key := inv_one_sub_mul_inv_one_sub (ne_one_of_norm_lt_one hzw₁)
      (ne_one_of_norm_lt_one hzw₂) (by rw [hprod]; exact ne_one_of_norm_lt_one hv)
    rw [hprod] at key
    rw [map_inv₀, map_sub, map_one]
    exact key
  rw [integral_congr_ae hae, integral_const_mul]
  have hi₁ := integrable_inv_one_sub_mul h₁
  have hi₂ : Integrable (fun z : ℂ => conj (1 - z * w₂)⁻¹) steinhausLaw := by
    refine (integrable_const ((1 - ‖w₂‖)⁻¹)).mono'
      (Complex.continuous_conj.measurable.comp
        (measurable_inv_one_sub_mul w₂)).aestronglyMeasurable ?_
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    rw [Complex.norm_conj]
    exact norm_inv_one_sub_mul_le hz h₂
  have hsum : Integrable (fun z : ℂ => (1 - z * w₁)⁻¹ + conj (1 - z * w₂)⁻¹) steinhausLaw :=
    hi₁.add hi₂
  rw [integral_sub hsum (integrable_const _), integral_add hi₁ hi₂, integral_conj,
    integral_inv_one_sub_mul_steinhausLaw h₁, integral_inv_one_sub_mul_steinhausLaw h₂]
  simp

set_option maxHeartbeats 700000 in

theorem integral_local_two_point_eq {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    ∫ z, ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2 ∂steinhausLaw
      = (1 - ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2)
          / ((1 - ‖w₁‖ ^ 2) * (1 - ‖w₂‖ ^ 2) * ‖1 - w₁ * conj w₂‖ ^ 2) := by
  set g₁ : ℂ → ℂ := fun z => (1 - z * w₁)⁻¹ with hg₁
  set g₂ : ℂ → ℂ := fun z => (1 - z * w₂)⁻¹ with hg₂
  set v : ℂ := w₁ * conj w₂ with hvdef
  have hv : ‖v‖ < 1 := by
    rw [hvdef, norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg w₁, norm_nonneg w₂]
  have hc₁ : 0 < 1 - ‖w₁‖ ^ 2 := by nlinarith [norm_nonneg w₁]
  have hc₂ : 0 < 1 - ‖w₂‖ ^ 2 := by nlinarith [norm_nonneg w₂]
  
  have hae : ∀ᵐ z ∂steinhausLaw, ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2
      = (1 - ‖w₁‖ ^ 2)⁻¹ * (1 - ‖w₂‖ ^ 2)⁻¹
          * (2 * (g₁ z * g₂ z).re + 2 * (g₁ z * conj (g₂ z)).re
              - 2 * (g₁ z).re - 2 * (g₂ z).re + 1) := by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    have hzw₁ : ‖z * w₁‖ < 1 := by rw [norm_mul, hz, one_mul]; exact h₁
    have hzw₂ : ‖z * w₂‖ < 1 := by rw [norm_mul, hz, one_mul]; exact h₂
    have e₁ := one_sub_sq_norm_mul_sq_norm_inv (ne_one_of_norm_lt_one hzw₁)
    have e₂ := one_sub_sq_norm_mul_sq_norm_inv (ne_one_of_norm_lt_one hzw₂)
    rw [norm_mul, hz, one_mul] at e₁ e₂
    have hsq₁ : ‖(1 - z * w₁)⁻¹‖ ^ 2 = (1 - ‖w₁‖ ^ 2)⁻¹ * (2 * (g₁ z).re - 1) := by
      rw [← e₁]; field_simp
    have hsq₂ : ‖(1 - z * w₂)⁻¹‖ ^ 2 = (1 - ‖w₂‖ ^ 2)⁻¹ * (2 * (g₂ z).re - 1) := by
      rw [← e₂]; field_simp
    rw [hsq₁, hsq₂]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  
  have hi₁ := integrable_inv_one_sub_mul h₁
  have hi₂ := integrable_inv_one_sub_mul h₂
  have hbnd : ∀ {w : ℂ}, ‖w‖ < 1 → ∀ᵐ z ∂steinhausLaw, ‖(1 - z * w)⁻¹‖ ≤ (1 - ‖w‖)⁻¹ :=
    fun hw => by
      filter_upwards [norm_eq_one_steinhausLaw] with z hz
      exact norm_inv_one_sub_mul_le hz hw
  have hi₁₂ : Integrable (fun z => g₁ z * g₂ z) steinhausLaw := by
    refine (integrable_const ((1 - ‖w₁‖)⁻¹ * (1 - ‖w₂‖)⁻¹)).mono'
      ((measurable_inv_one_sub_mul w₁).mul (measurable_inv_one_sub_mul w₂)).aestronglyMeasurable
      ?_
    filter_upwards [hbnd h₁, hbnd h₂] with z hz₁ hz₂
    rw [norm_mul]
    exact mul_le_mul hz₁ hz₂ (norm_nonneg _) (by have := norm_nonneg w₁; positivity)
  have hi₁₂' : Integrable (fun z => g₁ z * conj (g₂ z)) steinhausLaw := by
    refine (integrable_const ((1 - ‖w₁‖)⁻¹ * (1 - ‖w₂‖)⁻¹)).mono'
      ((measurable_inv_one_sub_mul w₁).mul
        (Complex.continuous_conj.measurable.comp
          (measurable_inv_one_sub_mul w₂))).aestronglyMeasurable ?_
    filter_upwards [hbnd h₁, hbnd h₂] with z hz₁ hz₂
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hz₁ hz₂ (norm_nonneg _) (by have := norm_nonneg w₁; positivity)
  have I₁₂ : ∫ z, (g₁ z * g₂ z).re ∂steinhausLaw = 1 := by
    have hre := integral_re hi₁₂
    simp only [RCLike.re_to_complex] at hre
    rw [hre]
    simp only [hg₁, hg₂]
    rw [integral_inv_mul_inv_steinhausLaw h₁ h₂, Complex.one_re]
  have I₁₂' : ∫ z, (g₁ z * conj (g₂ z)).re ∂steinhausLaw = ((1 - v)⁻¹).re := by
    have hre := integral_re hi₁₂'
    simp only [RCLike.re_to_complex] at hre
    rw [hre]
    simp only [hg₁, hg₂]
    rw [integral_inv_mul_conj_inv_steinhausLaw h₁ h₂]
  have I₁ : ∫ z, (g₁ z).re ∂steinhausLaw = 1 := by
    have hre := integral_re hi₁
    simp only [RCLike.re_to_complex] at hre
    rw [hre]
    rw [integral_inv_one_sub_mul_steinhausLaw h₁, Complex.one_re]
  have I₂ : ∫ z, (g₂ z).re ∂steinhausLaw = 1 := by
    have hre := integral_re hi₂
    simp only [RCLike.re_to_complex] at hre
    rw [hre]
    rw [integral_inv_one_sub_mul_steinhausLaw h₂, Complex.one_re]
  have hr₁₂ : Integrable (fun z => (g₁ z * g₂ z).re) steinhausLaw := hi₁₂.re
  have hr₁₂' : Integrable (fun z => (g₁ z * conj (g₂ z)).re) steinhausLaw := hi₁₂'.re
  have hr₁ : Integrable (fun z => (g₁ z).re) steinhausLaw := hi₁.re
  have hr₂ : Integrable (fun z => (g₂ z).re) steinhausLaw := hi₂.re
  rw [integral_congr_ae hae, integral_const_mul]
  have hlin : ∫ z, (2 * (g₁ z * g₂ z).re + 2 * (g₁ z * conj (g₂ z)).re
        - 2 * (g₁ z).re - 2 * (g₂ z).re + 1) ∂steinhausLaw
      = 2 * ((1 - v)⁻¹).re - 1 := by
    have ha := hr₁₂.const_mul (2 : ℝ)
    have hb := hr₁₂'.const_mul (2 : ℝ)
    have hc := hr₁.const_mul (2 : ℝ)
    have hd := hr₂.const_mul (2 : ℝ)
    have iab := integral_add ha hb
    have iabc := integral_sub (ha.add hb) hc
    have iabcd := integral_sub ((ha.add hb).sub hc) hd
    have iall := integral_add (((ha.add hb).sub hc).sub hd) (integrable_const (1 : ℝ))
    simp only [Pi.add_apply, Pi.sub_apply] at iab iabc iabcd iall
    rw [iall, iabcd, iabc, iab,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      I₁₂, I₁₂', I₁, I₂]
    simp
    ring
  rw [hlin]
  
  have ev := one_sub_sq_norm_mul_sq_norm_inv (ne_one_of_norm_lt_one hv)
  rw [← ev]
  have hnv : ‖v‖ ^ 2 = ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 := by
    rw [hvdef, norm_mul, Complex.norm_conj]; ring
  have h1v : ‖1 - v‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact sub_ne_zero.2 (Ne.symm (ne_one_of_norm_lt_one hv))
  rw [hnv, norm_inv, inv_pow]
  field_simp

lemma abs_log_one_sub_le_of_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 50) :
    |Real.log (1 - x)| ≤ 1.021 * x := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; linarith) 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, abs_of_nonneg hx0] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma abs_log_one_sub_add_le_of_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 50) :
    |Real.log (1 - x) + x| ≤ 1.021 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
    div_one, abs_of_nonneg hx0] at h
  rw [add_comm]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

lemma abs_re_log_one_sub_add_le {v : ℂ} (hv : ‖v‖ ≤ 1 / 50) :
    |(Complex.log (1 - v)).re + v.re| ≤ 0.511 * ‖v‖ ^ 2 := by
  have hv1 : ‖-v‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_sub_self_le hv1
  rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  have hre : |(Complex.log (1 - v)).re + v.re| ≤ ‖Complex.log (1 - v) + v‖ := by
    rw [← Complex.add_re]
    exact Complex.abs_re_le_norm _
  refine hre.trans (h.trans ?_)
  have hpos : 0 < 1 - ‖v‖ := by linarith
  have hinv : (1 - ‖v‖)⁻¹ ≤ 50 / 49 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hsq : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  calc ‖v‖ ^ 2 * (1 - ‖v‖)⁻¹ / 2 ≤ ‖v‖ ^ 2 * (50 / 49) / 2 := by gcongr
    _ ≤ 0.511 * ‖v‖ ^ 2 := by nlinarith

theorem abs_log_local_two_point_sub_le_quartic {w₁ w₂ : ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 0.136) (h₁ : ‖w₁‖ ≤ δ) (h₂ : ‖w₂‖ ≤ δ) :
    |Real.log (∫ z, ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2 ∂steinhausLaw)
        - ‖w₁ + w₂‖ ^ 2| ≤ 4.1 * δ ^ 4 := by
  have hδ2 : δ ^ 2 ≤ 1 / 50 := by
    calc δ ^ 2 ≤ 0.136 ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
      _ ≤ 1 / 50 := by norm_num
  have hδ4 : δ ^ 4 ≤ 1 / 50 := by
    calc δ ^ 4 = (δ ^ 2) ^ 2 := by ring
      _ ≤ (1 / 50) ^ 2 := pow_le_pow_left₀ (sq_nonneg δ) hδ2 2
      _ ≤ 1 / 50 := by norm_num
  have h4pos : 0 ≤ δ ^ 4 := by positivity
  have hn₁ : ‖w₁‖ < 1 := by linarith
  have hn₂ : ‖w₂‖ < 1 := by linarith
  have hu₁δ : ‖w₁‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have hu₂δ : ‖w₂‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  have hvn : ‖w₁ * conj w₂‖ = ‖w₁‖ * ‖w₂‖ := by rw [norm_mul, Complex.norm_conj]
  have hvδ : ‖w₁ * conj w₂‖ ≤ δ ^ 2 := by
    rw [hvn]
    calc ‖w₁‖ * ‖w₂‖ ≤ δ * δ := mul_le_mul h₁ h₂ (norm_nonneg _) hδ0
      _ = δ ^ 2 := by ring
  have hv1 : ‖w₁ * conj w₂‖ < 1 := by linarith
  rw [integral_local_two_point_eq hn₁ hn₂]
  set u₁ := ‖w₁‖ ^ 2 with hu₁
  set u₂ := ‖w₂‖ ^ 2 with hu₂
  set v := w₁ * conj w₂ with hvdef
  have hu₁0 : 0 ≤ u₁ := by positivity
  have hu₂0 : 0 ≤ u₂ := by positivity
  have hs0 : 0 ≤ u₁ * u₂ := mul_nonneg hu₁0 hu₂0
  have hsδ : u₁ * u₂ ≤ δ ^ 4 := by
    calc u₁ * u₂ ≤ δ ^ 2 * δ ^ 2 := mul_le_mul hu₁δ hu₂δ hu₂0 (sq_nonneg δ)
      _ = δ ^ 4 := by ring
  have hs1 : 0 < 1 - u₁ * u₂ := by linarith
  have h1u₁ : 0 < 1 - u₁ := by linarith
  have h1u₂ : 0 < 1 - u₂ := by linarith
  have h1v : 0 < ‖1 - v‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (ne_one_of_norm_lt_one hv1)))
  
  have hlogA : Real.log ((1 - u₁ * u₂) / ((1 - u₁) * (1 - u₂) * ‖1 - v‖ ^ 2))
      = Real.log (1 - u₁ * u₂) - Real.log (1 - u₁) - Real.log (1 - u₂)
          - 2 * (Complex.log (1 - v)).re := by
    rw [Real.log_div hs1.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul h1u₁.ne' h1u₂.ne', Real.log_pow, Complex.log_re]
    push_cast
    ring
  have hM : ‖w₁ + w₂‖ ^ 2 = u₁ + u₂ + 2 * v.re := by
    rw [Complex.sq_norm, Complex.normSq_add, hu₁, hu₂, Complex.sq_norm, Complex.sq_norm]
  rw [hlogA, hM]
  have e1 := abs_log_one_sub_le_of_le hs0 (by linarith)
  have e2 := abs_log_one_sub_add_le_of_le hu₁0 (by linarith)
  have e3 := abs_log_one_sub_add_le_of_le hu₂0 (by linarith)
  have e4 := abs_re_log_one_sub_add_le (v := v) (by linarith)
  have hu₁sq : u₁ ^ 2 ≤ δ ^ 4 := by
    calc u₁ ^ 2 ≤ (δ ^ 2) ^ 2 := pow_le_pow_left₀ hu₁0 hu₁δ 2
      _ = δ ^ 4 := by ring
  have hu₂sq : u₂ ^ 2 ≤ δ ^ 4 := by
    calc u₂ ^ 2 ≤ (δ ^ 2) ^ 2 := pow_le_pow_left₀ hu₂0 hu₂δ 2
      _ = δ ^ 4 := by ring
  have hvsq : ‖v‖ ^ 2 ≤ δ ^ 4 := by
    calc ‖v‖ ^ 2 ≤ (δ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hvδ 2
      _ = δ ^ 4 := by ring
  have hsplit : Real.log (1 - u₁ * u₂) - Real.log (1 - u₁) - Real.log (1 - u₂)
        - 2 * (Complex.log (1 - v)).re - (u₁ + u₂ + 2 * v.re)
      = Real.log (1 - u₁ * u₂) - (Real.log (1 - u₁) + u₁) - (Real.log (1 - u₂) + u₂)
          - 2 * ((Complex.log (1 - v)).re + v.re) := by ring
  rw [hsplit]
  have htri : |Real.log (1 - u₁ * u₂) - (Real.log (1 - u₁) + u₁) - (Real.log (1 - u₂) + u₂)
        - 2 * ((Complex.log (1 - v)).re + v.re)|
      ≤ |Real.log (1 - u₁ * u₂)| + |Real.log (1 - u₁) + u₁| + |Real.log (1 - u₂) + u₂|
          + 2 * |(Complex.log (1 - v)).re + v.re| := by
    have h2 : |2 * ((Complex.log (1 - v)).re + v.re)|
        = 2 * |(Complex.log (1 - v)).re + v.re| := by
      rw [abs_mul, abs_two]
    calc _ ≤ |Real.log (1 - u₁ * u₂) - (Real.log (1 - u₁) + u₁) - (Real.log (1 - u₂) + u₂)|
          + |2 * ((Complex.log (1 - v)).re + v.re)| := abs_sub _ _
      _ ≤ |Real.log (1 - u₁ * u₂) - (Real.log (1 - u₁) + u₁)| + |Real.log (1 - u₂) + u₂|
          + |2 * ((Complex.log (1 - v)).re + v.re)| := by gcongr; exact abs_sub _ _
      _ ≤ |Real.log (1 - u₁ * u₂)| + |Real.log (1 - u₁) + u₁| + |Real.log (1 - u₂) + u₂|
          + |2 * ((Complex.log (1 - v)).re + v.re)| := by gcongr; exact abs_sub _ _
      _ = _ := by rw [h2]
  refine htri.trans ?_
  linarith [e1, e2, e3, e4, hsδ, hu₁sq, hu₂sq, hvsq, h4pos]

theorem abs_log_local_two_point_sub_le_closed {w₁ w₂ : ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 0.136) (h₁ : ‖w₁‖ ≤ δ) (h₂ : ‖w₂‖ ≤ δ) :
    |Real.log (∫ z, ‖(1 - z * w₁)⁻¹‖ ^ 2 * ‖(1 - z * w₂)⁻¹‖ ^ 2 ∂steinhausLaw)
        - ‖w₁ + w₂‖ ^ 2| ≤ 0.56 * δ ^ 3 := by
  refine (abs_log_local_two_point_sub_le_quartic hδ0 hδ h₁ h₂).trans ?_
  have h3 : 0 ≤ δ ^ 3 := by positivity
  calc 4.1 * δ ^ 4 = (4.1 * δ) * δ ^ 3 := by ring
    _ ≤ (4.1 * 0.136) * δ ^ 3 := by gcongr
    _ ≤ 0.56 * δ ^ 3 := by gcongr; norm_num

end RMF
end HarperUnit87
