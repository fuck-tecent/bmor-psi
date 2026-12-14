import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart001
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart005
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart006
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart007
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.EulerProduct.Tilted -/
section HarperUnit42
open Finset MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}

lemma IsSteinhausRMF.isProbabilityMeasure (hf : IsSteinhausRMF f μ) : IsProbabilityMeasure μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  exact hX.isProbabilityMeasure

lemma IsRademacherRMF.isProbabilityMeasure (hf : IsRademacherRMF f μ) :
    IsProbabilityMeasure μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  exact hX.isProbabilityMeasure

lemma IsSteinhausRMF.ae_norm_randomEulerProduct_le (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    ∀ᵐ ω ∂μ, ‖randomEulerProduct f y s ω‖
      ≤ ∏ p ∈ Nat.primesBelow y, (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  filter_upwards [ae_forall_norm_le_one hX norm_le_one_steinhausLaw y] with ω hω
  rw [randomEulerProduct_compMult_eq hs hω, norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => ?_
  have hw : ‖(p : ℂ) ^ (-s)‖ < 1 :=
    norm_prime_cpow_neg_lt_one (Nat.prime_of_mem_primesBelow hp) hs
  have hlow : 1 - ‖(p : ℂ) ^ (-s)‖ ≤ ‖1 - X p ω * (p : ℂ) ^ (-s)‖ := by
    have h1 : ‖X p ω * (p : ℂ) ^ (-s)‖ ≤ ‖(p : ℂ) ^ (-s)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hω p hp)
    have h2 := norm_sub_norm_le (1 : ℂ) (X p ω * (p : ℂ) ^ (-s))
    rw [norm_one] at h2
    linarith
  rw [norm_inv]
  exact inv_anti₀ (by linarith) hlow

lemma IsSteinhausRMF.ae_randomEulerProduct_ne_zero (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) : ∀ᵐ ω ∂μ, randomEulerProduct f y s ω ≠ 0 := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  filter_upwards [ae_forall_norm_le_one hX norm_le_one_steinhausLaw y] with ω hω
  rw [randomEulerProduct_compMult_eq hs hω]
  refine Finset.prod_ne_zero_iff.2 fun p hp => inv_ne_zero fun hzero => ?_
  have hw : ‖(p : ℂ) ^ (-s)‖ < 1 :=
    norm_prime_cpow_neg_lt_one (Nat.prime_of_mem_primesBelow hp) hs
  have h1 : ‖X p ω * (p : ℂ) ^ (-s)‖ ≤ ‖(p : ℂ) ^ (-s)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hω p hp)
  have h2 := norm_sub_norm_le (1 : ℂ) (X p ω * (p : ℂ) ^ (-s))
  rw [norm_one, hzero, norm_zero] at h2
  linarith

lemma IsRademacherRMF.ae_randomEulerProduct_ne_zero (hf : IsRademacherRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) : ∀ᵐ ω ∂μ, randomEulerProduct f y s ω ≠ 0 := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  filter_upwards [ae_forall_norm_le_one hX norm_le_one_rademacherLaw y] with ω hω
  rw [randomEulerProduct, eulerProduct_squarefreeExtension]
  refine Finset.prod_ne_zero_iff.2 fun p hp hzero => ?_
  have hw : ‖(p : ℂ) ^ (-s)‖ < 1 :=
    norm_prime_cpow_neg_lt_one (Nat.prime_of_mem_primesBelow hp) hs
  have h1 : ‖X p ω * (p : ℂ) ^ (-s)‖ ≤ ‖(p : ℂ) ^ (-s)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hω p hp)
  have h2 := norm_sub_norm_le (1 : ℂ) (-(X p ω * (p : ℂ) ^ (-s)))
  rw [norm_one, norm_neg, show (1 : ℂ) - -(X p ω * (p : ℂ) ^ (-s))
    = 1 + X p ω * (p : ℂ) ^ (-s) by ring, hzero, norm_zero] at h2
  linarith

lemma IsSteinhausRMF.aemeasurable_randomEulerProduct (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) : AEMeasurable (randomEulerProduct f y s) μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hae : randomEulerProduct (fun ω => compMultExtension fun p => X p ω) y s
      =ᵐ[μ] fun ω => ∏ p ∈ Nat.primesBelow y, (1 - X p ω * (p : ℂ) ^ (-s))⁻¹ := by
    filter_upwards [ae_forall_norm_le_one hX norm_le_one_steinhausLaw y] with ω hω
    exact randomEulerProduct_compMult_eq hs hω
  refine AEMeasurable.congr ?_ hae.symm
  refine (Finset.measurable_prod _ fun p hp => ?_).aemeasurable
  have hm : Measurable (X p) := hX.measurable p (Nat.prime_of_mem_primesBelow hp)
  exact ((hm.mul measurable_const).const_sub 1).inv

theorem IsSteinhausRMF.integrable_norm_randomEulerProduct_sq (hf : IsSteinhausRMF f μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun ω => ‖randomEulerProduct f y s ω‖ ^ 2) μ := by
  have := hf.isProbabilityMeasure
  have hmeas : AEStronglyMeasurable (fun ω => ‖randomEulerProduct f y s ω‖ ^ 2) μ :=
    ((hf.aemeasurable_randomEulerProduct y hs).norm.pow_const 2).aestronglyMeasurable
  refine (memLp_top_of_bound hmeas
    ((∏ p ∈ Nat.primesBelow y, (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹) ^ 2) ?_).integrable le_top
  filter_upwards [hf.ae_norm_randomEulerProduct_le y hs] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

theorem IsRademacherRMF.integrable_norm_randomEulerProduct_sq (hf : IsRademacherRMF f μ) (y : ℕ)
    (s : ℂ) : Integrable (fun ω => ‖randomEulerProduct f y s ω‖ ^ 2) μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  haveI := hX.isProbabilityMeasure
  have hpt : ∀ ω, randomEulerProduct (fun ω => squarefreeExtension fun p => X p ω) y s ω
      = ∏ p ∈ Nat.primesBelow y, (1 + X p ω * ((p : ℕ) : ℂ) ^ (-s)) := fun ω => by
    rw [randomEulerProduct, eulerProduct_squarefreeExtension]
  have hmeas : AEStronglyMeasurable
      (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => X p ω) y s ω‖ ^ 2)
      μ := by
    refine (Measurable.aestronglyMeasurable ?_)
    simp only [hpt]
    refine ((Finset.measurable_prod _ fun p hp => ?_).norm).pow_const 2
    exact ((hX.measurable p (Nat.prime_of_mem_primesBelow hp)).mul_const _).const_add 1
  refine (memLp_top_of_bound hmeas
    ((∏ p ∈ Nat.primesBelow y, (1 + ‖((p : ℕ) : ℂ) ^ (-s)‖)) ^ 2) ?_).integrable le_top
  filter_upwards [ae_forall_norm_le_one hX norm_le_one_rademacherLaw y] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [hpt ω, norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => ?_
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_one, norm_mul]
  have := mul_le_of_le_one_left (norm_nonneg (((p : ℕ) : ℂ) ^ (-s))) (hω p hp)
  linarith

noncomputable def tiltExponent (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (s : ℂ) (ω : Ω) : ℝ :=
  2 * logNormEuler f y s ω

noncomputable def tiltedMeasure (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (s : ℂ) (μ : Measure Ω) :
    Measure Ω :=
  μ.tilted (tiltExponent f y s)

lemma IsSteinhausRMF.exp_tiltExponent_ae_eq (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (fun ω => Real.exp (tiltExponent f y s ω))
      =ᵐ[μ] fun ω => ‖randomEulerProduct f y s ω‖ ^ 2 := by
  filter_upwards [hf.ae_randomEulerProduct_ne_zero y hs] with ω hω
  have hpos : 0 < ‖randomEulerProduct f y s ω‖ := norm_pos_iff.2 hω
  rw [tiltExponent, logNormEuler, show (2 : ℝ) * Real.log ‖randomEulerProduct f y s ω‖
    = Real.log (‖randomEulerProduct f y s ω‖ ^ 2) by rw [Real.log_pow]; norm_num]
  exact Real.exp_log (pow_pos hpos 2)

lemma IsRademacherRMF.exp_tiltExponent_ae_eq (hf : IsRademacherRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (fun ω => Real.exp (tiltExponent f y s ω))
      =ᵐ[μ] fun ω => ‖randomEulerProduct f y s ω‖ ^ 2 := by
  filter_upwards [hf.ae_randomEulerProduct_ne_zero y hs] with ω hω
  have hpos : 0 < ‖randomEulerProduct f y s ω‖ := norm_pos_iff.2 hω
  rw [tiltExponent, logNormEuler, show (2 : ℝ) * Real.log ‖randomEulerProduct f y s ω‖
    = Real.log (‖randomEulerProduct f y s ω‖ ^ 2) by rw [Real.log_pow]; norm_num]
  exact Real.exp_log (pow_pos hpos 2)

theorem IsSteinhausRMF.integrable_exp_tiltExponent (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) : Integrable (fun ω => Real.exp (tiltExponent f y s ω)) μ :=
  (hf.integrable_norm_randomEulerProduct_sq y hs).congr (hf.exp_tiltExponent_ae_eq y hs).symm

lemma IsRademacherRMF.integral_norm_randomEulerProduct_sq_pos (hf : IsRademacherRMF f μ) (y : ℕ)
    (s : ℂ) : 0 < ∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ := by
  rw [hf.integral_norm_randomEulerProduct_sq y s]
  exact Finset.prod_pos fun p _ => by positivity

theorem IsSteinhausRMF.isProbabilityMeasure_tiltedMeasure (hf : IsSteinhausRMF f μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) : IsProbabilityMeasure (tiltedMeasure f y s μ) := by
  have := hf.isProbabilityMeasure
  exact isProbabilityMeasure_tilted (hf.integrable_exp_tiltExponent y hs)

theorem IsSteinhausRMF.tiltedMeasure_apply (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {A : Set Ω} (hA : MeasurableSet A) :
    tiltedMeasure f y s μ A
      = ENNReal.ofReal ((∫ ω in A, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ)
          / ∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ) := by
  have hZ : (∫ ω, Real.exp (tiltExponent f y s ω) ∂μ)
      = ∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ :=
    integral_congr_ae (hf.exp_tiltExponent_ae_eq y hs)
  rw [tiltedMeasure, tilted_apply_eq_ofReal_integral' _ hA, hZ, ← integral_div]
  refine congrArg ENNReal.ofReal (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (hf.exp_tiltExponent_ae_eq y hs)] with ω hω
  rw [hω]

theorem IsRademacherRMF.tiltedMeasure_apply (hf : IsRademacherRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {A : Set Ω} (hA : MeasurableSet A) :
    tiltedMeasure f y s μ A
      = ENNReal.ofReal ((∫ ω in A, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ)
          / ∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ) := by
  have hZ : (∫ ω, Real.exp (tiltExponent f y s ω) ∂μ)
      = ∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ :=
    integral_congr_ae (hf.exp_tiltExponent_ae_eq y hs)
  rw [tiltedMeasure, tilted_apply_eq_ofReal_integral' _ hA, hZ, ← integral_div]
  refine congrArg ENNReal.ofReal (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (hf.exp_tiltExponent_ae_eq y hs)] with ω hω
  rw [hω]

lemma tiltedMeasure_absolutelyContinuous (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (s : ℂ)
    (μ : Measure Ω) : tiltedMeasure f y s μ ≪ μ :=
  tilted_absolutelyContinuous μ _

lemma tiltExponent_ae_eq_sum {X : ℕ → Ω → ℂ} (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    tiltExponent (fun ω => compMultExtension fun p => X p ω) y s
      =ᵐ[μ] fun ω => ∑ p ∈ Nat.primesBelow y, 2 * localLog ((p : ℂ) ^ (-s)) (X p ω) := by
  filter_upwards [logNormEuler_ae_eq_sum hX y hs] with ω hω
  rw [tiltExponent, hω, Finset.mul_sum]

lemma tiltedMeasure_eq_tilted_sum {X : ℕ → Ω → ℂ} (hX : IsSteinhausPrimeValues X μ) (y : ℕ)
    {s : ℂ} (hs : 0 < s.re) :
    tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ
      = μ.tilted fun ω => ∑ p ∈ Nat.primesBelow y, 2 * localLog ((p : ℂ) ^ (-s)) (X p ω) :=
  tilted_congr (tiltExponent_ae_eq_sum hX y hs)

end RMF
end HarperUnit42

/- Source: RMF.EulerProduct.Block -/
section HarperUnit43
open Finset MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def primesIco (y₀ y₁ : ℕ) : Finset ℕ :=
  Nat.primesBelow y₁ \ Nat.primesBelow y₀

@[simp]
lemma mem_primesIco {y₀ y₁ p : ℕ} : p ∈ primesIco y₀ y₁ ↔ p.Prime ∧ y₀ ≤ p ∧ p < y₁ := by
  simp only [primesIco, Finset.mem_sdiff, Nat.primesBelow, Finset.mem_filter, Finset.mem_range,
    not_and]
  constructor
  · rintro ⟨⟨hlt, hp⟩, hnot⟩
    exact ⟨hp, by by_contra h; exact absurd hp (hnot (by omega)), hlt⟩
  · rintro ⟨hp, hge, hlt⟩
    exact ⟨⟨hlt, hp⟩, fun h => absurd h (by omega)⟩

lemma prime_of_mem_primesIco {y₀ y₁ p : ℕ} (hp : p ∈ primesIco y₀ y₁) : p.Prime :=
  (mem_primesIco.1 hp).1

@[simp]
lemma primesIco_zero (y : ℕ) : primesIco 0 y = Nat.primesBelow y := by
  ext p
  simp [Nat.primesBelow, and_comm]

lemma primesBelow_mono {y₀ y₁ : ℕ} (h : y₀ ≤ y₁) :
    Nat.primesBelow y₀ ⊆ Nat.primesBelow y₁ := by
  intro p hp
  simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨lt_of_lt_of_le hp.1 h, hp.2⟩

lemma disjoint_primesIco (y₀ y₁ y₂ : ℕ) :
    Disjoint (primesIco y₀ y₁) (primesIco y₁ y₂) := by
  refine Finset.disjoint_left.2 fun p hp hp' => ?_
  rw [mem_primesIco] at hp hp'
  omega

lemma primesIco_union {y₀ y₁ y₂ : ℕ} (h₀ : y₀ ≤ y₁) (h₁ : y₁ ≤ y₂) :
    primesIco y₀ y₁ ∪ primesIco y₁ y₂ = primesIco y₀ y₂ := by
  ext p
  simp only [Finset.mem_union, mem_primesIco]
  constructor
  · rintro (⟨hp, hge, hlt⟩ | ⟨hp, hge, hlt⟩) <;> exact ⟨hp, by omega, by omega⟩
  · rintro ⟨hp, hge, hlt⟩
    rcases lt_or_ge p y₁ with h | h
    · exact Or.inl ⟨hp, hge, h⟩
    · exact Or.inr ⟨hp, h, hlt⟩

lemma filter_prime_Ioc_eq_primesIco (m n : ℕ) :
    {p ∈ Finset.Ioc m n | Nat.Prime p} = primesIco (m + 1) (n + 1) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_Ioc, mem_primesIco]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨hq, by omega, by omega⟩
  · rintro ⟨hq, h1, h2⟩
    exact ⟨⟨by omega, by omega⟩, hq⟩

noncomputable def eulerProductIco (f : ℕ → ℂ) (y₀ y₁ : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ primesIco y₀ y₁, localFactor f p s

noncomputable def randomEulerProductIco (f : Ω → ArithmeticFunction ℂ) (y₀ y₁ : ℕ) (s : ℂ)
    (ω : Ω) : ℂ :=
  eulerProductIco (fun n => f ω n) y₀ y₁ s

@[simp]
lemma eulerProductIco_zero (f : ℕ → ℂ) (y : ℕ) (s : ℂ) :
    eulerProductIco f 0 y s = eulerProduct f y s := by
  rw [eulerProductIco, primesIco_zero, eulerProduct]

omit [MeasurableSpace Ω] in
@[simp]
lemma randomEulerProductIco_zero (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (s : ℂ) (ω : Ω) :
    randomEulerProductIco f 0 y s ω = randomEulerProduct f y s ω :=
  eulerProductIco_zero _ y s

lemma eulerProductIco_mul (f : ℕ → ℂ) {y₀ y₁ y₂ : ℕ} (h₀ : y₀ ≤ y₁) (h₁ : y₁ ≤ y₂) (s : ℂ) :
    eulerProductIco f y₀ y₁ s * eulerProductIco f y₁ y₂ s = eulerProductIco f y₀ y₂ s := by
  rw [eulerProductIco, eulerProductIco, eulerProductIco, ← primesIco_union h₀ h₁,
    Finset.prod_union (disjoint_primesIco y₀ y₁ y₂)]

lemma eulerProduct_mul_eulerProductIco (f : ℕ → ℂ) {y₀ y₁ : ℕ} (h : y₀ ≤ y₁) (s : ℂ) :
    eulerProduct f y₀ s * eulerProductIco f y₀ y₁ s = eulerProduct f y₁ s := by
  simpa using eulerProductIco_mul f (Nat.zero_le y₀) h s

lemma eulerProductIco_compMultExtension (x : ℕ → ℂ) (y₀ y₁ : ℕ) {s : ℂ}
    (hx : ∀ p ∈ primesIco y₀ y₁, ‖x p‖ < (p : ℝ) ^ s.re) :
    eulerProductIco (fun n => compMultExtension x n) y₀ y₁ s
      = ∏ p ∈ primesIco y₀ y₁, (1 - x p * (p : ℂ) ^ (-s))⁻¹ :=
  Finset.prod_congr rfl fun p hp =>
    localFactor_compMultExtension x (prime_of_mem_primesIco hp) (hx p hp)

omit [MeasurableSpace Ω] in

lemma randomEulerProductIco_compMult_eq {X : ℕ → Ω → ℂ} {y₀ y₁ : ℕ} {s : ℂ} (hs : 0 < s.re)
    {ω : Ω} (hω : ∀ p ∈ primesIco y₀ y₁, ‖X p ω‖ ≤ 1) :
    randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y₁ s ω
      = ∏ p ∈ primesIco y₀ y₁, (1 - X p ω * (p : ℂ) ^ (-s))⁻¹ :=
  eulerProductIco_compMultExtension _ y₀ y₁ fun p hp =>
    lt_of_le_of_lt (hω p hp) (one_lt_prime_rpow (prime_of_mem_primesIco hp) hs)

lemma ae_forall_norm_le_one_primesIco {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hX : IsIIDPrimeValues X ν μ) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (y₀ y₁ : ℕ) :
    ∀ᵐ ω ∂μ, ∀ p ∈ primesIco y₀ y₁, ‖X p ω‖ ≤ 1 := by
  refine (Filter.eventually_all_finset _).2 fun p hp => ?_
  have hmeasP : Measurable fun z : ℂ => ‖z‖ ≤ 1 :=
    measurableSet_setOf.1 (measurableSet_le measurable_norm measurable_const)
  exact ((hX.hasLaw p (prime_of_mem_primesIco hp)).ae_iff hmeasP).2 hν

lemma sum_primesIco_rpow_le {σ σ₀ : ℝ} (hσ₀ : 1 / 3 < σ₀) (hσ : σ₀ ≤ σ) (y₀ y₁ : ℕ) :
    ∑ p ∈ primesIco y₀ y₁, (p : ℝ) ^ (-3 * σ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 * σ₀) := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    (sum_primesBelow_rpow_le hσ₀ hσ y₁)
  · intro p hp
    rw [mem_primesIco] at hp
    exact Nat.mem_primesBelow.2 ⟨hp.2.2, hp.1⟩
  · exact fun p _ _ => Real.rpow_nonneg (Nat.cast_nonneg p) _

theorem integral_prod_norm_randomEulerProductIco_rpow_compMult {ι : Type*} {X : ℕ → Ω → ℂ}
    {ν : Measure ℂ} {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    (y₀ y₁ : ℕ) (J : Finset ι) {s : ι → ℂ} (hs : ∀ j ∈ J, 0 < (s j).re) {q : ι → ℝ} :
    (∫ ω, ∏ j ∈ J, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω)
        y₀ y₁ (s j) ω‖ ^ (2 * q j) ∂μ)
      = ∏ p ∈ primesIco y₀ y₁,
          ∫ z, ∏ j ∈ J, ‖(1 - z * (p : ℂ) ^ (-s j))⁻¹‖ ^ (2 * q j) ∂ν := by
  have hae : ∀ᵐ ω ∂μ,
      (∏ j ∈ J, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω)
          y₀ y₁ (s j) ω‖ ^ (2 * q j))
        = ∏ p ∈ primesIco y₀ y₁, ∏ j ∈ J,
            ‖(1 - X p ω * (p : ℂ) ^ (-s j))⁻¹‖ ^ (2 * q j) := by
    filter_upwards [ae_forall_norm_le_one_primesIco hX hν y₀ y₁] with ω hω
    have hj : ∀ j ∈ J,
        ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y₁ (s j) ω‖
            ^ (2 * q j)
          = ∏ p ∈ primesIco y₀ y₁, ‖(1 - X p ω * (p : ℂ) ^ (-s j))⁻¹‖ ^ (2 * q j) := by
      intro j hjJ
      rw [randomEulerProductIco_compMult_eq (hs j hjJ) hω, norm_prod,
        Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) (2 * q j)]
    rw [Finset.prod_congr rfl hj, Finset.prod_comm]
  have hmeas : ∀ p ∈ primesIco y₀ y₁, AEStronglyMeasurable
      (fun z => ∏ j ∈ J, ‖(1 - z * (p : ℂ) ^ (-s j))⁻¹‖ ^ (2 * q j)) ν := by
    intro p hp
    have hp2 := prime_of_mem_primesIco hp
    refine Finset.aestronglyMeasurable_fun_prod _ fun j hj => ?_
    have hlt : ‖((p : ℂ)) ^ (-s j)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp2.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp2.one_lt)
        (by linarith [hs j hj])
    exact aestronglyMeasurable_localIntegrand_of_norm_le hν hlt (2 * q j)
  rw [integral_congr_ae hae,
    hX.integral_prod (fun _ hp => prime_of_mem_primesIco hp)
      (fun p z => ∏ j ∈ J, ‖(1 - z * (p : ℂ) ^ (-s j))⁻¹‖ ^ (2 * q j)) hmeas]

theorem IsSteinhausRMF.integral_prod_norm_randomEulerProductIco_rpow {ι : Type*}
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsSteinhausRMF f μ) (y₀ y₁ : ℕ)
    (J : Finset ι) {s : ι → ℂ} (hs : ∀ j ∈ J, 0 < (s j).re) {q : ι → ℝ} :
    (∫ ω, ∏ j ∈ J, ‖randomEulerProductIco f y₀ y₁ (s j) ω‖ ^ (2 * q j) ∂μ)
      = ∏ p ∈ primesIco y₀ y₁,
          ∫ z, ∏ j ∈ J, ‖(1 - z * (p : ℂ) ^ (-s j))⁻¹‖ ^ (2 * q j) ∂steinhausLaw := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  exact integral_prod_norm_randomEulerProductIco_rpow_compMult hX norm_le_one_steinhausLaw
    y₀ y₁ J hs

lemma eulerProductIco_squarefreeExtension (x : ℕ → ℂ) (y₀ y₁ : ℕ) (s : ℂ) :
    eulerProductIco (fun n => squarefreeExtension x n) y₀ y₁ s
      = ∏ p ∈ primesIco y₀ y₁, (1 + x p * (p : ℂ) ^ (-s)) :=
  Finset.prod_congr rfl fun _p hp =>
    localFactor_squarefreeExtension x (prime_of_mem_primesIco hp) s

omit [MeasurableSpace Ω] in

lemma randomEulerProductIco_sqfree_eq {X : ℕ → Ω → ℂ} (y₀ y₁ : ℕ) (s : ℂ) (ω : Ω) :
    randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s ω
      = ∏ p ∈ primesIco y₀ y₁, (1 + X p ω * (p : ℂ) ^ (-s)) :=
  eulerProductIco_squarefreeExtension _ y₀ y₁ s

theorem integral_prod_norm_randomEulerProductIco_rpow_sqfree {ι : Type*} {X : ℕ → Ω → ℂ}
    {ν : Measure ℂ} {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    (y₀ y₁ : ℕ) (J : Finset ι) {s : ι → ℂ} (hs : ∀ j ∈ J, 0 < (s j).re) {q : ι → ℝ} :
    (∫ ω, ∏ j ∈ J, ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω)
        y₀ y₁ (s j) ω‖ ^ (2 * q j) ∂μ)
      = ∏ p ∈ primesIco y₀ y₁,
          ∫ z, ∏ j ∈ J, ‖1 + z * (p : ℂ) ^ (-s j)‖ ^ (2 * q j) ∂ν := by
  have hpt : ∀ ω : Ω,
      (∏ j ∈ J, ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω)
          y₀ y₁ (s j) ω‖ ^ (2 * q j))
        = ∏ p ∈ primesIco y₀ y₁, ∏ j ∈ J,
            ‖1 + X p ω * (p : ℂ) ^ (-s j)‖ ^ (2 * q j) := by
    intro ω
    have hj : ∀ j ∈ J,
        ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ (s j) ω‖
            ^ (2 * q j)
          = ∏ p ∈ primesIco y₀ y₁, ‖1 + X p ω * (p : ℂ) ^ (-s j)‖ ^ (2 * q j) := by
      intro j _
      rw [randomEulerProductIco_sqfree_eq, norm_prod,
        Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) (2 * q j)]
    rw [Finset.prod_congr rfl hj, Finset.prod_comm]
  have hmeas : ∀ p ∈ primesIco y₀ y₁, AEStronglyMeasurable
      (fun z => ∏ j ∈ J, ‖1 + z * (p : ℂ) ^ (-s j)‖ ^ (2 * q j)) ν := by
    intro p hp
    have hp2 := prime_of_mem_primesIco hp
    refine Finset.aestronglyMeasurable_fun_prod _ fun j hj => ?_
    have hlt : ‖((p : ℂ)) ^ (-s j)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp2.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp2.one_lt)
        (by linarith [hs j hj])
    exact aestronglyMeasurable_localIntegrandAdd_of_norm_le hν hlt (2 * q j)
  simp_rw [hpt]
  rw [hX.integral_prod (fun _ hp => prime_of_mem_primesIco hp)
    (fun p z => ∏ j ∈ J, ‖1 + z * (p : ℂ) ^ (-s j)‖ ^ (2 * q j)) hmeas]

theorem IsRademacherRMF.integral_prod_norm_randomEulerProductIco_rpow {ι : Type*}
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y₀ y₁ : ℕ)
    (J : Finset ι) {s : ι → ℂ} (hs : ∀ j ∈ J, 0 < (s j).re) {q : ι → ℝ} :
    (∫ ω, ∏ j ∈ J, ‖randomEulerProductIco f y₀ y₁ (s j) ω‖ ^ (2 * q j) ∂μ)
      = ∏ p ∈ primesIco y₀ y₁,
          ∫ z, ∏ j ∈ J, ‖1 + z * (p : ℂ) ^ (-s j)‖ ^ (2 * q j) ∂rademacherLaw := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  exact integral_prod_norm_randomEulerProductIco_rpow_sqfree hX norm_le_one_rademacherLaw
    y₀ y₁ J hs

omit [MeasurableSpace Ω] in

lemma norm_randomEulerProductIco_sqfree_le {X : ℕ → Ω → ℂ} (y₀ y₁ : ℕ) (s : ℂ) {ω : Ω}
    (hω : ∀ p ∈ primesIco y₀ y₁, ‖X p ω‖ ≤ 1) :
    ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s ω‖
      ≤ ∏ p ∈ primesIco y₀ y₁, (1 + ‖(p : ℂ) ^ (-s)‖) := by
  rw [randomEulerProductIco_sqfree_eq, norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => ?_
  have h1 : ‖X p ω * (p : ℂ) ^ (-s)‖ ≤ ‖(p : ℂ) ^ (-s)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hω p hp)
  have h2 := norm_add_le (1 : ℂ) (X p ω * (p : ℂ) ^ (-s))
  rw [norm_one] at h2
  linarith

omit [MeasurableSpace Ω] in

lemma le_norm_randomEulerProductIco_sqfree {X : ℕ → Ω → ℂ} (y₀ y₁ : ℕ) {s : ℂ}
    (hs : 0 < s.re) {ω : Ω} (hω : ∀ p ∈ primesIco y₀ y₁, ‖X p ω‖ ≤ 1) :
    (∏ p ∈ primesIco y₀ y₁, (1 - ‖(p : ℂ) ^ (-s)‖))
      ≤ ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s ω‖ := by
  rw [randomEulerProductIco_sqfree_eq, norm_prod]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · have hw := norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
    linarith
  · have h1 : ‖X p ω * (p : ℂ) ^ (-s)‖ ≤ ‖(p : ℂ) ^ (-s)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hω p hp)
    have h2 := norm_sub_norm_le (1 : ℂ) (-(X p ω * (p : ℂ) ^ (-s)))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h2
    linarith

lemma IsRademacherRMF.ae_norm_randomEulerProductIco_le {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y₀ y₁ : ℕ) (s : ℂ) :
    ∀ᵐ ω ∂μ, ‖randomEulerProductIco f y₀ y₁ s ω‖
      ≤ ∏ p ∈ primesIco y₀ y₁, (1 + ‖(p : ℂ) ^ (-s)‖) := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  filter_upwards [ae_forall_norm_le_one_primesIco hX norm_le_one_rademacherLaw y₀ y₁] with ω hω
  exact norm_randomEulerProductIco_sqfree_le y₀ y₁ s hω

theorem IsRademacherRMF.ae_randomEulerProductIco_ne_zero {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y₀ y₁ : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∀ᵐ ω ∂μ, randomEulerProductIco f y₀ y₁ s ω ≠ 0 := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  filter_upwards [ae_forall_norm_le_one_primesIco hX norm_le_one_rademacherLaw y₀ y₁] with ω hω
  have hlow := le_norm_randomEulerProductIco_sqfree y₀ y₁ hs hω
  have hpos : (0 : ℝ) < ∏ p ∈ primesIco y₀ y₁, (1 - ‖(p : ℂ) ^ (-s)‖) := by
    refine Finset.prod_pos fun p hp => ?_
    have hw := norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
    linarith
  intro h
  rw [h, norm_zero] at hlow
  linarith

lemma IsRademacherRMF.aemeasurable_randomEulerProductIco {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y₀ y₁ : ℕ) (s : ℂ) :
    AEMeasurable (randomEulerProductIco f y₀ y₁ s) μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have he : randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s
      = fun ω => ∏ p ∈ primesIco y₀ y₁, (1 + X p ω * (p : ℂ) ^ (-s)) :=
    funext fun ω => randomEulerProductIco_sqfree_eq y₀ y₁ s ω
  rw [he]
  exact (Finset.measurable_prod _ fun p hp =>
    ((hX.measurable p (prime_of_mem_primesIco hp)).mul_const _).const_add _).aemeasurable

lemma IsRademacherRMF.ae_norm_randomEulerProduct_le {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y : ℕ) (s : ℂ) :
    ∀ᵐ ω ∂μ, ‖randomEulerProduct f y s ω‖
      ≤ ∏ p ∈ Nat.primesBelow y, (1 + ‖((p : ℕ) : ℂ) ^ (-s)‖) := by
  filter_upwards [hf.ae_norm_randomEulerProductIco_le 0 y s] with ω hω
  rwa [randomEulerProductIco_zero, primesIco_zero] at hω

lemma IsRademacherRMF.aemeasurable_randomEulerProduct {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y : ℕ) (s : ℂ) :
    AEMeasurable (randomEulerProduct f y s) μ := by
  have he : randomEulerProductIco f 0 y s = randomEulerProduct f y s :=
    funext fun ω => randomEulerProductIco_zero f y s ω
  have h := hf.aemeasurable_randomEulerProductIco 0 y s
  rwa [he] at h

lemma IsSteinhausRMF.ae_norm_randomEulerProductIco_le {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsSteinhausRMF f μ) (y₀ y₁ : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∀ᵐ ω ∂μ, ‖randomEulerProductIco f y₀ y₁ s ω‖
      ≤ ∏ p ∈ primesIco y₀ y₁, (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  filter_upwards [ae_forall_norm_le_one_primesIco hX norm_le_one_steinhausLaw y₀ y₁] with ω hω
  rw [randomEulerProductIco_compMult_eq hs hω, norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => ?_
  have hw : ‖(p : ℂ) ^ (-s)‖ < 1 :=
    norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
  have hlow : 1 - ‖(p : ℂ) ^ (-s)‖ ≤ ‖1 - X p ω * (p : ℂ) ^ (-s)‖ := by
    have h1 : ‖X p ω * (p : ℂ) ^ (-s)‖ ≤ ‖(p : ℂ) ^ (-s)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hω p hp)
    have h2 := norm_sub_norm_le (1 : ℂ) (X p ω * (p : ℂ) ^ (-s))
    rw [norm_one] at h2
    linarith
  rw [norm_inv]
  exact inv_anti₀ (by linarith) hlow

lemma IsSteinhausRMF.aemeasurable_randomEulerProductIco {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsSteinhausRMF f μ) (y₀ y₁ : ℕ) {s : ℂ} (hs : 0 < s.re) :
    AEMeasurable (randomEulerProductIco f y₀ y₁ s) μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hae : randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y₁ s
      =ᵐ[μ] fun ω => ∏ p ∈ primesIco y₀ y₁, (1 - X p ω * (p : ℂ) ^ (-s))⁻¹ := by
    filter_upwards [ae_forall_norm_le_one_primesIco hX norm_le_one_steinhausLaw y₀ y₁] with ω hω
    exact randomEulerProductIco_compMult_eq hs hω
  refine AEMeasurable.congr ?_ hae.symm
  refine (Finset.measurable_prod _ fun p hp => ?_).aemeasurable
  have hm : Measurable (X p) := hX.measurable p (prime_of_mem_primesIco hp)
  exact ((hm.mul measurable_const).const_sub 1).inv

lemma IsSteinhausRMF.ae_randomEulerProductIco_ne_zero {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsSteinhausRMF f μ) (y₀ y₁ : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∀ᵐ ω ∂μ, randomEulerProductIco f y₀ y₁ s ω ≠ 0 := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  filter_upwards [ae_forall_norm_le_one_primesIco hX norm_le_one_steinhausLaw y₀ y₁] with ω hω
  rw [randomEulerProductIco_compMult_eq hs hω]
  refine Finset.prod_ne_zero_iff.2 fun p hp => inv_ne_zero fun hzero => ?_
  have hw : ‖(p : ℂ) ^ (-s)‖ < 1 :=
    norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
  have h1 : ‖X p ω * (p : ℂ) ^ (-s)‖ ≤ ‖(p : ℂ) ^ (-s)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hω p hp)
  have h2 := norm_sub_norm_le (1 : ℂ) (X p ω * (p : ℂ) ^ (-s))
  rw [norm_one, hzero, norm_zero] at h2
  linarith

end RMF
end HarperUnit43

/- Source: RMF.Probability.ProbabilityResult1 -/
section HarperUnit44
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {μ : Measure Ω}
variable [IsProbabilityMeasure μ]

noncomputable def result1Const (vmin vmax : ℝ) : ℝ :=
  max 1 (barrierConstBound vmin vmax 2
    + (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ * stepConst vmin vmax 200)

lemma one_le_result1Const (vmin vmax : ℝ) : 1 ≤ result1Const vmin vmax := le_max_left _ _

theorem IsGaussianWalk.measure_forall_le_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a : ℝ} (ha : 1000 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    (hbig : 2 * Real.log n ^ 20 ≤ (n : ℝ)) (hbig2 : 2 * Real.log n ^ 8 ≤ (n : ℝ) * vmin)
    {hf : ℕ → ℝ} (hhf : ∀ j, 1 ≤ j → j ≤ n → hf j ≤ 10 * Real.log j) :
    (μ {ω | ∀ j, 1 ≤ j → j ≤ n → walk G j ω ≤ a + hf j}).toReal
      ≤ result1Const vmin vmax * min 1 (a / √(n : ℝ)) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  
  have hsub : {ω | ∀ j, 1 ≤ j → j ≤ n → walk G j ω ≤ a + hf j}
      ⊆ {ω | ∀ j ≤ n, walk G j ω ≤ a + 10 * Real.log j} := by
    intro ω hω j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simpa [walk] using ha0
    · exact le_trans (hω j hj1 hj) (by linarith [hhf j hj1 hj])
  refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)) ?_
  rcases lt_or_ge a (√(n : ℝ)) with hcase | hcase
  swap
  · 
    rw [min_eq_left (by rw [le_div_iff₀ hsn]; linarith), mul_one]
    refine le_trans ?_ (one_le_result1Const vmin vmax)
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (by finiteness) prob_le_one
  · 
    rw [min_eq_right (by rw [div_le_one hsn]; linarith)]
    
    have han : a / 1000 ≤ (n : ℝ) := by
      have hsq : √(n : ℝ) ≤ (n : ℝ) := Real.sqrt_le_self_iff.2 (Or.inr hnR)
      linarith
    obtain ⟨k, hPk, hk1⟩ := exists_maximal_iterLog_ge (b := a / 1000) (by linarith) han
    have hgood : IterLogGood k (n : ℝ) := fun i hi => le_trans (by linarith) (hPk i hi)
    have haΛ : a ≤ 1000 * iterLog k (n : ℝ) := by linarith [hPk k le_rfl]
    have ht1 : (1 : ℝ) ≤ iterLog k (n : ℝ) := hgood.one_le le_rfl
    
    have hPL := (abs_le.1
      (h.abs_measure_forall_le_sub_iterLog_pow ⟨hvmin, hlo, hhi⟩ ha0 hgood haΛ hbig hbig2)).2
    
    have hlogL : 10 * Real.log (iterLog k (n : ℝ) ^ 20) = 200 * iterLog (k + 1) (n : ℝ) := by
      rw [Real.log_pow, iterLog_succ]; push_cast; ring
    have hk10 : (0 : ℝ) ≤ iterLog (k + 1) (n : ℝ) := by
      rw [iterLog_succ]; exact Real.log_nonneg ht1
    have hQ : curvedBarrierProb μ G a (iterLog k (n : ℝ) ^ 20) n
        ≤ barrierConstBound vmin vmax 2 * a / √(n : ℝ) := by
      refine le_trans (curvedBarrierProb_le_barrierProb (μ := μ) (one_le_pow₀ ht1) n) ?_
      rw [hlogL]
      refine le_trans (barrierProb_mono (μ := μ) G
        (by linarith : a + 200 * iterLog (k + 1) (n : ℝ) ≤ 2 * a) n) ?_
      refine le_trans (h.barrierProb_le_of_comparable_mgf (by linarith) ⟨hvmin, hlo, hhi⟩ hn) ?_
      exact div_le_div_of_nonneg_right (barrierConst_le_mul hvmin (by linarith) le_rfl) hsn.le
    
    have hEle : stepConst vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹
          / (√(n : ℝ) * iterLog k (n : ℝ) ^ 2)
        ≤ (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ * stepConst vmin vmax 200 * a / √(n : ℝ) := by
      have hS : (0 : ℝ) ≤ stepConst vmin vmax 200 := stepConst_nonneg hvmin (by norm_num)
      have hC : (0 : ℝ) < (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ := inv_pos.2 one_sub_inv_exp_sq_pos
      have hSC : (0 : ℝ) ≤ stepConst vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ :=
        mul_nonneg hS hC.le
      have ht2 : (1 : ℝ) ≤ iterLog k (n : ℝ) ^ 2 := one_le_pow₀ ht1
      calc stepConst vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹
              / (√(n : ℝ) * iterLog k (n : ℝ) ^ 2)
          = stepConst vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ / iterLog k (n : ℝ) ^ 2
              / √(n : ℝ) := by ring
        _ ≤ stepConst vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ * a / √(n : ℝ) := by
            gcongr
            rw [div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hSC (by nlinarith : (0 : ℝ) ≤ a * iterLog k (n : ℝ) ^ 2 - 1)]
        _ = (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ * stepConst vmin vmax 200 * a / √(n : ℝ) := by ring
    
    have hfin : barrierConstBound vmin vmax 2
        + (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ * stepConst vmin vmax 200 ≤ result1Const vmin vmax :=
      le_max_right _ _
    calc (μ {ω | ∀ j ≤ n, walk G j ω ≤ a + 10 * Real.log j}).toReal
        ≤ curvedBarrierProb μ G a (iterLog k (n : ℝ) ^ 20) n
            + stepConst vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹
              / (√(n : ℝ) * iterLog k (n : ℝ) ^ 2) := by linarith
      _ ≤ barrierConstBound vmin vmax 2 * a / √(n : ℝ)
            + (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ * stepConst vmin vmax 200 * a / √(n : ℝ) := by
          linarith
      _ = (barrierConstBound vmin vmax 2
            + (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ * stepConst vmin vmax 200) * (a / √(n : ℝ)) := by
          ring
      _ ≤ result1Const vmin vmax * (a / √(n : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hfin (by positivity)

lemma half_min_one_le_min_one_half (x : ℝ) : (1 / 2) * min 1 x ≤ min 1 (x / 2) := by
  refine le_min ?_ ?_
  · linarith [min_le_left (1 : ℝ) x]
  · linarith [min_le_right (1 : ℝ) x]

lemma min_one_mul_le {lam x : ℝ} (hlam : 1 ≤ lam) :
    min 1 (lam * x) ≤ lam * min 1 x := by
  rcases le_total x 1 with hx1 | hx1
  · rw [min_eq_right hx1]
    exact min_le_right _ _
  · rw [min_eq_left hx1]
    calc min 1 (lam * x) ≤ 1 := min_le_left _ _
      _ ≤ lam * 1 := by linarith

lemma min_one_div_le_min_one_div {a c s : ℝ} (hac : a ≤ c) (hs : 0 ≤ s) :
    min 1 (a / s) ≤ min 1 (c / s) :=
  min_le_min le_rfl (div_le_div_of_nonneg_right hac hs)

lemma half_min_one_div_le {a c s : ℝ} (hac : a / 2 ≤ c) (hs : 0 ≤ s) :
    (1 / 2) * min 1 (a / s) ≤ min 1 (c / s) := by
  have h1 := half_min_one_le_min_one_half (a / s)
  rw [show a / s / 2 = a / 2 / s by ring] at h1
  exact le_trans h1 (min_one_div_le_min_one_div hac hs)

theorem IsGaussianWalk.le_measure_forall_le_of_log_le (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    (halog : 20 * Real.log n ≤ a)
    {hf : ℕ → ℝ} (hhf : ∀ j, 1 ≤ j → j ≤ n → -(10 * Real.log j) ≤ hf j) :
    barrierConstLow vmin vmax / 2 * min 1 (a / √(n : ℝ))
      ≤ (μ {ω | ∀ j, 1 ≤ j → j ≤ n → walk G j ω ≤ a + hf j}).toReal := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsub : {ω | ∀ j ≤ n, walk G j ω ≤ a / 2}
      ⊆ {ω | ∀ j, 1 ≤ j → j ≤ n → walk G j ω ≤ a + hf j} := by
    intro ω hω j hj1 hjn
    have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hlogj : Real.log j ≤ Real.log n := Real.log_le_log hj0 (by exact_mod_cast hjn)
    linarith [hω j hjn, hhf j hj1 hjn]
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))
  have hA1 := h.barrierConstLow_le_barrierProb ⟨hvmin, hlo, hhi⟩ (by linarith : (0 : ℝ) ≤ a / 2) hn
  have hglue := half_min_one_div_le (a := a) (c := a / 2) (s := √(n : ℝ)) le_rfl hsn.le
  have hLpos : (0 : ℝ) ≤ barrierConstLow vmin vmax := (barrierConstLow_pos hvmin hvmax).le
  calc barrierConstLow vmin vmax / 2 * min 1 (a / √(n : ℝ))
      = barrierConstLow vmin vmax * (1 / 2 * min 1 (a / √(n : ℝ))) := by ring
    _ ≤ barrierConstLow vmin vmax * min 1 (a / 2 / √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hglue hLpos
    _ ≤ barrierProb μ G (a / 2) n := hA1

end RMF
end HarperUnit44

/- Source: RMF.EulerProduct.TiltedLaw -/
section HarperUnit45
open Finset MeasureTheory ProbabilityTheory

namespace RMF

lemma integral_pow_mul_geom_sum_mul_conj_steinhausLaw (a : ℂ) (d n : ℕ) :
    (∫ z, z ^ d * ((∑ j ∈ Finset.range n, (z * a) ^ j)
        * (starRingEnd ℂ) (∑ k ∈ Finset.range n, (z * a) ^ k)) ∂steinhausLaw)
      = ∑ j ∈ Finset.range (n - d), a ^ j * (starRingEnd ℂ) (a ^ (d + j)) := by
  have hpt : ∀ z : ℂ, z ^ d * ((∑ j ∈ Finset.range n, (z * a) ^ j)
      * (starRingEnd ℂ) (∑ k ∈ Finset.range n, (z * a) ^ k))
      = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (a ^ j * (starRingEnd ℂ) (a ^ k)) * (z ^ (d + j) * (starRingEnd ℂ) (z ^ k)) := by
    intro z
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_pow, map_mul, map_pow, pow_add]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    ((integrable_pow_mul_conj_steinhausLaw (d + j) k).const_mul _)]
  have hinner : ∀ j : ℕ, (∫ z, ∑ k ∈ Finset.range n,
      (a ^ j * (starRingEnd ℂ) (a ^ k)) * (z ^ (d + j) * (starRingEnd ℂ) (z ^ k)) ∂steinhausLaw)
      = if d + j ∈ Finset.range n then a ^ j * (starRingEnd ℂ) (a ^ (d + j)) else 0 := by
    intro j
    rw [integral_finsetSum _ fun k _ =>
      ((integrable_pow_mul_conj_steinhausLaw (d + j) k).const_mul _)]
    simp_rw [integral_const_mul, integral_pow_mul_conj_steinhausLaw, mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq _ _ _
  simp_rw [hinner]
  have hsub : Finset.range (n - d) ⊆ Finset.range n := Finset.range_mono (Nat.sub_le n d)
  have hzero : ∀ j ∈ Finset.range n, j ∉ Finset.range (n - d) →
      (if d + j ∈ Finset.range n then a ^ j * (starRingEnd ℂ) (a ^ (d + j)) else 0) = 0 := by
    intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    exact if_neg (by simp only [Finset.mem_range]; omega)
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  exact if_pos (by simp only [Finset.mem_range]; omega)

theorem integral_pow_mul_inv_one_sub_mul_conj_steinhausLaw {a : ℂ} (ha : ‖a‖ < 1) (d : ℕ) :
    (∫ z, z ^ d * ((1 - z * a)⁻¹ * (starRingEnd ℂ) ((1 - z * a)⁻¹)) ∂steinhausLaw)
      = (starRingEnd ℂ) (a ^ d) * (1 - a * (starRingEnd ℂ) a)⁻¹ := by
  have ha0 : (0 : ℝ) ≤ ‖a‖ := norm_nonneg a
  have hprod : ‖a * (starRingEnd ℂ) a‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith
  have hlim : Filter.Tendsto
      (fun n => ∫ z, z ^ d * ((∑ j ∈ Finset.range n, (z * a) ^ j)
        * (starRingEnd ℂ) (∑ k ∈ Finset.range n, (z * a) ^ k)) ∂steinhausLaw) Filter.atTop
      (nhds (∫ z, z ^ d * ((1 - z * a)⁻¹ * (starRingEnd ℂ) ((1 - z * a)⁻¹)) ∂steinhausLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 - ‖a‖)⁻¹ * (1 - ‖a‖)⁻¹)
      (fun n => by fun_prop) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [norm_eq_one_steinhausLaw] with z hz
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, hz, one_pow, one_mul]
      exact mul_le_mul (norm_geom_sum_le_steinhausLaw ha hz n)
        (norm_geom_sum_le_steinhausLaw ha hz n) (norm_nonneg _) (by positivity)
    · filter_upwards [norm_eq_one_steinhausLaw] with z hz
      have hza : ‖z * a‖ < 1 := by rw [norm_mul, hz, one_mul]; exact ha
      exact (tendsto_const_nhds).mul
        (((hasSum_geometric_of_norm_lt_one hza).tendsto_sum_nat).mul
          ((Complex.continuous_conj.tendsto _).comp
            ((hasSum_geometric_of_norm_lt_one hza).tendsto_sum_nat)))
  refine tendsto_nhds_unique hlim ?_
  simp_rw [integral_pow_mul_geom_sum_mul_conj_steinhausLaw]
  have hterm : ∀ j : ℕ, a ^ j * (starRingEnd ℂ) (a ^ (d + j))
      = (starRingEnd ℂ) (a ^ d) * (a * (starRingEnd ℂ) a) ^ j := by
    intro j
    simp only [pow_add, map_mul, map_pow, mul_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  refine Filter.Tendsto.const_mul _ ?_
  refine ((hasSum_geometric_of_norm_lt_one hprod).tendsto_sum_nat).comp ?_
  exact Filter.tendsto_atTop_atTop.2 fun b => ⟨b + d, fun n hn => by omega⟩

lemma exp_two_localLog_eq {a z : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ < 1) :
    Real.exp (2 * localLog a z) = ‖(1 - z * a)⁻¹‖ ^ 2 := by
  obtain ⟨hlow, -⟩ := norm_one_sub_mul_bounds (w := a) hz
  have h1 : (0 : ℝ) < 1 - ‖a‖ := by linarith [norm_nonneg a]
  have hpos : 0 < ‖1 - z * a‖ := by linarith
  rw [norm_inv, inv_pow, localLog,
    show (2 : ℝ) * -Real.log ‖1 - z * a‖ = -Real.log (‖1 - z * a‖ ^ 2) by
      rw [Real.log_pow]; push_cast; ring,
    Real.exp_neg, Real.exp_log (pow_pos hpos 2)]

lemma exp_two_localLog_le {a z : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ < 1) :
    Real.exp (2 * localLog a z) ≤ ((1 - ‖a‖)⁻¹) ^ 2 := by
  rw [exp_two_localLog_eq hz ha, norm_inv]
  obtain ⟨hlow, -⟩ := norm_one_sub_mul_bounds (w := a) hz
  have h1 : (0 : ℝ) < 1 - ‖a‖ := by linarith [norm_nonneg a]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h1 hlow) 2

lemma exp_two_localLog_ae_eq {a : ℂ} (ha : ‖a‖ < 1) :
    (fun z => Real.exp (2 * localLog a z))
      =ᵐ[steinhausLaw] fun z => ‖(1 - z * a)⁻¹‖ ^ 2 := by
  filter_upwards [norm_eq_one_steinhausLaw] with z hz
  exact exp_two_localLog_eq hz ha

theorem integral_pow_tilted_steinhausLaw {a : ℂ} (ha : ‖a‖ < 1) (d : ℕ) :
    (∫ z, z ^ d ∂(steinhausLaw.tilted fun z => 2 * localLog a z))
      = (starRingEnd ℂ) (a ^ d) := by
  have hZ : (∫ z, Real.exp (2 * localLog a z) ∂steinhausLaw) = (1 - ‖a‖ ^ 2 : ℝ)⁻¹ := by
    rw [integral_congr_ae (exp_two_localLog_ae_eq ha),
      integral_norm_inv_one_sub_mul_sq_steinhausLaw ha]
  have hZpos : (0 : ℝ) < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [integral_tilted, hZ]
  calc (∫ z, (Real.exp (2 * localLog a z) / (1 - ‖a‖ ^ 2 : ℝ)⁻¹) • (z ^ d) ∂steinhausLaw)
      = ∫ z, ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)
          * (z ^ d * ((1 - z * a)⁻¹ * (starRingEnd ℂ) ((1 - z * a)⁻¹))) ∂steinhausLaw := by
        refine integral_congr_ae ?_
        filter_upwards [exp_two_localLog_ae_eq ha] with z hz
        rw [hz, div_eq_mul_inv, inv_inv, Complex.real_smul, Complex.ofReal_mul,
          show ((‖(1 - z * a)⁻¹‖ ^ 2 : ℝ) : ℂ)
            = (1 - z * a)⁻¹ * (starRingEnd ℂ) ((1 - z * a)⁻¹) by
              rw [Complex.ofReal_pow, ← Complex.mul_conj']]
        ring
    _ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)
          * ∫ z, z ^ d * ((1 - z * a)⁻¹ * (starRingEnd ℂ) ((1 - z * a)⁻¹)) ∂steinhausLaw :=
        integral_const_mul _ _
    _ = (starRingEnd ℂ) (a ^ d) := by
        rw [integral_pow_mul_inv_one_sub_mul_conj_steinhausLaw ha d, Complex.mul_conj']
        have hne : (1 : ℂ) - (‖a‖ : ℂ) ^ 2 ≠ 0 := by
          have h := Complex.ofReal_ne_zero.2 (ne_of_gt hZpos)
          push_cast at h
          exact h
        push_cast
        field_simp

lemma integrable_exp_two_localLog {a : ℂ} (ha : ‖a‖ < 1) :
    Integrable (fun z => Real.exp (2 * localLog a z)) steinhausLaw := by
  refine (memLp_top_of_bound ?_ (((1 - ‖a‖)⁻¹) ^ 2) ?_).integrable le_top
  · exact ((measurable_localLog a).const_mul 2).exp.aestronglyMeasurable
  · filter_upwards [norm_eq_one_steinhausLaw] with z hz1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact exp_two_localLog_le hz1 ha

lemma isProbabilityMeasure_tilted_localLog {a : ℂ} (ha : ‖a‖ < 1) :
    IsProbabilityMeasure (steinhausLaw.tilted fun z => 2 * localLog a z) :=
  isProbabilityMeasure_tilted (integrable_exp_two_localLog ha)

theorem integral_localLog_tilted_steinhausLaw {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    (∫ z, localLog w z ∂(steinhausLaw.tilted fun z => 2 * localLog a z))
      = -Real.log ‖1 - w * (starRingEnd ℂ) a‖ := by
  have hprob := isProbabilityMeasure_tilted_localLog ha
  set ν := steinhausLaw.tilted fun z => 2 * localLog a z with hνdef
  have hcirc : ∀ᵐ z ∂ν, ‖z‖ = 1 :=
    (tilted_absolutelyContinuous steinhausLaw _) norm_eq_one_steinhausLaw
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hnormterm : ∀ (n : ℕ) (z : ℂ), ‖z‖ = 1 → ‖(z * w) ^ n / (n : ℂ)‖ ≤ ‖w‖ ^ n := by
    intro n z hz
    rw [norm_div, norm_pow, norm_mul, hz, one_mul, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_le_iff₀ (by exact_mod_cast hn)]
      nlinarith [pow_nonneg hw0 n, (Nat.one_le_cast (α := ℝ)).2 hn]
  have hterm : ∀ (n : ℕ) (z : ℂ), ‖z‖ = 1 → |((z * w) ^ n / (n : ℂ)).re| ≤ ‖w‖ ^ n :=
    fun n z hz => (Complex.abs_re_le_norm _).trans (hnormterm n z hz)
  have hintegrable : ∀ n : ℕ, Integrable (fun z : ℂ => ((z * w) ^ n / (n : ℂ)).re) ν := by
    intro n
    refine (integrable_const (‖w‖ ^ n)).mono' (by fun_prop) ?_
    filter_upwards [hcirc] with z hz
    rw [Real.norm_eq_abs]
    exact hterm n z hz
  have hintegrableC : ∀ n : ℕ, Integrable (fun z : ℂ => (z * w) ^ n / (n : ℂ)) ν := by
    intro n
    refine (integrable_const (‖w‖ ^ n)).mono' (by fun_prop) ?_
    filter_upwards [hcirc] with z hz
    exact hnormterm n z hz
  have hbdd : ∀ N : ℕ, ∀ᵐ z ∂ν,
      ‖∑ n ∈ Finset.range N, ((z * w) ^ n / (n : ℂ)).re‖ ≤ (1 - ‖w‖)⁻¹ := by
    intro N
    filter_upwards [hcirc] with z hz
    rw [Real.norm_eq_abs]
    calc |∑ n ∈ Finset.range N, ((z * w) ^ n / (n : ℂ)).re|
        ≤ ∑ n ∈ Finset.range N, |((z * w) ^ n / (n : ℂ)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N, ‖w‖ ^ n := Finset.sum_le_sum fun n _ => hterm n z hz
      _ ≤ (1 - ‖w‖)⁻¹ := by
          rw [← tsum_geometric_of_lt_one hw0 hw]
          exact (summable_geometric_of_lt_one hw0 hw).sum_le_tsum _ fun _ _ => by positivity
  have hpartial : ∀ N : ℕ, (∫ z, ∑ n ∈ Finset.range N, ((z * w) ^ n / (n : ℂ)).re ∂ν)
      = ∑ n ∈ Finset.range N, ((w * (starRingEnd ℂ) a) ^ n / (n : ℂ)).re := by
    intro N
    rw [integral_finsetSum _ fun n _ => hintegrable n]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hC : (∫ z, (z * w) ^ n / (n : ℂ) ∂ν) = (w * (starRingEnd ℂ) a) ^ n / (n : ℂ) := by
      rw [show (fun z : ℂ => (z * w) ^ n / (n : ℂ))
          = fun z : ℂ => (w ^ n / (n : ℂ)) * z ^ n by funext z; rw [mul_pow]; ring,
        integral_const_mul, integral_pow_tilted_steinhausLaw ha n, map_pow, mul_pow]
      ring
    rw [show (fun z : ℂ => ((z * w) ^ n / (n : ℂ)).re)
      = fun z : ℂ => RCLike.re ((z * w) ^ n / (n : ℂ)) from rfl, integral_re (hintegrableC n), hC]
    rfl
  have hlim : Filter.Tendsto
      (fun N => ∫ z, ∑ n ∈ Finset.range N, ((z * w) ^ n / (n : ℂ)).re ∂ν) Filter.atTop
      (nhds (∫ z, localLog w z ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 - ‖w‖)⁻¹)
      (fun N => by fun_prop) (integrable_const _) hbdd ?_
    filter_upwards [hcirc] with z hz
    have hzw : ‖z * w‖ < 1 := by rw [norm_mul, hz, one_mul]; exact hw
    have h := (Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log hzw)).tendsto_sum_nat
    simpa [localLog, Complex.log_re] using h
  have hsum : Filter.Tendsto
      (fun N => ∑ n ∈ Finset.range N, ((w * (starRingEnd ℂ) a) ^ n / (n : ℂ)).re) Filter.atTop
      (nhds (-Real.log ‖1 - w * (starRingEnd ℂ) a‖)) := by
    have hv : ‖w * (starRingEnd ℂ) a‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg w]
    have h := (Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log hv)).tendsto_sum_nat
    simpa [Complex.log_re] using h
  simp only [hpartial] at hlim
  exact tendsto_nhds_unique hlim hsum

theorem abs_integral_localLog_tilted_sub_re_le {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    |(∫ z, localLog w z ∂(steinhausLaw.tilted fun z => 2 * localLog a z))
        - (w * (starRingEnd ℂ) a).re|
      ≤ ‖w * (starRingEnd ℂ) a‖ ^ 2 * (1 - ‖w * (starRingEnd ℂ) a‖)⁻¹ / 2 := by
  have hv : ‖w * (starRingEnd ℂ) a‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg w]
  rw [integral_localLog_tilted_steinhausLaw ha hw,
    show -Real.log ‖1 - w * (starRingEnd ℂ) a‖
      = (Complex.log (1 - w * (starRingEnd ℂ) a)⁻¹).re by
      rw [Complex.log_re, norm_inv, Real.log_inv],
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (Complex.norm_log_one_sub_inv_sub_self_le hv)

lemma re_sq_eq (v : ℂ) : (v.re) ^ 2 = ((v ^ 2).re + ‖v‖ ^ 2) / 2 := by
  rw [pow_two v, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma abs_localLog_le_of_norm_le {w z : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1 / 5) :
    |localLog w z| ≤ 11 / 5 * ‖w‖ := by
  have hre : |(z * w).re| ≤ ‖w‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
  have h := abs_localLog_sub_re_le hz hw
  have habs := abs_sub_abs_le_abs_sub (localLog w z) ((z * w).re)
  nlinarith [norm_nonneg w]

theorem abs_integral_localLog_sq_tilted_sub_le {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ z, localLog w z ^ 2 ∂(steinhausLaw.tilted fun z => 2 * localLog a z)) - ‖w‖ ^ 2 / 2|
      ≤ 20 * ‖w‖ ^ 3 + ‖w‖ ^ 2 * ‖a‖ ^ 2 / 2 := by
  have hprob := isProbabilityMeasure_tilted_localLog ha
  set ν := steinhausLaw.tilted fun z => 2 * localLog a z with hνdef
  have hcirc : ∀ᵐ z ∂ν, ‖z‖ = 1 :=
    (tilted_absolutelyContinuous steinhausLaw _) norm_eq_one_steinhausLaw
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hmeas2 : Measurable (fun z : ℂ => localLog w z ^ 2) := (measurable_localLog w).pow_const 2
  
  have hpt : ∀ᵐ z ∂ν, |localLog w z ^ 2 - ((z ^ 2 * w ^ 2).re + ‖w‖ ^ 2) / 2| ≤ 20 * ‖w‖ ^ 3 := by
    filter_upwards [hcirc] with z hz
    have hre : |(z * w).re| ≤ ‖w‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
    have hsq : ((z * w).re) ^ 2 = ((z ^ 2 * w ^ 2).re + ‖w‖ ^ 2) / 2 := by
      rw [re_sq_eq (z * w), mul_pow, norm_mul, hz, one_mul]
    rw [← hsq, show localLog w z ^ 2 - ((z * w).re) ^ 2
      = (localLog w z - (z * w).re) * (localLog w z + (z * w).re) by ring, abs_mul]
    have hdiff := abs_localLog_sub_re_le hz hw
    have hbnd := abs_localLog_le_of_norm_le hz hw
    have h1 : |localLog w z + (z * w).re| ≤ 16 / 5 * ‖w‖ := by
      refine (abs_add_le _ _).trans ?_
      linarith
    calc |localLog w z - (z * w).re| * |localLog w z + (z * w).re|
        ≤ (6 * ‖w‖ ^ 2) * (16 / 5 * ‖w‖) :=
          mul_le_mul hdiff h1 (abs_nonneg _) (by positivity)
      _ ≤ 20 * ‖w‖ ^ 3 := by nlinarith
  
  have hint2 : Integrable (fun z : ℂ => localLog w z ^ 2) ν := by
    refine (integrable_const ((11 / 5 * ‖w‖) ^ 2)).mono' hmeas2.aestronglyMeasurable ?_
    filter_upwards [hcirc] with z hz
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_localLog_le_of_norm_le hz hw) 2
  have hintC : Integrable (fun z : ℂ => z ^ 2 * w ^ 2) ν := by
    refine (integrable_const (‖w‖ ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [hcirc] with z hz
    rw [norm_mul, norm_pow, norm_pow, hz, one_pow, one_mul]
  have hintR : Integrable (fun z : ℂ => ((z ^ 2 * w ^ 2).re + ‖w‖ ^ 2) / 2) ν :=
    ((hintC.re).add (integrable_const _)).div_const 2
  
  have hintCre : Integrable (fun z : ℂ => (z ^ 2 * w ^ 2).re) ν := hintC.re
  have hIC : (∫ z, z ^ 2 * w ^ 2 ∂ν) = w ^ 2 * ((starRingEnd ℂ) a) ^ 2 := by
    rw [show (fun z : ℂ => z ^ 2 * w ^ 2) = fun z : ℂ => w ^ 2 * z ^ 2 by funext z; ring,
      integral_const_mul, integral_pow_tilted_steinhausLaw ha 2, map_pow]
  have hI : (∫ z, (z ^ 2 * w ^ 2).re ∂ν) = (w ^ 2 * ((starRingEnd ℂ) a) ^ 2).re := by
    rw [show (fun z : ℂ => (z ^ 2 * w ^ 2).re) = fun z : ℂ => RCLike.re (z ^ 2 * w ^ 2) from rfl,
      integral_re hintC, hIC]
    rfl
  have hmean : (∫ z, ((z ^ 2 * w ^ 2).re + ‖w‖ ^ 2) / 2 ∂ν)
      = ((w ^ 2 * ((starRingEnd ℂ) a) ^ 2).re + ‖w‖ ^ 2) / 2 := by
    rw [integral_div, integral_add hintCre (integrable_const _), hI]
    simp
  
  have hcomp : |(∫ z, localLog w z ^ 2 ∂ν)
      - ((w ^ 2 * ((starRingEnd ℂ) a) ^ 2).re + ‖w‖ ^ 2) / 2| ≤ 20 * ‖w‖ ^ 3 := by
    rw [← hmean, ← integral_sub hint2 hintR]
    refine abs_integral_le_integral_abs.trans ?_
    calc (∫ z, |localLog w z ^ 2 - ((z ^ 2 * w ^ 2).re + ‖w‖ ^ 2) / 2| ∂ν)
        ≤ ∫ _z : ℂ, 20 * ‖w‖ ^ 3 ∂ν :=
          integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _) hpt
      _ = 20 * ‖w‖ ^ 3 := by simp
  have hsmall : |(w ^ 2 * ((starRingEnd ℂ) a) ^ 2).re| ≤ ‖w‖ ^ 2 * ‖a‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj]
  rw [show (∫ z, localLog w z ^ 2 ∂ν) - ‖w‖ ^ 2 / 2
      = ((∫ z, localLog w z ^ 2 ∂ν) - ((w ^ 2 * ((starRingEnd ℂ) a) ^ 2).re + ‖w‖ ^ 2) / 2)
        + (w ^ 2 * ((starRingEnd ℂ) a) ^ 2).re / 2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

lemma ae_abs_localLog_le_tilted {a w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    ∀ᵐ z ∂(steinhausLaw.tilted fun z => 2 * localLog a z), |localLog w z| ≤ 11 / 5 * ‖w‖ := by
  have hcirc : ∀ᵐ z ∂(steinhausLaw.tilted fun z => 2 * localLog a z), ‖z‖ = 1 :=
    (tilted_absolutelyContinuous steinhausLaw _) norm_eq_one_steinhausLaw
  filter_upwards [hcirc] with z hz
  exact abs_localLog_le_of_norm_le hz hw

lemma integrable_abs_pow_localLog_tilted {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 5) (p : ℕ) :
    Integrable (fun z => |localLog w z| ^ p)
      (steinhausLaw.tilted fun z => 2 * localLog a z) := by
  have hprob := isProbabilityMeasure_tilted_localLog ha
  have hm : Measurable fun z : ℂ => |localLog w z| ^ p := by
    simp only [← Real.norm_eq_abs]
    exact ((measurable_localLog w).norm).pow_const p
  refine (integrable_const ((11 / 5 * ‖w‖) ^ p)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_abs_localLog_le_tilted (a := a) hw] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) hz p

lemma integrable_localLog_mul_self_tilted {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (fun z => localLog w z * localLog w z)
      (steinhausLaw.tilted fun z => 2 * localLog a z) := by
  have h := integrable_abs_pow_localLog_tilted ha hw 2
  refine h.congr ?_
  filter_upwards with z
  rw [pow_two, abs_mul_abs_self]

lemma integrable_localLog_tilted {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 5) :
    Integrable (localLog w) (steinhausLaw.tilted fun z => 2 * localLog a z) := by
  have hprob := isProbabilityMeasure_tilted_localLog ha
  refine (integrable_const (11 / 5 * ‖w‖)).mono'
    (measurable_localLog w).aestronglyMeasurable ?_
  filter_upwards [ae_abs_localLog_le_tilted (a := a) hw] with z hz
  rwa [Real.norm_eq_abs]

theorem integral_abs_localLog_cube_tilted_le {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 5) :
    (∫ z, |localLog w z| ^ 3 ∂(steinhausLaw.tilted fun z => 2 * localLog a z))
      ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
  have hprob := isProbabilityMeasure_tilted_localLog ha
  set ν := steinhausLaw.tilted fun z => 2 * localLog a z with hνdef
  have hcirc : ∀ᵐ z ∂ν, ‖z‖ = 1 :=
    (tilted_absolutelyContinuous steinhausLaw _) norm_eq_one_steinhausLaw
  have hpt : ∀ᵐ z ∂ν, |localLog w z| ^ 3 ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
    filter_upwards [hcirc] with z hz
    calc |localLog w z| ^ 3 ≤ (11 / 5 * ‖w‖) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_localLog_le_of_norm_le hz hw) 3
      _ = (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by ring
  have hint : Integrable (fun z : ℂ => |localLog w z| ^ 3) ν := by
    have hm : Measurable (fun z : ℂ => |localLog w z| ^ 3) := by
      simp only [← Real.norm_eq_abs]
      exact ((measurable_localLog w).norm).pow_const 3
    refine (integrable_const ((11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hpt] with z hz
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (∫ z, |localLog w z| ^ 3 ∂ν) ≤ ∫ _z : ℂ, (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 ∂ν :=
        integral_mono_of_nonneg (.of_forall fun _ => by positivity) (integrable_const _) hpt
    _ = (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by simp

end RMF
end HarperUnit45

/- Source: RMF.Probability.ProbabilityLemma1Lower -/
section HarperUnit46
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {μ : Measure Ω}
variable [IsProbabilityMeasure μ]

section Envelope

variable {a L M : ℝ} {N : ℕ}

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma frozenBarrierLower_agree (hNM : (N : ℝ) ≤ M) (hML : M ≤ L) :
    ∀ j ≤ N, frozenBarrierLower a L j = frozenBarrierLower a M j := by
  intro j hj
  have hjM : (j : ℝ) ≤ M := le_trans (by exact_mod_cast hj) hNM
  rw [frozenBarrierLower_of_le (le_trans hjM hML), frozenBarrierLower_of_le hjM]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma frozenBarrierLower_const (hMN : M ≤ (N : ℝ) + 1) :
    ∀ j, N < j → frozenBarrierLower a M j = a - 10 * Real.log M := by
  intro j hj
  have hjR : M ≤ (j : ℝ) := le_trans hMN (by exact_mod_cast hj)
  rw [frozenBarrierLower, min_eq_right hjR]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma frozenBarrierLower_ge (hL : 0 < L) :
    ∀ j, N < j → a - 10 * Real.log L ≤ frozenBarrierLower a L j := by
  intro j hj
  have hj1 : 1 ≤ j := by omega
  have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hpos : (0 : ℝ) < min (j : ℝ) L := lt_min (by linarith) hL
  have := Real.log_le_log hpos (min_le_right (j : ℝ) L)
  simp only [frozenBarrierLower]
  linarith

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma frozenBarrierLower_le_const_of_lt (hM : 0 < M) (hMN : M ≤ (N : ℝ) + 1) (hML : M ≤ L) :
    ∀ j, N < j → frozenBarrierLower a L j ≤ a - 10 * Real.log M := by
  intro j hj
  have hjR : M ≤ (j : ℝ) := le_trans hMN (by exact_mod_cast hj)
  have hmin : M ≤ min (j : ℝ) L := le_min hjR hML
  have := Real.log_le_log hM hmin
  simp only [frozenBarrierLower]
  linarith

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in

lemma frozenBarrierLower_le_at_split (hN : 1 ≤ N) (hNM : (N : ℝ) ≤ M) :
    ∀ j, N ≤ j → frozenBarrierLower a M j ≤ a - 10 * Real.log N := by
  intro j hj
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmin : (N : ℝ) ≤ min (j : ℝ) M := le_min (by exact_mod_cast hj) hNM
  have := Real.log_le_log (by linarith) hmin
  simp only [frozenBarrierLower]
  linarith

end Envelope

theorem IsGaussianWalk.measure_prefix_inter_suffixLower_tail_le (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {a L M T T₁ : ℝ} {N n : ℕ} (hN : 1 ≤ N)
    (hNM : (N : ℝ) ≤ M) (hMN : M ≤ (N : ℝ) + 1) (hML : M ≤ L)
    (hT₁ : 0 < T₁) (hnN : 1 ≤ n - N) (hTn : T₁ ≤ √((((n - N : ℕ)) : ℝ) * vmin))
    (hfloor : T₁ ≤ a - 10 * Real.log L + T)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hAsub : A ⊆ {x | x N ≤ -T}) :
    μ ({ω | (prefixSums N fun i => G i ω) ∈ A}
        ∩ {ω | (blockSums N n fun i => G i ω)
            ∈ suffixSet (frozenBarrierLower a M) N n (prefixSums N fun i => G i ω)})
      ≤ ENNReal.ofReal
            (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T₁ (n - N))
        * μ ({ω | (prefixSums N fun i => G i ω) ∈ A}
            ∩ {ω | (blockSums N n fun i => G i ω)
                ∈ suffixSet (frozenBarrierLower a L) N n (prefixSums N fun i => G i ω)}) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  classical
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := le_trans hN1 hNM
  have hL1 : (1 : ℝ) ≤ L := le_trans hM1 hML
  have hlogML : Real.log M ≤ Real.log L := Real.log_le_log (by linarith) hML
  have hband : a - 10 * Real.log L - (a - 10 * Real.log M)
      = -(10 * Real.log L - 10 * Real.log M) := by ring
  rw [h.measure_prefix_inter_block N n hA (measurableSet_suffixSet (frozenBarrierLower a M) N n),
    h.measure_prefix_inter_block N n hA (measurableSet_suffixSet (frozenBarrierLower a L) N n),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [self_mem_ae_restrict hA] with x hx
  have hxT : x N ≤ -T := hAsub hx
  have hgen := h.suffixSet_tail_pointwise (β := frozenBarrierLower a L)
    (β₀ := frozenBarrierLower a M) (c := a - 10 * Real.log M)
    (clo := a - 10 * Real.log L) (chi := a - 10 * Real.log M)
    ⟨hvmin, hlo, hhi⟩ hT₁ hnN hTn (frozenBarrierLower_const hMN)
    (frozenBarrierLower_ge (by linarith)) (frozenBarrierLower_le_const_of_lt (by linarith) hMN hML)
    (by linarith) le_rfl (x := x) (by linarith)
  rw [show a - 10 * Real.log M - (a - 10 * Real.log L)
      = 10 * Real.log L - 10 * Real.log M by ring] at hgen
  exact hgen.2

theorem IsGaussianWalk.curvedBarrierLower_step_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a L M T T₁ : ℝ} {N n : ℕ} (hN : 1 ≤ N)
    (hNM : (N : ℝ) ≤ M) (hMN : M ≤ (N : ℝ) + 1) (hML : M ≤ L)
    (hT₁ : 0 < T₁) (hNn : N ≤ n) (hnN : 1 ≤ n - N)
    (hTn : T₁ ≤ √((((n - N : ℕ)) : ℝ) * vmin))
    (hfloor : T₁ ≤ a - 10 * Real.log L + T) :
    μ {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrierLower a M j}
      ≤ ENNReal.ofReal
            (barrierConst vmin vmax (a - 10 * Real.log N + T) / √((((n - N : ℕ)) : ℝ)))
          * μ {ω | (prefixSums N fun i => G i ω)
              ∈ prefixSet (frozenBarrierLower a M) N ∩ {x | -T < x N}}
        + ENNReal.ofReal
            (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T₁ (n - N))
          * μ {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrierLower a L j} := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  classical
  set Pm : Set (ℕ → ℝ) := prefixSet (frozenBarrierLower a M) N ∩ {x | -T < x N} with hPm
  set Pt : Set (ℕ → ℝ) := prefixSet (frozenBarrierLower a M) N ∩ {x | x N ≤ -T} with hPt
  have hmP : Measurable fun ω => prefixSums N fun i => G i ω :=
    (measurable_prefixSums N).comp (measurable_pi_lambda fun i => h.measurable (i : ℕ))
  have hmB : Measurable fun ω => blockSums N n fun i => G i ω :=
    (measurable_blockSums N n).comp (measurable_pi_lambda fun i => h.measurable (i : ℕ))
  have hPmm : MeasurableSet Pm :=
    (measurableSet_prefixSet _ N).inter
      (measurableSet_lt measurable_const (measurable_pi_apply N))
  have hPtm : MeasurableSet Pt :=
    (measurableSet_prefixSet _ N).inter
      (measurableSet_le (measurable_pi_apply N) measurable_const)
  have hunion : prefixSet (frozenBarrierLower a M) N = Pm ∪ Pt := by
    ext x
    simp only [hPm, hPt, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hx
      rcases lt_or_ge (-T) (x N) with hlt | hge
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hge⟩
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  have hdisj : Disjoint ({ω | (prefixSums N fun i => G i ω) ∈ Pm}
        ∩ {ω | (blockSums N n fun i => G i ω)
            ∈ suffixSet (frozenBarrierLower a M) N n (prefixSums N fun i => G i ω)})
      ({ω | (prefixSums N fun i => G i ω) ∈ Pt}
        ∩ {ω | (blockSums N n fun i => G i ω)
            ∈ suffixSet (frozenBarrierLower a M) N n (prefixSums N fun i => G i ω)}) := by
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    have hm := h1.1
    have ht := h2.1
    simp only [hPm, hPt, Set.mem_setOf_eq, Set.mem_inter_iff] at hm ht
    linarith [hm.2, ht.2]
  have hmeasT : MeasurableSet ({ω | (prefixSums N fun i => G i ω) ∈ Pt}
      ∩ {ω | (blockSums N n fun i => G i ω)
          ∈ suffixSet (frozenBarrierLower a M) N n (prefixSums N fun i => G i ω)}) :=
    (hmP hPtm).inter ((hmP.prodMk hmB) (measurableSet_suffixSet _ N n))
  have hpre : {ω | (prefixSums N fun i => G i ω) ∈ Pm ∪ Pt}
      = {ω | (prefixSums N fun i => G i ω) ∈ Pm}
        ∪ {ω | (prefixSums N fun i => G i ω) ∈ Pt} := rfl
  rw [barrier_event_eq G (frozenBarrierLower a M) hNn, hunion, hpre,
    Set.union_inter_distrib_right, measure_union hdisj hmeasT]
  gcongr
  · exact h.measure_prefixSet_inter_suffixSet_le ⟨hvmin, hlo, hhi⟩
      (frozenBarrierLower_le_at_split hN hNM) hnN hPmm (by rw [hPm])
  · refine le_trans (h.measure_prefix_inter_suffixLower_tail_le ⟨hvmin, hlo, hhi⟩ hN hNM hMN hML
      hT₁ hnN hTn hfloor hPtm (by rw [hPt]; exact Set.inter_subset_right)) ?_
    gcongr
    rw [barrier_event_eq G (frozenBarrierLower a L) hNn]
    refine Set.inter_subset_inter_left _ fun ω hω => ?_
    have hmem : (prefixSums N fun i => G i ω)
        ∈ prefixSet (frozenBarrierLower a M) N := hω.1
    rwa [← prefixSet_congr (frozenBarrierLower_agree hNM hML)] at hmem

theorem IsGaussianWalk.measure_prefix_midLower_le (h : IsGaussianWalk G v μ) {a M T : ℝ}
    {N : ℕ} (hNM : (N : ℝ) ≤ M) (hV : (∑ m ∈ Finset.range N, v m) ≠ 0) :
    μ {ω | (prefixSums N fun i => G i ω)
        ∈ prefixSet (frozenBarrierLower a M) N ∩ {x | -T < x N}}
      ≤ ENNReal.ofReal ((a - 10 * Real.log N + T)
          / √(2 * π * ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ))) := by
  have hsub : {ω | (prefixSums N fun i => G i ω)
        ∈ prefixSet (frozenBarrierLower a M) N ∩ {x | -T < x N}}
      ⊆ walk G N ⁻¹' Set.Icc (-T) (-T + (a - 10 * Real.log N + T)) := by
    rintro ω ⟨h1, h2⟩
    have hpe : prefixSums N (fun i => G i ω) N = walk G N ω := prefixSums_comp G (le_refl N) ω
    simp only [Set.mem_setOf_eq] at h2
    rw [hpe] at h2
    have hup := h1 N le_rfl
    rw [frozenBarrierLower, min_eq_left hNM, hpe] at hup
    exact ⟨h2.le, by linarith⟩
  refine le_trans (measure_mono hsub) ?_
  rw [← Measure.map_apply (h.measurable_walk N) measurableSet_Icc, h.map_walk N]
  exact measure_Icc_gaussianReal_le_ofReal 0 hV _ _

theorem IsGaussianWalk.measure_frozenBarrierLower_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a L : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    μ {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrierLower a L j}
      ≤ ENNReal.ofReal (barrierConst vmin vmax a / √(n : ℝ)) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hnR : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsub : {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrierLower a L j}
      ⊆ {ω | ∀ j ≤ n, walk G j ω ≤ a} :=
    fun ω hω j hj => (hω j hj).trans (frozenBarrierLower_le_const hL j)
  refine le_trans (measure_mono hsub) ?_
  refine ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (div_nonneg (barrierConst_nonneg hvmin ha) hnR.le) |>.2 ?_
  exact h.barrierProb_le_of_comparable_mgf ha ⟨hvmin, hlo, hhi⟩ hn

theorem IsGaussianWalk.curvedBarrierProbLower_step_le (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a L M T T₁ : ℝ} {N n : ℕ} (hN : 1 ≤ N)
    (hNM : (N : ℝ) ≤ M) (hMN : M ≤ (N : ℝ) + 1) (hML : M ≤ L)
    (hT₁ : 0 < T₁) (hNn : N ≤ n) (hnN : 1 ≤ n - N)
    (hTn : T₁ ≤ √((((n - N : ℕ)) : ℝ) * vmin))
    (hfloor : T₁ ≤ a - 10 * Real.log L + T)
    (hmid0 : 0 ≤ a - 10 * Real.log N + T) :
    curvedBarrierProbLower μ G a M n
      ≤ barrierConst vmin vmax (a - 10 * Real.log N + T) / √((((n - N : ℕ)) : ℝ))
          * (μ {ω | (prefixSums N fun i => G i ω)
              ∈ prefixSet (frozenBarrierLower a M) N ∩ {x | -T < x N}}).toReal
        + (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T₁ (n - N))
          * curvedBarrierProbLower μ G a L n := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := le_trans hN1 hNM
  have hc0 : (0 : ℝ) ≤ 10 * Real.log L - 10 * Real.log M := by
    linarith [Real.log_le_log (by linarith : (0 : ℝ) < M) hML]
  have hA1 : (0 : ℝ)
      ≤ barrierConst vmin vmax (a - 10 * Real.log N + T) / √((((n - N : ℕ)) : ℝ)) :=
    div_nonneg (barrierConst_nonneg hvmin hmid0) (Real.sqrt_nonneg _)
  have hratio : (0 : ℝ)
      ≤ tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T₁ (n - N) :=
    tailRatio_nonneg hvmin hc0 hT₁.le _
  have hstep := h.curvedBarrierLower_step_le ⟨hvmin, hlo, hhi⟩ hN hNM hMN hML hT₁ hNn hnN hTn hfloor
  have hfin1 : ENNReal.ofReal
        (barrierConst vmin vmax (a - 10 * Real.log N + T) / √((((n - N : ℕ)) : ℝ)))
      * μ {ω | (prefixSums N fun i => G i ω)
          ∈ prefixSet (frozenBarrierLower a M) N ∩ {x | -T < x N}} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfin2 : ENNReal.ofReal
        (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) T₁ (n - N))
      * μ {ω | ∀ j ≤ n, walk G j ω ≤ frozenBarrierLower a L j} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have := ENNReal.toReal_mono (by finiteness) hstep
  rwa [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hA1, ENNReal.toReal_ofReal (by linarith)] at this

noncomputable def stepConstLower (vmin vmax c₀ : ℝ) : ℝ :=
  √2 * (barrierConstBound vmin vmax 1001 * 1001 * (√2 / √(2 * π * vmin)))
    + maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax) / Real.exp (-(1 : ℝ) / 2)
        * barrierConstBound vmin vmax 1000

lemma stepConstLower_nonneg {vmin vmax c₀ : ℝ} (hvmin : 0 < vmin) (hc₀ : 0 ≤ c₀) :
    0 ≤ stepConstLower vmin vmax c₀ := by
  have h1 : (0 : ℝ) ≤ barrierConstBound vmin vmax 1001 :=
    barrierConstBound_nonneg hvmin (by norm_num)
  have h2 : (0 : ℝ) ≤ barrierConstBound vmin vmax 1000 :=
    barrierConstBound_nonneg hvmin (by norm_num)
  have h3 : (0 : ℝ) ≤ maxWindowConstBound vmin vmax c₀ := maxWindowConstBound_nonneg hvmin hc₀
  have hA : (0 : ℝ)
      ≤ √2 * (barrierConstBound vmin vmax 1001 * 1001 * (√2 / √(2 * π * vmin))) :=
    mul_nonneg (Real.sqrt_nonneg 2)
      (mul_nonneg (mul_nonneg h1 (by norm_num)) (by positivity))
  have hB : (0 : ℝ) ≤ maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax)
      / Real.exp (-(1 : ℝ) / 2) * barrierConstBound vmin vmax 1000 :=
    mul_nonneg (div_nonneg (mul_nonneg h3 (Real.sqrt_nonneg _)) (by positivity)) h2
  rw [stepConstLower]
  linarith

theorem IsGaussianWalk.abs_curvedBarrierProbLower_sub_le (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {a Λ L M c₀ : ℝ} {N n : ℕ}
    (hΛ : 1 ≤ Λ) (ha : 0 ≤ a) (haΛ : a ≤ 1000 * Λ) (hML : M ≤ L)
    (hlogL : 10 * Real.log L ≤ c₀ * Λ) (hΛM : Λ ^ 20 ≤ M)
    (hNM : (N : ℝ) ≤ M) (hMN : M ≤ (N : ℝ) + 1) (hN : 1 ≤ N) (hNn : 2 * N ≤ n)
    (hc₀Λ : 2 * c₀ ≤ Λ ^ 3)
    (hTn : Λ ^ 4 / 2 ≤ √((((n - N : ℕ)) : ℝ) * vmin)) :
    |curvedBarrierProbLower μ G a L n - curvedBarrierProbLower μ G a M n|
      ≤ stepConstLower vmin vmax c₀ / (Λ ^ 2 * √(n : ℝ)) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hΛ4 : (1 : ℝ) ≤ Λ ^ 4 := one_le_pow₀ hΛ
  have hT : (0 : ℝ) < Λ ^ 4 := by positivity
  have hT₁ : (0 : ℝ) < Λ ^ 4 / 2 := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := le_trans hN1 hNM
  have hL1 : (1 : ℝ) ≤ L := le_trans hM1 hML
  have hNn' : N ≤ n := by omega
  have hn : 1 ≤ n := by omega
  have hnN : 1 ≤ n - N := by omega
  have hmn : (n : ℝ) ≤ 2 * (((n - N : ℕ)) : ℝ) := by
    have hcast : (((n - N : ℕ)) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub hNn'
    have h2N : (2 : ℝ) * (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
    rw [hcast]; linarith
  
  have hlogN0 : (0 : ℝ) ≤ Real.log N := Real.log_nonneg hN1
  have hlogM0 : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM1
  have hlogL0 : (0 : ℝ) ≤ Real.log L := Real.log_nonneg hL1
  have hlogNM : Real.log N ≤ Real.log M := Real.log_le_log (by linarith) hNM
  have hlogML : Real.log M ≤ Real.log L := Real.log_le_log (by linarith) hML
  have hc₀ : (0 : ℝ) ≤ c₀ := nonneg_of_mul_nonneg_left (by linarith) hΛ0
  have hΛΛ4 : Λ ≤ Λ ^ 4 := le_self_pow₀ hΛ (by norm_num)
  
  have hkey : c₀ * Λ ≤ Λ ^ 4 / 2 := by
    linarith [mul_le_mul_of_nonneg_right hc₀Λ hΛ0.le]
  have hmid0 : (0 : ℝ) ≤ a - 10 * Real.log N + Λ ^ 4 := by linarith
  have hfloor : Λ ^ 4 / 2 ≤ a - 10 * Real.log L + Λ ^ 4 := by linarith
  have hargY : a - 10 * Real.log N + Λ ^ 4 ≤ 1001 * Λ ^ 4 := by linarith
  have hwin : 10 * Real.log L - 10 * Real.log M ≤ c₀ * Λ := by linarith
  
  have hA1 : barrierConst vmin vmax (a - 10 * Real.log N + Λ ^ 4)
      ≤ barrierConstBound vmin vmax 1001 * Λ ^ 4 := barrierConst_le_mul hvmin hΛ4 hargY
  have hA2 : barrierConst vmin vmax a ≤ barrierConstBound vmin vmax 1000 * Λ :=
    barrierConst_le_mul hvmin hΛ (by linarith)
  have hA1nn : (0 : ℝ) ≤ barrierConst vmin vmax (a - 10 * Real.log N + Λ ^ 4) :=
    barrierConst_nonneg hvmin hmid0
  have hA2nn : (0 : ℝ) ≤ barrierConst vmin vmax a := barrierConst_nonneg hvmin ha
  
  have hΛ2N : Λ ^ 20 ≤ 2 * (N : ℝ) := by linarith
  have hVcast : ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ) = ∑ m ∈ Finset.range N, ((v m : ℝ)) :=
    NNReal.coe_sum _ _
  have hsum : (N : ℝ) * vmin ≤ ∑ m ∈ Finset.range N, ((v m : ℝ)) := by
    calc (N : ℝ) * vmin = ∑ _m ∈ Finset.range N, vmin := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range N, ((v m : ℝ)) := Finset.sum_le_sum fun m _ => hlo m
  have hVpos : (0 : ℝ) < ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ) := by
    rw [hVcast]
    exact Finset.sum_pos (fun m _ => lt_of_lt_of_le hvmin (hlo m))
      (Finset.nonempty_range_iff.2 (by omega))
  have hVN : (∑ m ∈ Finset.range N, v m) ≠ 0 := by
    intro hc; rw [hc] at hVpos; simp at hVpos
  have hVlow : Λ ^ 20 * vmin ≤ 2 * ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ) := by
    rw [hVcast]
    have h1 : Λ ^ 20 * vmin ≤ (2 * (N : ℝ)) * vmin := mul_le_mul_of_nonneg_right hΛ2N hvmin.le
    have h2 : (2 * (N : ℝ)) * vmin = 2 * ((N : ℝ) * vmin) := by ring
    linarith
  have hs : Λ ^ 10 / (√2 / √(2 * π * vmin))
      ≤ √(2 * π * ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ)) := by
    have hs2 : √2 ≠ 0 := ne_of_gt (by positivity)
    have hpv : √(π * vmin) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    have e1 : √((Λ ^ 10) ^ 2 * (π * vmin)) = Λ ^ 10 * √(π * vmin) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have e2 : √(2 * π * vmin) = √2 * √(π * vmin) := by
      rw [show 2 * π * vmin = 2 * (π * vmin) by ring, Real.sqrt_mul (by norm_num)]
    have hrw : Λ ^ 10 / (√2 / √(2 * π * vmin)) = √((Λ ^ 10) ^ 2 * (π * vmin)) := by
      rw [e1, e2]; field_simp
    rw [hrw]
    refine Real.sqrt_le_sqrt ?_
    have hπ := Real.pi_pos
    linarith [mul_le_mul_of_nonneg_left hVlow hπ.le]
  
  have hmidR : (μ {ω | (prefixSums N fun i => G i ω)
        ∈ prefixSet (frozenBarrierLower a M) N ∩ {x | -(Λ ^ 4) < x N}}).toReal
      ≤ (a - 10 * Real.log N + Λ ^ 4)
          / √(2 * π * ((∑ m ∈ Finset.range N, v m : ℝ≥0) : ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg hmid0 (Real.sqrt_nonneg _))
      (h.measure_prefix_midLower_le hNM hVN)
  have hQL : curvedBarrierProbLower μ G a L n ≤ barrierConst vmin vmax a / √(n : ℝ) := by
    simp only [curvedBarrierProbLower]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hA2nn (Real.sqrt_nonneg _))
      (h.measure_frozenBarrierLower_le ⟨hvmin, hlo, hhi⟩ hL1 ha hn)
  
  have hρ0 : (0 : ℝ)
      ≤ tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4 / 2) (n - N) :=
    tailRatio_nonneg hvmin (by linarith) (by positivity) _
  have hρ : tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4 / 2) (n - N)
      ≤ maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax)
          / Real.exp (-(1 : ℝ) / 2) / Λ ^ 3 := by
    refine le_trans (tailRatio_le hvmax hT₁ hnN (maxWindowConst_le_mul hvmin hΛ hwin))
      (le_of_eq ?_)
    have hE : Real.exp (-(1 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hΛne : Λ ≠ 0 := ne_of_gt hΛ0
    field_simp
  
  have h1 : curvedBarrierProbLower μ G a M n
      ≤ √2 * (barrierConstBound vmin vmax 1001 * 1001 * (√2 / √(2 * π * vmin)))
            / (Λ ^ 2 * √(n : ℝ))
        + (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4 / 2) (n - N))
            * curvedBarrierProbLower μ G a L n := by
    refine le_trans (h.curvedBarrierProbLower_step_le ⟨hvmin, hlo, hhi⟩ hN hNM hMN hML hT₁ hNn' hnN
      hTn hfloor hmid0) (add_le_add ?_ le_rfl)
    refine le_trans (mul_le_mul_of_nonneg_left hmidR (by positivity)) ?_
    exact middle_term_le hΛ (by positivity) hA1nn hmid0 hA1 hargY hs hnN hn hmn
  have h2 : tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4 / 2) (n - N)
        * curvedBarrierProbLower μ G a L n
      ≤ maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax) / Real.exp (-(1 : ℝ) / 2)
          * barrierConstBound vmin vmax 1000 / (Λ ^ 2 * √(n : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_left hQL hρ0) (tail_term_le hΛ hn hρ0 hA2nn hρ hA2)
  
  have hmono : curvedBarrierProbLower μ G a L n ≤ curvedBarrierProbLower μ G a M n :=
    curvedBarrierProbLower_anti (μ := μ) (by linarith : (0 : ℝ) < M) hML n
  have hring : (1 + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4 / 2) (n - N))
        * curvedBarrierProbLower μ G a L n
      = curvedBarrierProbLower μ G a L n
        + tailRatio vmin vmax (10 * Real.log L - 10 * Real.log M) (Λ ^ 4 / 2) (n - N)
          * curvedBarrierProbLower μ G a L n := by ring
  have hsplit : stepConstLower vmin vmax c₀ / (Λ ^ 2 * √(n : ℝ))
      = √2 * (barrierConstBound vmin vmax 1001 * 1001 * (√2 / √(2 * π * vmin)))
            / (Λ ^ 2 * √(n : ℝ))
        + maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax) / Real.exp (-(1 : ℝ) / 2)
            * barrierConstBound vmin vmax 1000 / (Λ ^ 2 * √(n : ℝ)) := by
    rw [stepConstLower]; ring
  have hMb0 : (0 : ℝ)
      ≤ √2 * (barrierConstBound vmin vmax 1001 * 1001 * (√2 / √(2 * π * vmin)))
        / (Λ ^ 2 * √(n : ℝ)) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
      (mul_nonneg (mul_nonneg (barrierConstBound_nonneg hvmin (by norm_num)) (by norm_num))
        (by positivity))) (by positivity)
  have hTb0 : (0 : ℝ) ≤ maxWindowConstBound vmin vmax c₀ * √(2 * π * vmax)
      / Real.exp (-(1 : ℝ) / 2) * barrierConstBound vmin vmax 1000 / (Λ ^ 2 * √(n : ℝ)) := by
    have h3 : (0 : ℝ) ≤ maxWindowConstBound vmin vmax c₀ := maxWindowConstBound_nonneg hvmin hc₀
    exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg h3 (Real.sqrt_nonneg _))
      (by positivity)) (barrierConstBound_nonneg hvmin (by norm_num))) (by positivity)
  rw [abs_le, hsplit]
  exact ⟨by linarith, by linarith⟩

theorem IsGaussianWalk.abs_curvedBarrierProbLower_sub_iterLog (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {a c₀ : ℝ} (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀)
    {L : ℕ → ℝ} {N : ℕ → ℕ} {k n : ℕ}
    (hgood : IterLogGood k (n : ℝ)) (haΛ : a ≤ 1000 * iterLog k (n : ℝ))
    (hmono : ∀ i < k, L (i + 1) ≤ L i)
    (hlogL : ∀ i < k, 10 * Real.log (L i) ≤ c₀ * iterLog (i + 1) (n : ℝ))
    (hpow : ∀ i < k, iterLog (i + 1) (n : ℝ) ^ 20 ≤ L (i + 1))
    (hsplitL : ∀ i < k, ((N i : ℕ) : ℝ) ≤ L (i + 1))
    (hsplitU : ∀ i < k, L (i + 1) ≤ ((N i : ℕ) : ℝ) + 1)
    (hNone : ∀ i < k, 1 ≤ N i)
    (hhalf : ∀ i < k, 2 * N i ≤ n)
    (hthr : ∀ i < k, 2 * c₀ ≤ iterLog (i + 1) (n : ℝ) ^ 3)
    (hfloor : ∀ i < k, iterLog (i + 1) (n : ℝ) ^ 4 / 2 ≤ √(((n - N i : ℕ) : ℝ) * vmin)) :
    |curvedBarrierProbLower μ G a (L 0) n - curvedBarrierProbLower μ G a (L k) n|
      ≤ stepConstLower vmin vmax c₀ * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹
          / (√(n : ℝ) * iterLog k (n : ℝ) ^ 2) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by simpa using hgood.one_le (Nat.zero_le k)
  have hR : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  refine abs_sub_telescope_iterLog (f := fun i => curvedBarrierProbLower μ G a (L i) n)
    (stepConstLower_nonneg hvmin hc₀) hR hgood ?_
  intro i hi
  have hΛ : (1 : ℝ) ≤ iterLog (i + 1) (n : ℝ) := hgood.one_le hi
  have haΛi : a ≤ 1000 * iterLog (i + 1) (n : ℝ) := by
    have := iterLog_le_iterLog hi hgood
    linarith
  have key := h.abs_curvedBarrierProbLower_sub_le ⟨hvmin, hlo, hhi⟩ hΛ ha haΛi (hmono i hi)
    (hlogL i hi) (hpow i hi) (hsplitL i hi) (hsplitU i hi) (hNone i hi) (hhalf i hi)
    (hthr i hi) (hfloor i hi)
  rwa [mul_comm (iterLog (i + 1) (n : ℝ) ^ 2) (√(n : ℝ))] at key

theorem IsGaussianWalk.abs_measure_forall_le_sub_iterLog_lower (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {a c₀ : ℝ} (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀)
    {L : ℕ → ℝ} {N : ℕ → ℕ} {k n : ℕ}
    (hgood : IterLogGood k (n : ℝ)) (haΛ : a ≤ 1000 * iterLog k (n : ℝ))
    (hL0 : (n : ℝ) ≤ L 0)
    (hmono : ∀ i < k, L (i + 1) ≤ L i)
    (hlogL : ∀ i < k, 10 * Real.log (L i) ≤ c₀ * iterLog (i + 1) (n : ℝ))
    (hpow : ∀ i < k, iterLog (i + 1) (n : ℝ) ^ 20 ≤ L (i + 1))
    (hsplitL : ∀ i < k, ((N i : ℕ) : ℝ) ≤ L (i + 1))
    (hsplitU : ∀ i < k, L (i + 1) ≤ ((N i : ℕ) : ℝ) + 1)
    (hNone : ∀ i < k, 1 ≤ N i)
    (hhalf : ∀ i < k, 2 * N i ≤ n)
    (hthr : ∀ i < k, 2 * c₀ ≤ iterLog (i + 1) (n : ℝ) ^ 3)
    (hfloor : ∀ i < k, iterLog (i + 1) (n : ℝ) ^ 4 / 2 ≤ √(((n - N i : ℕ) : ℝ) * vmin)) :
    |(μ {ω | ∀ j ≤ n, walk G j ω ≤ a - 10 * Real.log j}).toReal
        - curvedBarrierProbLower μ G a (L k) n|
      ≤ stepConstLower vmin vmax c₀ * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹
          / (√(n : ℝ) * iterLog k (n : ℝ) ^ 2) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  rw [← curvedBarrierProbLower_of_le (μ := μ) (G := G) (a := a) hL0]
  exact h.abs_curvedBarrierProbLower_sub_iterLog ⟨hvmin, hlo, hhi⟩ ha hc₀ hgood haΛ hmono hlogL
    hpow hsplitL hsplitU hNone hhalf hthr hfloor

theorem IsGaussianWalk.abs_measure_forall_le_sub_iterLog_lower_pow (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {a : ℝ} (ha : 0 ≤ a) {k n : ℕ}
    (hgood8 : ∀ i ≤ k, (8 : ℝ) ≤ iterLog i (n : ℝ))
    (haΛ : a ≤ 1000 * iterLog k (n : ℝ))
    (hbig : 2 * Real.log n ^ 20 ≤ (n : ℝ))
    (hbig2 : 2 * Real.log n ^ 8 ≤ (n : ℝ) * vmin) :
    |(μ {ω | ∀ j ≤ n, walk G j ω ≤ a - 10 * Real.log j}).toReal
        - curvedBarrierProbLower μ G a (iterLog k (n : ℝ) ^ 20) n|
      ≤ stepConstLower vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹
          / (√(n : ℝ) * iterLog k (n : ℝ) ^ 2) := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hgood : IterLogGood k (n : ℝ) := fun i hi => le_trans (by norm_num) (hgood8 i hi)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by simpa using hgood.one_le (Nat.zero_le k)
  have hle1 : ∀ i, i < k → iterLog (i + 1) (n : ℝ) ≤ Real.log n := by
    intro i hi
    have h2 := iterLog_le_iterLog (Nat.succ_le_succ (Nat.zero_le i)) (hgood.mono hi)
    rwa [iterLog_one] at h2
  have hpos : ∀ i, i < k → (0 : ℝ) < iterLog (i + 1) (n : ℝ) := fun i hi => hgood.pos hi
  have hpow8 : ∀ i, i < k → ∀ m : ℕ, iterLog (i + 1) (n : ℝ) ^ m ≤ Real.log n ^ m :=
    fun i hi m => pow_le_pow_left₀ (hpos i hi).le (hle1 i hi) m
  have hhalfAll : ∀ i < k, 2 * ⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ ≤ n := by
    intro i hi
    have hfl : ((⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ) ≤ iterLog (i + 1) (n : ℝ) ^ 20 :=
      Nat.floor_le (by positivity)
    have hR : (2 : ℝ) * ((⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
      linarith [hpow8 i hi 20]
    exact_mod_cast hR
  refine h.abs_measure_forall_le_sub_iterLog_lower (L := fun i => iterLog i (n : ℝ) ^ 20)
    (N := fun i => ⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊) ⟨hvmin, hlo, hhi⟩ ha (by norm_num) hgood haΛ
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hhalfAll ?_ ?_
  · simpa using le_self_pow₀ hn1 (by norm_num)
  · intro i hi
    exact pow_le_pow_left₀ (hpos i hi).le (iterLog_le_iterLog (Nat.le_succ i) (hgood.mono hi)) 20
  · intro i hi
    rw [Real.log_pow, iterLog_succ]
    push_cast
    linarith
  · intro i _
    exact le_rfl
  · intro i _
    exact Nat.floor_le (by positivity)
  · intro i _
    exact (Nat.lt_floor_add_one _).le
  · intro i hi
    refine Nat.le_floor ?_
    push_cast
    exact one_le_pow₀ (hgood.one_le hi)
  · intro i hi
    have h8 : (8 : ℝ) ≤ iterLog (i + 1) (n : ℝ) := hgood8 (i + 1) hi
    have : (8 : ℝ) ^ 3 ≤ iterLog (i + 1) (n : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h8 3
    norm_num at this ⊢
    linarith
  · intro i hi
    have h4 : (0 : ℝ) < iterLog (i + 1) (n : ℝ) ^ 4 / 2 := by
      have := pow_pos (hpos i hi) 4; linarith
    have hhi2 := hhalfAll i hi
    have hcast : ((n - ⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ)
        = (n : ℝ) - ((⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
    have hNn : (2 : ℝ) * ((⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hhi2
    have hNv : ((⌊iterLog (i + 1) (n : ℝ) ^ 20⌋₊ : ℕ) : ℝ) * vmin ≤ ((n : ℝ) / 2) * vmin :=
      mul_le_mul_of_nonneg_right (by linarith) hvmin.le
    rw [Real.le_sqrt' h4, hcast]
    nlinarith [hpow8 i hi 8, hbig2, hNv, pow_pos (hpos i hi) 8]

theorem IsGaussianWalk.le_measure_forall_le_of_lt_log (h : IsGaussianWalk G v μ)
    {vmin vmax : ℝ} (hv : VarBracket v vmin vmax) {α : ℝ} (hα : 0 < α)
    (hA1 : ∀ c : ℝ, 1 ≤ c → ∀ m : ℕ, 1 ≤ m → α * min 1 (c / √(m : ℝ)) ≤ barrierProb μ G c m)
    {a : ℝ} (ha : 8000 ≤ a)
    (hthr : 4 * 1000000 * (stepConstLower vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹)
      ≤ α * a ^ 2)
    {n : ℕ} (hn : 1 ≤ n) (hle : a ≤ 1000 * (n : ℝ))
    (hbig : 2 * Real.log n ^ 20 ≤ (n : ℝ)) (hbig2 : 2 * Real.log n ^ 8 ≤ (n : ℝ) * vmin)
    {hf : ℕ → ℝ} (hhf : ∀ j, 1 ≤ j → j ≤ n → -(10 * Real.log j) ≤ hf j) :
    α / 4 * min 1 (a / √(n : ℝ))
      ≤ (μ {ω | ∀ j, 1 ≤ j → j ≤ n → walk G j ω ≤ a + hf j}).toReal := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsn1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 hnR
  
  have hsub : {ω | ∀ j ≤ n, walk G j ω ≤ a - 10 * Real.log j}
      ⊆ {ω | ∀ j, 1 ≤ j → j ≤ n → walk G j ω ≤ a + hf j} := by
    intro ω hω j hj1 hjn
    linarith [hω j hjn, hhf j hj1 hjn]
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))
  
  have han : a / 1000 ≤ (n : ℝ) := by linarith
  obtain ⟨k, hPk, hk1⟩ := exists_maximal_iterLog_ge (b := a / 1000) (by linarith) han
  have hgood8 : ∀ i ≤ k, (8 : ℝ) ≤ iterLog i (n : ℝ) :=
    fun i hi => le_trans (by linarith) (hPk i hi)
  have hgood : IterLogGood k (n : ℝ) := fun i hi => le_trans (by norm_num) (hgood8 i hi)
  have haΛ : a ≤ 1000 * iterLog k (n : ℝ) := by linarith [hPk k le_rfl]
  have htk : (8 : ℝ) ≤ iterLog k (n : ℝ) := hgood8 k le_rfl
  have htk2 : (a / 1000) ^ 2 ≤ iterLog k (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (hPk k le_rfl) 2
  
  have hPL := (abs_le.1 (h.abs_measure_forall_le_sub_iterLog_lower_pow ⟨hvmin, hlo, hhi⟩ ha0
    hgood8 haΛ hbig hbig2)).1
  
  have hL1 : (1 : ℝ) ≤ iterLog k (n : ℝ) ^ 20 := one_le_pow₀ (by linarith)
  have hlogL : 10 * Real.log (iterLog k (n : ℝ) ^ 20) = 200 * iterLog (k + 1) (n : ℝ) := by
    rw [Real.log_pow, iterLog_succ]; push_cast; ring
  have hQL : barrierProb μ G (4 * a / 5) n
      ≤ curvedBarrierProbLower μ G a (iterLog k (n : ℝ) ^ 20) n := by
    refine le_trans (barrierProb_mono (μ := μ) G ?_ n)
      (barrierProb_le_curvedBarrierProbLower (μ := μ) hL1 n)
    rw [hlogL]
    linarith
  
  have hmain : α / 2 * min 1 (a / √(n : ℝ)) ≤ barrierProb μ G (4 * a / 5) n := by
    refine le_trans ?_ (hA1 (4 * a / 5) (by linarith) n hn)
    have h0 := mul_le_mul_of_nonneg_left
      (half_min_one_div_le (by linarith : a / 2 ≤ 4 * a / 5) hsn.le) hα.le
    calc α / 2 * min 1 (a / √(n : ℝ)) = α * (1 / 2 * min 1 (a / √(n : ℝ))) := by ring
      _ ≤ α * min 1 (4 * a / 5 / √(n : ℝ)) := h0
  
  have hCnn : (0 : ℝ) ≤ stepConstLower vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ :=
    mul_nonneg (stepConstLower_nonneg hvmin (by norm_num))
      (le_of_lt (inv_pos.2 one_sub_inv_exp_sq_pos))
  have hE : stepConstLower vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹
        / (√(n : ℝ) * iterLog k (n : ℝ) ^ 2)
      ≤ α / 4 * min 1 (a / √(n : ℝ)) := by
    have htpos : (0 : ℝ) < iterLog k (n : ℝ) ^ 2 := by positivity
    rcases le_or_gt (a / √(n : ℝ)) 1 with hc | hc
    · rw [min_eq_right hc, div_le_iff₀ (by positivity)]
      have hrw : α / 4 * (a / √(n : ℝ)) * (√(n : ℝ) * iterLog k (n : ℝ) ^ 2)
          = α / 4 * a * iterLog k (n : ℝ) ^ 2 := by
        field_simp
      rw [hrw]
      have h1 : α / 4 * a * (a / 1000) ^ 2 ≤ α / 4 * a * iterLog k (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left htk2 (by positivity)
      have h2 : 4 * 1000000 * (stepConstLower vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹) * a
          ≤ α * a ^ 2 * a := mul_le_mul_of_nonneg_right hthr (by linarith)
      linarith [h1, h2, mul_nonneg hCnn (by linarith : (0 : ℝ) ≤ a - 1)]
    · rw [min_eq_left hc.le, div_le_iff₀ (by positivity)]
      have hprod : (a / 1000) ^ 2 ≤ √(n : ℝ) * iterLog k (n : ℝ) ^ 2 :=
        htk2.trans (le_mul_of_one_le_left htpos.le hsn1)
      have h1 : α / 4 * (a / 1000) ^ 2 ≤ α / 4 * (√(n : ℝ) * iterLog k (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      linarith [h1, hthr]
  linarith

noncomputable def result1LowerConst (vmin vmax : ℝ) : ℝ := barrierConstLow vmin vmax / 4

noncomputable def result1Threshold (vmin vmax : ℝ) : ℝ :=
  max 8000 (√(4 * 1000000 * (stepConstLower vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹)
    / barrierConstLow vmin vmax))

lemma result1LowerConst_pos {vmin vmax : ℝ} (hvmin : 0 < vmin) (hvmax : 0 < vmax) :
    0 < result1LowerConst vmin vmax := by
  rw [result1LowerConst]
  exact div_pos (barrierConstLow_pos hvmin hvmax) (by norm_num)

theorem IsGaussianWalk.result1_lower (h : IsGaussianWalk G v μ) {vmin vmax : ℝ}
    (hv : VarBracket v vmin vmax)
    {a : ℝ} (ha : result1Threshold vmin vmax ≤ a) {n : ℕ} (hn : 1 ≤ n)
    (hbig : 2 * Real.log n ^ 20 ≤ (n : ℝ)) (hbig2 : 2 * Real.log n ^ 8 ≤ (n : ℝ) * vmin)
    {hf : ℕ → ℝ} (hhf : ∀ j, 1 ≤ j → j ≤ n → -(10 * Real.log j) ≤ hf j) :
    result1LowerConst vmin vmax * min 1 (a / √(n : ℝ))
      ≤ (μ {ω | ∀ j, 1 ≤ j → j ≤ n → walk G j ω ≤ a + hf j}).toReal := by
  obtain ⟨hvmin, hlo, hhi⟩ := hv
  have hvmax : (0 : ℝ) < vmax := lt_of_lt_of_le hvmin ((hlo 0).trans (hhi 0))
  have hLpos : (0 : ℝ) < barrierConstLow vmin vmax := barrierConstLow_pos hvmin hvmax
  have ha8000 : (8000 : ℝ) ≤ a := le_trans (le_max_left _ _) ha
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hmnn : (0 : ℝ) ≤ min 1 (a / √(n : ℝ)) := le_min zero_le_one (by positivity)
  have hthr : 4 * 1000000 * (stepConstLower vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹)
      ≤ barrierConstLow vmin vmax * a ^ 2 := by
    have h0 : √(4 * 1000000 * (stepConstLower vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹)
        / barrierConstLow vmin vmax) ≤ a := le_trans (le_max_right _ _) ha
    have hy : (0 : ℝ) ≤ 4 * 1000000 * (stepConstLower vmin vmax 200
        * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹) / barrierConstLow vmin vmax := by
      have hC : (0 : ℝ) ≤ stepConstLower vmin vmax 200 * (1 - (Real.exp 1 ^ 2)⁻¹)⁻¹ :=
        mul_nonneg (stepConstLower_nonneg hvmin (by norm_num))
          (le_of_lt (inv_pos.2 one_sub_inv_exp_sq_pos))
      positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
    rw [Real.sq_sqrt hy, div_le_iff₀ hLpos] at hsq
    linarith
  rcases le_or_gt (20 * Real.log n) a with hcase | hcase
  · refine le_trans ?_ (h.le_measure_forall_le_of_log_le ⟨hvmin, hlo, hhi⟩
    (by linarith) hn hcase hhf)
    rw [result1LowerConst]
    exact mul_le_mul_of_nonneg_right (by linarith) hmnn
  · have hlogn : Real.log n ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (n : ℝ)); linarith
    refine le_trans ?_ (h.le_measure_forall_le_of_lt_log ⟨hvmin, hlo, hhi⟩ hLpos
      (fun c hc m hm => h.barrierConstLow_le_barrierProb ⟨hvmin, hlo, hhi⟩ (by linarith) hm)
      ha8000 hthr hn (by linarith) hbig hbig2 hhf)
    rw [result1LowerConst]

lemma thousand_le_result1Threshold (vmin vmax : ℝ) : (1000 : ℝ) ≤ result1Threshold vmin vmax :=
  le_trans (by norm_num) (le_max_left _ _)

universe u

theorem result1Lower_iteratedLog (vmin vmax : ℝ) :
    Result1Lower.{u} vmin vmax (result1Threshold vmin vmax) (result1LowerConst vmin vmax) := by
  intro Ω _ μ _ G v h hv a ha n hn hbig hbig2 hf hhf
  exact h.result1_lower hv ha hn hbig hbig2 hhf

end RMF
end HarperUnit46

/- Source: RMF.EulerProduct.RademacherTiltedLaw -/
section HarperUnit47
open MeasureTheory ProbabilityTheory

namespace RMF

lemma norm_one_add_mul_pos {a z : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ < 1) : 0 < ‖1 + z * a‖ := by
  have hza : ‖z * a‖ = ‖a‖ := by rw [norm_mul, hz, one_mul]
  have h := norm_sub_norm_le (1 : ℂ) (-(z * a))
  rw [norm_one, norm_neg, hza, sub_neg_eq_add] at h
  linarith

lemma exp_two_localLogAdd_eq {a z : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ < 1) :
    Real.exp (2 * localLogAdd a z) = ‖1 + z * a‖ ^ 2 := by
  have h0 : (0 : ℝ) < ‖1 + z * a‖ := norm_one_add_mul_pos hz ha
  rw [localLogAdd, show 2 * Real.log ‖1 + z * a‖ = Real.log (‖1 + z * a‖ ^ 2) by
    rw [Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by positivity)

lemma exp_two_localLogAdd_le {a z : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ < 1) :
    Real.exp (2 * localLogAdd a z) ≤ (1 + ‖a‖) ^ 2 := by
  rw [exp_two_localLogAdd_eq hz ha]
  have h := norm_add_le (1 : ℂ) (z * a)
  rw [norm_one, norm_mul, hz, one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma exp_two_localLogAdd_ae_eq {a : ℂ} (ha : ‖a‖ < 1) :
    (fun z => Real.exp (2 * localLogAdd a z))
      =ᵐ[rademacherLaw] fun z => ‖1 + z * a‖ ^ 2 := by
  filter_upwards [norm_eq_one_rademacherLaw] with z hz
  exact exp_two_localLogAdd_eq hz ha

lemma integrable_exp_two_localLogAdd {a : ℂ} (ha : ‖a‖ < 1) :
    Integrable (fun z => Real.exp (2 * localLogAdd a z)) rademacherLaw := by
  refine (memLp_top_of_bound ?_ ((1 + ‖a‖) ^ 2) ?_).integrable le_top
  · exact ((measurable_localLogAdd a).const_mul 2).exp.aestronglyMeasurable
  · filter_upwards [norm_eq_one_rademacherLaw] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact exp_two_localLogAdd_le hz ha

lemma integral_exp_two_localLogAdd_rademacherLaw {a : ℂ} (ha : ‖a‖ < 1) :
    (∫ z, Real.exp (2 * localLogAdd a z) ∂rademacherLaw) = 1 + ‖a‖ ^ 2 := by
  rw [integral_congr_ae (exp_two_localLogAdd_ae_eq ha), integral_rademacherLaw_eq,
    norm_one_add_mul_sq_eq (z := 1) (by simp), norm_one_add_mul_sq_eq (z := -1) (by simp)]
  simp only [one_mul, smul_eq_mul, neg_one_mul, Complex.neg_re]
  ring

lemma isProbabilityMeasure_tilted_localLogAdd {a : ℂ} (ha : ‖a‖ < 1) :
    IsProbabilityMeasure (rademacherLaw.tilted fun z => 2 * localLogAdd a z) :=
  isProbabilityMeasure_tilted (integrable_exp_two_localLogAdd ha)

theorem integral_tilted_localLogAdd_rademacherLaw {a : ℂ} (ha : ‖a‖ < 1) (g : ℂ → ℝ) :
    (∫ z, g z ∂(rademacherLaw.tilted fun z => 2 * localLogAdd a z))
      = (g 1 * (1 + 2 * a.re + ‖a‖ ^ 2) + g (-1) * (1 - 2 * a.re + ‖a‖ ^ 2))
          / (2 * (1 + ‖a‖ ^ 2)) := by
  have hZ : (0 : ℝ) < 1 + ‖a‖ ^ 2 := by positivity
  rw [integral_tilted, integral_exp_two_localLogAdd_rademacherLaw ha, integral_rademacherLaw_eq,
    exp_two_localLogAdd_eq (z := 1) (by simp) ha,
    exp_two_localLogAdd_eq (z := -1) (by simp) ha,
    norm_one_add_mul_sq_eq (z := 1) (by simp), norm_one_add_mul_sq_eq (z := -1) (by simp)]
  simp only [one_mul, smul_eq_mul, neg_one_mul, Complex.neg_re]
  field_simp
  ring

theorem integral_localLogAdd_tilted_rademacherLaw {a w : ℂ} (ha : ‖a‖ < 1) :
    (∫ z, localLogAdd w z ∂(rademacherLaw.tilted fun z => 2 * localLogAdd a z))
      = (Real.log (1 + (2 * w.re + ‖w‖ ^ 2)) / 2 * (1 + 2 * a.re + ‖a‖ ^ 2)
          + Real.log (1 + (-(2 * w.re) + ‖w‖ ^ 2)) / 2 * (1 - 2 * a.re + ‖a‖ ^ 2))
        / (2 * (1 + ‖a‖ ^ 2)) := by
  rw [integral_tilted_localLogAdd_rademacherLaw ha, localLogAdd_one, localLogAdd_neg_one]

theorem integral_tilted_eq_add_rademacherLaw {a : ℂ} (ha : ‖a‖ < 1) (g : ℂ → ℝ) :
    (∫ z, g z ∂(rademacherLaw.tilted fun z => 2 * localLogAdd a z))
      = (∫ z, g z ∂rademacherLaw) + a.re / (1 + ‖a‖ ^ 2) * (g 1 - g (-1)) := by
  have hZ : (0 : ℝ) < 1 + ‖a‖ ^ 2 := by positivity
  rw [integral_tilted_localLogAdd_rademacherLaw ha, integral_rademacherLaw_eq, smul_eq_mul]
  field_simp
  ring

lemma abs_tiltMultiplier_le (a : ℂ) :
    |a.re / (1 + ‖a‖ ^ 2)| ≤ ‖a‖ ∧ |a.re / (1 + ‖a‖ ^ 2)| ≤ 1 / 2
      ∧ |a.re / (1 + ‖a‖ ^ 2) - a.re| ≤ ‖a‖ ^ 3 := by
  have hZ : (0 : ℝ) < 1 + ‖a‖ ^ 2 := by positivity
  have hre : |a.re| ≤ ‖a‖ := Complex.abs_re_le_norm a
  have hmul : |a.re| * ‖a‖ ^ 2 ≤ ‖a‖ * ‖a‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hre (sq_nonneg ‖a‖)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    nlinarith [norm_nonneg a, abs_nonneg a.re]
  · rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    nlinarith [sq_nonneg (‖a‖ - 1)]
  · have hid : a.re / (1 + ‖a‖ ^ 2) - a.re = -(a.re * ‖a‖ ^ 2) / (1 + ‖a‖ ^ 2) := by
      field_simp
      ring
    rw [hid, abs_div, abs_of_pos hZ, div_le_iff₀ hZ, abs_neg, abs_mul, abs_pow,
      abs_of_nonneg (norm_nonneg a)]
    nlinarith [mul_nonneg (pow_nonneg (norm_nonneg a) 3) (sq_nonneg ‖a‖)]

lemma norm_sq_div_two_sub_re_sq (w : ℂ) : ‖w‖ ^ 2 / 2 - w.re ^ 2 = -((w ^ 2).re / 2) := by
  have hn : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hn, show w ^ 2 = w * w from sq w, Complex.mul_re]
  ring

lemma abs_localLogAdd_le_of_norm_le {w z : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1 / 5) :
    |localLogAdd w z| ≤ 11 / 5 * ‖w‖ := by
  rw [localLogAdd_eq_neg_localLog, abs_neg]
  have h := abs_localLog_le_of_norm_le hz (by rwa [norm_neg] : ‖-w‖ ≤ 1 / 5)
  rwa [norm_neg] at h

theorem abs_integral_localLogAdd_tilted_sub_le {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ z, localLogAdd w z ∂(rademacherLaw.tilted fun z => 2 * localLogAdd a z))
        - (2 * a.re * w.re - (w ^ 2).re / 2)|
      ≤ 36 * ‖w‖ ^ 3 + 2 * ‖a‖ ^ 3 * ‖w‖ := by
  obtain ⟨hκ, -, hκre⟩ := abs_tiltMultiplier_le a
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have ha0 : (0 : ℝ) ≤ ‖a‖ := norm_nonneg a
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hmean := abs_integral_localLogAdd_sub_le hw
  have hdiff := abs_localLogAdd_diff_sub_le hw
  have hmain : 2 * a.re * w.re - (w ^ 2).re / 2
      = 2 * a.re * w.re + (‖w‖ ^ 2 / 2 - w.re ^ 2) := by
    rw [norm_sq_div_two_sub_re_sq]
    ring
  rw [integral_tilted_eq_add_rademacherLaw ha (localLogAdd w), hmain]
  set κ : ℝ := a.re / (1 + ‖a‖ ^ 2) with hκdef
  set Δ : ℝ := localLogAdd w 1 - localLogAdd w (-1) with hΔdef
  
  have h1 : |κ * (Δ - 2 * w.re)| ≤ 24 * ‖a‖ * ‖w‖ ^ 3 := by
    rw [abs_mul]
    linarith [mul_le_mul hκ hdiff (abs_nonneg _) ha0]
  have h2 : |2 * w.re * (κ - a.re)| ≤ 2 * ‖a‖ ^ 3 * ‖w‖ := by
    rw [abs_mul, abs_mul, abs_two]
    have h := mul_le_mul hre hκre (abs_nonneg _) hw0
    nlinarith [abs_nonneg (κ - a.re), abs_nonneg w.re]
  have hfive : 24 * ‖a‖ * ‖w‖ ^ 3 ≤ 24 * ‖w‖ ^ 3 := by
    nlinarith [pow_nonneg hw0 3]
  rw [abs_le] at hmean h1 h2 ⊢
  constructor <;> linarith [hmean.1, hmean.2, h1.1, h1.2, h2.1, h2.2]

private lemma abs_sq_moment_sub_le {S Δ κ u r : ℝ} (hr0 : 0 ≤ r) (hr5 : r ≤ 1 / 5)
    (hu : |u| ≤ r) (hS : |S| ≤ 4 * r ^ 2) (hΔ : |Δ - 2 * u| ≤ 24 * r ^ 3)
    (hκ : |κ| ≤ 1 / 2) :
    |S ^ 2 + Δ ^ 2 / 4 + κ * (2 * S * Δ) - u ^ 2| ≤ 22 * r ^ 3 := by
  have hr3 : (0 : ℝ) ≤ r ^ 3 := pow_nonneg hr0 3
  have hΔb : |Δ| ≤ 3 * r := by
    rw [abs_le] at hΔ hu ⊢
    constructor <;> nlinarith [hΔ.1, hΔ.2, hu.1, hu.2]
  have hsum : |Δ + 2 * u| ≤ 5 * r := by
    rw [abs_le] at hΔb hu ⊢
    constructor <;> linarith [hΔb.1, hΔb.2, hu.1, hu.2]
  have h1 : |Δ ^ 2 / 4 - u ^ 2| ≤ 30 * r ^ 4 := by
    have hfac : Δ ^ 2 / 4 - u ^ 2 = (Δ - 2 * u) * (Δ + 2 * u) / 4 := by ring
    rw [hfac, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith [mul_le_mul hΔ hsum (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 24 * r ^ 3)]
  have h2 : S ^ 2 ≤ 16 * r ^ 4 := by
    nlinarith [sq_abs S, abs_nonneg S, sq_nonneg r]
  have h3 : |κ * (2 * S * Δ)| ≤ 12 * r ^ 3 := by
    have hSΔ : |S| * |Δ| ≤ 12 * r ^ 3 := by
      nlinarith [mul_le_mul hS hΔb (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 4 * r ^ 2)]
    calc |κ * (2 * S * Δ)| = |κ| * (2 * (|S| * |Δ|)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_two]
          ring
      _ ≤ 1 / 2 * (2 * (12 * r ^ 3)) := by gcongr
      _ = 12 * r ^ 3 := by ring
  have hquart : r ^ 4 ≤ r ^ 3 / 5 := by nlinarith
  rw [abs_le] at h1 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h2, sq_nonneg S]

theorem abs_integral_localLogAdd_sq_tilted_sub_le {a w : ℂ} (ha : ‖a‖ < 1)
    (hw : ‖w‖ ≤ 1 / 5) :
    |(∫ z, localLogAdd w z ^ 2 ∂(rademacherLaw.tilted fun z => 2 * localLogAdd a z))
        - w.re ^ 2| ≤ 22 * ‖w‖ ^ 3 := by
  obtain ⟨-, hκ, -⟩ := abs_tiltMultiplier_le a
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hmean := abs_integral_localLogAdd_sub_le hw
  have hdiff := abs_localLogAdd_diff_sub_le hw
  rw [integral_tilted_eq_add_rademacherLaw ha (fun z => localLogAdd w z ^ 2)]
  set S : ℝ := ∫ z, localLogAdd w z ∂rademacherLaw with hSdef
  set Δ : ℝ := localLogAdd w 1 - localLogAdd w (-1) with hΔdef
  
  have hL : localLogAdd w 1 = S + Δ / 2 ∧ localLogAdd w (-1) = S - Δ / 2 := by
    rw [hSdef, integral_rademacherLaw_eq, smul_eq_mul, hΔdef]
    constructor <;> ring
  have hsq : (∫ z, localLogAdd w z ^ 2 ∂rademacherLaw) = S ^ 2 + Δ ^ 2 / 4 := by
    rw [integral_rademacherLaw_eq, smul_eq_mul, hL.1, hL.2]
    ring
  have hcorr : localLogAdd w 1 ^ 2 - localLogAdd w (-1) ^ 2 = 2 * S * Δ := by
    rw [hL.1, hL.2]
    ring
  have hSb : |S| ≤ 4 * ‖w‖ ^ 2 := by
    rw [abs_le] at hmean hre ⊢
    constructor <;> nlinarith [hmean.1, hmean.2, hre.1, hre.2, pow_nonneg hw0 3]
  rw [hsq, hcorr]
  exact abs_sq_moment_sub_le hw0 hw hre hSb hdiff hκ

theorem integral_abs_localLogAdd_cube_tilted_le {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 5) :
    (∫ z, |localLogAdd w z| ^ 3 ∂(rademacherLaw.tilted fun z => 2 * localLogAdd a z))
      ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
  have hprob := isProbabilityMeasure_tilted_localLogAdd ha
  set ν := rademacherLaw.tilted fun z => 2 * localLogAdd a z with hνdef
  have hcirc : ∀ᵐ z ∂ν, ‖z‖ = 1 :=
    (tilted_absolutelyContinuous rademacherLaw _) norm_eq_one_rademacherLaw
  have hpt : ∀ᵐ z ∂ν, |localLogAdd w z| ^ 3 ≤ (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by
    filter_upwards [hcirc] with z hz
    calc |localLogAdd w z| ^ 3 ≤ (11 / 5 * ‖w‖) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_localLogAdd_le_of_norm_le hz hw) 3
      _ = (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by ring
  calc (∫ z, |localLogAdd w z| ^ 3 ∂ν) ≤ ∫ _z : ℂ, (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 ∂ν :=
        integral_mono_of_nonneg (.of_forall fun _ => by positivity) (integrable_const _) hpt
    _ = (11 / 5 : ℝ) ^ 3 * ‖w‖ ^ 3 := by simp

end RMF
end HarperUnit47

/- Source: RMF.EulerProduct.TiltedPrimes -/
section HarperUnit48
open Finset MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def primesBelowSub (y : ℕ) : Finset Nat.Primes :=
  (Nat.primesBelow y).subtype Nat.Prime

@[simp]
lemma mem_primesBelowSub {y : ℕ} {p : Nat.Primes} :
    p ∈ primesBelowSub y ↔ (p : ℕ) ∈ Nat.primesBelow y :=
  Finset.mem_subtype

lemma sum_primesBelowSub {M : Type*} [AddCommMonoid M] (y : ℕ) (F : ℕ → M) :
    ∑ p ∈ primesBelowSub y, F (p : ℕ) = ∑ p ∈ Nat.primesBelow y, F p :=
  Finset.sum_subtype_of_mem F fun _ hp => Nat.prime_of_mem_primesBelow hp

noncomputable def localTilt (s : ℂ) (p : Nat.Primes) (z : ℂ) : ℝ :=
  2 * localLog (((p : ℕ) : ℂ) ^ (-s)) z

lemma measurable_localTilt (s : ℂ) (p : Nat.Primes) : Measurable (localTilt s p) :=
  (measurable_localLog _).const_mul 2

lemma tiltedMeasure_eq_tilted_finsetSum {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ
      = μ.tilted fun ω => ∑ p ∈ primesBelowSub y, localTilt s p (X (p : ℕ) ω) := by
  rw [tiltedMeasure_eq_tilted_sum hX y hs]
  congr 1
  funext ω
  exact (sum_primesBelowSub y fun p => 2 * localLog ((p : ℂ) ^ (-s)) (X p ω)).symm

lemma integrable_exp_localTilt {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun ω => Real.exp (localTilt s p (X (p : ℕ) ω))) μ := by
  have hprob := hX.isProbabilityMeasure
  have hw : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one p.2 hs
  have hae : ∀ᵐ ω ∂μ, ‖X (p : ℕ) ω‖ = 1 := by
    refine ((hX.hasLaw (p : ℕ) p.2).ae_iff ?_).2 norm_eq_one_steinhausLaw
    exact measurableSet_setOf.1 (measurableSet_eq_fun measurable_norm measurable_const)
  refine (memLp_top_of_bound
    (((measurable_localTilt s p).comp (hX.measurable (p : ℕ) p.2)).exp.aestronglyMeasurable)
    (((1 - ‖((p : ℕ) : ℂ) ^ (-s)‖)⁻¹) ^ 2) ?_).integrable le_top
  filter_upwards [hae] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact exp_two_localLog_le hω hw

theorem IsSteinhausPrimeValues.iIndepFun_tiltedMeasure {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iIndepFun (fun p : Nat.Primes => X (p : ℕ))
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) := by
  rw [tiltedMeasure_eq_tilted_finsetSum hX y hs]
  exact iIndepFun_tilted_finsetSum (𝓧 := fun _ : Nat.Primes => ℂ)
    (X := fun p : Nat.Primes => X (p : ℕ)) (g := localTilt s)
    hX.iIndep (fun p => hX.measurable (p : ℕ) p.2) (measurable_localTilt s)
    (fun p _ => integrable_exp_localTilt hX p hs)

theorem IsSteinhausPrimeValues.isProbabilityMeasure_tiltedMeasure {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IsProbabilityMeasure (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) :=
  IsSteinhausRMF.isProbabilityMeasure_tiltedMeasure hX.isSteinhausRMF y hs

theorem IsSteinhausPrimeValues.iIndepFun_localLog_tiltedMeasure {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) (w : Nat.Primes → ℂ) :
    iIndepFun (fun (p : Nat.Primes) (ω : Ω) => localLog (w p) (X (p : ℕ) ω))
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ) :=
  (hX.iIndepFun_tiltedMeasure y hs).comp (fun p => localLog (w p))
    (fun p => measurable_localLog (w p))

theorem IsSteinhausPrimeValues.map_tiltedMeasure {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y) :
    (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) y s μ).map (X (p : ℕ))
      = steinhausLaw.tilted (localTilt s p) := by
  rw [tiltedMeasure_eq_tilted_finsetSum hX y hs,
    map_tilted_finsetSum_of_mem (𝓧 := fun _ : Nat.Primes => ℂ)
      (X := fun q : Nat.Primes => X (q : ℕ)) (g := localTilt s)
      hX.iIndep (fun q => hX.measurable (q : ℕ) q.2) (measurable_localTilt s)
      (fun q _ => integrable_exp_localTilt hX q hs) hp,
    (hX.hasLaw (p : ℕ) p.2).map_eq]

end RMF
end HarperUnit48
