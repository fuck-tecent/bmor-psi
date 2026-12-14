import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart001
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart002
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart004
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.Khintchine -/
section HarperUnit29
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def primeLinearForm (f : Ω → ArithmeticFunction ℂ) (s : Finset ℕ) (c : ℕ → ℂ)
    (ω : Ω) : ℂ :=
  ∑ p ∈ s, c p * f ω p

lemma prime_pair_eq_of_mul_eq {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : p * q = r * t) : (r = p ∧ t = q) ∨ (r = q ∧ t = p) := by
  have hrd : r ∣ p * q := ⟨t, h⟩
  rcases (Nat.Prime.dvd_mul hr).1 hrd with h1 | h1
  · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).1 h1
    subst hrp
    exact Or.inl ⟨rfl, (Nat.eq_of_mul_eq_mul_left hr.pos h).symm⟩
  · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).1 h1
    subst hrq
    refine Or.inr ⟨rfl, ?_⟩
    have hswap : r * p = r * t := by rw [← h]; ring
    exact (Nat.eq_of_mul_eq_mul_left hr.pos hswap).symm

omit [MeasurableSpace Ω] in

lemma normSq_primeLinearForm_expand (f : Ω → ArithmeticFunction ℂ) (s : Finset ℕ) (c : ℕ → ℂ)
    (ω : Ω) :
    ((‖primeLinearForm f s c ω‖ ^ 2 : ℝ) : ℂ)
      = ∑ p ∈ s, ∑ q ∈ s, c p * (starRingEnd ℂ) (c q)
          * (f ω p * (starRingEnd ℂ) (f ω q)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', primeLinearForm, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by simp only [map_mul]; ring

structure IsOrthonormalAtPrimes (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω) : Prop where
  
  measurable_apply : ∀ n : ℕ, Measurable fun ω => f ω n
  
  ae_norm_prime : ∀ p : ℕ, p.Prime → ∀ᵐ ω ∂μ, ‖f ω p‖ = 1
  
  integrable_mul_conj_prime : ∀ p q : ℕ, p.Prime → q.Prime →
    Integrable (fun ω => f ω p * (starRingEnd ℂ) (f ω q)) μ
  
  orthogonality_prime : ∀ p q : ℕ, p.Prime → q.Prime →
    (∫ ω, f ω p * (starRingEnd ℂ) (f ω q) ∂μ) = if p = q then 1 else 0

lemma IsSteinhausRMF.isOrthonormalAtPrimes {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsSteinhausRMF f μ) : IsOrthonormalAtPrimes f μ where
  measurable_apply := hf.measurable_apply
  ae_norm_prime _p hp := hf.norm_apply hp.ne_zero
  integrable_mul_conj_prime _p _q hp hq := hf.integrable_mul_conj hp.ne_zero hq.ne_zero
  orthogonality_prime _p _q hp hq := hf.orthogonality hp.ne_zero hq.ne_zero

lemma IsRademacherRMF.isOrthonormalAtPrimes {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsRademacherRMF f μ) : IsOrthonormalAtPrimes f μ where
  measurable_apply := hf.measurable_apply
  ae_norm_prime p hp := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    have hmeasP : Measurable fun z : ℂ => ‖z‖ = 1 :=
      measurableSet_setOf.1 (measurable_norm (measurableSet_singleton 1))
    filter_upwards [((hX.hasLaw p hp).ae_iff hmeasP).2 norm_eq_one_rademacherLaw] with ω hω
    rwa [squarefreeExtension_apply_prime _ hp]
  integrable_mul_conj_prime p q _ _ := hf.integrable_mul_conj p q
  orthogonality_prime p q hp hq := by
    rw [hf.orthogonality hp.ne_zero hq.ne_zero]
    by_cases h : p = q
    · rw [if_pos ⟨h, hp.squarefree⟩, if_pos h]
    · rw [if_neg (fun hh => h hh.1), if_neg h]

lemma integrable_cross {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsOrthonormalAtPrimes f μ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c : ℕ → ℂ) :
    Integrable (fun ω => c p * (starRingEnd ℂ) (c q)
      * (f ω p * (starRingEnd ℂ) (f ω q))) μ :=
  (hf.integrable_mul_conj_prime p q hp hq).const_mul _

theorem integral_normSq_primeLinearForm {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsOrthonormalAtPrimes f μ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (c : ℕ → ℂ) :
    (∫ ω, ‖primeLinearForm f s c ω‖ ^ 2 ∂μ) = ∑ p ∈ s, ‖c p‖ ^ 2 := by
  have hcast : ((∫ ω, ‖primeLinearForm f s c ω‖ ^ 2 ∂μ : ℝ) : ℂ)
      = ((∑ p ∈ s, ‖c p‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [normSq_primeLinearForm_expand f s c]
    rw [integral_finsetSum _ fun p hp => integrable_finsetSum _ fun q hq =>
      integrable_cross hf (hs p hp) (hs q hq) c]
    push_cast
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finsetSum _ fun q hq =>
      integrable_cross hf (hs p hp) (hs q hq) c]
    have hterm : ∀ q ∈ s, (∫ ω, c p * (starRingEnd ℂ) (c q)
        * (f ω p * (starRingEnd ℂ) (f ω q)) ∂μ)
        = if p = q then c p * (starRingEnd ℂ) (c q) else 0 := by
      intro q hq
      rw [integral_const_mul, hf.orthogonality_prime p q (hs p hp) (hs q hq)]
      split <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq _ _ _, if_pos hp,
      Complex.mul_conj']
  exact_mod_cast hcast

lemma sq_primeLinearForm {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) {s : Finset ℕ} (c : ℕ → ℂ) (ω : Ω) :
    primeLinearForm f s c ω ^ 2 = ∑ p ∈ s, ∑ q ∈ s, c p * c q * f ω (p * q) := by
  rw [primeLinearForm, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [hf.apply_mul]
  ring

lemma fibre_sum_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (c : ℕ → ℂ)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (∑ r ∈ s, ∑ t ∈ s, (if p * q = r * t then ‖c r‖ * ‖c t‖ else 0))
      ≤ 2 * (‖c p‖ * ‖c q‖) := by
  have hprod : (∑ r ∈ s, ∑ t ∈ s, (if p * q = r * t then ‖c r‖ * ‖c t‖ else 0))
      = ∑ z ∈ s ×ˢ s, (if p * q = z.1 * z.2 then ‖c z.1‖ * ‖c z.2‖ else 0) :=
    (Finset.sum_product' _ _ _).symm
  have hsub : {z ∈ s ×ˢ s | p * q = z.1 * z.2} ⊆ ({(p, q), (q, p)} : Finset (ℕ × ℕ)) := by
    intro z hz
    rw [Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨h1, _⟩, h3⟩ := hz
    rcases prime_pair_eq_of_mul_eq hp hq (hs z.1 h1) h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp [Finset.mem_insert, Prod.ext_iff, e1, e2]
    · simp [Finset.mem_insert, Prod.ext_iff, e1, e2]
  have hbound : ∀ z ∈ ({(p, q), (q, p)} : Finset (ℕ × ℕ)),
      ‖c z.1‖ * ‖c z.2‖ ≤ ‖c p‖ * ‖c q‖ := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz2
    · exact le_refl _
    · rw [Finset.mem_singleton] at hz2
      subst hz2
      exact le_of_eq (mul_comm _ _)
  have hcard : ({(p, q), (q, p)} : Finset (ℕ × ℕ)).card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by simp)
  calc (∑ r ∈ s, ∑ t ∈ s, (if p * q = r * t then ‖c r‖ * ‖c t‖ else 0))
      = ∑ z ∈ {z ∈ s ×ˢ s | p * q = z.1 * z.2}, ‖c z.1‖ * ‖c z.2‖ := by
        rw [hprod, Finset.sum_filter]
    _ ≤ ∑ z ∈ ({(p, q), (q, p)} : Finset (ℕ × ℕ)), ‖c z.1‖ * ‖c z.2‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => by positivity)
    _ ≤ ({(p, q), (q, p)} : Finset (ℕ × ℕ)).card • (‖c p‖ * ‖c q‖) :=
        Finset.sum_le_card_nsmul _ _ _ hbound
    _ ≤ 2 * (‖c p‖ * ‖c q‖) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem integral_norm_pow_four_primeLinearForm_le {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hf : IsSteinhausRMF f μ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (c : ℕ → ℂ) :
    (∫ ω, ‖primeLinearForm f s c ω‖ ^ 4 ∂μ) ≤ 2 * (∑ p ∈ s, ‖c p‖ ^ 2) ^ 2 := by
  have hne : ∀ z ∈ s ×ˢ s, z.1 * z.2 ≠ 0 := by
    intro z hz
    rw [Finset.mem_product] at hz
    exact Nat.mul_ne_zero (hs z.1 hz.1).ne_zero (hs z.2 hz.2).ne_zero
  
  have hsq : ∀ ω, primeLinearForm f s c ω ^ 2
      = ∑ z ∈ s ×ˢ s, c z.1 * c z.2 * f ω (z.1 * z.2) := fun ω => by
    rw [sq_primeLinearForm hf c ω, ← Finset.sum_product']
  
  have hexp : ∀ ω, ((‖primeLinearForm f s c ω‖ ^ 4 : ℝ) : ℂ)
      = ∑ z ∈ s ×ˢ s, ∑ w ∈ s ×ˢ s,
          c z.1 * c z.2 * (starRingEnd ℂ) (c w.1 * c w.2)
            * (f ω (z.1 * z.2) * (starRingEnd ℂ) (f ω (w.1 * w.2))) := by
    intro ω
    have h4 : (‖primeLinearForm f s c ω‖ ^ 4 : ℝ) = ‖primeLinearForm f s c ω ^ 2‖ ^ 2 := by
      rw [norm_pow]; ring
    rw [h4, Complex.ofReal_pow, ← Complex.mul_conj', hsq ω, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by simp only [map_mul]; ring
  
  have hint : ∀ z ∈ s ×ˢ s, ∀ w ∈ s ×ˢ s,
      Integrable (fun ω => c z.1 * c z.2 * (starRingEnd ℂ) (c w.1 * c w.2)
        * (f ω (z.1 * z.2) * (starRingEnd ℂ) (f ω (w.1 * w.2)))) μ :=
    fun z hz w hw => (hf.integrable_mul_conj (hne z hz) (hne w hw)).const_mul _
  have hval : ((∫ ω, ‖primeLinearForm f s c ω‖ ^ 4 ∂μ : ℝ) : ℂ)
      = ∑ z ∈ s ×ˢ s, ∑ w ∈ s ×ˢ s,
          (if z.1 * z.2 = w.1 * w.2 then
            c z.1 * c z.2 * (starRingEnd ℂ) (c w.1 * c w.2) else 0) := by
    rw [← integral_complex_ofReal]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun z hz => integrable_finsetSum _ fun w hw => hint z hz w hw]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [integral_finsetSum _ fun w hw => hint z hz w hw]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [integral_const_mul, hf.orthogonality (hne z hz) (hne w hw)]
    split <;> simp
  
  have hnn : (0 : ℝ) ≤ ∫ ω, ‖primeLinearForm f s c ω‖ ^ 4 ∂μ :=
    integral_nonneg fun ω => by positivity
  have hmod : (∫ ω, ‖primeLinearForm f s c ω‖ ^ 4 ∂μ)
      ≤ ∑ z ∈ s ×ˢ s, ∑ w ∈ s ×ˢ s,
          (if z.1 * z.2 = w.1 * w.2 then ‖c z.1‖ * ‖c z.2‖ * (‖c w.1‖ * ‖c w.2‖) else 0) := by
    have h1 : (∫ ω, ‖primeLinearForm f s c ω‖ ^ 4 ∂μ)
        = ‖((∫ ω, ‖primeLinearForm f s c ω‖ ^ 4 ∂μ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [h1, hval]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun w _ => ?_)
    split
    · rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul]
    · simp
  refine le_trans hmod ?_
  
  have hstep : ∀ z ∈ s ×ˢ s, (∑ w ∈ s ×ˢ s,
      (if z.1 * z.2 = w.1 * w.2 then ‖c z.1‖ * ‖c z.2‖ * (‖c w.1‖ * ‖c w.2‖) else 0))
      ≤ 2 * (‖c z.1‖ ^ 2 * ‖c z.2‖ ^ 2) := by
    intro z hz
    rw [Finset.mem_product] at hz
    have hpull : (∑ w ∈ s ×ˢ s,
        (if z.1 * z.2 = w.1 * w.2 then ‖c z.1‖ * ‖c z.2‖ * (‖c w.1‖ * ‖c w.2‖) else 0))
        = (‖c z.1‖ * ‖c z.2‖) * ∑ r ∈ s, ∑ t ∈ s,
            (if z.1 * z.2 = r * t then ‖c r‖ * ‖c t‖ else 0) := by
      rw [← Finset.sum_product', Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by split <;> simp
    rw [hpull]
    have hfib := fibre_sum_le hs c (hs z.1 hz.1) (hs z.2 hz.2)
    nlinarith [hfib, norm_nonneg (c z.1), norm_nonneg (c z.2),
      mul_nonneg (norm_nonneg (c z.1)) (norm_nonneg (c z.2))]
  refine le_trans (Finset.sum_le_sum hstep) ?_
  have hprodsum : (∑ i ∈ s ×ˢ s, ‖c i.1‖ ^ 2 * ‖c i.2‖ ^ 2)
      = (∑ p ∈ s, ‖c p‖ ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.mul_sum, hprodsum]

lemma integrable_norm_rpow_primeLinearForm {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsOrthonormalAtPrimes f μ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (c : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω => ‖primeLinearForm f s c ω‖ ^ r) μ := by
  have hmeas : Measurable fun ω => primeLinearForm f s c ω := by
    unfold primeLinearForm
    exact Finset.measurable_sum _ fun p _ => (hf.measurable_apply p).const_mul _
  have hae : ∀ᵐ ω ∂μ, ‖primeLinearForm f s c ω‖ ≤ ∑ p ∈ s, ‖c p‖ := by
    have hprimes : ∀ p ∈ s, ∀ᵐ ω ∂μ, ‖f ω p‖ = 1 := fun p hp =>
      hf.ae_norm_prime p (hs p hp)
    filter_upwards [(Filter.eventually_all_finset s).2 hprimes] with ω hω
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p hp => ?_)
    rw [norm_mul, hω p hp, mul_one]
  refine (memLp_top_of_bound (hmeas.norm.pow_const r).aestronglyMeasurable
    ((∑ p ∈ s, ‖c p‖) ^ r) ?_).integrable le_top
  filter_upwards [hae] with ω hb
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
  exact Real.rpow_le_rpow (norm_nonneg _) hb hr

lemma integral_norm_rpow_four_primeLinearForm_le {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hf : IsSteinhausRMF f μ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (c : ℕ → ℂ) :
    (∫ ω, ‖primeLinearForm f s c ω‖ ^ (4 : ℝ) ∂μ) ≤ 2 * (∑ p ∈ s, ‖c p‖ ^ 2) ^ 2 := by
  have heq : (∫ ω, ‖primeLinearForm f s c ω‖ ^ (4 : ℝ) ∂μ)
      = ∫ ω, ‖primeLinearForm f s c ω‖ ^ 4 ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [heq]
  exact integral_norm_pow_four_primeLinearForm_le hf hs c

theorem khintchine_lower_of_fourth_of_pos {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsOrthonormalAtPrimes f μ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (c : ℕ → ℂ) {K : ℝ} (hK0 : 0 < K)
    (hfour : (∫ ω, ‖primeLinearForm f s c ω‖ ^ (4 : ℝ) ∂μ)
      ≤ K * (∑ p ∈ s, ‖c p‖ ^ 2) ^ 2)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    K ^ (-(1 - q)) * (∑ p ∈ s, ‖c p‖ ^ 2) ^ q
      ≤ ∫ ω, ‖primeLinearForm f s c ω‖ ^ (2 * q) ∂μ := by
  have h2q : (0 : ℝ) < 2 - q := by linarith
  set α : ℝ := 1 / (2 - q) with hαdef
  set β : ℝ := (1 - q) / (2 - q) with hβdef
  have hα0 : (0 : ℝ) < α := by rw [hαdef]; positivity
  have hβ0 : (0 : ℝ) ≤ β := by rw [hβdef]; positivity
  have hαβ : α + β = 1 := by rw [hαdef, hβdef]; field_simp; ring
  have habc : 2 * q * α + 4 * β = 2 := by rw [hαdef, hβdef]; field_simp; ring
  set M : ℝ := ∑ p ∈ s, ‖c p‖ ^ 2 with hMdef
  set A : ℝ := ∫ ω, ‖primeLinearForm f s c ω‖ ^ (2 * q) ∂μ with hAdef
  have hM0 : (0 : ℝ) ≤ M := Finset.sum_nonneg fun p _ => by positivity
  have hA0 : (0 : ℝ) ≤ A := integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  
  have hcast2 : (∫ ω, ‖primeLinearForm f s c ω‖ ^ (2 : ℝ) ∂μ) = M := by
    rw [hMdef, ← integral_normSq_primeLinearForm hf hs c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h40 : (0 : ℝ) ≤ ∫ ω, ‖primeLinearForm f s c ω‖ ^ (4 : ℝ) ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  
  have hhold := integral_rpow_le_mul_rpow (S := fun ω => primeLinearForm f s c ω) (μ := μ)
    hα0.le hβ0 hαβ habc (by norm_num)
    (integrable_norm_rpow_primeLinearForm hf hs c (by linarith : (0 : ℝ) ≤ 2 * q))
    (integrable_norm_rpow_primeLinearForm hf hs c (by norm_num : (0 : ℝ) ≤ 4))
    (integrable_norm_rpow_primeLinearForm hf hs c (by norm_num : (0 : ℝ) ≤ 2))
  rw [hcast2] at hhold
  have hstep : M ≤ A ^ α * (K * M ^ 2) ^ β :=
    le_trans hhold (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h40 hfour hβ0) (Real.rpow_nonneg hA0 α))
  
  rcases eq_or_lt_of_le hM0 with hM | hM
  · rw [← hM, Real.zero_rpow hq0.ne', mul_zero]
    exact hA0
  · by_contra hcon
    push Not at hcon
    have hKa : (K ^ (-(1 - q)) * M ^ q) ^ α = K ^ (-β) * M ^ (q * α) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hK0.le _) (Real.rpow_nonneg hM0 _),
        ← Real.rpow_mul hK0.le, ← Real.rpow_mul hM0]
      congr 2
      rw [hαdef, hβdef]
      field_simp
    have h2M : (K * M ^ 2) ^ β = K ^ β * M ^ (2 * β) := by
      rw [Real.mul_rpow hK0.le (by positivity), ← Real.rpow_natCast M 2,
        ← Real.rpow_mul hM0]
      norm_num
    have hlt : A ^ α < (K ^ (-(1 - q)) * M ^ q) ^ α := Real.rpow_lt_rpow hA0 hcon hα0
    have hsum : q * α + 2 * β = 1 := by rw [hαdef, hβdef]; field_simp; ring
    have hfin : A ^ α * (K * M ^ 2) ^ β < M := by
      calc A ^ α * (K * M ^ 2) ^ β
          < (K ^ (-β) * M ^ (q * α)) * (K ^ β * M ^ (2 * β)) := by
            rw [← hKa, ← h2M]
            exact mul_lt_mul_of_pos_right hlt (by positivity)
        _ = M := by
            rw [show K ^ (-β) * M ^ (q * α) * (K ^ β * M ^ (2 * β))
                = (K ^ (-β) * K ^ β) * (M ^ (q * α) * M ^ (2 * β)) by ring,
              ← Real.rpow_add hK0, ← Real.rpow_add hM,
              show -β + β = (0 : ℝ) by ring, Real.rpow_zero, one_mul, hsum, Real.rpow_one]
    linarith

theorem integral_le_of_indepFun_fibrewise {Ω γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → γ} {Z : Ω → δ} (hW : Measurable W) (hZ : Measurable Z)
    (hind : ProbabilityTheory.IndepFun W Z μ) {G : γ → ℝ} {F : γ → δ → ℝ}
    (hGm : StronglyMeasurable G) (hFm : StronglyMeasurable fun p : γ × δ => F p.1 p.2)
    (hFi : Integrable (fun ω => F (W ω) (Z ω)) μ)
    (hGi : Integrable (fun ω => G (W ω)) μ)
    (hfib : ∀ y, G y ≤ ∫ ω, F y (Z ω) ∂μ) :
    (∫ ω, G (W ω) ∂μ) ≤ ∫ ω, F (W ω) (Z ω) ∂μ := by
  haveI : IsProbabilityMeasure (μ.map W) := inferInstance
  haveI : IsProbabilityMeasure (μ.map Z) := inferInstance
  have hpair : Measurable fun ω => (W ω, Z ω) := hW.prodMk hZ
  have hmap : μ.map (fun ω => (W ω, Z ω)) = (μ.map W).prod (μ.map Z) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable
      hZ.aemeasurable).1 hind
  have hG : (∫ ω, G (W ω) ∂μ) = ∫ y, G y ∂(μ.map W) :=
    (integral_map hW.aemeasurable hGm.aestronglyMeasurable).symm
  have hFprod : Integrable (fun p : γ × δ => F p.1 p.2) ((μ.map W).prod (μ.map Z)) := by
    rw [← hmap, integrable_map_measure hFm.aestronglyMeasurable hpair.aemeasurable]
    exact hFi
  have hF : (∫ ω, F (W ω) (Z ω) ∂μ) = ∫ y, (∫ z, F y z ∂(μ.map Z)) ∂(μ.map W) := by
    rw [← integral_prod _ hFprod, ← hmap,
      integral_map hpair.aemeasurable hFm.aestronglyMeasurable]
  have hfib' : ∀ y, G y ≤ ∫ z, F y z ∂(μ.map Z) := by
    intro y
    have hmy : AEStronglyMeasurable (fun z => F y z) (μ.map Z) :=
      (hFm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [integral_map hZ.aemeasurable hmy]
    exact hfib y
  have hGmap : Integrable G (μ.map W) := by
    rw [integrable_map_measure hGm.aestronglyMeasurable hW.aemeasurable]
    exact hGi
  rw [hG, hF]
  exact integral_mono hGmap hFprod.integral_prod_left hfib'

theorem khintchine_lower_indep_of_pos {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsOrthonormalAtPrimes f μ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime)
    {γ : Type*} [MeasurableSpace γ] {W : Ω → γ} (hW : Measurable W)
    {C : γ → ℕ → ℂ} (hC : ∀ p, Measurable fun y => C y p)
    {K : ℝ} (hK0 : 0 < K)
    (hfour : ∀ y : γ, (∫ ω, ‖primeLinearForm f s (C y) ω‖ ^ (4 : ℝ) ∂μ)
      ≤ K * (∑ p ∈ s, ‖C y p‖ ^ 2) ^ 2)
    {B : ℝ} (hB : ∀ y, ∀ p ∈ s, ‖C y p‖ ≤ B)
    (hind : ProbabilityTheory.IndepFun W (fun ω n => if n ∈ s then f ω n else 0) μ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    K ^ (-(1 - q)) * ∫ ω, (∑ p ∈ s, ‖C (W ω) p‖ ^ 2) ^ q ∂μ
      ≤ ∫ ω, ‖∑ p ∈ s, C (W ω) p * f ω p‖ ^ (2 * q) ∂μ := by
  set Z : Ω → (ℕ → ℂ) := fun ω n => if n ∈ s then f ω n else 0 with hZdef
  set F : γ → (ℕ → ℂ) → ℝ := fun y z => ‖∑ p ∈ s, C y p * z p‖ ^ (2 * q) with hFdef
  set G : γ → ℝ := fun y => K ^ (-(1 - q)) * (∑ p ∈ s, ‖C y p‖ ^ 2) ^ q with hGdef
  have hZm : Measurable Z := by
    rw [hZdef]
    refine measurable_pi_lambda fun n => ?_
    by_cases hn : n ∈ s
    · simpa [hn] using hf.measurable_apply n
    · simp [hn]
  
  have hlin : Measurable fun p : γ × (ℕ → ℂ) => ∑ r ∈ s, C p.1 r * p.2 r :=
    Finset.measurable_sum _ fun r _ =>
      ((hC r).comp measurable_fst).mul ((measurable_pi_apply r).comp measurable_snd)
  have hFm : StronglyMeasurable fun p : γ × (ℕ → ℂ) => F p.1 p.2 :=
    (hlin.norm.pow_const (2 * q)).stronglyMeasurable
  have hGm : StronglyMeasurable G :=
    ((Finset.measurable_sum _ fun r _ =>
      ((hC r).norm.pow_const 2)).pow_const q).const_mul _ |>.stronglyMeasurable
  
  have hfibeq : ∀ y ω, F y (Z ω) = ‖primeLinearForm f s (C y) ω‖ ^ (2 * q) := by
    intro y ω
    have hsum : (∑ p ∈ s, C y p * Z ω p) = ∑ p ∈ s, C y p * f ω p :=
      Finset.sum_congr rfl fun p hp => by simp [hZdef, hp]
    simp only [hFdef, primeLinearForm]
    rw [hsum]
  have hfib : ∀ y, G y ≤ ∫ ω, F y (Z ω) ∂μ := by
    intro y
    simp_rw [hfibeq y]
    exact khintchine_lower_of_fourth_of_pos hf hs (C y) hK0 (hfour y) hq0 hq1
  
  have hone : ∀ᵐ ω ∂μ, ∀ p ∈ s, ‖f ω p‖ = 1 :=
    (Filter.eventually_all_finset s).2 fun p hp => hf.ae_norm_prime p (hs p hp)
  have hFb : ∀ᵐ ω ∂μ, ‖F (W ω) (Z ω)‖ ≤ (s.card * B) ^ (2 * q) := by
    filter_upwards [hone] with ω hω
    rw [hfibeq, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => B) fun p hp => ?_) ?_
    · rw [norm_mul, hω p hp, mul_one]
      exact hB (W ω) p hp
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hGb : ∀ᵐ ω ∂μ, ‖G (W ω)‖ ≤ K ^ (-(1 - q)) * (s.card * B ^ 2) ^ q := by
    filter_upwards with ω
    have hsum0 : (0 : ℝ) ≤ ∑ p ∈ s, ‖C (W ω) p‖ ^ 2 :=
      Finset.sum_nonneg fun p _ => by positivity
    rw [hGdef, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hK0.le _)
        (Real.rpow_nonneg hsum0 q))]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsum0 ?_ hq0.le)
      (Real.rpow_nonneg hK0.le _)
    refine le_trans (Finset.sum_le_sum (g := fun _ => B ^ 2) fun p hp => ?_) ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) (hB (W ω) p hp) 2
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hFi : Integrable (fun ω => F (W ω) (Z ω)) μ := by
    refine (memLp_top_of_bound ?_ _ hFb).integrable le_top
    exact (hFm.comp_measurable (hW.prodMk hZm)).aestronglyMeasurable
  have hGi : Integrable (fun ω => G (W ω)) μ :=
    (memLp_top_of_bound ((hGm.comp_measurable hW).aestronglyMeasurable) _ hGb).integrable le_top
  have hmain := integral_le_of_indepFun_fibrewise hW hZm hind hGm hFm hFi hGi hfib
  
  have hL : (∫ ω, G (W ω) ∂μ)
      = K ^ (-(1 - q)) * ∫ ω, (∑ p ∈ s, ‖C (W ω) p‖ ^ 2) ^ q ∂μ := by
    rw [hGdef, integral_const_mul]
  have hR : (∫ ω, F (W ω) (Z ω) ∂μ)
      = ∫ ω, ‖∑ p ∈ s, C (W ω) p * f ω p‖ ^ (2 * q) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [hfibeq, primeLinearForm]
  rw [hL, hR] at hmain
  exact hmain

theorem khintchine_lower_indep {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf : IsOrthonormalAtPrimes f μ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime)
    {γ : Type*} [MeasurableSpace γ] {W : Ω → γ} (hW : Measurable W)
    {C : γ → ℕ → ℂ} (hC : ∀ p, Measurable fun y => C y p)
    {K : ℝ} (hK0 : 0 < K)
    (hfour : ∀ y : γ, (∫ ω, ‖primeLinearForm f s (C y) ω‖ ^ (4 : ℝ) ∂μ)
      ≤ K * (∑ p ∈ s, ‖C y p‖ ^ 2) ^ 2)
    {B : ℝ} (hB : ∀ y, ∀ p ∈ s, ‖C y p‖ ≤ B)
    (hind : ProbabilityTheory.IndepFun W (fun ω n => if n ∈ s then f ω n else 0) μ)
    {q : ℝ} (hq23 : 2 / 3 ≤ q) (hq1 : q ≤ 1) :
    K ^ (-(1 - q)) * ∫ ω, (∑ p ∈ s, ‖C (W ω) p‖ ^ 2) ^ q ∂μ
      ≤ ∫ ω, ‖∑ p ∈ s, C (W ω) p * f ω p‖ ^ (2 * q) ∂μ :=
  khintchine_lower_indep_of_pos hf hs hW hC hK0 hfour hB hind (by linarith) hq1

end RMF
end HarperUnit29

/- Source: RMF.Reduction.Periodisation -/
section HarperUnit30
open MeasureTheory

open scoped ENNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

variable (σ : ℝ)

theorem rpow_tsum_le_tsum_rpow {ι : Type*} (z : ι → ℝ≥0∞) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑' i, z i) ^ q ≤ ∑' i, z i ^ q := by
  classical
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, z i) ^ q ≤ ∑ i ∈ s, z i ^ q := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hq0]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (ENNReal.rpow_add_le_add_rpow _ _ hq0.le hq1) (by gcongr)
  have hsum : (∑' i, z i) ≤ (∑' i, z i ^ q) ^ (1 / q) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hle := ENNReal.rpow_le_rpow
      (le_trans (hfin s) (ENNReal.sum_le_tsum s)) (one_div_pos.2 hq0).le
    rwa [← ENNReal.rpow_mul, mul_one_div, div_self hq0.ne', ENNReal.rpow_one] at hle
  calc (∑' i, z i) ^ q ≤ ((∑' i, z i ^ q) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow hsum hq0.le
    _ = ∑' i, z i ^ q := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]

lemma normSq_ofReal_add_mul_I (t : ℝ) :
    ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma one_add_sq_div_eight_le {n : ℤ} {t : ℝ} (h0 : (n : ℝ) ≤ t) (h1 : t ≤ (n : ℝ) + 1) :
    (1 + (n : ℝ) ^ 2) / 8 ≤ 1 / 4 + t ^ 2 := by
  rcases le_or_gt 0 n with hn | hn
  · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℝ) - t)]
  · rcases eq_or_lt_of_le (by omega : n ≤ -1) with hn1 | hn1
    · have : (n : ℝ) = -1 := by rw [hn1]; norm_num
      rw [this]
      nlinarith [sq_nonneg t]
    · have hn2 : (n : ℝ) ≤ -2 := by
        have : n ≤ -2 := by omega
        exact_mod_cast this
      have ht2 : ((n : ℝ) + 1) ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith [ht2]

lemma norm_div_sq_le (hσ : 1 / 2 ≤ σ) {n : ℤ} {t : ℝ} (h0 : (n : ℝ) ≤ t)
    (h1 : t ≤ (n : ℝ) + 1) (z : ℂ) :
    ‖z / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ 8 / (1 + (n : ℝ) ^ 2) * ‖z‖ ^ 2 := by
  have hden : (0 : ℝ) < σ ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hnsq : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
  have hlow : (1 + (n : ℝ) ^ 2) / 8 ≤ σ ^ 2 + t ^ 2 := by
    have h14 : (1 : ℝ) / 4 ≤ σ ^ 2 := by nlinarith
    linarith [one_add_sq_div_eight_le h0 h1]
  have hstep : ‖z‖ ^ 2 / (σ ^ 2 + t ^ 2) ≤ ‖z‖ ^ 2 / ((1 + (n : ℝ) ^ 2) / 8) := by
    gcongr
  rw [norm_div, div_pow, normSq_ofReal_add_mul_I]
  refine le_trans hstep (le_of_eq ?_)
  field_simp

noncomputable def shiftConst (n : ℝ) (p : ℕ) : ℂ := (p : ℂ) ^ (-(n : ℂ) * Complex.I)

lemma norm_shiftConst (n : ℝ) {p : ℕ} (hp : 0 < p) : ‖shiftConst n p‖ = 1 := by
  rw [shiftConst, Complex.norm_natCast_cpow_of_pos hp]
  simp

lemma localFactor_shift (x : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) (n : ℝ) :
    localFactor (fun m => compMultExtension x m) p (s + (n : ℂ) * Complex.I)
      = localFactor (fun m => compMultExtension (fun q => shiftConst n q * x q) m) p s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.pos.ne'
  have hbase : x p * (p : ℂ) ^ (-(s + (n : ℂ) * Complex.I))
      = shiftConst n p * x p * (p : ℂ) ^ (-s) := by
    rw [shiftConst, show -(s + (n : ℂ) * Complex.I) = -s + -(n : ℂ) * Complex.I by ring,
      Complex.cpow_add _ _ hp0]
    ring
  rw [localFactor, localFactor]
  refine tsum_congr fun k => ?_
  rw [compMultExtension_apply_prime_pow _ hp, compMultExtension_apply_prime_pow _ hp,
    ← mul_pow, ← mul_pow, hbase]

lemma eulerProduct_shift (x : ℕ → ℂ) (y : ℕ) (s : ℂ) (n : ℝ) :
    eulerProduct (fun m => compMultExtension x m) y (s + (n : ℂ) * Complex.I)
      = eulerProduct (fun m => compMultExtension (fun q => shiftConst n q * x q) m) y s :=
  Finset.prod_congr rfl fun _ hp => localFactor_shift x (Nat.prime_of_mem_primesBelow hp) s n

omit [MeasurableSpace Ω] in

lemma randomEulerProduct_shift {X : ℕ → Ω → ℂ} (y : ℕ) (s : ℂ) (n : ℝ) (ω : Ω) :
    randomEulerProduct (fun ω => compMultExtension fun p => X p ω) y
        (s + (n : ℂ) * Complex.I) ω
      = randomEulerProduct (fun ω => compMultExtension fun p => shiftConst n p * X p ω) y s ω :=
  eulerProduct_shift _ y s n

noncomputable def primeExtend (x : Nat.Primes → ℂ) (n : ℕ) : ℂ :=
  if h : n.Prime then x ⟨n, h⟩ else 0

lemma primeExtend_apply (x : Nat.Primes → ℂ) {p : ℕ} (hp : p.Prime) :
    primeExtend x p = x ⟨p, hp⟩ := dif_pos hp

lemma measurable_primeExtend (n : ℕ) :
    Measurable fun x : Nat.Primes → ℂ => primeExtend x n := by
  unfold primeExtend
  split
  · exact measurable_pi_apply _
  · exact measurable_const

lemma compMultExtension_congr_primes {x y : ℕ → ℂ} (h : ∀ p, p.Prime → x p = y p) :
    compMultExtension x = compMultExtension y := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [compMultExtension_apply_of_ne_zero _ hn, compMultExtension_apply_of_ne_zero _ hn]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only
    rw [h p (Nat.prime_of_mem_primeFactors (by simpa using hp))]

noncomputable def eulerClosed (x : Nat.Primes → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ Nat.primesBelow N, (1 - primeExtend x p * (p : ℂ) ^ (-s))⁻¹

lemma measurable_eulerClosed_uncurry (σ : ℝ) (N : ℕ) :
    Measurable fun z : (Nat.Primes → ℂ) × ℝ =>
      eulerClosed z.1 N ((σ : ℂ) + (z.2 : ℂ) * Complex.I) := by
  unfold eulerClosed
  refine Finset.measurable_prod _ fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.prime_of_mem_primesBelow hp).pos.ne'
  have hcont : Continuous fun t : ℝ => (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hp0)
  refine Measurable.inv (measurable_const.sub ?_)
  exact ((measurable_primeExtend p).comp measurable_fst).mul
    (hcont.measurable.comp measurable_snd)

noncomputable def unitFunctional (σ : ℝ) (N : ℕ) (x : Nat.Primes → ℂ) : ℝ :=
  ∫ h in Set.Ioc (0 : ℝ) 1, ‖eulerClosed x N ((σ : ℂ) + (h : ℂ) * Complex.I)‖ ^ 2

set_option maxHeartbeats 350000 in
lemma measurable_unitFunctional (σ : ℝ) (N : ℕ) : Measurable (unitFunctional σ N) := by
  let g : (Nat.Primes → ℂ) × ℝ → ℝ := fun z =>
    ‖eulerClosed z.1 N ((σ : ℂ) + (z.2 : ℂ) * Complex.I)‖ ^ (2 : ℕ)
  have hg : StronglyMeasurable g :=
    ((measurable_eulerClosed_uncurry σ N).norm.pow_const (2 : ℕ)).stronglyMeasurable
  exact (hg.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))).measurable

omit [MeasurableSpace Ω] in

lemma eulerClosed_eq_randomEulerProduct {X : ℕ → Ω → ℂ} {N : ℕ} {s : ℂ} (hs : 0 < s.re)
    {ω : Ω} (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    eulerClosed (fun p : Nat.Primes => X (p : ℕ) ω) N s
      = randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N s ω := by
  rw [randomEulerProduct_compMult_eq hs hω, eulerClosed]
  exact Finset.prod_congr rfl fun p hp => by
    rw [primeExtend_apply _ (Nat.prime_of_mem_primesBelow hp)]

theorem integral_rpow_unitFunctional_rotate {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (N : ℕ) (n : ℝ) (q : ℝ) :
    ∫ ω, unitFunctional σ N (fun p => shiftConst n (p : ℕ) * X (p : ℕ) ω) ^ q ∂μ
      = ∫ ω, unitFunctional σ N (fun p => X (p : ℕ) ω) ^ q ∂μ := by
  have hm := measurable_unitFunctional σ N
  exact hX.integral_comp_rotate (Φ := fun x => unitFunctional σ N x ^ q)
    (fun p hp => norm_shiftConst n hp) (by fun_prop)

set_option maxHeartbeats 350000 in
omit [MeasurableSpace Ω] in

lemma window_eq_unitFunctional {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (hσ : 1 / 2 ≤ σ) (n : ℝ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    (∫ t in Set.Ioc (n) (n + 1),
        ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
          ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2)
      = unitFunctional σ N (fun p => shiftConst n (p : ℕ) * X (p : ℕ) ω) := by
  set F : ℝ → ℝ := fun t =>
    ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
      ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 with hF
  have hrot : ∀ p ∈ Nat.primesBelow N, ‖shiftConst n p * X p ω‖ ≤ 1 := by
    intro p hp
    rw [norm_mul, norm_shiftConst _ (Nat.prime_of_mem_primesBelow hp).pos, one_mul]
    exact hω p hp
  have hre : ∀ h : ℝ, (0 : ℝ) < ((σ : ℂ) + (h : ℂ) * Complex.I).re := by
    intro h
    simp
    linarith
  have hpt : ∀ h : ℝ, F (h + n)
      = ‖eulerClosed (fun p : Nat.Primes => shiftConst n (p : ℕ) * X (p : ℕ) ω) N
          ((σ : ℂ) + (h : ℂ) * Complex.I)‖ ^ 2 := by
    intro h
    have hz : ((σ : ℂ) + ((h + n : ℝ) : ℂ) * Complex.I)
        = ((σ : ℂ) + (h : ℂ) * Complex.I) + (n : ℂ) * Complex.I := by
      push_cast
      ring
    let E : ℂ → ℂ := fun z => randomEulerProduct
      (fun ω => compMultExtension fun p => X p ω) N z ω
    have hshift := randomEulerProduct_shift (X := X) N ((σ : ℂ) + (h : ℂ) * Complex.I) n ω
    have heq := eulerClosed_eq_randomEulerProduct
      (X := fun p w => shiftConst n p * X p w) (hre h) hrot
    exact congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) ((congrArg E hz).trans (hshift.trans heq.symm))
  calc (∫ t in Set.Ioc (n) (n + 1), F t)
      = ∫ t in (n)..(n + 1), F t :=
        (intervalIntegral.integral_of_le (by linarith)).symm
    _ = ∫ h in (0 : ℝ)..1, F (h + n) := by
        rw [intervalIntegral.integral_comp_add_right F n, zero_add, add_comm (1 : ℝ)]
    _ = ∫ h in (0 : ℝ)..1,
          ‖eulerClosed (fun p : Nat.Primes => shiftConst n (p : ℕ) * X (p : ℕ) ω) N
            ((σ : ℂ) + (h : ℂ) * Complex.I)‖ ^ 2 :=
        intervalIntegral.integral_congr fun h _ => hpt h
    _ = unitFunctional σ N (fun p => shiftConst n (p : ℕ) * X (p : ℕ) ω) :=
        intervalIntegral.integral_of_le zero_le_one

@[simp]
lemma shiftConst_zero (p : ℕ) : shiftConst 0 p = 1 := by
  rw [shiftConst]
  norm_num

theorem integral_rpow_window_eq {X : ℕ → Ω → ℂ} {μ : Measure Ω} (hσ : 1 / 2 ≤ σ)
    (hX : IsSteinhausPrimeValues X μ) (N : ℕ) (n : ℝ) (q : ℝ) :
    (∫ ω, (∫ t in Set.Ioc (n) (n + 1),
        ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
          ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2) ^ q ∂μ)
      = ∫ ω, (∫ h in Set.Ioc (0 : ℝ) 1,
          ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
            ((σ : ℂ) + (h : ℂ) * Complex.I) ω‖ ^ 2) ^ q ∂μ := by
  have hae := ae_forall_norm_le_one hX norm_le_one_steinhausLaw N
  have hL : (∫ ω, (∫ t in Set.Ioc (n) (n + 1),
      ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
        ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2) ^ q ∂μ)
      = ∫ ω, unitFunctional σ N (fun p => shiftConst n (p : ℕ) * X (p : ℕ) ω) ^ q ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [window_eq_unitFunctional σ hσ (n : ℝ) hω]
  have hR : (∫ ω, (∫ h in Set.Ioc (0 : ℝ) 1,
      ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
        ((σ : ℂ) + (h : ℂ) * Complex.I) ω‖ ^ 2) ^ q ∂μ)
      = ∫ ω, unitFunctional σ N (fun p => X (p : ℕ) ω) ^ q ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have h0 := window_eq_unitFunctional σ hσ (X := X) (N := N) (ω := ω) 0 hω
    norm_num at h0
    rw [h0]
  rw [hL, hR, integral_rpow_unitFunctional_rotate σ hX N n q]

noncomputable def eulerBound (N : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesBelow N, (1 - (Real.sqrt p)⁻¹)⁻¹

lemma one_lt_sqrt_prime {p : ℕ} (hp : p.Prime) : (1 : ℝ) < Real.sqrt p := by
  have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ < Real.sqrt p := Real.sqrt_lt_sqrt (by norm_num) h1

lemma one_sub_inv_sqrt_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (Real.sqrt p)⁻¹ := by
  have h1 := one_lt_sqrt_prime hp
  have hs : (0 : ℝ) < Real.sqrt p := lt_trans zero_lt_one h1
  have hlt : (Real.sqrt p)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr h1
  linarith

lemma norm_inv_one_sub_le {x : ℂ} (hx : ‖x‖ ≤ 1) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) :
    ‖(1 - x * (p : ℂ) ^ (-s))⁻¹‖ ≤ (1 - (Real.sqrt p)⁻¹)⁻¹ := by
  have hpos := one_sub_inv_sqrt_pos hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hhalf : (p : ℝ) ^ (-(1 / 2) : ℝ) = (Real.sqrt p)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg p), Real.sqrt_eq_rpow]
  have hnorm : ‖x * (p : ℂ) ^ (-s)‖ ≤ (Real.sqrt p)⁻¹ := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    have hle : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    calc ‖x‖ * (p : ℝ) ^ (-s.re)
        ≤ 1 * (p : ℝ) ^ (-(1 / 2) : ℝ) :=
          mul_le_mul hx hle (Real.rpow_nonneg (Nat.cast_nonneg p) _) zero_le_one
      _ = (Real.sqrt p)⁻¹ := by rw [one_mul, hhalf]
  have hge : 1 - (Real.sqrt p)⁻¹ ≤ ‖1 - x * (p : ℂ) ^ (-s)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (x * (p : ℂ) ^ (-s))
    simp only [norm_one] at this
    linarith
  rw [norm_inv]
  exact inv_anti₀ hpos hge

lemma eulerBound_nonneg (N : ℕ) : 0 ≤ eulerBound N :=
  Finset.prod_nonneg fun _ hp =>
    (inv_pos.2 (one_sub_inv_sqrt_pos (Nat.prime_of_mem_primesBelow hp))).le

omit [MeasurableSpace Ω] in

lemma norm_randomEulerProduct_le {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω}
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N s ω‖ ≤ eulerBound N := by
  rw [randomEulerProduct_compMult_eq (by linarith) hω, eulerBound, norm_prod]
  exact Finset.prod_le_prod₀ (fun p _ => norm_nonneg _)
    fun p hp => norm_inv_one_sub_le (hω p hp) (Nat.prime_of_mem_primesBelow hp) hs

lemma measurable_eulerClosed_line (σ : ℝ) (x : Nat.Primes → ℂ) (N : ℕ) :
    Measurable fun t : ℝ => eulerClosed x N ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  unfold eulerClosed
  refine Finset.measurable_prod _ fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.prime_of_mem_primesBelow hp).pos.ne'
  have hcont : Continuous fun t : ℝ => (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hp0)
  exact ((hcont.measurable.const_mul (primeExtend x p)).const_sub 1).inv

noncomputable def lineSqOf (σ : ℝ) (F : Ω → ArithmeticFunction ℂ) (N : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  ‖randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2

noncomputable def lineDivSqOf (σ : ℝ) (F : Ω → ArithmeticFunction ℂ) (N : ℕ) (ω : Ω)
    (t : ℝ) : ℝ :=
  ‖randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω
    / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2

omit [MeasurableSpace Ω] in

lemma integrable_lineDivSqOf {F : Ω → ArithmeticFunction ℂ} {N : ℕ} {ω : Ω} {C : ℝ}
    (hσ : 1 / 2 ≤ σ)
    (hmeas : Measurable fun t : ℝ =>
      randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω)
    (hbd : ∀ t : ℝ, ‖randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ≤ C) :
    Integrable fun t : ℝ => lineDivSqOf σ F N ω t := by
  have hC0 : (0 : ℝ) ≤ C := le_trans (norm_nonneg _) (hbd 0)
  have hm : Measurable fun t : ℝ => lineDivSqOf σ F N ω t := by
    simp only [lineDivSqOf]
    exact (hmeas.div (by fun_prop)).norm.pow_const 2
  refine Integrable.mono' (g := fun t : ℝ => C ^ 2 * (4 * (1 + t ^ 2)⁻¹))
    ((integrable_inv_one_add_sq.const_mul (4 : ℝ)).const_mul _)
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hden : (0 : ℝ) < σ ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  simp only [lineDivSqOf]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_div, div_pow,
    normSq_ofReal_add_mul_I]
  have hsq : ‖randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hbd t) 2
  have h4 : (1 + t ^ 2) / 4 ≤ σ ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hstep : C ^ 2 / (σ ^ 2 + t ^ 2) ≤ C ^ 2 * (4 * (1 + t ^ 2)⁻¹) := by
    have hd : C ^ 2 / (σ ^ 2 + t ^ 2) ≤ C ^ 2 / ((1 + t ^ 2) / 4) := by gcongr
    refine le_trans hd (le_of_eq ?_)
    have hne : (1 + t ^ 2) ≠ 0 := by positivity
    field_simp
  exact le_trans (by gcongr) hstep

omit [MeasurableSpace Ω] in

lemma integrableOn_windowOf {F : Ω → ArithmeticFunction ℂ} {N : ℕ} {ω : Ω} {C : ℝ}
    (hmeas : Measurable fun t : ℝ =>
      randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω)
    (hbd : ∀ t : ℝ, ‖randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ≤ C)
    (a b : ℝ) :
    IntegrableOn (fun t : ℝ => lineSqOf σ F N ω t) (Set.Ioc a b) := by
  refine Measure.integrableOn_of_bounded (M := C ^ 2) measure_Ioc_lt_top.ne ?_ ?_
  · exact (hmeas.norm.pow_const 2).aestronglyMeasurable
  · filter_upwards with t
    simp only [lineSqOf]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd t) 2

omit [MeasurableSpace Ω] in

lemma measurable_randomEulerProduct_compMult_line {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω}
    (hσ : 1 / 2 ≤ σ) (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    Measurable fun t : ℝ =>
      randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
        ((σ : ℂ) + (t : ℂ) * Complex.I) ω := by
  have hre : ∀ t : ℝ, 1 / 2 ≤ ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    intro t
    simpa using hσ
  have hpos : ∀ t : ℝ, (0 : ℝ) < ((σ : ℂ) + (t : ℂ) * Complex.I).re := fun t => by
    have h := hre t
    linarith
  have heq : ∀ t : ℝ,
      randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
          ((σ : ℂ) + (t : ℂ) * Complex.I) ω
        = eulerClosed (fun p : Nat.Primes => X (p : ℕ) ω) N ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    fun t => (eulerClosed_eq_randomEulerProduct (hpos t) hω).symm
  simp_rw [heq]
  exact measurable_eulerClosed_line σ _ N

omit [MeasurableSpace Ω] in

lemma integrable_line_integrand {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (hσ : 1 / 2 ≤ σ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    Integrable fun t : ℝ =>
      ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
        ((σ : ℂ) + (t : ℂ) * Complex.I) ω / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
  integrable_lineDivSqOf σ hσ (measurable_randomEulerProduct_compMult_line σ hσ hω)
    (fun t => norm_randomEulerProduct_le hω (by simpa using hσ))

lemma pairwise_disjoint_Ioc_intCast :
    Pairwise (Function.onFun Disjoint fun n : ℤ => Set.Ioc ((n : ℝ)) ((n : ℝ) + 1)) := by
  intro m n hmn
  simp only [Function.onFun, Set.Ioc_disjoint_Ioc]
  rcases lt_or_gt_of_ne hmn with h | h
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
    simp only [min_def, max_def]
    split_ifs <;> linarith

omit [MeasurableSpace Ω] in

lemma integrableOn_window {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (hσ : 1 / 2 ≤ σ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) (a b : ℝ) :
    IntegrableOn (fun t : ℝ =>
      ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
        ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2) (Set.Ioc a b) :=
  integrableOn_windowOf σ (measurable_randomEulerProduct_compMult_line σ hσ hω)
    (fun t => norm_randomEulerProduct_le hω (by simpa using hσ)) a b

omit [MeasurableSpace Ω] in

lemma window_boundOf {F : Ω → ArithmeticFunction ℂ} {N : ℕ} {ω : Ω} {C : ℝ} (hσ : 1 / 2 ≤ σ)
    (hmeas : Measurable fun t : ℝ =>
      randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω)
    (hbd : ∀ t : ℝ, ‖randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ≤ C) (n : ℤ) :
    (∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineDivSqOf σ F N ω t)
      ≤ 8 / (1 + (n : ℝ) ^ 2) * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSqOf σ F N ω t := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrable_lineDivSqOf σ hσ hmeas hbd).integrableOn
    ((integrableOn_windowOf σ hmeas hbd ((n : ℝ)) ((n : ℝ) + 1)).const_mul _) measurableSet_Ioc
    fun t ht => ?_
  exact norm_div_sq_le σ hσ ht.1.le ht.2 _

noncomputable def lineSq (σ : ℝ) (X : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
    ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ^ 2

noncomputable def lineDivSq (σ : ℝ) (X : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) N
    ((σ : ℂ) + (t : ℂ) * Complex.I) ω / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2

lemma rpow_tsum_le_tsum_rpow_real {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hs : Summable a) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hsq : Summable fun i => a i ^ q) :
    (∑' i, a i) ^ q ≤ ∑' i, a i ^ q := by
  have hnn : 0 ≤ ∑' i, a i ^ q := tsum_nonneg fun i => Real.rpow_nonneg (ha i) q
  rw [← ENNReal.ofReal_le_ofReal_iff hnn,
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg ha) hq0.le,
    ENNReal.ofReal_tsum_of_nonneg ha hs,
    ENNReal.ofReal_tsum_of_nonneg (fun i => Real.rpow_nonneg (ha i) q) hsq]
  refine le_trans (rpow_tsum_le_tsum_rpow _ hq0 hq1) (le_of_eq (tsum_congr fun i => ?_))
  rw [ENNReal.ofReal_rpow_of_nonneg (ha i) hq0.le]

lemma hasSum_integral_Ioc {F : ℝ → ℝ} (hF : Integrable F) :
    HasSum (fun n : ℤ => ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), F t) (∫ t : ℝ, F t) := by
  have hu := MeasureTheory.hasSum_integral_iUnion (μ := volume) (f := F)
    (fun _ : ℤ => measurableSet_Ioc) pairwise_disjoint_Ioc_intCast
    (by rw [iUnion_Ioc_intCast ℝ]; exact hF.integrableOn)
  rwa [iUnion_Ioc_intCast ℝ, MeasureTheory.setIntegral_univ] at hu

omit [MeasurableSpace Ω] in

lemma window_leOf {F : Ω → ArithmeticFunction ℂ} {N : ℕ} {ω : Ω} {C : ℝ}
    (hmeas : Measurable fun t : ℝ =>
      randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω)
    (hbd : ∀ t : ℝ, ‖randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ≤ C) (n : ℝ) :
    (∫ t in Set.Ioc n (n + 1), lineSqOf σ F N ω t) ≤ C ^ 2 := by
  have hmono := setIntegral_mono_on (integrableOn_windowOf σ hmeas hbd n (n + 1))
    (integrableOn_const (by simp)) measurableSet_Ioc
    (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hbd t) 2)
  refine le_trans hmono (le_of_eq ?_)
  rw [setIntegral_const]
  simp [Real.volume_real_Ioc]

omit [MeasurableSpace Ω] in
lemma integral_lineSqOf_nonneg {F : Ω → ArithmeticFunction ℂ} {N : ℕ} {ω : Ω} (a b : ℝ) :
    0 ≤ ∫ t in Set.Ioc a b, lineSqOf σ F N ω t :=
  integral_nonneg fun t => by unfold lineSqOf; positivity

omit [MeasurableSpace Ω] in

lemma window_le {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (hσ : 1 / 2 ≤ σ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) (n : ℝ) :
    (∫ t in Set.Ioc n (n + 1), lineSq σ X N ω t) ≤ eulerBound N ^ 2 :=
  window_leOf σ (measurable_randomEulerProduct_compMult_line σ hσ hω)
    (fun t => norm_randomEulerProduct_le hω (by simpa using hσ)) n

omit [MeasurableSpace Ω] in
lemma integral_lineSq_nonneg {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (a b : ℝ) :
    0 ≤ ∫ t in Set.Ioc a b, lineSq σ X N ω t :=
  integral_lineSqOf_nonneg σ a b

lemma eight_div_eq (n : ℤ) : 8 / (1 + (n : ℝ) ^ 2) = 8 * shiftWeight 1 n := by
  rw [shiftWeight, Real.rpow_neg_one]
  ring

lemma rpow_eight_div (n : ℤ) {q : ℝ} :
    (8 / (1 + (n : ℝ) ^ 2)) ^ q = 8 ^ q * shiftWeight q n := by
  have hpos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
  rw [shiftWeight, div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
    Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]

omit [MeasurableSpace Ω] in

theorem rpow_line_leOf {F : Ω → ArithmeticFunction ℂ} {N : ℕ} {ω : Ω} {C : ℝ}
    (hσ : 1 / 2 ≤ σ)
    (hmeas : Measurable fun t : ℝ =>
      randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω)
    (hbd : ∀ t : ℝ, ‖randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ≤ C)
    {c : ℝ} (hc : 0 ≤ c) {q : ℝ} (hq0 : 1 / 2 < q) (hq1 : q ≤ 1) :
    (c * ∫ t : ℝ, lineDivSqOf σ F N ω t) ^ q
      ≤ 8 * ∑' n : ℤ, shiftWeight q n
          * (c * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSqOf σ F N ω t) ^ q := by
  have hq0' : (0 : ℝ) < q := lt_trans (by norm_num) hq0
  set W : ℤ → ℝ := fun n => ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSqOf σ F N ω t with hWdef
  set B : ℝ := C with hBdef
  have hWnn : ∀ n, 0 ≤ W n := fun n => integral_lineSqOf_nonneg σ (n : ℝ) ((n : ℝ) + 1)
  have hWle : ∀ n, W n ≤ B ^ 2 := fun n => window_leOf σ hmeas hbd (n : ℝ)
  have hw1 : Summable (shiftWeight (1 : ℝ)) := summable_shiftWeight (by norm_num)
  have hwq : Summable (shiftWeight q) := summable_shiftWeight hq0
  have hcW : ∀ n, 0 ≤ c * W n := fun n => mul_nonneg hc (hWnn n)
  
  have hkey : Summable fun n : ℤ => shiftWeight q n * (c * W n) ^ q := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (shiftWeight_nonneg q n) (Real.rpow_nonneg (hcW n) q))
      (fun n => ?_) (hwq.mul_right ((c * B ^ 2) ^ q))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hcW n) (mul_le_mul_of_nonneg_left (hWle n) hc) hq0'.le)
      (shiftWeight_nonneg q n)
  
  have hIsum : HasSum (fun n : ℤ => ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineDivSqOf σ F N ω t)
      (∫ t : ℝ, lineDivSqOf σ F N ω t) :=
    hasSum_integral_Ioc (integrable_lineDivSqOf σ hσ hmeas hbd)
  have hMnn : ∀ n : ℤ, 0 ≤ 8 / (1 + (n : ℝ) ^ 2) * W n :=
    fun n => mul_nonneg (by positivity) (hWnn n)
  have hMsum : Summable fun n : ℤ => 8 / (1 + (n : ℝ) ^ 2) * W n := by
    refine Summable.of_nonneg_of_le hMnn (fun n => ?_) (hw1.mul_left (8 * B ^ 2))
    rw [eight_div_eq]
    calc 8 * shiftWeight 1 n * W n ≤ 8 * shiftWeight 1 n * B ^ 2 :=
          mul_le_mul_of_nonneg_left (hWle n)
            (mul_nonneg (by norm_num) (shiftWeight_nonneg 1 n))
      _ = 8 * B ^ 2 * shiftWeight 1 n := by ring
  have hline : (∫ t : ℝ, lineDivSqOf σ F N ω t) ≤ ∑' n : ℤ, 8 / (1 + (n : ℝ) ^ 2) * W n := by
    rw [← hIsum.tsum_eq]
    exact hIsum.summable.tsum_le_tsum (fun n => window_boundOf σ hσ hmeas hbd n) hMsum
  
  set a : ℤ → ℝ := fun n => 8 / (1 + (n : ℝ) ^ 2) * (c * W n) with hadef
  have hann : ∀ n, 0 ≤ a n := fun n => mul_nonneg (by positivity) (hcW n)
  have hasum : Summable a := by
    have hc' : Summable fun n : ℤ => c * (8 / (1 + (n : ℝ) ^ 2) * W n) := hMsum.mul_left c
    refine hc'.congr fun n => ?_
    rw [hadef]
    ring
  have hcline : c * (∫ t : ℝ, lineDivSqOf σ F N ω t) ≤ ∑' n : ℤ, a n := by
    have hrw : ∑' n : ℤ, a n = c * ∑' n : ℤ, 8 / (1 + (n : ℝ) ^ 2) * W n := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n => by rw [hadef]; ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hline hc
  
  have haq : ∀ n : ℤ, a n ^ q = 8 ^ q * (shiftWeight q n * (c * W n) ^ q) := by
    intro n
    rw [hadef]
    simp only
    rw [Real.mul_rpow (by positivity) (hcW n), rpow_eight_div n]
    ring
  have haqsum : Summable fun n : ℤ => a n ^ q := by
    refine (hkey.mul_left ((8 : ℝ) ^ q)).congr fun n => ?_
    rw [haq n]
  have h8q : (8 : ℝ) ^ q ≤ 8 := by
    calc (8 : ℝ) ^ q ≤ 8 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
      _ = 8 := Real.rpow_one 8
  have hnn0 : 0 ≤ c * ∫ t : ℝ, lineDivSqOf σ F N ω t :=
    mul_nonneg hc (integral_nonneg fun t => by unfold lineDivSqOf; positivity)
  calc (c * ∫ t : ℝ, lineDivSqOf σ F N ω t) ^ q
      ≤ (∑' n : ℤ, a n) ^ q := Real.rpow_le_rpow hnn0 hcline hq0'.le
    _ ≤ ∑' n : ℤ, a n ^ q := rpow_tsum_le_tsum_rpow_real hann hasum hq0' hq1 haqsum
    _ ≤ 8 * ∑' n : ℤ, shiftWeight q n * (c * W n) ^ q := by
        rw [← tsum_mul_left]
        refine haqsum.tsum_le_tsum (fun n => ?_) (hkey.mul_left 8)
        rw [haq n]
        exact mul_le_mul_of_nonneg_right h8q
          (mul_nonneg (shiftWeight_nonneg q n) (Real.rpow_nonneg (hcW n) q))

omit [MeasurableSpace Ω] in

theorem rpow_line_le {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (hσ : 1 / 2 ≤ σ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    {q : ℝ} (hq0 : 1 / 2 < q) (hq1 : q ≤ 1) :
    (c * ∫ t : ℝ, lineDivSq σ X N ω t) ^ q
      ≤ 8 * ∑' n : ℤ, shiftWeight q n
          * (c * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSq σ X N ω t) ^ q :=
  rpow_line_leOf σ hσ (measurable_randomEulerProduct_compMult_line σ hσ hω)
    (fun t => norm_randomEulerProduct_le hω (by simpa using hσ)) hc hq0 hq1

omit [MeasurableSpace Ω] in

lemma integral_lineDivSqOf_ge {G : Ω → ArithmeticFunction ℂ} {N : ℕ} {ω : Ω} {C : ℝ}
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1)
    (hmeas : Measurable fun t : ℝ =>
      randomEulerProduct G N ((σ : ℂ) + (t : ℂ) * Complex.I) ω)
    (hbd : ∀ t : ℝ, ‖randomEulerProduct G N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ≤ C) :
    (4 / 5 : ℝ) * ∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ), lineSqOf σ G N ω t
      ≤ ∫ t : ℝ, lineDivSqOf σ G N ω t := by
  have hint : Integrable (fun t : ℝ => lineDivSqOf σ G N ω t) :=
    integrable_lineDivSqOf σ hσ hmeas hbd
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume] fun t => lineDivSqOf σ G N ω t :=
    Filter.Eventually.of_forall fun t => by
      simp only [Pi.zero_apply]
      unfold lineDivSqOf
      positivity
  refine le_trans ?_
    (setIntegral_le_integral (s := Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ)) hint hnn)
  rw [← integral_const_mul]
  refine setIntegral_mono_on
    ((integrableOn_windowOf σ hmeas hbd (-(1 : ℝ) / 2) (1 / 2 : ℝ)).const_mul _)
    hint.integrableOn measurableSet_Ioc fun t ht => ?_
  
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    rcases abs_le.1 (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) with ⟨h1, h2⟩
    nlinarith
  have hden : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 ≤ 5 / 4 := by
    rw [normSq_ofReal_add_mul_I]
    nlinarith
  have hd0 : (0 : ℝ) < ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
    rw [normSq_ofReal_add_mul_I]
    nlinarith [sq_nonneg t]
  simp only [lineSqOf, lineDivSqOf, norm_div, div_pow]
  rw [le_div_iff₀ hd0]
  nlinarith [sq_nonneg (‖randomEulerProduct G N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖)]

omit [MeasurableSpace Ω] in

lemma integral_lineDivSq_ge {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    (4 / 5 : ℝ) * ∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ), lineSq σ X N ω t
      ≤ ∫ t : ℝ, lineDivSq σ X N ω t :=
  integral_lineDivSqOf_ge σ hσ hσ1 (measurable_randomEulerProduct_compMult_line σ hσ hω)
    (fun t => norm_randomEulerProduct_le hω (by simpa using hσ))

noncomputable def lineFunctional (σ : ℝ) (N : ℕ) (x : Nat.Primes → ℂ) : ℝ :=
  ∫ t : ℝ, ‖eulerClosed x N ((σ : ℂ) + (t : ℂ) * Complex.I)
    / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2

lemma measurable_lineFunctional (σ : ℝ) (N : ℕ) : Measurable (lineFunctional σ N) := by
  have hden : Measurable fun z : (Nat.Primes → ℂ) × ℝ => ((σ : ℂ) + (z.2 : ℂ) * Complex.I) := by
    fun_prop
  have hnum := measurable_eulerClosed_uncurry σ N
  have hjoint : Measurable fun z : (Nat.Primes → ℂ) × ℝ =>
      ‖eulerClosed z.1 N ((σ : ℂ) + (z.2 : ℂ) * Complex.I)
        / ((σ : ℂ) + (z.2 : ℂ) * Complex.I)‖ ^ 2 := (hnum.div hden).norm.pow_const 2
  unfold lineFunctional
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ)) hjoint.stronglyMeasurable).measurable

omit [MeasurableSpace Ω] in
lemma lineFunctional_eq {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (hσ : 1 / 2 ≤ σ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    lineFunctional σ N (fun p : Nat.Primes => X (p : ℕ) ω) = ∫ t : ℝ, lineDivSq σ X N ω t := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hre : 1 / 2 ≤ ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ
  simp only [lineDivSq]
  rw [eulerClosed_eq_randomEulerProduct (X := X) (by linarith) hω]

set_option maxHeartbeats 400000 in

theorem integral_rpow_line_le {X : ℕ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hσ : 1 / 2 ≤ σ) (hX : IsSteinhausPrimeValues X μ) (N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    {q : ℝ} (hq0 : 1 / 2 < q) (hq1 : q ≤ 1) :
    (∫ ω, (c * ∫ t : ℝ, lineDivSq σ X N ω t) ^ q ∂μ)
      ≤ 8 * (∑' n : ℤ, shiftWeight q n)
        * ∫ ω, (c * ∫ h in Set.Ioc (0 : ℝ) 1, lineSq σ X N ω h) ^ q ∂μ := by
  have hq0' : (0 : ℝ) < q := lt_trans (by norm_num) hq0
  have hae := ae_forall_norm_le_one hX norm_le_one_steinhausLaw N
  have hwq : Summable (shiftWeight q) := summable_shiftWeight hq0
  have hwnn : 0 ≤ ∑' n : ℤ, shiftWeight q n := tsum_nonneg fun n => shiftWeight_nonneg q n
  set K : ℝ := (c * eulerBound N ^ 2) ^ q with hKdef
  have hK : 0 ≤ K := Real.rpow_nonneg (mul_nonneg hc (by positivity)) q
  set W : ℤ → Ω → ℝ := fun n ω => ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSq σ X N ω t
    with hWdef
  set F : ℤ → Ω → ℝ := fun n ω => shiftWeight q n * (c * W n ω) ^ q with hFdef
  set M : ℝ := ∫ ω, (c * ∫ h in Set.Ioc (0 : ℝ) 1, lineSq σ X N ω h) ^ q ∂μ with hMdef
  have hWnn : ∀ n ω, 0 ≤ W n ω := fun n ω => integral_lineSq_nonneg σ (n : ℝ) ((n : ℝ) + 1)
  have hFnn : ∀ n ω, 0 ≤ F n ω := fun n ω =>
    mul_nonneg (shiftWeight_nonneg q n) (Real.rpow_nonneg (mul_nonneg hc (hWnn n ω)) q)
  have hMnn : 0 ≤ M :=
    integral_nonneg fun ω => Real.rpow_nonneg
      (mul_nonneg hc (integral_nonneg fun t => by unfold lineSq; positivity)) q
  
  have hgood : ∀ᵐ ω ∂μ, (∀ n : ℤ, F n ω ≤ shiftWeight q n * K) ∧
      (c * ∫ t : ℝ, lineDivSq σ X N ω t) ^ q ≤ 8 * ∑' n : ℤ, F n ω := by
    filter_upwards [hae] with ω hω
    refine ⟨fun n => ?_, rpow_line_le σ hσ hω hc hq0 hq1⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hc (hWnn n ω))
        (mul_le_mul_of_nonneg_left (window_le σ hσ hω (n : ℝ)) hc) hq0'.le)
      (shiftWeight_nonneg q n)
  
  have hFmeas : ∀ n : ℤ, AEStronglyMeasurable (F n) μ := by
    intro n
    have hrot : Measurable fun ω =>
        (fun p : Nat.Primes => shiftConst (n : ℝ) (p : ℕ) * X (p : ℕ) ω) :=
      measurable_pi_lambda fun p => (hX.measurable (p : ℕ) p.2).const_mul _
    have h1 : Measurable fun ω => unitFunctional σ N
        (fun p : Nat.Primes => shiftConst (n : ℝ) (p : ℕ) * X (p : ℕ) ω) :=
      (measurable_unitFunctional σ N).comp hrot
    have h2 : Measurable fun ω => shiftWeight q n * (c * unitFunctional σ N
        (fun p : Nat.Primes => shiftConst (n : ℝ) (p : ℕ) * X (p : ℕ) ω)) ^ q := by fun_prop
    refine h2.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω hω
    have h := window_eq_unitFunctional σ hσ (X := X) (N := N) (ω := ω) (n : ℝ) hω
    rw [hFdef]
    simp only [hWdef, lineSq]
    rw [h]
  have hFint : ∀ n : ℤ, Integrable (F n) μ := by
    intro n
    refine (memLp_top_of_bound (hFmeas n) (shiftWeight q n * K) ?_).integrable le_top
    filter_upwards [hgood] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnn n ω)]
    exact hω.1 n
  
  have hsplit : ∀ m : ℤ, ∫ ω, (c * W m ω) ^ q ∂μ = c ^ q * ∫ ω, W m ω ^ q ∂μ := by
    intro m
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => Real.mul_rpow hc (hWnn m ω))
  have hsplit0 : M = c ^ q * ∫ ω, (∫ h in Set.Ioc (0 : ℝ) 1, lineSq σ X N ω h) ^ q ∂μ := by
    rw [hMdef, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      Real.mul_rpow hc (integral_nonneg fun t => by unfold lineSq; positivity))
  have hFval : ∀ n : ℤ, ∫ ω, F n ω ∂μ = shiftWeight q n * M := by
    intro n
    have hwin : ∫ ω, W n ω ^ q ∂μ
        = ∫ ω, (∫ h in Set.Ioc (0 : ℝ) 1, lineSq σ X N ω h) ^ q ∂μ := by
      simp only [hWdef, lineSq]
      exact integral_rpow_window_eq σ hσ hX N (n : ℝ) q
    rw [hFdef]
    simp only
    rw [integral_const_mul, hsplit n, hwin, ← hsplit0]
  
  have hLnn : ∀ ω, 0 ≤ (c * ∫ t : ℝ, lineDivSq σ X N ω t) ^ q := fun ω =>
    Real.rpow_nonneg
      (mul_nonneg hc (integral_nonneg fun t => by unfold lineDivSq; positivity)) q
  have hLmeas : AEStronglyMeasurable (fun ω => (c * ∫ t : ℝ, lineDivSq σ X N ω t) ^ q) μ := by
    have hmap : Measurable fun ω =>
        (c * lineFunctional σ N (fun p : Nat.Primes => X (p : ℕ) ω)) ^ q := by
      have h1 := (measurable_lineFunctional σ N).comp
        (measurable_pi_lambda fun p : Nat.Primes => hX.measurable (p : ℕ) p.2)
      fun_prop
    refine hmap.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω hω
    rw [lineFunctional_eq σ hσ hω]
  have hLbd : ∀ᵐ ω ∂μ,
      ‖(c * ∫ t : ℝ, lineDivSq σ X N ω t) ^ q‖ ≤ 8 * (∑' n : ℤ, shiftWeight q n) * K := by
    filter_upwards [hgood] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hLnn ω), mul_assoc]
    refine le_trans hω.2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← tsum_mul_right]
    exact (Summable.of_nonneg_of_le (fun n => hFnn n ω) hω.1
      (hwq.mul_right K)).tsum_le_tsum hω.1 (hwq.mul_right K)
  have hLint : Integrable (fun ω => (c * ∫ t : ℝ, lineDivSq σ X N ω t) ^ q) μ :=
    (memLp_top_of_bound hLmeas _ hLbd).integrable le_top
  
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hLint (Filter.Eventually.of_forall hLnn)]
  calc ∫⁻ ω, ENNReal.ofReal ((c * ∫ t : ℝ, lineDivSq σ X N ω t) ^ q) ∂μ
      ≤ ∫⁻ ω, 8 * ∑' n : ℤ, ENNReal.ofReal (F n ω) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgood] with ω hω
        refine le_trans (ENNReal.ofReal_le_ofReal hω.2) ?_
        rw [ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_tsum_of_nonneg (fun n => hFnn n ω)
            (Summable.of_nonneg_of_le (fun n => hFnn n ω) hω.1 (hwq.mul_right K))]
        norm_num
    _ = 8 * ∑' n : ℤ, ∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_tsum (f := fun (n : ℤ) (ω : Ω) => ENNReal.ofReal (F n ω))
            (fun n =>
              ENNReal.measurable_ofReal.comp_aemeasurable (hFmeas n).aemeasurable)]
    _ = ENNReal.ofReal (8 * (∑' n : ℤ, shiftWeight q n) * M) := by
        have hterm : ∀ n : ℤ, ∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ
            = ENNReal.ofReal (shiftWeight q n * M) := by
          intro n
          rw [← ofReal_integral_eq_lintegral_ofReal (hFint n)
            (Filter.Eventually.of_forall fun ω => hFnn n ω), hFval n]
        simp_rw [hterm]
        rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun n => mul_nonneg (shiftWeight_nonneg q n) hMnn) (hwq.mul_right M),
          tsum_mul_right,
          show (8 : ℝ) * (∑' n : ℤ, shiftWeight q n) * M
            = 8 * ((∑' n : ℤ, shiftWeight q n) * M) from by ring,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
        norm_num

set_option maxHeartbeats 400000 in

theorem integral_rpow_line_le_maxOf {G : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hσ : 1 / 2 ≤ σ) (N : ℕ) {C : ℝ}
    (hae : ∀ᵐ ω ∂μ,
      (Measurable fun t : ℝ => randomEulerProduct G N ((σ : ℂ) + (t : ℂ) * Complex.I) ω) ∧
        ∀ t : ℝ, ‖randomEulerProduct G N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ≤ C)
    (hWmeas : ∀ n : ℤ, AEStronglyMeasurable
      (fun ω => ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSqOf σ G N ω t) μ)
    (hLmeas : AEStronglyMeasurable (fun ω => ∫ t : ℝ, lineDivSqOf σ G N ω t) μ)
    {c : ℝ} (hc : 0 ≤ c)
    {q : ℝ} (hq0 : 5 / 8 < q) (hq1 : q ≤ 1) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ n : ℤ, (∫ ω, (c * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1),
        lineSqOf σ G N ω t) ^ q ∂μ) ≤ (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4) * S) :
    (∫ ω, (c * ∫ t : ℝ, lineDivSqOf σ G N ω t) ^ q ∂μ)
      ≤ 8 * (∑' n : ℤ, shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4)) * S := by
  have hq0'' : (1 : ℝ) / 2 < q := by linarith
  have hq0' : (0 : ℝ) < q := lt_trans (by norm_num) hq0''
  have hwq : Summable (shiftWeight q) := summable_shiftWeight hq0''
  have hwq' : Summable fun n : ℤ => shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4) :=
    summable_shiftWeight_mul_abs_add_one_rpow hq0
  have hwnn' : ∀ n : ℤ, (0 : ℝ) ≤ shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4) :=
    fun n => mul_nonneg (shiftWeight_nonneg q n) (Real.rpow_nonneg (by positivity) _)
  have hwnn : 0 ≤ ∑' n : ℤ, shiftWeight q n := tsum_nonneg fun n => shiftWeight_nonneg q n
  set K : ℝ := (c * C ^ 2) ^ q with hKdef
  have hK : 0 ≤ K := Real.rpow_nonneg (mul_nonneg hc (by positivity)) q
  set W : ℤ → Ω → ℝ := fun n ω => ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSqOf σ G N ω t
    with hWdef
  set F : ℤ → Ω → ℝ := fun n ω => shiftWeight q n * (c * W n ω) ^ q with hFdef
  have hWnn : ∀ n ω, 0 ≤ W n ω := fun n ω => integral_lineSqOf_nonneg σ (n : ℝ) ((n : ℝ) + 1)
  have hFnn : ∀ n ω, 0 ≤ F n ω := fun n ω =>
    mul_nonneg (shiftWeight_nonneg q n) (Real.rpow_nonneg (mul_nonneg hc (hWnn n ω)) q)
  
  have hgood : ∀ᵐ ω ∂μ, (∀ n : ℤ, F n ω ≤ shiftWeight q n * K) ∧
      (c * ∫ t : ℝ, lineDivSqOf σ G N ω t) ^ q ≤ 8 * ∑' n : ℤ, F n ω := by
    filter_upwards [hae] with ω hω
    refine ⟨fun n => ?_, rpow_line_leOf σ hσ hω.1 hω.2 hc hq0'' hq1⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hc (hWnn n ω))
        (mul_le_mul_of_nonneg_left (window_leOf σ hω.1 hω.2 (n : ℝ)) hc) hq0'.le)
      (shiftWeight_nonneg q n)
  
  have hFmeas : ∀ n : ℤ, AEStronglyMeasurable (F n) μ := fun n =>
    (((Real.continuous_rpow_const hq0'.le).comp_aestronglyMeasurable
      ((hWmeas n).const_mul c)).const_mul (shiftWeight q n))
  have hFint : ∀ n : ℤ, Integrable (F n) μ := by
    intro n
    refine (memLp_top_of_bound (hFmeas n) (shiftWeight q n * K) ?_).integrable le_top
    filter_upwards [hgood] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnn n ω)]
    exact hω.1 n
  
  have hFle : ∀ n : ℤ, ∫ ω, F n ω ∂μ
      ≤ shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4) * S := by
    intro n
    rw [hFdef]
    simp only
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hS n) (shiftWeight_nonneg q n)
  
  have hLnn : ∀ ω, 0 ≤ (c * ∫ t : ℝ, lineDivSqOf σ G N ω t) ^ q := fun ω =>
    Real.rpow_nonneg
      (mul_nonneg hc (integral_nonneg fun t => by unfold lineDivSqOf; positivity)) q
  have hLmeas' : AEStronglyMeasurable (fun ω => (c * ∫ t : ℝ, lineDivSqOf σ G N ω t) ^ q) μ :=
    (Real.continuous_rpow_const hq0'.le).comp_aestronglyMeasurable (hLmeas.const_mul c)
  have hLbd : ∀ᵐ ω ∂μ,
      ‖(c * ∫ t : ℝ, lineDivSqOf σ G N ω t) ^ q‖ ≤ 8 * (∑' n : ℤ, shiftWeight q n) * K := by
    filter_upwards [hgood] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hLnn ω), mul_assoc]
    refine le_trans hω.2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← tsum_mul_right]
    exact (Summable.of_nonneg_of_le (fun n => hFnn n ω) hω.1
      (hwq.mul_right K)).tsum_le_tsum hω.1 (hwq.mul_right K)
  have hLint : Integrable (fun ω => (c * ∫ t : ℝ, lineDivSqOf σ G N ω t) ^ q) μ :=
    (memLp_top_of_bound hLmeas' _ hLbd).integrable le_top
  
  rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg (by norm_num) (tsum_nonneg hwnn')) hS0),
    ofReal_integral_eq_lintegral_ofReal hLint (Filter.Eventually.of_forall hLnn)]
  calc ∫⁻ ω, ENNReal.ofReal ((c * ∫ t : ℝ, lineDivSqOf σ G N ω t) ^ q) ∂μ
      ≤ ∫⁻ ω, 8 * ∑' n : ℤ, ENNReal.ofReal (F n ω) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgood] with ω hω
        refine le_trans (ENNReal.ofReal_le_ofReal hω.2) ?_
        rw [ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_tsum_of_nonneg (fun n => hFnn n ω)
            (Summable.of_nonneg_of_le (fun n => hFnn n ω) hω.1 (hwq.mul_right K))]
        norm_num
    _ = 8 * ∑' n : ℤ, ∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_tsum (f := fun (n : ℤ) (ω : Ω) => ENNReal.ofReal (F n ω))
            (fun n =>
              ENNReal.measurable_ofReal.comp_aemeasurable (hFmeas n).aemeasurable)]
    _ ≤ 8 * ∑' n : ℤ, ENNReal.ofReal
          (shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4) * S) := by
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun n => ?_) _
        rw [← ofReal_integral_eq_lintegral_ofReal (hFint n)
          (Filter.Eventually.of_forall fun ω => hFnn n ω)]
        exact ENNReal.ofReal_le_ofReal (hFle n)
    _ = ENNReal.ofReal
          (8 * (∑' n : ℤ, shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4)) * S) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun n => mul_nonneg (hwnn' n) hS0) (hwq'.mul_right S),
          tsum_mul_right,
          show (8 : ℝ) * (∑' n : ℤ, shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4)) * S
            = 8 * ((∑' n : ℤ, shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4)) * S)
            from by ring,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
        norm_num

omit [MeasurableSpace Ω] in

lemma integral_lineDivSqOf_le {F : Ω → ArithmeticFunction ℂ} {N : ℕ} {ω : Ω} {C : ℝ}
    (hσ : 1 / 2 ≤ σ)
    (hmeas : Measurable fun t : ℝ =>
      randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω)
    (hbd : ∀ t : ℝ, ‖randomEulerProduct F N ((σ : ℂ) + (t : ℂ) * Complex.I) ω‖ ≤ C) :
    (∫ t : ℝ, lineDivSqOf σ F N ω t) ≤ 8 * C ^ 2 * ∑' n : ℤ, shiftWeight 1 n := by
  have hw1 : Summable (shiftWeight (1 : ℝ)) := summable_shiftWeight (by norm_num)
  have hIsum : HasSum (fun n : ℤ => ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1),
      lineDivSqOf σ F N ω t) (∫ t : ℝ, lineDivSqOf σ F N ω t) :=
    hasSum_integral_Ioc (integrable_lineDivSqOf σ hσ hmeas hbd)
  have hMnn : ∀ n : ℤ, 0 ≤ 8 / (1 + (n : ℝ) ^ 2)
      * (∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSqOf σ F N ω t) :=
    fun n => mul_nonneg (by positivity) (integral_lineSqOf_nonneg σ (n : ℝ) ((n : ℝ) + 1))
  have hterm : ∀ n : ℤ, 8 / (1 + (n : ℝ) ^ 2)
      * (∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSqOf σ F N ω t)
      ≤ 8 * C ^ 2 * shiftWeight 1 n := by
    intro n
    rw [eight_div_eq]
    calc 8 * shiftWeight 1 n * (∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSqOf σ F N ω t)
        ≤ 8 * shiftWeight 1 n * C ^ 2 :=
          mul_le_mul_of_nonneg_left (window_leOf σ hmeas hbd (n : ℝ))
            (mul_nonneg (by norm_num) (shiftWeight_nonneg 1 n))
      _ = 8 * C ^ 2 * shiftWeight 1 n := by ring
  have hMsum : Summable fun n : ℤ => 8 / (1 + (n : ℝ) ^ 2)
      * (∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1), lineSqOf σ F N ω t) :=
    Summable.of_nonneg_of_le hMnn hterm (hw1.mul_left (8 * C ^ 2))
  rw [← hIsum.tsum_eq, ← tsum_mul_left]
  refine le_trans (hIsum.summable.tsum_le_tsum
    (fun n => window_boundOf σ hσ hmeas hbd n) hMsum) ?_
  exact hMsum.tsum_le_tsum hterm (hw1.mul_left (8 * C ^ 2))

omit [MeasurableSpace Ω] in

lemma integral_lineDivSq_le {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (hσ : 1 / 2 ≤ σ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    (∫ t : ℝ, lineDivSq σ X N ω t)
      ≤ 8 * eulerBound N ^ 2 * ∑' n : ℤ, shiftWeight 1 n :=
  integral_lineDivSqOf_le σ hσ (measurable_randomEulerProduct_compMult_line σ hσ hω)
    (fun t => norm_randomEulerProduct_le hω (by simpa using hσ))

omit [MeasurableSpace Ω] in

lemma unitFunctional_eq {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (hσ : 1 / 2 ≤ σ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    unitFunctional σ N (fun p : Nat.Primes => X (p : ℕ) ω)
      = ∫ h in Set.Ioc (0 : ℝ) 1, lineSq σ X N ω h := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hre : 1 / 2 ≤ ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ
  simp only [lineSq]
  rw [eulerClosed_eq_randomEulerProduct (X := X) (by linarith) hω]

omit [MeasurableSpace Ω] in

lemma integral_unit_le {X : ℕ → Ω → ℂ} {N : ℕ} {ω : Ω} (hσ : 1 / 2 ≤ σ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖X p ω‖ ≤ 1) :
    (∫ h in Set.Ioc (0 : ℝ) 1, lineSq σ X N ω h) ≤ eulerBound N ^ 2 := by
  simpa using window_le σ hσ hω (0 : ℝ)

end RMF
end HarperUnit30

/- Source: RMF.EulerProduct.Moments -/
section HarperUnit31
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

lemma integral_norm_one_add_mul_sq_of_centered {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hid : Integrable (fun z : ℂ => z) ν) (hsq : Integrable (fun z : ℂ => ‖z‖ ^ 2) ν)
    (hcent : (∫ z, z ∂ν) = 0) (hvar : (∫ z, ‖z‖ ^ 2 ∂ν) = 1) (w : ℂ) :
    (∫ z, ‖1 + z * w‖ ^ 2 ∂ν) = 1 + ‖w‖ ^ 2 := by
  have hexp : ∀ z : ℂ, ‖1 + z * w‖ ^ 2 = 1 + 2 * (z * w).re + ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    intro z
    have h2 : ‖z‖ ^ 2 * ‖w‖ ^ 2 = Complex.normSq z * Complex.normSq w := by
      rw [Complex.sq_norm, Complex.sq_norm]
    rw [Complex.sq_norm, h2, ← Complex.normSq_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hre : Integrable (fun z : ℂ => (z * w).re) ν := (hid.mul_const w).re
  have hcross : (∫ z, (z * w).re ∂ν) = 0 := by
    have h : (∫ z, (z * w).re ∂ν) = (∫ z, z * w ∂ν).re := integral_re (hid.mul_const w)
    rw [h, integral_mul_const, hcent]
    simp
  have hi1 : Integrable (fun z : ℂ => 1 + 2 * (z * w).re) ν :=
    (integrable_const (1 : ℝ)).add (hre.const_mul 2)
  have hi2 : Integrable (fun z : ℂ => ‖z‖ ^ 2 * ‖w‖ ^ 2) ν := hsq.mul_const _
  calc (∫ z, ‖1 + z * w‖ ^ 2 ∂ν)
      = ∫ z, (1 + 2 * (z * w).re + ‖z‖ ^ 2 * ‖w‖ ^ 2) ∂ν := by simp_rw [hexp]
    _ = (∫ z, (1 + 2 * (z * w).re) ∂ν) + ∫ z, ‖z‖ ^ 2 * ‖w‖ ^ 2 ∂ν := integral_add hi1 hi2
    _ = ((∫ _z : ℂ, (1 : ℝ) ∂ν) + ∫ z, 2 * (z * w).re ∂ν)
          + ∫ z, ‖z‖ ^ 2 * ‖w‖ ^ 2 ∂ν := by
        rw [integral_add (integrable_const (1 : ℝ)) (hre.const_mul 2)]
    _ = 1 + ‖w‖ ^ 2 := by
        rw [integral_const_mul, hcross, integral_mul_const, hvar, integral_const]
        simp

lemma integrable_rademacherLaw {E : Type*} [NormedAddCommGroup E]
    (f : ℂ → E) : Integrable f rademacherLaw := by
  rw [rademacherLaw]
  refine (integrable_smul_measure (by simp) (by simp)).2 ?_
  exact integrable_add_measure.2 ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩

lemma integral_id_rademacherLaw : (∫ z, z ∂rademacherLaw) = 0 := by
  rw [rademacherLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp

lemma integral_norm_sq_rademacherLaw : (∫ z, ‖z‖ ^ 2 ∂rademacherLaw) = 1 := by
  rw [rademacherLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp
  norm_num

lemma integral_norm_one_add_mul_sq_rademacherLaw (w : ℂ) :
    (∫ z, ‖1 + z * w‖ ^ 2 ∂rademacherLaw) = 1 + ‖w‖ ^ 2 :=
  integral_norm_one_add_mul_sq_of_centered (integrable_rademacherLaw _)
    (integrable_rademacherLaw _) integral_id_rademacherLaw integral_norm_sq_rademacherLaw w

theorem IsRademacherRMF.integral_norm_randomEulerProduct_sq {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y : ℕ) (s : ℂ) :
    (∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ)
      = ∏ p ∈ Nat.primesBelow y, (1 + ‖(p : ℂ) ^ (-s)‖ ^ 2) := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hpt : ∀ ω : Ω,
      ‖randomEulerProduct (fun ω => squarefreeExtension fun p => X p ω) y s ω‖ ^ 2
        = ∏ p ∈ Nat.primesBelow y, ‖1 + X p ω * (p : ℂ) ^ (-s)‖ ^ 2 := by
    intro ω
    rw [randomEulerProduct, eulerProduct_squarefreeExtension, norm_prod, ← Finset.prod_pow]
  simp_rw [hpt]
  rw [hX.integral_prod (fun _ hp => Nat.prime_of_mem_primesBelow hp)
    (fun p z => ‖1 + z * (p : ℂ) ^ (-s)‖ ^ 2) fun _ _ => by fun_prop (disch := assumption)]
  exact Finset.prod_congr rfl fun p _ => integral_norm_one_add_mul_sq_rademacherLaw _

theorem IsRademacherRMF.integral_norm_randomEulerProduct_sq' {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y : ℕ) (s : ℂ) :
    (∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ)
      = ∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-2 * s.re)) := by
  rw [hf.integral_norm_randomEulerProduct_sq y s]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : 0 < p := (Nat.prime_of_mem_primesBelow hp).pos
  rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by positivity)]
  ring_nf

lemma integrable_pow_mul_conj_steinhausLaw (j k : ℕ) :
    Integrable (fun z : ℂ => z ^ j * (starRingEnd ℂ) (z ^ k)) steinhausLaw := by
  have hb : ∀ᵐ z ∂steinhausLaw, ‖z ^ j * (starRingEnd ℂ) (z ^ k)‖ ≤ 1 := by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    rw [norm_mul, norm_pow, Complex.norm_conj, norm_pow, hz]
    simp
  exact (memLp_top_of_bound (by fun_prop) 1 hb).integrable le_top

lemma integral_geom_sum_mul_conj_steinhausLaw (w₁ w₂ : ℂ) (n : ℕ) :
    (∫ z, (∑ j ∈ Finset.range n, (z * w₁) ^ j)
        * (starRingEnd ℂ) (∑ k ∈ Finset.range n, (z * w₂) ^ k) ∂steinhausLaw)
      = ∑ k ∈ Finset.range n, (w₁ * (starRingEnd ℂ) w₂) ^ k := by
  have hpt : ∀ z : ℂ, (∑ j ∈ Finset.range n, (z * w₁) ^ j)
      * (starRingEnd ℂ) (∑ k ∈ Finset.range n, (z * w₂) ^ k)
      = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (w₁ ^ j * (starRingEnd ℂ) (w₂ ^ k)) * (z ^ j * (starRingEnd ℂ) (z ^ k)) := by
    intro z
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_pow, map_mul, map_pow]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    ((integrable_pow_mul_conj_steinhausLaw j k).const_mul _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k _ => ((integrable_pow_mul_conj_steinhausLaw j k).const_mul _)]
  simp_rw [integral_const_mul, integral_pow_mul_conj_steinhausLaw, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  rw [if_pos hj, map_pow, ← mul_pow]

lemma norm_geom_sum_le_steinhausLaw {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, (z * w) ^ k‖ ≤ (1 - ‖w‖)⁻¹ := by
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  calc ‖∑ k ∈ Finset.range n, (z * w) ^ k‖
      ≤ ∑ k ∈ Finset.range n, ‖(z * w) ^ k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range n, ‖w‖ ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_pow, norm_mul, hz, one_mul]
    _ ≤ (1 - ‖w‖)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hw0 hw]
        exact (summable_geometric_of_lt_one hw0 hw).sum_le_tsum _ fun _ _ => by positivity

theorem integral_inv_one_sub_mul_conj_steinhausLaw {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    (∫ z, (1 - z * w₁)⁻¹ * (starRingEnd ℂ) ((1 - z * w₂)⁻¹) ∂steinhausLaw)
      = (1 - w₁ * (starRingEnd ℂ) w₂)⁻¹ := by
  have hprod : ‖w₁ * (starRingEnd ℂ) w₂‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖w₁‖ * ‖w₂‖ ≤ ‖w₁‖ * 1 := by
          exact mul_le_mul_of_nonneg_left h₂.le (norm_nonneg w₁)
      _ < 1 := by simpa using h₁
  have hlim : Filter.Tendsto
      (fun n => ∫ z, (∑ j ∈ Finset.range n, (z * w₁) ^ j)
        * (starRingEnd ℂ) (∑ k ∈ Finset.range n, (z * w₂) ^ k) ∂steinhausLaw) Filter.atTop
      (nhds (∫ z, (1 - z * w₁)⁻¹ * (starRingEnd ℂ) ((1 - z * w₂)⁻¹) ∂steinhausLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 - ‖w₁‖)⁻¹ * (1 - ‖w₂‖)⁻¹)
      (fun n => by fun_prop) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [norm_eq_one_steinhausLaw] with z hz
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_geom_sum_le_steinhausLaw h₁ hz n)
        (norm_geom_sum_le_steinhausLaw h₂ hz n) (norm_nonneg _) (by positivity)
    · filter_upwards [norm_eq_one_steinhausLaw] with z hz
      have hz₁ : ‖z * w₁‖ < 1 := by rw [norm_mul, hz, one_mul]; exact h₁
      have hz₂ : ‖z * w₂‖ < 1 := by rw [norm_mul, hz, one_mul]; exact h₂
      exact ((hasSum_geometric_of_norm_lt_one hz₁).tendsto_sum_nat).mul
        ((Complex.continuous_conj.tendsto _).comp
          ((hasSum_geometric_of_norm_lt_one hz₂).tendsto_sum_nat))
  rw [tendsto_nhds_unique hlim ?_]
  simp_rw [integral_geom_sum_mul_conj_steinhausLaw]
  exact (hasSum_geometric_of_norm_lt_one hprod).tendsto_sum_nat

theorem integral_norm_inv_one_sub_mul_sq_steinhausLaw {w : ℂ} (hw : ‖w‖ < 1) :
    (∫ z, ‖(1 - z * w)⁻¹‖ ^ 2 ∂steinhausLaw) = (1 - ‖w‖ ^ 2)⁻¹ := by
  have hcast : ((∫ z, ‖(1 - z * w)⁻¹‖ ^ 2 ∂steinhausLaw : ℝ) : ℂ) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
    rw [← integral_complex_ofReal]
    have hpt : ∀ z : ℂ, ((‖(1 - z * w)⁻¹‖ ^ 2 : ℝ) : ℂ)
        = (1 - z * w)⁻¹ * (starRingEnd ℂ) ((1 - z * w)⁻¹) := fun z => by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp_rw [hpt]
    rw [integral_inv_one_sub_mul_conj_steinhausLaw hw hw, Complex.mul_conj', Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_one]
  exact_mod_cast hcast

theorem IsSteinhausRMF.integral_norm_randomEulerProduct_sq {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ)
      = ∏ p ∈ Nat.primesBelow y, (1 - ‖(p : ℂ) ^ (-s)‖ ^ 2)⁻¹ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hae : ∀ᵐ ω ∂μ,
      ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) y s ω‖ ^ 2
        = ∏ p ∈ Nat.primesBelow y, ‖(1 - X p ω * (p : ℂ) ^ (-s))⁻¹‖ ^ 2 := by
    filter_upwards [ae_forall_norm_le_one hX norm_le_one_steinhausLaw y] with ω hω
    rw [randomEulerProduct_compMult_eq hs hω, norm_prod, ← Finset.prod_pow]
  rw [integral_congr_ae hae,
    hX.integral_prod (fun _ hp => Nat.prime_of_mem_primesBelow hp)
      (fun p z => ‖(1 - z * (p : ℂ) ^ (-s))⁻¹‖ ^ 2) fun _ _ => by fun_prop (disch := assumption)]
  exact Finset.prod_congr rfl fun p hp =>
    integral_norm_inv_one_sub_mul_sq_steinhausLaw
      (norm_prime_cpow_neg_lt_one (Nat.prime_of_mem_primesBelow hp) hs)

theorem IsSteinhausRMF.integral_norm_randomEulerProduct_sq' {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ)
      = ∏ p ∈ Nat.primesBelow y, (1 - (p : ℝ) ^ (-2 * s.re))⁻¹ := by
  rw [hf.integral_norm_randomEulerProduct_sq y hs]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : 0 < p := (Nat.prime_of_mem_primesBelow hp).pos
  rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by positivity)]
  ring_nf

lemma aestronglyMeasurable_localIntegrand_of_norm_le {ν : Measure ℂ}
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) (r : ℝ) :
    AEStronglyMeasurable (fun z : ℂ => ‖(1 - z * w)⁻¹‖ ^ r) ν := by
  have hmax : ∀ z : ℂ, (0 : ℝ) < max ‖1 - z * w‖ (1 - ‖w‖) :=
    fun z => lt_max_of_lt_right (by linarith)
  have hc : Continuous fun z : ℂ => (max ‖1 - z * w‖ (1 - ‖w‖))⁻¹ :=
    Continuous.inv₀ ((continuous_const.sub (continuous_id.mul continuous_const)).norm.max continuous_const) fun z => (hmax z).ne'
  have hcr : Continuous fun z : ℂ => ((max ‖1 - z * w‖ (1 - ‖w‖))⁻¹) ^ r :=
    hc.rpow_const fun z => Or.inl (inv_ne_zero (hmax z).ne')
  refine hcr.aestronglyMeasurable.congr ?_
  filter_upwards [hν] with z hz
  have hzw : ‖z * w‖ ≤ ‖w‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg w, norm_nonneg z]
  have h1 : 1 - ‖w‖ ≤ ‖1 - z * w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z * w)
    rw [norm_one] at this
    linarith
  rw [max_eq_left h1, norm_inv]

theorem integral_norm_randomEulerProduct_rpow_sqfree {X : ℕ → Ω → ℂ} {ν : Measure ℂ}
    {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) (y : ℕ) (s : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => X p ω) y s ω‖ ^ r ∂μ)
      = ∏ p ∈ Nat.primesBelow y, ∫ z, ‖1 + z * (p : ℂ) ^ (-s)‖ ^ r ∂ν := by
  have hpt : ∀ ω : Ω,
      ‖randomEulerProduct (fun ω => squarefreeExtension fun p => X p ω) y s ω‖ ^ r
        = ∏ p ∈ Nat.primesBelow y, ‖1 + X p ω * (p : ℂ) ^ (-s)‖ ^ r := by
    intro ω
    rw [randomEulerProduct, eulerProduct_squarefreeExtension, norm_prod,
      Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) r]
  simp_rw [hpt]
  rw [hX.integral_prod (fun _ hp => Nat.prime_of_mem_primesBelow hp)
    (fun p z => ‖1 + z * (p : ℂ) ^ (-s)‖ ^ r) fun _ _ => by fun_prop (disch := assumption)]

lemma aestronglyMeasurable_localIntegrandAdd_of_norm_le {ν : Measure ℂ}
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) (r : ℝ) :
    AEStronglyMeasurable (fun z : ℂ => ‖1 + z * w‖ ^ r) ν := by
  have hmax : ∀ z : ℂ, (0 : ℝ) < max ‖1 + z * w‖ (1 - ‖w‖) :=
    fun z => lt_max_of_lt_right (by linarith)
  have hc : Continuous fun z : ℂ => max ‖1 + z * w‖ (1 - ‖w‖) := by fun_prop
  have hcr : Continuous fun z : ℂ => (max ‖1 + z * w‖ (1 - ‖w‖)) ^ r :=
    hc.rpow_const fun z => Or.inl (hmax z).ne'
  refine hcr.aestronglyMeasurable.congr ?_
  filter_upwards [hν] with z hz
  have hzw : ‖z * w‖ ≤ ‖w‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg w, norm_nonneg z]
  have h1 : 1 - ‖w‖ ≤ ‖1 + z * w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-(z * w))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  rw [max_eq_left h1]

theorem integral_norm_randomEulerProduct_rpow_sqfree_of_norm_le {X : ℕ → Ω → ℂ} {ν : Measure ℂ}
    {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) (r : ℝ) :
    (∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => X p ω) y s ω‖ ^ r ∂μ)
      = ∏ p ∈ Nat.primesBelow y, ∫ z, ‖1 + z * (p : ℂ) ^ (-s)‖ ^ r ∂ν := by
  have hpt : ∀ ω : Ω,
      ‖randomEulerProduct (fun ω => squarefreeExtension fun p => X p ω) y s ω‖ ^ r
        = ∏ p ∈ Nat.primesBelow y, ‖1 + X p ω * (p : ℂ) ^ (-s)‖ ^ r := by
    intro ω
    rw [randomEulerProduct, eulerProduct_squarefreeExtension, norm_prod,
      Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) r]
  simp_rw [hpt]
  rw [hX.integral_prod (fun _ hp => Nat.prime_of_mem_primesBelow hp)
    (fun p z => ‖1 + z * (p : ℂ) ^ (-s)‖ ^ r) fun p hp => ?_]
  have hp2 := Nat.prime_of_mem_primesBelow hp
  have hlt : ‖((p : ℂ)) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp2.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp2.one_lt) (by linarith)
  exact aestronglyMeasurable_localIntegrandAdd_of_norm_le hν hlt r

theorem IsRademacherRMF.integral_norm_randomEulerProduct_rpow_of_pos
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) (r : ℝ) :
    (∫ ω, ‖randomEulerProduct f y s ω‖ ^ r ∂μ)
      = ∏ p ∈ Nat.primesBelow y, ∫ z, ‖1 + z * (p : ℂ) ^ (-s)‖ ^ r ∂rademacherLaw := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  exact integral_norm_randomEulerProduct_rpow_sqfree_of_norm_le hX norm_le_one_rademacherLaw
    y hs r

lemma integrable_of_norm_le_steinhausLaw {E : Type*} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : AEStronglyMeasurable g steinhausLaw) (C : ℝ)
    (h : ∀ᵐ z ∂steinhausLaw, ‖g z‖ ≤ C) : Integrable g steinhausLaw :=
  (memLp_top_of_bound hg C h).integrable le_top

lemma ae_norm_one_sub_mul_bounds (w : ℂ) :
    ∀ᵐ z ∂steinhausLaw, 1 - ‖w‖ ≤ ‖1 - z * w‖ ∧ ‖1 - z * w‖ ≤ 1 + ‖w‖ := by
  filter_upwards [norm_eq_one_steinhausLaw] with z hz
  have hzw : ‖z * w‖ = ‖w‖ := by rw [norm_mul, hz, one_mul]
  constructor
  · have := norm_sub_norm_le (1 : ℂ) (z * w)
    rwa [norm_one, hzw] at this
  · have := norm_sub_le (1 : ℂ) (z * w)
    rwa [norm_one, hzw] at this

lemma aestronglyMeasurable_localIntegrand {w : ℂ} (hw : ‖w‖ < 1) (r : ℝ) :
    AEStronglyMeasurable (fun z : ℂ => ‖(1 - z * w)⁻¹‖ ^ r) steinhausLaw :=
  aestronglyMeasurable_localIntegrand_of_norm_le
    (by filter_upwards [norm_eq_one_steinhausLaw] with z hz using hz.le) hw r

lemma integrable_re_mul_steinhausLaw (w : ℂ) :
    Integrable (fun z : ℂ => (z * w).re) steinhausLaw :=
  integrable_of_norm_le_steinhausLaw (by fun_prop) ‖w‖ <| by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])

lemma integrable_re_mul_sq_steinhausLaw (w : ℂ) :
    Integrable (fun z : ℂ => ((z * w).re) ^ 2) steinhausLaw :=
  integrable_of_norm_le_steinhausLaw (by fun_prop) (‖w‖ ^ 2) <| by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    have h := (Complex.abs_re_le_norm (z * w)).trans_eq (by rw [norm_mul, hz, one_mul])
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2

lemma integral_re_mul_steinhausLaw (w : ℂ) : (∫ z, (z * w).re ∂steinhausLaw) = 0 := by
  have hint : Integrable (fun z : ℂ => z * w) steinhausLaw :=
    integrable_of_norm_le_steinhausLaw (by fun_prop) ‖w‖ <| by
      filter_upwards [norm_eq_one_steinhausLaw] with z hz
      rw [norm_mul, hz, one_mul]
  simp only [← RCLike.re_to_complex]
  rw [integral_re hint, integral_mul_const, integral_steinhausLaw, zero_mul]
  simp

@[simp]
lemma integral_sq_steinhausLaw : (∫ z, z ^ 2 ∂steinhausLaw) = 0 := by
  simpa using integral_pow_mul_conj_steinhausLaw 2 0

lemma re_mul_re (a b : ℂ) :
    a.re * b.re = ((a * b).re + (a * (starRingEnd ℂ) b).re) / 2 := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma sum_sum_re_mul_conj_eq_norm_sq {ι : Type*} (A : Finset ι) (q : ι → ℝ) (w : ι → ℂ) :
    (∑ a ∈ A, ∑ b ∈ A, q a * q b * (w a * (starRingEnd ℂ) (w b)).re)
      = ‖∑ a ∈ A, (q a : ℂ) * w a‖ ^ 2 := by
  have h1 : ‖∑ a ∈ A, (q a : ℂ) * w a‖ ^ 2
      = ((∑ a ∈ A, (q a : ℂ) * w a) * (starRingEnd ℂ) (∑ a ∈ A, (q a : ℂ) * w a)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h2 : (q a : ℂ) * w a * ((starRingEnd ℂ) ((q b : ℂ) * w b))
      = ((q a * q b : ℝ) : ℂ) * (w a * (starRingEnd ℂ) (w b)) := by
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [h2, Complex.re_ofReal_mul]

lemma integral_re_mul_mul_re_steinhausLaw (w₁ w₂ : ℂ) :
    (∫ z, (z * w₁).re * (z * w₂).re ∂steinhausLaw) = (w₁ * (starRingEnd ℂ) w₂).re / 2 := by
  have hsq : Integrable (fun z : ℂ => (z ^ 2 * (w₁ * w₂)).re) steinhausLaw :=
    integrable_of_norm_le_steinhausLaw (by fun_prop) (‖w₁ * w₂‖) <| by
      filter_upwards [norm_eq_one_steinhausLaw] with z hz
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_pow, hz, one_pow, one_mul]
  have hchar : (∫ z, (z ^ 2 * (w₁ * w₂)).re ∂steinhausLaw) = 0 := by
    have hint : Integrable (fun z : ℂ => z ^ 2 * (w₁ * w₂)) steinhausLaw :=
      integrable_of_norm_le_steinhausLaw (by fun_prop) (‖w₁ * w₂‖) <| by
        filter_upwards [norm_eq_one_steinhausLaw] with z hz
        rw [norm_mul, norm_pow, hz, one_pow, one_mul]
    simp only [← RCLike.re_to_complex]
    rw [integral_re hint, integral_mul_const, integral_sq_steinhausLaw, zero_mul]
    simp
  have key : (fun z : ℂ => (z * w₁).re * (z * w₂).re) =ᵐ[steinhausLaw]
      fun z => ((z ^ 2 * (w₁ * w₂)).re + (w₁ * (starRingEnd ℂ) w₂).re) / 2 := by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    rw [re_mul_re]
    congr 2
    · congr 1; ring
    · congr 1
      rw [map_mul, show z * w₁ * ((starRingEnd ℂ) z * (starRingEnd ℂ) w₂)
        = z * (starRingEnd ℂ) z * (w₁ * (starRingEnd ℂ) w₂) by ring, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hz]
      norm_num
  rw [integral_congr_ae key, integral_div, integral_add hsq (integrable_const _), hchar,
    integral_const]
  simp

lemma integral_re_mul_sq_steinhausLaw (w : ℂ) :
    (∫ z, ((z * w).re) ^ 2 ∂steinhausLaw) = ‖w‖ ^ 2 / 2 := by
  simp_rw [pow_two ((_ : ℂ) * w).re]
  rw [integral_re_mul_mul_re_steinhausLaw w w, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma integral_pow_steinhausLaw {j : ℕ} (hj : j ≠ 0) : (∫ z, z ^ j ∂steinhausLaw) = 0 := by
  simpa [hj] using integral_pow_mul_conj_steinhausLaw j 0

lemma integrable_re_pow_mul_steinhausLaw (j : ℕ) (w : ℂ) :
    Integrable (fun z : ℂ => (z ^ j * w).re) steinhausLaw :=
  integrable_of_norm_le_steinhausLaw (by fun_prop) ‖w‖ <| by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_pow, hz, one_pow, one_mul])

lemma integral_re_pow_mul_steinhausLaw {j : ℕ} (hj : j ≠ 0) (w : ℂ) :
    (∫ z, (z ^ j * w).re ∂steinhausLaw) = 0 := by
  have hint : Integrable (fun z : ℂ => z ^ j * w) steinhausLaw :=
    integrable_of_norm_le_steinhausLaw (by fun_prop) ‖w‖ <| by
      filter_upwards [norm_eq_one_steinhausLaw] with z hz
      rw [norm_mul, norm_pow, hz, one_pow, one_mul]
  simp only [← RCLike.re_to_complex]
  rw [integral_re hint, integral_mul_const, integral_pow_steinhausLaw hj, zero_mul]
  simp

lemma integrable_re_pow_mul_mul_re_pow_mul_steinhausLaw (j k : ℕ) (w₁ w₂ : ℂ) :
    Integrable (fun z : ℂ => (z ^ j * w₁).re * (z ^ k * w₂).re) steinhausLaw :=
  integrable_of_norm_le_steinhausLaw (by fun_prop) (‖w₁‖ * ‖w₂‖) <| by
    filter_upwards [norm_eq_one_steinhausLaw] with z hz
    have h₁ : |(z ^ j * w₁).re| ≤ ‖w₁‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_pow, hz, one_pow, one_mul])
    have h₂ : |(z ^ k * w₂).re| ≤ ‖w₂‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_pow, hz, one_pow, one_mul])
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)

lemma integral_re_pow_mul_mul_re_pow_mul_steinhausLaw {j k : ℕ} (hjk : j + k ≠ 0) (w₁ w₂ : ℂ) :
    (∫ z, (z ^ j * w₁).re * (z ^ k * w₂).re ∂steinhausLaw)
      = if j = k then (w₁ * (starRingEnd ℂ) w₂).re / 2 else 0 := by
  have hprod : Integrable (fun z : ℂ => (z ^ (j + k) * (w₁ * w₂)).re) steinhausLaw :=
    integrable_re_pow_mul_steinhausLaw _ _
  have hcross : Integrable (fun z : ℂ =>
      (z ^ j * (starRingEnd ℂ) (z ^ k) * (w₁ * (starRingEnd ℂ) w₂)).re) steinhausLaw :=
    integrable_of_norm_le_steinhausLaw (by fun_prop) ‖w₁ * (starRingEnd ℂ) w₂‖ <| by
      filter_upwards [norm_eq_one_steinhausLaw] with z hz
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, norm_pow, hz]
      simp
  have h2 : (∫ z, (z ^ j * (starRingEnd ℂ) (z ^ k) * (w₁ * (starRingEnd ℂ) w₂)).re ∂steinhausLaw)
      = if j = k then (w₁ * (starRingEnd ℂ) w₂).re else 0 := by
    have hint : Integrable (fun z : ℂ =>
        z ^ j * (starRingEnd ℂ) (z ^ k) * (w₁ * (starRingEnd ℂ) w₂)) steinhausLaw :=
      (integrable_pow_mul_conj_steinhausLaw j k).mul_const _
    simp only [← RCLike.re_to_complex]
    rw [integral_re hint, integral_mul_const, integral_pow_mul_conj_steinhausLaw]
    split_ifs with h <;> simp
  have key : ∀ z : ℂ, (z ^ j * w₁).re * (z ^ k * w₂).re
      = ((z ^ (j + k) * (w₁ * w₂)).re
        + (z ^ j * (starRingEnd ℂ) (z ^ k) * (w₁ * (starRingEnd ℂ) w₂)).re) / 2 := by
    intro z
    rw [re_mul_re]
    have e₁ : z ^ j * w₁ * (z ^ k * w₂) = z ^ (j + k) * (w₁ * w₂) := by rw [pow_add]; ring
    have e₂ : z ^ j * w₁ * (starRingEnd ℂ) (z ^ k * w₂)
        = z ^ j * (starRingEnd ℂ) (z ^ k) * (w₁ * (starRingEnd ℂ) w₂) := by rw [map_mul]; ring
    rw [e₁, e₂]
  simp_rw [key]
  rw [integral_div, integral_add hprod hcross, integral_re_pow_mul_steinhausLaw hjk, h2]
  split_ifs with h <;> simp

noncomputable def localTaylorTwo (w z : ℂ) : ℝ := (z * w).re + (z ^ 2 * w ^ 2).re / 2

lemma measurable_localTaylorTwo (w : ℂ) : Measurable (localTaylorTwo w) := by
  unfold localTaylorTwo
  fun_prop

lemma abs_localTaylorTwo_le {w z : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1) :
    |localTaylorTwo w z| ≤ 2 * ‖w‖ := by
  have h₁ : |(z * w).re| ≤ ‖w‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul])
  have h₂ : |(z ^ 2 * w ^ 2).re| ≤ ‖w‖ ^ 2 :=
    (Complex.abs_re_le_norm _).trans_eq (by
      rw [norm_mul, norm_pow, norm_pow, hz, one_pow, one_mul])
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg _
  have hsq : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith
  have hsplit : |localTaylorTwo w z| ≤ |(z * w).re| + |(z ^ 2 * w ^ 2).re| / 2 := by
    unfold localTaylorTwo
    calc |(z * w).re + (z ^ 2 * w ^ 2).re / 2|
        ≤ |(z * w).re| + |(z ^ 2 * w ^ 2).re / 2| := abs_add_le _ _
      _ = |(z * w).re| + |(z ^ 2 * w ^ 2).re| / 2 := by rw [abs_div]; norm_num
  linarith

lemma integrable_localTaylorTwo (w : ℂ) : Integrable (localTaylorTwo w) steinhausLaw := by
  have h₁ : Integrable (fun z : ℂ => (z * w).re) steinhausLaw := integrable_re_mul_steinhausLaw w
  have h₂ : Integrable (fun z : ℂ => (z ^ 2 * w ^ 2).re / 2) steinhausLaw :=
    (integrable_re_pow_mul_steinhausLaw 2 (w ^ 2)).div_const 2
  unfold localTaylorTwo
  exact h₁.add h₂

@[simp]
lemma integral_localTaylorTwo (w : ℂ) : (∫ z, localTaylorTwo w z ∂steinhausLaw) = 0 := by
  have h₁ : Integrable (fun z : ℂ => (z * w).re) steinhausLaw := integrable_re_mul_steinhausLaw w
  have h₂ : Integrable (fun z : ℂ => (z ^ 2 * w ^ 2).re / 2) steinhausLaw :=
    (integrable_re_pow_mul_steinhausLaw 2 (w ^ 2)).div_const 2
  unfold localTaylorTwo
  rw [integral_add h₁ h₂, integral_re_mul_steinhausLaw, integral_div,
    integral_re_pow_mul_steinhausLaw two_ne_zero]
  norm_num

lemma localTaylorTwo_mul_expand (w₁ w₂ z : ℂ) :
    localTaylorTwo w₁ z * localTaylorTwo w₂ z
      = (z ^ 1 * w₁).re * (z ^ 1 * w₂).re + (z ^ 1 * w₁).re * (z ^ 2 * w₂ ^ 2).re / 2
        + (z ^ 2 * w₁ ^ 2).re * (z ^ 1 * w₂).re / 2
        + (z ^ 2 * w₁ ^ 2).re * (z ^ 2 * w₂ ^ 2).re / 4 := by
  unfold localTaylorTwo
  rw [pow_one]
  ring

lemma integrable_localTaylorTwo_mul (w₁ w₂ : ℂ) :
    Integrable (fun z : ℂ => localTaylorTwo w₁ z * localTaylorTwo w₂ z) steinhausLaw := by
  have i11 := integrable_re_pow_mul_mul_re_pow_mul_steinhausLaw 1 1 w₁ w₂
  have i12 := (integrable_re_pow_mul_mul_re_pow_mul_steinhausLaw 1 2 w₁ (w₂ ^ 2)).div_const 2
  have i21 := (integrable_re_pow_mul_mul_re_pow_mul_steinhausLaw 2 1 (w₁ ^ 2) w₂).div_const 2
  have i22 := (integrable_re_pow_mul_mul_re_pow_mul_steinhausLaw 2 2 (w₁ ^ 2) (w₂ ^ 2)).div_const 4
  have j1 : Integrable (fun z : ℂ => (z ^ 1 * w₁).re * (z ^ 1 * w₂).re
      + (z ^ 1 * w₁).re * (z ^ 2 * w₂ ^ 2).re / 2) steinhausLaw := i11.add i12
  have j2 : Integrable (fun z : ℂ => (z ^ 1 * w₁).re * (z ^ 1 * w₂).re
      + (z ^ 1 * w₁).re * (z ^ 2 * w₂ ^ 2).re / 2
      + (z ^ 2 * w₁ ^ 2).re * (z ^ 1 * w₂).re / 2) steinhausLaw := j1.add i21
  exact (j2.add i22).congr
    (Filter.Eventually.of_forall fun z => (localTaylorTwo_mul_expand w₁ w₂ z).symm)

lemma integral_localTaylorTwo_mul (w₁ w₂ : ℂ) :
    (∫ z, localTaylorTwo w₁ z * localTaylorTwo w₂ z ∂steinhausLaw)
      = (w₁ * (starRingEnd ℂ) w₂).re / 2
        + (w₁ ^ 2 * (starRingEnd ℂ) (w₂ ^ 2)).re / 8 := by
  have hexp := localTaylorTwo_mul_expand w₁ w₂
  have i11 := integrable_re_pow_mul_mul_re_pow_mul_steinhausLaw 1 1 w₁ w₂
  have i12 := (integrable_re_pow_mul_mul_re_pow_mul_steinhausLaw 1 2 w₁ (w₂ ^ 2)).div_const 2
  have i21 := (integrable_re_pow_mul_mul_re_pow_mul_steinhausLaw 2 1 (w₁ ^ 2) w₂).div_const 2
  have i22 := (integrable_re_pow_mul_mul_re_pow_mul_steinhausLaw 2 2 (w₁ ^ 2) (w₂ ^ 2)).div_const 4
  have e11 : (∫ z, (z ^ 1 * w₁).re * (z ^ 1 * w₂).re ∂steinhausLaw)
      = (w₁ * (starRingEnd ℂ) w₂).re / 2 := by
    rw [integral_re_pow_mul_mul_re_pow_mul_steinhausLaw (by norm_num) w₁ w₂, if_pos rfl]
  have e12 : (∫ z, (z ^ 1 * w₁).re * (z ^ 2 * w₂ ^ 2).re ∂steinhausLaw) = 0 := by
    rw [integral_re_pow_mul_mul_re_pow_mul_steinhausLaw (by norm_num) w₁ (w₂ ^ 2),
      if_neg (by norm_num)]
  have e21 : (∫ z, (z ^ 2 * w₁ ^ 2).re * (z ^ 1 * w₂).re ∂steinhausLaw) = 0 := by
    rw [integral_re_pow_mul_mul_re_pow_mul_steinhausLaw (by norm_num) (w₁ ^ 2) w₂,
      if_neg (by norm_num)]
  have e22 : (∫ z, (z ^ 2 * w₁ ^ 2).re * (z ^ 2 * w₂ ^ 2).re ∂steinhausLaw)
      = (w₁ ^ 2 * (starRingEnd ℂ) (w₂ ^ 2)).re / 2 := by
    rw [integral_re_pow_mul_mul_re_pow_mul_steinhausLaw (by norm_num) (w₁ ^ 2) (w₂ ^ 2),
      if_pos rfl]

  have j1 : Integrable (fun z : ℂ => (z ^ 1 * w₁).re * (z ^ 1 * w₂).re
      + (z ^ 1 * w₁).re * (z ^ 2 * w₂ ^ 2).re / 2) steinhausLaw := i11.add i12
  have j2 : Integrable (fun z : ℂ => (z ^ 1 * w₁).re * (z ^ 1 * w₂).re
      + (z ^ 1 * w₁).re * (z ^ 2 * w₂ ^ 2).re / 2
      + (z ^ 2 * w₁ ^ 2).re * (z ^ 1 * w₂).re / 2) steinhausLaw := j1.add i21
  simp_rw [hexp]
  rw [integral_add j2 i22, integral_add j1 i21, integral_add i11 i12, e11,
    integral_div, e12, integral_div, e21, integral_div, e22]
  ring

lemma integral_sum_smul_localTaylorTwo_sq {ι : Type*} (A : Finset ι) (q : ι → ℝ) (w : ι → ℂ) :
    (∫ z, (∑ a ∈ A, q a * localTaylorTwo (w a) z) ^ 2 ∂steinhausLaw)
      = ‖∑ a ∈ A, (q a : ℂ) * w a‖ ^ 2 / 2
        + ‖∑ a ∈ A, (q a : ℂ) * w a ^ 2‖ ^ 2 / 8 := by
  have hint : ∀ a ∈ A, ∀ b ∈ A, Integrable
      (fun z : ℂ => q a * q b * (localTaylorTwo (w a) z * localTaylorTwo (w b) z)) steinhausLaw :=
    fun a _ b _ => (integrable_localTaylorTwo_mul (w a) (w b)).const_mul _
  have hsq : ∀ z : ℂ, (∑ a ∈ A, q a * localTaylorTwo (w a) z) ^ 2
      = ∑ a ∈ A, ∑ b ∈ A, q a * q b * (localTaylorTwo (w a) z * localTaylorTwo (w b) z) := by
    intro z
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hstep : (∫ z, (∑ a ∈ A, q a * localTaylorTwo (w a) z) ^ 2 ∂steinhausLaw)
      = ∑ a ∈ A, ∑ b ∈ A, (q a * q b * (w a * (starRingEnd ℂ) (w b)).re / 2
          + q a * q b * (w a ^ 2 * (starRingEnd ℂ) (w b ^ 2)).re / 8) := by
    simp_rw [hsq]
    rw [integral_finsetSum A fun a ha => integrable_finsetSum A fun b hb => hint a ha b hb]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_finsetSum A fun b hb => hint a ha b hb]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, integral_localTaylorTwo_mul]
    ring
  rw [hstep]
  have hsplit : ∑ a ∈ A, ∑ b ∈ A, (q a * q b * (w a * (starRingEnd ℂ) (w b)).re / 2
        + q a * q b * (w a ^ 2 * (starRingEnd ℂ) (w b ^ 2)).re / 8)
      = (∑ a ∈ A, ∑ b ∈ A, q a * q b * (w a * (starRingEnd ℂ) (w b)).re) / 2
        + (∑ a ∈ A, ∑ b ∈ A, q a * q b * (w a ^ 2 * (starRingEnd ℂ) (w b ^ 2)).re) / 8 := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hsplit, sum_sum_re_mul_conj_eq_norm_sq A q w,
    sum_sum_re_mul_conj_eq_norm_sq A q fun a => w a ^ 2]

variable {X : ℕ → Ω → ℂ} {μ : Measure Ω}

lemma norm_one_sub_mul_sq_eq {z w : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - z * w‖ ^ 2 = 1 - (2 * (z * w).re - ‖w‖ ^ 2) := by
  have h1 : ‖z * w‖ = ‖w‖ := by rw [norm_mul, hz, one_mul]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
    Complex.normSq_eq_norm_sq, h1]
  simp [Complex.mul_re]
  ring

lemma norm_one_add_mul_sq_eq {z w : ℂ} (hz : ‖z‖ = 1) :
    ‖1 + z * w‖ ^ 2 = 1 + 2 * (z * w).re + ‖w‖ ^ 2 := by
  have h := norm_one_sub_mul_sq_eq (z := z) (w := -w) hz
  rw [show z * -w = -(z * w) by ring, sub_neg_eq_add, norm_neg] at h
  rw [h]
  simp [Complex.neg_re]
  ring

noncomputable def localW (w : ℂ) (z : ℂ) : ℝ := 2 * (z * w).re - ‖w‖ ^ 2

lemma integrable_localW (w : ℂ) : Integrable (localW w) steinhausLaw :=
  ((integrable_re_mul_steinhausLaw w).const_mul 2).sub (integrable_const _)

lemma integrable_localW_sq (w : ℂ) : Integrable (fun z => localW w z ^ 2) steinhausLaw := by
  have h : ∀ z : ℂ, localW w z ^ 2
      = 4 * ((z * w).re) ^ 2 - 4 * ‖w‖ ^ 2 * (z * w).re + ‖w‖ ^ 4 := by
    intro z; rw [localW]; ring
  have hA : Integrable
      (fun z : ℂ => 4 * ((z * w).re) ^ 2 - 4 * ‖w‖ ^ 2 * (z * w).re) steinhausLaw :=
    ((integrable_re_mul_sq_steinhausLaw w).const_mul 4).sub
      ((integrable_re_mul_steinhausLaw w).const_mul (4 * ‖w‖ ^ 2))
  simp_rw [h]
  exact hA.add (integrable_const _)

lemma integral_localW (w : ℂ) : (∫ z, localW w z ∂steinhausLaw) = -‖w‖ ^ 2 := by
  have hA : Integrable (fun z : ℂ => 2 * (z * w).re) steinhausLaw :=
    (integrable_re_mul_steinhausLaw w).const_mul 2
  simp_rw [localW]
  rw [integral_sub hA (integrable_const _), integral_const_mul, integral_re_mul_steinhausLaw,
    integral_const]
  simp

lemma integral_localW_sq (w : ℂ) :
    (∫ z, localW w z ^ 2 ∂steinhausLaw) = 2 * ‖w‖ ^ 2 + ‖w‖ ^ 4 := by
  have h : ∀ z : ℂ, localW w z ^ 2
      = 4 * ((z * w).re) ^ 2 - 4 * ‖w‖ ^ 2 * (z * w).re + ‖w‖ ^ 4 := by
    intro z; rw [localW]; ring
  have hA : Integrable (fun z : ℂ => 4 * ((z * w).re) ^ 2) steinhausLaw :=
    (integrable_re_mul_sq_steinhausLaw w).const_mul 4
  have hB : Integrable (fun z : ℂ => 4 * ‖w‖ ^ 2 * (z * w).re) steinhausLaw :=
    (integrable_re_mul_steinhausLaw w).const_mul (4 * ‖w‖ ^ 2)
  have hAB : Integrable
      (fun z : ℂ => 4 * ((z * w).re) ^ 2 - 4 * ‖w‖ ^ 2 * (z * w).re) steinhausLaw := hA.sub hB
  simp_rw [h]
  rw [integral_add hAB (integrable_const _), integral_sub hA hB, integral_const_mul,
    integral_const_mul, integral_re_mul_sq_steinhausLaw, integral_re_mul_steinhausLaw,
    integral_const]
  simp
  ring

lemma norm_inv_one_sub_rpow_eq (q : ℝ) {w z : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) :
    ‖(1 - z * w)⁻¹‖ ^ (2 * q) = (1 - localW w z) ^ (-q) := by
  have hsq : ‖1 - z * w‖ ^ 2 = 1 - localW w z := norm_one_sub_mul_sq_eq hz
  have hpos : (0 : ℝ) < ‖1 - z * w‖ := by
    have hzw : ‖z * w‖ = ‖w‖ := by rw [norm_mul, hz, one_mul]
    have : 1 - ‖w‖ ≤ ‖1 - z * w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (z * w)
      rwa [norm_one, hzw] at this
    linarith
  rw [← hsq, norm_inv, ← Real.rpow_natCast ‖1 - z * w‖ 2, ← Real.rpow_mul hpos.le,
    Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
  norm_num

lemma abs_neg_log_one_sub_sub_le {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |(-Real.log (1 - w)) - (w + w ^ 2 / 2)| ≤ 2 * |w| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := w) (by linarith) 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
  norm_num at h
  have habs : (0 : ℝ) ≤ |w| := abs_nonneg w
  have hden : (1 : ℝ) / 2 ≤ 1 - |w| := by linarith
  have hb : |w| ^ 3 / (1 - |w|) ≤ 2 * |w| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg habs 3]
  calc |(-Real.log (1 - w)) - (w + w ^ 2 / 2)| = |w + w ^ 2 / 2 + Real.log (1 - w)| := by
        rw [← abs_neg]; ring_nf
    _ ≤ |w| ^ 3 / (1 - |w|) := by convert h using 2
    _ ≤ 2 * |w| ^ 3 := hb

lemma abs_exp_sub_taylor_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
  have h := Real.exp_bound hu (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  calc |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 * (4 / 18) := by convert h using 2; ring
    _ ≤ |u| ^ 3 := by linarith [pow_nonneg (abs_nonneg u) 3]

lemma exists_taylor_bound_one_sub_rpow {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ C > 0, ∀ α ∈ Set.Icc (-Q) Q, ∀ w : ℝ, |w| ≤ 1 / 2 →
      |(1 - w) ^ (-α) - (1 + α * w + α * (α + 1) / 2 * w ^ 2)| ≤ C * |w| ^ 3 := by
  set c : ℝ := 1 / (2 * Q + 2) with hcdef
  have hc0 : 0 < c := by rw [hcdef]; positivity
  set B : ℝ := Real.exp Q + 1 + Q / 2 + Q * (Q + 1) / 8 with hBdef
  have hB0 : 0 < B := by rw [hBdef]; positivity
  refine ⟨B / c ^ 3 + 2 * Q + 3 * Q ^ 2 + 8 * Q ^ 3, by positivity, ?_⟩
  rintro α ⟨hαl, hαu⟩ w hw
  have hαabs : |α| ≤ Q := abs_le.mpr ⟨hαl, hαu⟩
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  have hpos : (0 : ℝ) < 1 - w := by linarith
  have habs : (0 : ℝ) ≤ |w| := abs_nonneg w
  have hcube : (0 : ℝ) ≤ |w| ^ 3 := pow_nonneg habs 3
  
  set L : ℝ := -Real.log (1 - w) with hLdef
  have hrpow : (1 - w) ^ (-α) = Real.exp (α * L) := by
    rw [Real.rpow_def_of_pos hpos, hLdef]; ring_nf
  have hLtaylor : |L - (w + w ^ 2 / 2)| ≤ 2 * |w| ^ 3 := abs_neg_log_one_sub_sub_le hw
  have hsqle : |w| ^ 2 ≤ |w| / 2 := by nlinarith [sq_abs w]
  have hcubele : |w| ^ 3 ≤ |w| ^ 2 / 2 := by nlinarith [sq_abs w]
  
  have hLabs : |L| ≤ 2 * |w| := by
    have := (abs_sub_abs_le_abs_sub L (w + w ^ 2 / 2)).trans hLtaylor
    have h1 : |w + w ^ 2 / 2| ≤ |w| + |w| ^ 2 / 2 := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_div, abs_pow, abs_two]
    linarith
  have hLw : |L - w| ≤ 3 / 2 * |w| ^ 2 := by
    have h1 : |L - w| ≤ |L - (w + w ^ 2 / 2)| + |w ^ 2 / 2| := by
      have : L - w = (L - (w + w ^ 2 / 2)) + w ^ 2 / 2 := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_div, abs_pow, abs_two] at h1
    linarith
  have hαL : |α * L| ≤ 2 * Q * |w| := by
    rw [abs_mul]
    calc |α| * |L| ≤ Q * (2 * |w|) := mul_le_mul hαabs hLabs (abs_nonneg L) hQ
      _ = 2 * Q * |w| := by ring
  by_cases hsmall : |w| ≤ c
  · 
    have hu : |α * L| ≤ 1 := by
      refine hαL.trans ?_
      have h2 : 2 * Q * c ≤ 1 := by
        rw [hcdef, mul_one_div, div_le_one (by linarith)]; linarith
      have h3 : 2 * Q * |w| ≤ 2 * Q * c := by
        exact mul_le_mul_of_nonneg_left hsmall (by positivity)
      linarith
    have hexp : |Real.exp (α * L) - (1 + α * L + (α * L) ^ 2 / 2)| ≤ |α * L| ^ 3 :=
      abs_exp_sub_taylor_le hu
    
    have hsplit : Real.exp (α * L) - (1 + α * w + α * (α + 1) / 2 * w ^ 2)
        = (Real.exp (α * L) - (1 + α * L + (α * L) ^ 2 / 2))
          + α * (L - (w + w ^ 2 / 2)) + α ^ 2 * ((L - w) * (L + w)) / 2 := by ring
    have hT1 : |α * L| ^ 3 ≤ 8 * Q ^ 3 * |w| ^ 3 := by
      calc |α * L| ^ 3 ≤ (2 * Q * |w|) ^ 3 := by gcongr
        _ = 8 * Q ^ 3 * |w| ^ 3 := by ring
    have hT2 : |α * (L - (w + w ^ 2 / 2))| ≤ 2 * Q * |w| ^ 3 := by
      rw [abs_mul]
      calc |α| * |L - (w + w ^ 2 / 2)| ≤ Q * (2 * |w| ^ 3) :=
            mul_le_mul hαabs hLtaylor (abs_nonneg _) hQ
        _ = 2 * Q * |w| ^ 3 := by ring
    have hT3 : |α ^ 2 * ((L - w) * (L + w)) / 2| ≤ 3 * Q ^ 2 * |w| ^ 3 := by
      have hsum : |L + w| ≤ 3 * |w| := (abs_add_le _ _).trans (by linarith)
      have hprod : |(L - w) * (L + w)| ≤ 3 / 2 * |w| ^ 2 * (3 * |w|) := by
        rw [abs_mul]
        exact mul_le_mul hLw hsum (abs_nonneg _) (by positivity)
      have hq2 : |α ^ 2| ≤ Q ^ 2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg α) hαabs 2
      have hQw : (0 : ℝ) ≤ Q ^ 2 * |w| ^ 3 := by positivity
      calc |α ^ 2 * ((L - w) * (L + w)) / 2|
          = |α ^ 2| * |(L - w) * (L + w)| / 2 := by rw [abs_div, abs_mul, abs_two]
        _ ≤ Q ^ 2 * (3 / 2 * |w| ^ 2 * (3 * |w|)) / 2 := by gcongr
        _ = 9 / 4 * (Q ^ 2 * |w| ^ 3) := by ring
        _ ≤ 3 * Q ^ 2 * |w| ^ 3 := by linarith
    have hC0 : (0 : ℝ) ≤ B / c ^ 3 := by positivity
    rw [hrpow, hsplit]
    calc |(Real.exp (α * L) - (1 + α * L + (α * L) ^ 2 / 2))
            + α * (L - (w + w ^ 2 / 2)) + α ^ 2 * ((L - w) * (L + w)) / 2|
        ≤ |(Real.exp (α * L) - (1 + α * L + (α * L) ^ 2 / 2)) + α * (L - (w + w ^ 2 / 2))|
            + |α ^ 2 * ((L - w) * (L + w)) / 2| := abs_add_le _ _
      _ ≤ (|Real.exp (α * L) - (1 + α * L + (α * L) ^ 2 / 2)| + |α * (L - (w + w ^ 2 / 2))|)
            + |α ^ 2 * ((L - w) * (L + w)) / 2| := by gcongr; exact abs_add_le _ _
      _ ≤ (8 * Q ^ 3 * |w| ^ 3 + 2 * Q * |w| ^ 3) + 3 * Q ^ 2 * |w| ^ 3 := by
          gcongr
          exact hexp.trans hT1
      _ = (2 * Q + 3 * Q ^ 2 + 8 * Q ^ 3) * |w| ^ 3 := by ring
      _ ≤ (B / c ^ 3 + 2 * Q + 3 * Q ^ 2 + 8 * Q ^ 3) * |w| ^ 3 := by gcongr; linarith
  · 
    rw [not_le] at hsmall
    have hL1 : |L| ≤ 1 := hLabs.trans (by linarith)
    have hexpQ : Real.exp (α * L) ≤ Real.exp Q := by
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      calc |α| * |L| ≤ Q * 1 := mul_le_mul hαabs hL1 (abs_nonneg L) hQ
        _ = Q := mul_one Q
    have hlow : |1 + α * w + α * (α + 1) / 2 * w ^ 2| ≤ 1 + Q / 2 + Q * (Q + 1) / 8 := by
      have h1 : |α * w| ≤ Q / 2 := by
        rw [abs_mul]
        calc |α| * |w| ≤ Q * (1 / 2) := mul_le_mul hαabs hw (abs_nonneg w) hQ
          _ = Q / 2 := by ring
      have h2 : |α * (α + 1) / 2 * w ^ 2| ≤ Q * (Q + 1) / 8 := by
        have hα1 : |α + 1| ≤ Q + 1 := by
          rw [abs_le]; constructor <;> linarith [abs_le.mp hαabs |>.1, abs_le.mp hαabs |>.2]
        have hww : |w| ^ 2 ≤ 1 / 4 := by nlinarith
        have hnum : |α * (α + 1)| ≤ Q * (Q + 1) := by
          rw [abs_mul]
          exact mul_le_mul hαabs hα1 (abs_nonneg _) hQ
        calc |α * (α + 1) / 2 * w ^ 2| = |α * (α + 1)| / 2 * |w| ^ 2 := by
              rw [abs_mul, abs_div, abs_two, abs_pow]
          _ ≤ Q * (Q + 1) / 2 * (1 / 4) :=
              mul_le_mul (by linarith) hww (by positivity) (by positivity)
          _ = Q * (Q + 1) / 8 := by ring
      calc |1 + α * w + α * (α + 1) / 2 * w ^ 2|
          ≤ |1 + α * w| + |α * (α + 1) / 2 * w ^ 2| := abs_add_le _ _
        _ ≤ (1 + |α * w|) + |α * (α + 1) / 2 * w ^ 2| := by
            gcongr; simpa using abs_add_le (1 : ℝ) (α * w)
        _ ≤ 1 + Q / 2 + Q * (Q + 1) / 8 := by linarith
    have hcw : c ^ 3 ≤ |w| ^ 3 := pow_le_pow_left₀ hc0.le hsmall.le 3
    have hLHS : |(1 - w) ^ (-α) - (1 + α * w + α * (α + 1) / 2 * w ^ 2)| ≤ B := by
      rw [hrpow, hBdef]
      calc |Real.exp (α * L) - (1 + α * w + α * (α + 1) / 2 * w ^ 2)|
          ≤ |Real.exp (α * L)| + |1 + α * w + α * (α + 1) / 2 * w ^ 2| :=
            abs_sub _ _
        _ ≤ Real.exp Q + (1 + Q / 2 + Q * (Q + 1) / 8) := by
            gcongr
            rw [abs_of_pos (Real.exp_pos _)]; exact hexpQ
        _ = Real.exp Q + 1 + Q / 2 + Q * (Q + 1) / 8 := by ring
    have hstep : B ≤ B / c ^ 3 * |w| ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc0 3)]
      exact mul_le_mul_of_nonneg_left hcw hB0.le
    have hrest : (0 : ℝ) ≤ (2 * Q + 3 * Q ^ 2 + 8 * Q ^ 3) * |w| ^ 3 := by positivity
    calc |(1 - w) ^ (-α) - (1 + α * w + α * (α + 1) / 2 * w ^ 2)| ≤ B := hLHS
      _ ≤ B / c ^ 3 * |w| ^ 3 := hstep
      _ ≤ (B / c ^ 3 + 2 * Q + 3 * Q ^ 2 + 8 * Q ^ 3) * |w| ^ 3 := by linarith

end RMF
end HarperUnit31
