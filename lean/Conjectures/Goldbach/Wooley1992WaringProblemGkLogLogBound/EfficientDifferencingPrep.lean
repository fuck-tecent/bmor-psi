import Mathlib
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.SmoothNumbers
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.SmoothDensity

/-!
# Preparatory Lemmas for Wooley (1992) Repeated Efficient Differencing

This module provides the four self-contained building blocks for Wooley's
repeated efficient differencing:
1. Additive character `eAdd`, orthogonality on `[0, 1]`, `smoothWeylSum`,
   `smoothMeanValue`, and dilation invariance.
2. Rankin's trick bound on `q`-friable numbers (`card_primeFactors_subset_le_rpow`):
   for `1 ≤ q ≤ P^C`, the number of `d ∈ [1, P]` whose prime factors all divide `q`
   is `≤ K * P^ε`.
3. Non-singular Hensel root bound (`card_poly_roots_nonsingular_mod_le`):
   for any `f : Polynomial ℤ` of degree `≤ d` and any `M ≥ 1`, the number of
   `a : ZMod M` with `f.eval a = 0` and `IsUnit (f.derivative.eval a)` is `≤ d ^ ω(M)`.
4. Iterated modified forward difference polynomials `wooleyPsiPoly k params`
   with non-negative coefficients, exact degree `k - params.length`, positive
   derivative for `z ≥ 1`, strict monotonicity, and terminal constant `k! * ∏ h_i`.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound

open scoped BigOperators
open MeasureTheory

/-! ## Part 1: Additive Character, Orthogonality, and Smooth Mean Values -/

/-- The additive character `e(x) = exp(2πi x)`. -/
noncomputable def eAdd (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

theorem norm_eAdd (x : ℝ) : ‖eAdd x‖ = 1 := by
  unfold eAdd
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem eAdd_add (x y : ℝ) : eAdd (x + y) = eAdd x * eAdd y := by
  unfold eAdd
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem eAdd_sub (x y : ℝ) : eAdd (x - y) = eAdd x * starRingEnd ℂ (eAdd y) := by
  unfold eAdd
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem eAdd_zero : eAdd 0 = 1 := by
  unfold eAdd; simp

theorem eAdd_int (n : ℤ) : eAdd (n : ℝ) = 1 := by
  unfold eAdd
  have h : (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem continuous_eAdd_mul (c : ℝ) : Continuous (fun α : ℝ => eAdd (α * c)) := by
  unfold eAdd
  fun_prop

/-- Orthogonality of `eAdd` over `[0, 1]`. -/
theorem integral_eAdd_int (n : ℤ) :
    (∫ α in (0 : ℝ)..1, eAdd (α * (n : ℝ))) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [eAdd_zero]
  · simp only [hn, ↓reduceIte]
    have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hn'
    have hfn : ∀ α : ℝ, eAdd (α * (n : ℝ)) =
        Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (α : ℂ)) := by
      intro α; unfold eAdd; congr 1; push_cast; ring
    simp_rw [hfn]
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ =>
            Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (t : ℂ)) /
              (2 * Real.pi * Complex.I * (n : ℂ)))
          (Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (α : ℂ))) α := by
      intro α _
      have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (n : ℂ)) * (t : ℂ))
          (2 * Real.pi * Complex.I * (n : ℂ)) α := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul
          (2 * Real.pi * Complex.I * (n : ℂ))
      have h2 := h1.cexp
      have h3 := h2.div_const (2 * Real.pi * Complex.I * (n : ℂ))
      simpa [mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable
        (fun α : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (α : ℂ)))
        volume (0 : ℝ) 1 := by
      exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (1 : ℂ)) = 1 := by
      have h : (2 * Real.pi * Complex.I * (n : ℂ)) * (1 : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp1, sub_self]

/-- Helper: interval integral of a finite sum. -/
private lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hsum_int : ∀ u : Finset ι, (∀ j ∈ u, IntervalIntegrable (f j) volume a b) →
      IntervalIntegrable (fun x => ∑ j ∈ u, f j x) volume a b := by
    intro u
    induction u using Finset.induction with
    | empty => intro _; simp
    | insert j v hj ihv =>
      intro hv
      simp_rw [Finset.sum_insert hj]
      exact (hv j (Finset.mem_insert_self j v)).add
        (ihv (fun l hl => hv l (Finset.mem_insert_of_mem hl)))
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    have hf_i : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have hf_t : ∀ j ∈ t, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hf_i (hsum_int t hf_t), ih hf_t]

/-- General orthogonality for `∫₀¹ F(α) * conj(G(α)) dα` where `F, G` are finite
exponential sums with integer phases. -/
theorem integral_mul_conj_expSum {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (φ : ι → ℤ) (ψ : κ → ℤ) :
    (∫ α in (0 : ℝ)..1,
      (∑ x ∈ S, eAdd (α * (φ x : ℝ))) *
        starRingEnd ℂ (∑ y ∈ T, eAdd (α * (ψ y : ℝ)))) =
      (((S ×ˢ T).filter (fun p => φ p.1 = ψ p.2)).card : ℂ) := by
  have hexpand : ∀ α : ℝ,
      (∑ x ∈ S, eAdd (α * (φ x : ℝ))) *
        starRingEnd ℂ (∑ y ∈ T, eAdd (α * (ψ y : ℝ))) =
      ∑ p ∈ S ×ˢ T, eAdd (α * ((φ p.1 - ψ p.2 : ℤ) : ℝ)) := by
    intro α
    rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [← eAdd_sub]
    congr 1; push_cast; ring
  simp_rw [hexpand]
  rw [intervalIntegral_finset_sum]
  · simp_rw [integral_eAdd_int]
    simp only [sub_eq_zero]
    rw [Finset.sum_boole]
  · intro p _
    exact (continuous_eAdd_mul _).intervalIntegrable 0 1

/-- Real-valued version of `integral_mul_conj_expSum` for `‖F(α)‖^2`. -/
theorem integral_norm_sq_expSum {ι : Type*} (S : Finset ι) (φ : ι → ℤ) :
    (∫ α in (0 : ℝ)..1, ‖∑ x ∈ S, eAdd (α * (φ x : ℝ))‖ ^ 2) =
      (((S ×ˢ S).filter (fun p => φ p.1 = φ p.2)).card : ℝ) := by
  have h1 : ∀ α : ℝ,
      ((‖∑ x ∈ S, eAdd (α * (φ x : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      (∑ x ∈ S, eAdd (α * (φ x : ℝ))) *
        starRingEnd ℂ (∑ y ∈ S, eAdd (α * (φ y : ℝ))) := by
    intro α
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ((∫ α in (0 : ℝ)..1, ‖∑ x ∈ S, eAdd (α * (φ x : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ∫ α in (0 : ℝ)..1, ((‖∑ x ∈ S, eAdd (α * (φ x : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
    exact (intervalIntegral.integral_ofReal).symm
  have h3 := integral_mul_conj_expSum S S φ φ
  simp_rw [← h1] at h3
  rw [← h2] at h3
  exact_mod_cast h3

/-- Smooth Weyl exponential sum `f(α; P, R) = ∑_{n ∈ A(P, R)} e(α n^k)`. -/
noncomputable def smoothWeylSum (k P R : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ smoothSet P R, eAdd (α * ((n ^ k : ℕ) : ℝ))

private lemma continuous_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem continuous_smoothWeylSum (k P R : ℕ) : Continuous (smoothWeylSum k P R) := by
  unfold smoothWeylSum
  exact continuous_finset_sum_complex (smoothSet P R)
    (fun n α => eAdd (α * ((n ^ k : ℕ) : ℝ))) (fun n _ => continuous_eAdd_mul _)

theorem norm_smoothWeylSum_le (k P R : ℕ) (α : ℝ) :
    ‖smoothWeylSum k P R α‖ ≤ ((smoothSet P R).card : ℝ) := by
  unfold smoothWeylSum
  calc ‖∑ n ∈ smoothSet P R, eAdd (α * ((n ^ k : ℕ) : ℝ))‖
      ≤ ∑ n ∈ smoothSet P R, ‖eAdd (α * ((n ^ k : ℕ) : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _n ∈ smoothSet P R, (1 : ℝ) := by simp_rw [norm_eAdd]
    _ = ((smoothSet P R).card : ℝ) := by simp

theorem norm_smoothWeylSum_le_P (k P R : ℕ) (α : ℝ) :
    ‖smoothWeylSum k P R α‖ ≤ (P : ℝ) := by
  calc ‖smoothWeylSum k P R α‖ ≤ ((smoothSet P R).card : ℝ) := norm_smoothWeylSum_le k P R α
    _ ≤ (P : ℝ) := by
      have hsub : smoothSet P R ⊆ Finset.Icc 1 P := fun n hn => by
        rw [mem_smoothSet] at hn
        exact Finset.mem_Icc.mpr ⟨hn.1, hn.2.1⟩
      have hcard : (smoothSet P R).card ≤ P := by
        calc (smoothSet P R).card ≤ (Finset.Icc 1 P).card := Finset.card_le_card hsub
          _ = P := by simp
      exact_mod_cast hcard

/-- The `2s`-th moment `S_s(k; P, R) = ∫₀¹ |f(α; P, R)|^{2s} dα`. -/
noncomputable def smoothMeanValue (k s P R : ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1, ‖smoothWeylSum k P R α‖ ^ (2 * s)

theorem smoothMeanValue_nonneg (k s P R : ℕ) : 0 ≤ smoothMeanValue k s P R := by
  unfold smoothMeanValue
  exact intervalIntegral.integral_nonneg (by norm_num) (fun α _ => by positivity)

theorem smoothMeanValue_le_pow (k s P R : ℕ) :
    smoothMeanValue k s P R ≤ (P : ℝ) ^ (2 * s) := by
  unfold smoothMeanValue
  have h1 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖smoothWeylSum k P R α‖ ^ (2 * s) ≤ (P : ℝ) ^ (2 * s) := by
    intro α _
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_smoothWeylSum_le_P k P R α) (2 * s)
  have hint : IntervalIntegrable (fun α => ‖smoothWeylSum k P R α‖ ^ (2 * s)) volume (0 : ℝ) 1 :=
    ((continuous_smoothWeylSum k P R).norm.pow _).intervalIntegrable 0 1
  calc ∫ α in (0 : ℝ)..1, ‖smoothWeylSum k P R α‖ ^ (2 * s)
      ≤ ∫ _α in (0 : ℝ)..1, (P : ℝ) ^ (2 * s) :=
        intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const h1
    _ = (P : ℝ) ^ (2 * s) := by simp

/-- Power of a finite exponential sum is a finite exponential sum over tuples. -/
theorem smoothWeylSum_pow (k s P R : ℕ) (α : ℝ) :
    (smoothWeylSum k P R α) ^ s =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s => smoothSet P R),
        eAdd (α * ((∑ i : Fin s, (x i) ^ k : ℕ) : ℝ)) := by
  unfold smoothWeylSum
  have h1 : (∑ n ∈ smoothSet P R, eAdd (α * ((n ^ k : ℕ) : ℝ))) ^ s =
      ∏ _i : Fin s, ∑ n ∈ smoothSet P R, eAdd (α * ((n ^ k : ℕ) : ℝ)) := by
    simp
  rw [h1, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  have hprod : ∀ (S : Finset (Fin s)) (g : Fin s → ℕ),
      ∏ i ∈ S, eAdd (α * (g i : ℝ)) = eAdd (α * ((∑ i ∈ S, g i : ℕ) : ℝ)) := by
    intro S g
    induction S using Finset.cons_induction with
    | empty => simp [eAdd_zero]
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, ← eAdd_add]
      congr 1; push_cast; ring
  exact hprod Finset.univ (fun i => (x i) ^ k)

/-- `smoothMeanValue k s P R` equals the number of solutions to
`x_1^k + ... + x_s^k = y_1^k + ... + y_s^k` in `smoothSet P R`. -/
theorem smoothMeanValue_eq_card (k s P R : ℕ) :
    smoothMeanValue k s P R =
      ((((Fintype.piFinset (fun _ : Fin s => smoothSet P R)) ×ˢ
          (Fintype.piFinset (fun _ : Fin s => smoothSet P R))).filter
        (fun p => (∑ i : Fin s, (p.1 i) ^ k : ℤ) = (∑ i : Fin s, (p.2 i) ^ k : ℤ))).card : ℝ) := by
  unfold smoothMeanValue
  let S := Fintype.piFinset (fun _ : Fin s => smoothSet P R)
  let φ : (Fin s → ℕ) → ℤ := fun x => (∑ i : Fin s, (x i) ^ k : ℤ)
  have h1 : ∀ α : ℝ,
      ‖smoothWeylSum k P R α‖ ^ (2 * s) =
      ‖∑ x ∈ S, eAdd (α * (φ x : ℝ))‖ ^ 2 := by
    intro α
    have h2 : (smoothWeylSum k P R α) ^ s = ∑ x ∈ S, eAdd (α * (φ x : ℝ)) := by
      rw [smoothWeylSum_pow]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [φ]
      congr 1
      simp only [Nat.cast_sum, Int.cast_sum, Nat.cast_pow, Int.cast_pow, Int.cast_natCast]
    rw [mul_comm 2 s, pow_mul, ← norm_pow, h2]
  simp_rw [h1]
  exact integral_norm_sq_expSum S φ

/-- Dilation invariance: `∫₀¹ |f(α d; P, R)|^{2s} dα = S_s(k; P, R)` for any `d ≥ 1`. -/
theorem integral_norm_smoothWeylSum_dilate (k s P R d : ℕ) (hd : 1 ≤ d) :
    (∫ α in (0 : ℝ)..1, ‖smoothWeylSum k P R (α * (d : ℝ))‖ ^ (2 * s)) =
      smoothMeanValue k s P R := by
  have h1 : ∀ α : ℝ,
      ‖smoothWeylSum k P R (α * (d : ℝ))‖ ^ (2 * s) =
      ‖(smoothWeylSum k P R (α * (d : ℝ))) ^ s‖ ^ 2 := by
    intro α; rw [mul_comm 2 s, pow_mul, ← norm_pow]
  simp_rw [h1, smoothWeylSum_pow]
  have h2 : ∀ α : ℝ,
      (∑ x ∈ Fintype.piFinset (fun _ : Fin s => smoothSet P R),
        eAdd (α * (d : ℝ) * ((∑ i : Fin s, (x i) ^ k : ℕ) : ℝ))) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s => smoothSet P R),
        eAdd (α * (((d : ℤ) * (∑ i : Fin s, (x i) ^ k : ℤ) : ℤ) : ℝ)) := by
    intro α
    refine Finset.sum_congr rfl ?_
    intro x _
    congr 1; push_cast; ring
  simp_rw [h2]
  rw [integral_norm_sq_expSum, smoothMeanValue_eq_card]
  congr 2
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have hd0 : (d : ℤ) ≠ 0 := by omega
  exact mul_right_inj' hd0

/-- Monotonicity of `smoothMeanValue` in `P`. -/
theorem smoothMeanValue_mono_P {k s P₁ P₂ R : ℕ} (hP : P₁ ≤ P₂) :
    smoothMeanValue k s P₁ R ≤ smoothMeanValue k s P₂ R := by
  rw [smoothMeanValue_eq_card, smoothMeanValue_eq_card]
  exact_mod_cast Finset.card_le_card (by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    exact ⟨⟨fun i => smoothSet_mono_left hP (hp.1.1 i),
            fun i => smoothSet_mono_left hP (hp.1.2 i)⟩, hp.2⟩)

/-- `1 ≤ smoothMeanValue k s P R` whenever `1 ≤ P`. -/
theorem one_le_smoothMeanValue {k s P R : ℕ} (hP : 1 ≤ P) :
    (1 : ℝ) ≤ smoothMeanValue k s P R := by
  rw [smoothMeanValue_eq_card]
  have hmem : ((fun _ : Fin s => 1), (fun _ : Fin s => 1)) ∈
      ((Fintype.piFinset (fun _ : Fin s => smoothSet P R)) ×ˢ
        (Fintype.piFinset (fun _ : Fin s => smoothSet P R))).filter
        (fun p => (∑ i : Fin s, (p.1 i) ^ k : ℤ) = (∑ i : Fin s, (p.2 i) ^ k : ℤ)) := by
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨⟨fun _ => one_mem_smoothSet hP, fun _ => one_mem_smoothSet hP⟩, trivial⟩
  have hpos : 1 ≤ (((Fintype.piFinset (fun _ : Fin s => smoothSet P R)) ×ˢ
      (Fintype.piFinset (fun _ : Fin s => smoothSet P R))).filter
      (fun p => (∑ i : Fin s, (p.1 i) ^ k : ℤ) = (∑ i : Fin s, (p.2 i) ^ k : ℤ))).card :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  exact_mod_cast hpos

/-! ## Part 2: Rankin's Trick for `q`-Friable Numbers -/

/-- The set of `d ∈ [1, P]` whose prime factors all divide `q`. -/
noncomputable def qFriableSet (P q : ℕ) : Finset ℕ :=
  letI := Classical.decPred (fun d : ℕ => ∀ p, p.Prime → p ∣ d → p ∣ q)
  (Finset.Icc 1 P).filter (fun d => ∀ p, p.Prime → p ∣ d → p ∣ q)

private lemma mem_qFriableSet {P q d : ℕ} :
    d ∈ qFriableSet P q ↔ 1 ≤ d ∧ d ≤ P ∧ ∀ p, p.Prime → p ∣ d → p ∣ q := by
  classical
  simp [qFriableSet, and_assoc]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hle_a : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hle_t : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hle_a hle_t hft (le_trans hfa hle_a)

private lemma finset_prod_le_prod_of_subset_real {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  have h1 : ∏ i ∈ t, f i = (∏ i ∈ s, f i) * (∏ i ∈ t \ s, f i) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hst]
  rw [h1]
  have hs0 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => le_trans zero_le_one (hf1 i (hst hi)))
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := by
    calc (1 : ℝ) = ∏ _i ∈ t \ s, (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ t \ s, f i := finset_prod_le_prod_real (t \ s) _ _
          (fun _ _ => zero_le_one) (fun i hi => hf1 i (Finset.sdiff_subset hi))
  nlinarith

/-- Helper: every `d ∈ qFriableSet P q` is a product of prime powers over `q.primeFactors`
with exponents `≤ Nat.log 2 P`. -/
private lemma qFriable_sum_rpow_le (P q : ℕ) (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    ∑ d ∈ qFriableSet P q, ((d : ℝ) ^ (-δ)) ≤
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-δ))⁻¹ := by
  set E := Nat.log 2 P
  set T := (Finset.univ : Finset (q.primeFactors → Fin (E + 1)))
  have hinj : ∀ d ∈ qFriableSet P q,
      ∃ e ∈ T, (∏ p : q.primeFactors, (p : ℕ) ^ ((e p : ℕ))) = d := by
    intro d hd
    rw [mem_qFriableSet] at hd
    have hd0 : d ≠ 0 := by omega
    have hexp : ∀ p : q.primeFactors, d.factorization p < E + 1 := by
      intro p
      have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
      have h2le : 2 ≤ (p : ℕ) := hp.two_le
      have hpow : (p : ℕ) ^ (d.factorization p) ≤ d :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)
      have h2pow : 2 ^ (d.factorization p) ≤ P :=
        le_trans (le_trans (Nat.pow_le_pow_left h2le _) hpow) hd.2.1
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by omega) h2pow)
    refine ⟨fun p => ⟨d.factorization p, hexp p⟩, Finset.mem_univ _, ?_⟩
    have hsub : d.primeFactors ⊆ q.primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, hd.2.2 p hp.1 hp.2.1, by omega⟩
    have hprod : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
      have h1 := Nat.prod_factorization_pow_eq_self hd0
      simpa [Finsupp.prod, Nat.support_factorization] using h1
    change (∏ p : q.primeFactors, (p : ℕ) ^ (d.factorization p)) = d
    rw [Finset.prod_coe_sort q.primeFactors (fun p => p ^ d.factorization p)]
    have hEq : ∏ p ∈ q.primeFactors, p ^ d.factorization p =
        ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      symm
      refine Finset.prod_subset hsub ?_
      intro p _ hpnot
      have hzero : d.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpnot)
      simp [hzero]
    rw [hEq, hprod]
  -- Upper bound the sum over `qFriableSet P q` by the sum over `T`
  have hsum_le : ∑ d ∈ qFriableSet P q, ((d : ℝ) ^ (-δ)) ≤
      ∑ e ∈ T, ((∏ p : q.primeFactors, (p : ℕ) ^ ((e p : ℕ)) : ℕ) : ℝ) ^ (-δ) := by
    have hsub : qFriableSet P q ⊆ T.image (fun e => ∏ p : q.primeFactors, (p : ℕ) ^ ((e p : ℕ))) := by
      intro d hd
      rcases hinj d hd with ⟨e, he, rfl⟩
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    calc ∑ d ∈ qFriableSet P q, ((d : ℝ) ^ (-δ))
        ≤ ∑ d ∈ T.image (fun e => ∏ p : q.primeFactors, (p : ℕ) ^ ((e p : ℕ))), ((d : ℝ) ^ (-δ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ e ∈ T, ((∏ p : q.primeFactors, (p : ℕ) ^ ((e p : ℕ)) : ℕ) : ℝ) ^ (-δ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
  -- Factor the sum over `T` as a product of finite geometric sums
  have hfactor : ∑ e ∈ T, ((∏ p : q.primeFactors, (p : ℕ) ^ ((e p : ℕ)) : ℕ) : ℝ) ^ (-δ) =
      ∏ p : q.primeFactors, ∑ a : Fin (E + 1), (((p : ℕ) : ℝ) ^ (-δ)) ^ (a : ℕ) := by
    have hterm : ∀ e : q.primeFactors → Fin (E + 1),
        ((∏ p : q.primeFactors, (p : ℕ) ^ ((e p : ℕ)) : ℕ) : ℝ) ^ (-δ) =
        ∏ p : q.primeFactors, (((p : ℕ) : ℝ) ^ (-δ)) ^ ((e p : ℕ)) := by
      intro e
      rw [Nat.cast_prod, finset_prod_rpow _ _ _ (fun p _ => by positivity)]
      refine Finset.prod_congr rfl ?_
      intro p _
      rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℕ) : ℝ) (e p : ℕ),
          ← Real.rpow_mul (by positivity), mul_comm,
          Real.rpow_mul (by positivity), Real.rpow_natCast]
    simp_rw [hterm]
    exact (Fintype.prod_sum
      (fun (p : q.primeFactors) (a : Fin (E + 1)) => (((p : ℕ) : ℝ) ^ (-δ)) ^ (a : ℕ))).symm
  -- Bound each finite geometric sum by `(1 - p^{-δ})⁻¹`
  have hgeom : ∏ p : q.primeFactors, ∑ a : Fin (E + 1), (((p : ℕ) : ℝ) ^ (-δ)) ^ (a : ℕ) ≤
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-δ))⁻¹ := by
    rw [← Finset.prod_coe_sort q.primeFactors (fun p => (1 - (p : ℝ) ^ (-δ))⁻¹)]
    refine finset_prod_le_prod_real Finset.univ _ _
      (fun p _ => Finset.sum_nonneg (fun _ _ => by positivity)) ?_
    intro p _
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hp.one_lt
    have hr0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-δ) := by positivity
    have hr1 : ((p : ℕ) : ℝ) ^ (-δ) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hδ)
    rw [Fin.sum_univ_eq_sum_range (fun a => (((p : ℕ) : ℝ) ^ (-δ)) ^ a), geom_sum_eq (ne_of_lt hr1)]
    have hden : 0 < 1 - ((p : ℕ) : ℝ) ^ (-δ) := by linarith
    have hnum : 1 - (((p : ℕ) : ℝ) ^ (-δ)) ^ (E + 1) ≤ 1 := by
      have : 0 ≤ (((p : ℕ) : ℝ) ^ (-δ)) ^ (E + 1) := by positivity
      linarith
    rw [show (((p : ℕ) : ℝ) ^ (-δ)) ^ (E + 1) - 1 = -(1 - (((p : ℕ) : ℝ) ^ (-δ)) ^ (E + 1)) by ring,
        show ((p : ℕ) : ℝ) ^ (-δ) - 1 = -(1 - ((p : ℕ) : ℝ) ^ (-δ)) by ring,
        neg_div_neg_eq, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hden)
  exact le_trans hsum_le (hfactor ▸ hgeom)

/-- Rankin's trick: for any `C > 0` and `ε > 0`, there exists `K > 0` such that
for all `P ≥ 1` and `1 ≤ q ≤ P^C`, the number of `d ∈ [1, P]` whose prime factors
all divide `q` is at most `K * P^ε`. -/
theorem card_qFriableSet_le_rpow {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P q : ℕ), 1 ≤ P → 1 ≤ q → (q : ℝ) ≤ (P : ℝ) ^ C →
      ((qFriableSet P q).card : ℝ) ≤ K * (P : ℝ) ^ ε := by
  set δ := ε / 2
  have hδ : 0 < δ := by positivity
  -- Choose threshold L so that for all primes p > L, (1 - p^{-δ})⁻¹ ≤ p^{δ / C}
  have hexistsL : ∃ L : ℕ, 2 ≤ L ∧ ∀ p : ℕ, L < p →
      (1 - (p : ℝ) ^ (-δ))⁻¹ ≤ (p : ℝ) ^ (δ / C) := by
    have hpow : Filter.Tendsto (fun x : ℝ => x ^ (δ / C)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by positivity)
    have hinv : Filter.Tendsto (fun x : ℝ => (1 - x ^ (-δ))⁻¹) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ => x ^ (-δ)) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop hδ
      have h1 : Filter.Tendsto (fun x : ℝ => 1 - x ^ (-δ)) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub h0
      rw [sub_zero] at h1
      simpa using h1.inv₀ one_ne_zero
    have hev1 : ∀ᶠ x : ℝ in Filter.atTop, (1 - x ^ (-δ))⁻¹ < 2 :=
      hinv.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    have hev2 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ^ (δ / C) :=
      hpow.eventually (Filter.eventually_ge_atTop 2)
    rcases Filter.eventually_atTop.mp (hev1.and hev2) with ⟨X, hX⟩
    refine ⟨max 2 (Nat.ceil X), le_max_left _ _, fun p hp => ?_⟩
    have hXp : X ≤ (p : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast le_trans (le_max_right 2 _) (le_of_lt hp))
    have ⟨ha, hb⟩ := hX (p : ℝ) hXp
    linarith
  rcases hexistsL with ⟨L, hL2, hL⟩
  set K : ℝ := ∏ p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 - (p : ℝ) ^ (-δ))⁻¹
  have hKpos : 0 < K := by
    refine Finset.prod_pos ?_
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.one_lt
    have hr1 : (p : ℝ) ^ (-δ) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hδ)
    exact inv_pos.mpr (by linarith)
  refine ⟨K, hKpos, fun P q hP hq hqP => ?_⟩
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  -- Step 1: card ≤ P^δ * ∑ d^{-δ}
  have hrankin : ((qFriableSet P q).card : ℝ) ≤
      (P : ℝ) ^ δ * ∑ d ∈ qFriableSet P q, ((d : ℝ) ^ (-δ)) := by
    rw [Finset.mul_sum]
    calc ((qFriableSet P q).card : ℝ)
        = ∑ _d ∈ qFriableSet P q, (1 : ℝ) := by simp
      _ ≤ ∑ d ∈ qFriableSet P q, (P : ℝ) ^ δ * ((d : ℝ) ^ (-δ)) := by
        refine Finset.sum_le_sum ?_
        intro d hd
        rw [mem_qFriableSet] at hd
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hdleP : (d : ℝ) ≤ (P : ℝ) := by exact_mod_cast hd.2.1
        rw [Real.rpow_neg (le_of_lt hdpos)]
        have h1 : (d : ℝ) ^ δ ≤ (P : ℝ) ^ δ := Real.rpow_le_rpow (le_of_lt hdpos) hdleP (le_of_lt hδ)
        rw [← div_eq_mul_inv]
        exact (one_le_div (by positivity)).mpr h1
  -- Step 2: split Euler product at L
  have heuler : ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-δ))⁻¹ ≤ K * (q : ℝ) ^ (δ / C) := by
    rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ≤ L)]
    have hsmall : ∏ p ∈ q.primeFactors.filter (fun p => p ≤ L), (1 - (p : ℝ) ^ (-δ))⁻¹ ≤ K := by
      refine finset_prod_le_prod_of_subset_real ?_ _ ?_
      · intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp.1
        exact ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hp.2⟩, hpr⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.one_lt
        have hr0 : 0 < (p : ℝ) ^ (-δ) := by positivity
        have hr1 : (p : ℝ) ^ (-δ) < 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hδ)
        exact (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hlarge : ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ≤ L), (1 - (p : ℝ) ^ (-δ))⁻¹ ≤
        (q : ℝ) ^ (δ / C) := by
      calc ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ≤ L), (1 - (p : ℝ) ^ (-δ))⁻¹
          ≤ ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ≤ L), (p : ℝ) ^ (δ / C) := by
            refine finset_prod_le_prod_real _ _ _ ?_ ?_
            · intro p hp
              have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
              have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
              have hr1 : (p : ℝ) ^ (-δ) < 1 := by
                rw [Real.rpow_neg (by positivity)]
                exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hδ)
              exact le_of_lt (inv_pos.mpr (by linarith))
            · intro p hp
              exact hL p (not_le.mp (Finset.mem_filter.mp hp).2)
        _ = (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ≤ L), (p : ℝ)) ^ (δ / C) := by
            symm
            exact finset_prod_rpow _ _ _ (fun _ _ => by positivity)
        _ ≤ (q : ℝ) ^ (δ / C) := by
            refine Real.rpow_le_rpow (Finset.prod_nonneg (fun _ _ => by positivity)) ?_ (by positivity)
            have hprod_le : (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ≤ L), p) ≤ q := by
              have h1 : (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ≤ L), p) ∣
                  (∏ p ∈ q.primeFactors, p) :=
                Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
              have h2 : (∏ p ∈ q.primeFactors, p) ∣ q :=
                Nat.prod_primeFactors_dvd q
              exact Nat.le_of_dvd (by omega) (dvd_trans h1 h2)
            rw [← Nat.cast_prod]
            exact_mod_cast hprod_le
    exact mul_le_mul hsmall hlarge
      (Finset.prod_nonneg (fun p hp => by
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
        have hr1 : (p : ℝ) ^ (-δ) < 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hδ)
        exact le_of_lt (inv_pos.mpr (by linarith))))
      (le_of_lt hKpos)
  -- Step 3: combine
  have hqpow : (q : ℝ) ^ (δ / C) ≤ (P : ℝ) ^ δ := by
    calc (q : ℝ) ^ (δ / C) ≤ ((P : ℝ) ^ C) ^ (δ / C) :=
          Real.rpow_le_rpow (by positivity) hqP (by positivity)
      _ = (P : ℝ) ^ (C * (δ / C)) := by rw [← Real.rpow_mul (le_of_lt hPpos)]
      _ = (P : ℝ) ^ δ := by rw [mul_div_cancel₀ _ (ne_of_gt hC)]
  calc ((qFriableSet P q).card : ℝ)
      ≤ (P : ℝ) ^ δ * ∑ d ∈ qFriableSet P q, ((d : ℝ) ^ (-δ)) := hrankin
    _ ≤ (P : ℝ) ^ δ * ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-δ))⁻¹ :=
        mul_le_mul_of_nonneg_left (qFriable_sum_rpow_le P q hq hδ) (by positivity)
    _ ≤ (P : ℝ) ^ δ * (K * (q : ℝ) ^ (δ / C)) :=
        mul_le_mul_of_nonneg_left heuler (by positivity)
    _ ≤ (P : ℝ) ^ δ * (K * (P : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqpow (le_of_lt hKpos)) (by positivity)
    _ = K * ((P : ℝ) ^ δ * (P : ℝ) ^ δ) := by ring
    _ = K * (P : ℝ) ^ ε := by
        rw [← Real.rpow_add hPpos, show δ + δ = ε by ring]

/-! ## Part 3: Non-Singular Hensel Root Bound mod `M` -/

/-- Non-singular roots of `f : Polynomial ℤ` in `ZMod M`. -/
noncomputable def nonSingRoots (f : Polynomial ℤ) (M : ℕ) [NeZero M] : Finset (ZMod M) :=
  Finset.univ.filter (fun a : ZMod M =>
    (f.map (Int.castRingHom (ZMod M))).eval a = 0 ∧
    IsUnit ((f.derivative.map (Int.castRingHom (ZMod M))).eval a))

/-- Taylor expansion of `f(a + t)` mod `p^(n+1)` when `p^n ∣ t`. -/
private lemma poly_eval_add_mul_prime_pow (f : Polynomial ℤ) (p n : ℕ) (a b : ℤ)
    (hn : 1 ≤ n) :
    ((p : ℤ) ^ (n + 1)) ∣ (f.eval (a + b * (p : ℤ) ^ n) - f.eval a -
      f.derivative.eval a * (b * (p : ℤ) ^ n)) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    have h : (f₁.eval (a + b * (p : ℤ) ^ n) + f₂.eval (a + b * (p : ℤ) ^ n)) -
        (f₁.eval a + f₂.eval a) -
        (f₁.derivative.eval a + f₂.derivative.eval a) * (b * (p : ℤ) ^ n) =
        (f₁.eval (a + b * (p : ℤ) ^ n) - f₁.eval a - f₁.derivative.eval a * (b * (p : ℤ) ^ n)) +
        (f₂.eval (a + b * (p : ℤ) ^ n) - f₂.eval a - f₂.derivative.eval a * (b * (p : ℤ) ^ n)) := by
      ring
    rw [h]
    exact dvd_add ih₁ ih₂
  | monomial r c =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    cases r with
    | zero => simp
    | succ r =>
      have hbin : (a + b * (p : ℤ) ^ n) ^ (r + 1) =
          ∑ i ∈ Finset.range (r + 2),
            (Nat.choose (r + 1) i : ℤ) * a ^ (r + 1 - i) * (b * (p : ℤ) ^ n) ^ i := by
        rw [add_comm a (b * (p : ℤ) ^ n), add_pow]
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
      rw [hbin, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one, one_mul,
        Nat.add_sub_cancel]
      have hch1 : (Nat.choose (r + 1) (0 + 1) : ℤ) = (r + 1 : ℤ) := by
        norm_num [Nat.choose_one_right]
      rw [hch1]
      have hring : c * (∑ k ∈ Finset.range r,
          (Nat.choose (r + 1) (k + 1 + 1) : ℤ) * a ^ (r + 1 - (k + 1 + 1)) * (b * (p : ℤ) ^ n) ^ (k + 1 + 1) +
          (r + 1 : ℤ) * a ^ r * (b * (p : ℤ) ^ n) ^ (0 + 1) + a ^ (r + 1)) -
          c * a ^ (r + 1) - c * ((r + 1 : ℕ) : ℤ) * a ^ r * (b * (p : ℤ) ^ n) =
          c * ∑ k ∈ Finset.range r,
            (Nat.choose (r + 1) (k + 1 + 1) : ℤ) * a ^ (r + 1 - (k + 1 + 1)) * (b * (p : ℤ) ^ n) ^ (k + 1 + 1) := by
        push_cast; ring
      rw [hring]
      refine dvd_mul_of_dvd_right ?_ c
      refine Finset.dvd_sum ?_
      intro x _
      refine dvd_mul_of_dvd_right ?_ _
      rw [mul_pow]
      refine dvd_mul_of_dvd_right ?_ _
      rw [← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by nlinarith)

/-- For a prime `p` and `n ≥ 1`, the reduction map `ZMod (p^(n+1)) → ZMod (p^n)` is injective
on `nonSingRoots f (p^(n+1))` and maps into `nonSingRoots f (p^n)`. -/
private lemma card_nonSingRoots_prime_pow_succ_le (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (n : ℕ) (hn : 1 ≤ n) :
    haveI : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    (nonSingRoots f (p ^ (n + 1))).card ≤ (nonSingRoots f (p ^ n)).card := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let castMap : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n) :=
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
  refine Finset.card_le_card_of_injOn castMap ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, nonSingRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hcomp : castMap.comp (Int.castRingHom (ZMod (p ^ (n + 1)))) =
        Int.castRingHom (ZMod (p ^ n)) := RingHom.ext (fun z => by simp)
    constructor
    · have h1 := congr_arg castMap hx.1
      rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, hcomp] at h1
      simpa [Polynomial.eval_map] using h1
    · have h2 := hx.2.map castMap
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, hcomp] at h2
      simpa [Polynomial.eval_map] using h2
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, nonSingRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    -- Lift x, y to integers
    let a : ℤ := (x.val : ℤ)
    let c : ℤ := (y.val : ℤ)
    have hax : (a : ZMod (p ^ (n + 1))) = x := by simp [a]
    have hcy : (c : ZMod (p ^ (n + 1))) = y := by simp [c]
    have hmod_n : (p : ℤ) ^ n ∣ (c - a) := by
      have h1 : ((c - a : ℤ) : ZMod (p ^ n)) = 0 := by
        have hca : castMap x = ((a : ℤ) : ZMod (p ^ n)) := by
          rw [← hax]; simp [castMap]
        have hcc : castMap y = ((c : ℤ) : ZMod (p ^ n)) := by
          rw [← hcy]; simp [castMap]
        rw [Int.cast_sub, ← hca, ← hcc, hxy, sub_self]
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c - a) (p ^ n)).mp h1
      simpa using h2
    rcases hmod_n with ⟨b, hb⟩
    have hc_eq : c = a + b * (p : ℤ) ^ n := by linarith
    -- Use Taylor expansion mod p^(n+1)
    have htay := poly_eval_add_mul_prime_pow f p n a b hn
    have hfa : ((p : ℤ) ^ (n + 1)) ∣ f.eval a := by
      have h1 : ((f.eval a : ℤ) : ZMod (p ^ (n + 1))) = 0 := by
        have := hx.1
        rw [← hax] at this
        simpa [Polynomial.eval_map, Polynomial.eval₂_at_intCast] using this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval a) (p ^ (n + 1))).mp h1
    have hfc : ((p : ℤ) ^ (n + 1)) ∣ f.eval c := by
      have h1 : ((f.eval c : ℤ) : ZMod (p ^ (n + 1))) = 0 := by
        have := hy.1
        rw [← hcy] at this
        simpa [Polynomial.eval_map, Polynomial.eval₂_at_intCast] using this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval c) (p ^ (n + 1))).mp h1
    rw [← hc_eq] at htay
    have hdiv : ((p : ℤ) ^ (n + 1)) ∣ (f.derivative.eval a * (b * (p : ℤ) ^ n)) := by
      have hsub := dvd_sub (dvd_sub hfc hfa) htay
      have hring : f.eval c - f.eval a -
          (f.eval c - f.eval a - f.derivative.eval a * (b * (p : ℤ) ^ n)) =
          f.derivative.eval a * (b * (p : ℤ) ^ n) := by ring
      rwa [hring] at hsub
    -- Cancel p^n to get p ∣ f'(a) * b
    have hpn_ne : (p : ℤ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hp.ne_zero)
    have hp_div : (p : ℤ) ∣ (f.derivative.eval a * b) := by
      rcases hdiv with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h1 : (p : ℤ) ^ n * (f.derivative.eval a * b) = (p : ℤ) ^ n * ((p : ℤ) * q) := by
        calc (p : ℤ) ^ n * (f.derivative.eval a * b)
            = f.derivative.eval a * (b * (p : ℤ) ^ n) := by ring
          _ = (p : ℤ) ^ (n + 1) * q := hq
          _ = (p : ℤ) ^ n * ((p : ℤ) * q) := by rw [pow_succ]; ring
      exact mul_left_cancel₀ hpn_ne h1
    -- Since f'(a) is a unit mod p^(n+1), p ∤ f'(a), so p ∣ b
    have hp_ndvd : ¬ ((p : ℤ) ∣ f.derivative.eval a) := by
      intro hpd
      have hunit : IsUnit ((f.derivative.eval a : ℤ) : ZMod (p ^ (n + 1))) := by
        have := hx.2
        rw [← hax] at this
        simpa [Polynomial.eval_map, Polynomial.eval₂_at_intCast] using this
      have hcop : Nat.Coprime (f.derivative.eval a).natAbs (p ^ (n + 1)) := by
        have h1 := (ZMod.isUnit_iff_coprime (f.derivative.eval a).natAbs (p ^ (n + 1))).mp
        have h2 : (((f.derivative.eval a).natAbs : ℕ) : ZMod (p ^ (n + 1))) =
            ((f.derivative.eval a : ℤ) : ZMod (p ^ (n + 1))) ∨
            (((f.derivative.eval a).natAbs : ℕ) : ZMod (p ^ (n + 1))) =
            -((f.derivative.eval a : ℤ) : ZMod (p ^ (n + 1))) := by
          rcases Int.natAbs_eq (f.derivative.eval a) with h | h
          · left
            have h' := congr_arg (Int.cast (R := ZMod (p ^ (n + 1)))) h
            simpa using h'.symm
          · right
            have h' := congr_arg (Int.cast (R := ZMod (p ^ (n + 1)))) h
            have h'' : ((f.derivative.eval a : ℤ) : ZMod (p ^ (n + 1))) =
                -(((f.derivative.eval a).natAbs : ℕ) : ZMod (p ^ (n + 1))) := by
              simpa using h'
            rw [h'', neg_neg]
        rcases h2 with h2 | h2
        · exact h1 (h2 ▸ hunit)
        · exact h1 (h2 ▸ hunit.neg)
      have hp_dvd_abs : p ∣ (f.derivative.eval a).natAbs := Int.natCast_dvd.mp hpd
      have hp_dvd_pow : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
      have hp_dvd_1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hp_dvd_abs hp_dvd_pow
      exact hp.not_dvd_one hp_dvd_1
    have hp_dvd_b : (p : ℤ) ∣ b :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hp_div |>.resolve_left hp_ndvd
    have hmod_succ : ((p : ℤ) ^ (n + 1)) ∣ (c - a) := by
      rcases hp_dvd_b with ⟨b', rfl⟩
      refine ⟨b', ?_⟩
      rw [hb, pow_succ]; ring
    have hzero : ((c - a : ℤ) : ZMod (p ^ (n + 1))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (c - a) (p ^ (n + 1))).mpr (by simpa using hmod_succ)
    rw [Int.cast_sub, hcy, hax, sub_eq_zero] at hzero
    exact hzero.symm

/-- Congruence helper for `nonSingRoots` under modulus equality. -/
private lemma card_nonSingRoots_congr (f : Polynomial ℤ) {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (h : M₁ = M₂) : (nonSingRoots f M₁).card = (nonSingRoots f M₂).card := by
  subst h; rfl

/-- Non-singular root bound modulo a prime power `p^σ` (`σ ≥ 1`). -/
theorem card_nonSingRoots_prime_pow_le (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (σ : ℕ) (hσ : 1 ≤ σ) :
    haveI : NeZero (p ^ σ) := ⟨pow_ne_zero _ hp.ne_zero⟩
    (nonSingRoots f (p ^ σ)).card ≤ f.natDegree := by
  induction σ, hσ using Nat.le_induction with
  | base =>
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hcongr : (nonSingRoots f (p ^ 1)).card = (nonSingRoots f p).card :=
      card_nonSingRoots_congr f (pow_one p)
    rw [hcongr]
    set g : Polynomial (ZMod p) := f.map (Int.castRingHom (ZMod p))
    by_cases hg0 : g = 0
    · have hempty : nonSingRoots f p = ∅ := by
        ext a
        simp only [nonSingRoots, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro _
        have hderiv0 : f.derivative.map (Int.castRingHom (ZMod p)) = 0 := by
          rw [← Polynomial.derivative_map]
          change g.derivative = 0
          rw [hg0, Polynomial.derivative_zero]
        rw [hderiv0, Polynomial.eval_zero]
        exact not_isUnit_zero
      simp [hempty]
    · have hsub : nonSingRoots f p ⊆ g.roots.toFinset := by
        intro a ha
        simp only [nonSingRoots, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0]
        exact ha.1
      calc (nonSingRoots f p).card ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ f.natDegree := Polynomial.natDegree_map_le
  | succ n hn ih =>
    have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact le_trans (card_nonSingRoots_prime_pow_succ_le f hp n hn) ih

/-- Multiplicativity of `nonSingRoots` for coprime moduli via CRT. -/
theorem card_nonSingRoots_mul (f : Polynomial ℤ) {a b : ℕ} [NeZero a] [NeZero b]
    (hcop : Nat.Coprime a b) :
    haveI : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    (nonSingRoots f (a * b)).card = (nonSingRoots f a).card * (nonSingRoots f b).card := by
  have : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let e := ZMod.chineseRemainder hcop
  have heval : ∀ (x : ZMod (a * b)) (g : Polynomial ℤ),
      e ((g.map (Int.castRingHom (ZMod (a * b)))).eval x) =
      ((g.map (Int.castRingHom (ZMod a))).eval (e x).1,
       (g.map (Int.castRingHom (ZMod b))).eval (e x).2) := by
    intro x g
    apply Prod.ext
    · have hc : ((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom).comp
          (Int.castRingHom (ZMod (a * b))) = Int.castRingHom (ZMod a) := by
        ext; simp
      have h := Polynomial.hom_eval₂ g (Int.castRingHom (ZMod (a * b)))
        ((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom) x
      rw [hc] at h
      simp only [Polynomial.eval_map]
      exact h
    · have hc : ((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom).comp
          (Int.castRingHom (ZMod (a * b))) = Int.castRingHom (ZMod b) := by
        ext; simp
      have h := Polynomial.hom_eval₂ g (Int.castRingHom (ZMod (a * b)))
        ((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom) x
      rw [hc] at h
      simp only [Polynomial.eval_map]
      exact h
  have hcard : (nonSingRoots f (a * b)).card =
      ((nonSingRoots f a) ×ˢ (nonSingRoots f b)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [nonSingRoots, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product] at hx ⊢
      have h1 := congr_arg e hx.1
      have h2 : IsUnit (e ((f.derivative.map (Int.castRingHom (ZMod (a * b)))).eval x)) :=
        hx.2.map e.toRingHom
      rw [heval x f, map_zero] at h1
      rw [heval x f.derivative, Prod.isUnit_iff] at h2
      exact ⟨⟨congr_arg Prod.fst h1, h2.1⟩, ⟨congr_arg Prod.snd h1, h2.2⟩⟩
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [nonSingRoots, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product] at hy ⊢
      have heval_symm : ∀ (g : Polynomial ℤ),
          e ((g.map (Int.castRingHom (ZMod (a * b)))).eval (e.symm y)) =
          ((g.map (Int.castRingHom (ZMod a))).eval y.1,
           (g.map (Int.castRingHom (ZMod b))).eval y.2) := by
        intro g
        have h := heval (e.symm y) g
        rwa [e.apply_symm_apply] at h
      constructor
      · apply e.injective
        rw [heval_symm f, map_zero]
        exact Prod.ext hy.1.1 hy.2.1
      · have hu : IsUnit (e ((f.derivative.map (Int.castRingHom (ZMod (a * b)))).eval (e.symm y))) := by
          rw [heval_symm f.derivative, Prod.isUnit_iff]
          exact ⟨hy.1.2, hy.2.2⟩
        have hback := hu.map e.symm.toRingHom
        simpa using hback
  rw [hcard, Finset.card_product]

/-- Non-singular root bound modulo any `M ≥ 1`: at most `d ^ ω(M)` roots when `f.natDegree ≤ d`. -/
theorem card_nonSingRoots_mod_le (f : Polynomial ℤ) {d M : ℕ} (hd : f.natDegree ≤ d)
    (hM : 1 ≤ M) :
    haveI : NeZero M := ⟨by omega⟩
    (nonSingRoots f M).card ≤ d ^ M.primeFactors.card := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    have : NeZero M := ⟨by omega⟩
    by_cases hM1 : M = 1
    · subst hM1
      have hle : (nonSingRoots f 1).card ≤ (Finset.univ : Finset (ZMod 1)).card :=
        Finset.card_le_univ _
      simpa using hle
    · have hp_exists : ∃ p, p.Prime ∧ p ∣ M := Nat.exists_prime_and_dvd hM1
      rcases hp_exists with ⟨p, hp, hpM⟩
      set a := M.factorization p
      have ha1 : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpM
      set q := M / p ^ a
      have hpa_dvd : p ^ a ∣ M := Nat.ordProj_dvd M p
      have hM_eq : M = p ^ a * q := (Nat.mul_div_cancel' hpa_dvd).symm
      have hq1 : 1 ≤ q := by
        have hpa_le : p ^ a ≤ M := Nat.le_of_dvd (by omega) hpa_dvd
        exact Nat.div_pos hpa_le (pow_pos hp.pos a)
      have hcop : Nat.Coprime (p ^ a) q := by
        refine Nat.Coprime.pow_left a ?_
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp (by omega)
      have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
      have : NeZero q := ⟨by omega⟩
      have hq_lt : q < M := by
        have hpa_gt : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
        exact Nat.div_lt_self (by omega) hpa_gt
      have hmul := card_nonSingRoots_mul f hcop
      have hcongr := card_nonSingRoots_congr f hM_eq
      rw [hcongr, hmul]
      have h1 : (nonSingRoots f (p ^ a)).card ≤ d :=
        le_trans (card_nonSingRoots_prime_pow_le f hp a ha1) hd
      have h2 : (nonSingRoots f q).card ≤ d ^ q.primeFactors.card := ih q hq_lt hq1
      have hpf : M.primeFactors.card = q.primeFactors.card + 1 := by
        have hdisj : Disjoint (p ^ a).primeFactors q.primeFactors := hcop.disjoint_primeFactors
        have hunion : M.primeFactors = (p ^ a).primeFactors ∪ q.primeFactors := by
          rw [hM_eq]
          exact Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) (by omega)
        rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.primeFactors_pow p (by omega),
            hp.primeFactors, Finset.card_singleton, add_comm]
      rw [hpf, pow_succ']
      exact Nat.mul_le_mul h1 h2

/-! ## Part 4: Iterated Modified Forward Difference Polynomials `wooleyPsiPoly` -/

/-- One step of the modified forward difference operator on `Polynomial ℤ`:
given `Q(z)` and `(h, m)`, returns the polynomial `P(z)` such that
`m^k * P(z) = Q(z + h m^k) - Q(z)`, constructed directly with zero division. -/
noncomputable def wooleyDiffStep (k h m : ℕ) (Q : Polynomial ℤ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (Q.natDegree + 1),
    ∑ i ∈ Finset.range r,
      Polynomial.monomial i
        (Q.coeff r * (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) *
          ((m : ℤ) ^ k) ^ (r - i - 1))

/-- Key identity: `m^k * (wooleyDiffStep k h m Q).eval z = Q.eval (z + h m^k) - Q.eval z`. -/
theorem wooleyDiffStep_eval_mul (k h m : ℕ) (Q : Polynomial ℤ) (z : ℤ) :
    ((m : ℤ) ^ k) * (wooleyDiffStep k h m Q).eval z =
      Q.eval (z + (h : ℤ) * (m : ℤ) ^ k) - Q.eval z := by
  unfold wooleyDiffStep
  have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℤ),
      (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
    fun s f => map_sum (Polynomial.evalRingHom z) f s
  rw [heval_sum]
  simp_rw [heval_sum, Polynomial.eval_monomial]
  rw [Finset.mul_sum]
  have hQ1 : Q.eval (z + (h : ℤ) * (m : ℤ) ^ k) =
      ∑ r ∈ Finset.range (Q.natDegree + 1), Q.coeff r * (z + (h : ℤ) * (m : ℤ) ^ k) ^ r := by
    rw [Polynomial.eval_eq_sum_range]
  have hQ2 : Q.eval z =
      ∑ r ∈ Finset.range (Q.natDegree + 1), Q.coeff r * z ^ r := by
    rw [Polynomial.eval_eq_sum_range]
  rw [hQ1, hQ2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Finset.mul_sum, add_pow, Finset.sum_range_succ, mul_add]
  simp only [Nat.choose_self, Nat.cast_one, pow_zero, mul_one, Nat.sub_self]
  rw [show Q.coeff r * ∑ i ∈ Finset.range r, z ^ i * ((h : ℤ) * (m : ℤ) ^ k) ^ (r - i) *
      (Nat.choose r i : ℤ) + Q.coeff r * z ^ r - Q.coeff r * z ^ r =
      Q.coeff r * ∑ i ∈ Finset.range r, z ^ i * ((h : ℤ) * (m : ℤ) ^ k) ^ (r - i) *
      (Nat.choose r i : ℤ) by ring]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hir : 1 ≤ r - i := by
    have := Finset.mem_range.mp hi
    omega
  rw [mul_pow]
  have hpow : (m : ℤ) ^ k * ((m : ℤ) ^ k) ^ (r - i - 1) = ((m : ℤ) ^ k) ^ (r - i) := by
    rw [← pow_succ', Nat.sub_add_cancel hir]
  calc (m : ℤ) ^ k * (Q.coeff r * (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) *
        ((m : ℤ) ^ k) ^ (r - i - 1) * z ^ i)
      = Q.coeff r * (z ^ i * ((h : ℤ) ^ (r - i) *
        ((m : ℤ) ^ k * ((m : ℤ) ^ k) ^ (r - i - 1))) * (Nat.choose r i : ℤ)) := by ring
    _ = Q.coeff r * (z ^ i * ((h : ℤ) ^ (r - i) * ((m : ℤ) ^ k) ^ (r - i)) *
        (Nat.choose r i : ℤ)) := by rw [hpow]

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j :=
  map_sum (Polynomial.lcoeff ℤ j) f s

/-- Non-negativity of coefficients is preserved by `wooleyDiffStep`. -/
theorem wooleyDiffStep_coeff_nonneg (k h m : ℕ) (Q : Polynomial ℤ)
    (hQ : ∀ i, 0 ≤ Q.coeff i) (j : ℕ) :
    0 ≤ (wooleyDiffStep k h m Q).coeff j := by
  unfold wooleyDiffStep
  rw [poly_sum_coeff]
  simp_rw [poly_sum_coeff, Polynomial.coeff_monomial]
  refine Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun i _ => ?_))
  rw [Finsupp.single_apply]
  split_ifs
  · have hQr := hQ r
    positivity
  · exact le_refl 0

/-- Exact coefficient formula for `wooleyDiffStep` at degree `d - 1` and above. -/
theorem wooleyDiffStep_coeff_ge (k h m : ℕ) (Q : Polynomial ℤ) {j : ℕ}
    (hj : Q.natDegree ≤ j) :
    (wooleyDiffStep k h m Q).coeff j = 0 := by
  unfold wooleyDiffStep
  rw [poly_sum_coeff]
  simp_rw [poly_sum_coeff, Polynomial.coeff_monomial]
  refine Finset.sum_eq_zero (fun r hr => Finset.sum_eq_zero (fun i hi => ?_))
  have hrle : r ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hilt : i < r := Finset.mem_range.mp hi
  have hij : i ≠ j := by omega
  simp [hij]

theorem wooleyDiffStep_coeff_pred (k h m : ℕ) (Q : Polynomial ℤ)
    (hdeg : 1 ≤ Q.natDegree) :
    (wooleyDiffStep k h m Q).coeff (Q.natDegree - 1) =
      Q.leadingCoeff * (Q.natDegree : ℤ) * (h : ℤ) := by
  unfold wooleyDiffStep
  rw [poly_sum_coeff]
  simp_rw [poly_sum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single Q.natDegree]
  · rw [Finset.sum_eq_single (Q.natDegree - 1)]
    · have hsub : Q.natDegree - (Q.natDegree - 1) = 1 := by omega
      rw [Finsupp.single_eq_same]
      simp only [hsub, pow_one, Nat.sub_self, pow_zero, mul_one,
        Polynomial.leadingCoeff]
      have hch : Nat.choose Q.natDegree (Q.natDegree - 1) = Q.natDegree := by
        cases hd : Q.natDegree with
        | zero => omega
        | succ d => simp [Nat.choose_succ_self_right]
      rw [hch]
    · intro i _ hne
      simp [hne]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · intro r hr hne
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hrle : r ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hilt : i < r := Finset.mem_range.mp hi
    have hij : i ≠ Q.natDegree - 1 := by omega
    simp [hij]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))

/-- Exact degree and leading coefficient of `wooleyDiffStep`. -/
theorem wooleyDiffStep_natDegree_and_leadingCoeff (k h m : ℕ) (Q : Polynomial ℤ)
    (hh : 1 ≤ h) (hdeg : 1 ≤ Q.natDegree) (hlc : 0 < Q.leadingCoeff) :
    (wooleyDiffStep k h m Q).natDegree = Q.natDegree - 1 ∧
    (wooleyDiffStep k h m Q).leadingCoeff = Q.leadingCoeff * (Q.natDegree : ℤ) * (h : ℤ) := by
  have hcp := wooleyDiffStep_coeff_pred k h m Q hdeg
  have hcp_ne : (wooleyDiffStep k h m Q).coeff (Q.natDegree - 1) ≠ 0 := by
    rw [hcp]
    have h1 : (Q.natDegree : ℤ) ≠ 0 := by omega
    have h2 : (h : ℤ) ≠ 0 := by omega
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hlc) h1) h2
  have hle : (wooleyDiffStep k h m Q).natDegree ≤ Q.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact wooleyDiffStep_coeff_ge k h m Q (by omega)
  have hge : Q.natDegree - 1 ≤ (wooleyDiffStep k h m Q).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcp_ne
  have hdeg_eq : (wooleyDiffStep k h m Q).natDegree = Q.natDegree - 1 := le_antisymm hle hge
  refine ⟨hdeg_eq, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg_eq, hcp]

/-- Iterated modified forward difference polynomial `Ψ_j(z; h_1,...,h_j; m_1,...,m_j)`
parameterized by a list of `(h, m)` pairs (head is the most recent difference). -/
noncomputable def wooleyPsiPoly (k : ℕ) : List (ℕ × ℕ) → Polynomial ℤ
  | [] => Polynomial.X ^ k
  | (h, m) :: rest => wooleyDiffStep k h m (wooleyPsiPoly k rest)

theorem wooleyPsiPoly_nil (k : ℕ) : wooleyPsiPoly k [] = Polynomial.X ^ k := rfl

theorem wooleyPsiPoly_cons_eval_mul (k h m : ℕ) (rest : List (ℕ × ℕ)) (z : ℤ) :
    ((m : ℤ) ^ k) * (wooleyPsiPoly k ((h, m) :: rest)).eval z =
      (wooleyPsiPoly k rest).eval (z + (h : ℤ) * (m : ℤ) ^ k) -
        (wooleyPsiPoly k rest).eval z :=
  wooleyDiffStep_eval_mul k h m (wooleyPsiPoly k rest) z

theorem wooleyPsiPoly_coeff_nonneg (k : ℕ) (params : List (ℕ × ℕ)) (j : ℕ) :
    0 ≤ (wooleyPsiPoly k params).coeff j := by
  induction params generalizing j with
  | nil =>
    simp only [wooleyPsiPoly, Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  | cons p rest ih =>
    rcases p with ⟨h, m⟩
    exact wooleyDiffStep_coeff_nonneg k h m (wooleyPsiPoly k rest) ih j

/-- Degree and leading coefficient of `wooleyPsiPoly k params`. -/
theorem wooleyPsiPoly_natDegree_and_leadingCoeff (k : ℕ) (params : List (ℕ × ℕ))
    (hlen : params.length ≤ k) (hh : ∀ p ∈ params, 1 ≤ p.1) :
    (wooleyPsiPoly k params).natDegree = k - params.length ∧
    (wooleyPsiPoly k params).leadingCoeff =
      (k.descFactorial params.length : ℤ) * (params.map Prod.fst).prod := by
  induction params with
  | nil =>
    simp [wooleyPsiPoly]
  | cons p rest ih =>
    rcases p with ⟨h, m⟩
    simp only [List.length_cons] at hlen
    have hrest := ih (by omega) (fun q hq => hh q (List.mem_cons_of_mem _ hq))
    have hh1 : 1 ≤ h := hh (h, m) (List.mem_cons_self ..)
    have hdeg_pos : 1 ≤ (wooleyPsiPoly k rest).natDegree := by omega
    have hlc_pos : 0 < (wooleyPsiPoly k rest).leadingCoeff := by
      rw [hrest.2]
      have h1 : 0 < k.descFactorial rest.length :=
        Nat.descFactorial_pos.mpr (by omega)
      have h2 : 0 < (rest.map Prod.fst).prod := by
        apply List.prod_pos
        intro x hx
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (hh q (List.mem_cons_of_mem _ hq))
      positivity
    have hstep := wooleyDiffStep_natDegree_and_leadingCoeff k h m (wooleyPsiPoly k rest)
      hh1 hdeg_pos hlc_pos
    refine ⟨?_, ?_⟩
    · rw [wooleyPsiPoly, hstep.1, hrest.1]; simp only [List.length_cons]; omega
    · rw [wooleyPsiPoly, hstep.2, hrest.1, hrest.2, List.map_cons, List.prod_cons,
          List.length_cons, Nat.descFactorial_succ]
      push_cast
      ring

/-- At `params.length = k`, `wooleyPsiPoly k params` is the constant polynomial
`k! * ∏ h_i`, independent of `z` and `m_i`. -/
theorem wooleyPsiPoly_terminal_eval (k : ℕ) (params : List (ℕ × ℕ))
    (hlen : params.length = k) (hh : ∀ p ∈ params, 1 ≤ p.1) (z : ℤ) :
    (wooleyPsiPoly k params).eval z =
      (Nat.factorial k : ℤ) * ((params.map Prod.fst).prod : ℕ) := by
  have hdl := wooleyPsiPoly_natDegree_and_leadingCoeff k params (le_of_eq hlen) hh
  have hdeg0 : (wooleyPsiPoly k params).natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C]
  have h0 : (wooleyPsiPoly k params).coeff 0 = (wooleyPsiPoly k params).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg0]
  rw [h0, hdl.2, hlen, Nat.descFactorial_self]

/-- For `params.length < k` and `z ≥ 1`, the derivative of `wooleyPsiPoly k params`
at `z` is strictly positive. -/
theorem wooleyPsiPoly_deriv_pos (k : ℕ) (params : List (ℕ × ℕ))
    (hlen : params.length < k) (hh : ∀ p ∈ params, 1 ≤ p.1) {z : ℤ} (hz : 1 ≤ z) :
    0 < (wooleyPsiPoly k params).derivative.eval z := by
  set Q := wooleyPsiPoly k params
  have hdl := wooleyPsiPoly_natDegree_and_leadingCoeff k params (le_of_lt hlen) hh
  have hQdeg : Q.natDegree = k - params.length := hdl.1
  have hdeg_pos : 1 ≤ Q.natDegree := by omega
  have hlc_pos : 0 < Q.leadingCoeff := by
    change 0 < (wooleyPsiPoly k params).leadingCoeff
    rw [hdl.2]
    have h1 : 0 < k.descFactorial params.length := Nat.descFactorial_pos.mpr (by omega)
    have h2 : 0 < (params.map Prod.fst).prod := by
      apply List.prod_pos
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact lt_of_lt_of_le Nat.zero_lt_one (hh q hq)
    positivity
  rw [Polynomial.eval_eq_sum_range]
  have htop : Q.natDegree - 1 ∈ Finset.range (Q.derivative.natDegree + 1) := by
    rw [Finset.mem_range]
    have hc : Q.derivative.coeff (Q.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative]
      rw [show Q.natDegree - 1 + 1 = Q.natDegree by omega]
      have h1 : ((Q.natDegree - 1 : ℕ) : ℤ) + 1 ≠ 0 := by omega
      exact mul_ne_zero (ne_of_gt hlc_pos) h1
    exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc)
  have hnonneg : ∀ i ∈ Finset.range (Q.derivative.natDegree + 1),
      0 ≤ Q.derivative.coeff i * z ^ i := by
    intro i _
    rw [Polynomial.coeff_derivative]
    have hc := wooleyPsiPoly_coeff_nonneg k params (i + 1)
    have hz0 : 0 ≤ z := by omega
    positivity
  have htop_pos : 0 < Q.derivative.coeff (Q.natDegree - 1) * z ^ (Q.natDegree - 1) := by
    rw [Polynomial.coeff_derivative, show Q.natDegree - 1 + 1 = Q.natDegree by omega]
    have hzpos : 0 < z := by omega
    have hdegz : (0 : ℤ) < (Q.natDegree : ℤ) := by omega
    have hlc' : 0 < Q.coeff Q.natDegree := hlc_pos
    positivity
  exact lt_of_lt_of_le htop_pos
    (Finset.single_le_sum hnonneg htop)

/-- For `params.length < k`, `wooleyPsiPoly k params` is strictly increasing on `z ≥ 1`. -/
theorem wooleyPsiPoly_strictMono (k : ℕ) (params : List (ℕ × ℕ))
    (hlen : params.length < k) (hh : ∀ p ∈ params, 1 ≤ p.1)
    {z₁ z₂ : ℤ} (hz₁ : 1 ≤ z₁) (hlt : z₁ < z₂) :
    (wooleyPsiPoly k params).eval z₁ < (wooleyPsiPoly k params).eval z₂ := by
  set Q := wooleyPsiPoly k params
  have hdl := wooleyPsiPoly_natDegree_and_leadingCoeff k params (le_of_lt hlen) hh
  have hQdeg : Q.natDegree = k - params.length := hdl.1
  have hdeg_pos : 1 ≤ Q.natDegree := by omega
  have hlc_pos : 0 < Q.leadingCoeff := by
    change 0 < (wooleyPsiPoly k params).leadingCoeff
    rw [hdl.2]
    have h1 : 0 < k.descFactorial params.length := Nat.descFactorial_pos.mpr (by omega)
    have h2 : 0 < (params.map Prod.fst).prod := by
      apply List.prod_pos
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact lt_of_lt_of_le Nat.zero_lt_one (hh q hq)
    positivity
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_lt_sum ?_ ?_
  · intro i _
    have hc := wooleyPsiPoly_coeff_nonneg k params i
    have hpow : z₁ ^ i ≤ z₂ ^ i := pow_le_pow_left₀ (by omega) (le_of_lt hlt) i
    exact mul_le_mul_of_nonneg_left hpow hc
  · refine ⟨Q.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    have hpow : z₁ ^ Q.natDegree < z₂ ^ Q.natDegree :=
      pow_lt_pow_left₀ hlt (by omega) (by omega)
    exact mul_lt_mul_of_pos_left hpow hlc_pos

/-- Coarse upper bound on `(wooleyPsiPoly k params).derivative.eval z` when all
`h_i ≤ P`, `m_i ≤ P`, and `z ≤ P`: bounded by `(2 P)^(k^2 + k)` for `P ≥ 2`. -/
theorem wooleyPsiPoly_eval_and_deriv_le (k : ℕ) (params : List (ℕ × ℕ)) {P : ℕ}
    (hP : 2 ≤ P) (hlen : params.length ≤ k)
    (hbd : ∀ p ∈ params, 1 ≤ p.1 ∧ p.1 ≤ P ∧ 1 ≤ p.2 ∧ p.2 ≤ P) :
    (∀ z : ℤ, 0 ≤ z → z ≤ (P : ℤ) →
      (wooleyPsiPoly k params).eval z ≤ ((2 * P : ℤ) ^ (k * (k + 1))) ^ (params.length + 1)) := by
  induction params with
  | nil =>
    intro z hz0 hzP
    simp only [wooleyPsiPoly, Polynomial.eval_pow, Polynomial.eval_X, List.length_nil,
      zero_add, pow_one]
    have h1 : z ≤ (2 * P : ℤ) := by omega
    have h2 : (1 : ℤ) ≤ (2 * P : ℤ) := by omega
    calc z ^ k ≤ (2 * P : ℤ) ^ k := pow_le_pow_left₀ hz0 h1 k
      _ ≤ (2 * P : ℤ) ^ (k * (k + 1)) :=
        pow_le_pow_right₀ h2 (Nat.le_mul_of_pos_right k (Nat.succ_pos k))
  | cons p rest ih =>
    rcases p with ⟨h, m⟩
    simp only [List.length_cons] at hlen ⊢
    intro z hz0 hzP
    have hp := hbd (h, m) (List.mem_cons_self ..)
    have hrest := ih (by omega) (fun q hq => hbd q (List.mem_cons_of_mem _ hq))
    -- Note: eval z ≤ m^k * eval z = Q(z + h m^k) - Q(z) ≤ Q(z + h m^k)
    have hmk1 : (1 : ℤ) ≤ (m : ℤ) ^ k := one_le_pow₀ (by omega)
    have hnonneg : 0 ≤ (wooleyPsiPoly k ((h, m) :: rest)).eval z := by
      rw [Polynomial.eval_eq_sum_range]
      exact Finset.sum_nonneg (fun i _ =>
        mul_nonneg (wooleyPsiPoly_coeff_nonneg k _ i) (pow_nonneg hz0 i))
    have hQnonneg : 0 ≤ (wooleyPsiPoly k rest).eval z := by
      rw [Polynomial.eval_eq_sum_range]
      exact Finset.sum_nonneg (fun i _ =>
        mul_nonneg (wooleyPsiPoly_coeff_nonneg k _ i) (pow_nonneg hz0 i))
    have hstep := wooleyPsiPoly_cons_eval_mul k h m rest z
    have hle1 : (wooleyPsiPoly k ((h, m) :: rest)).eval z ≤
        (wooleyPsiPoly k rest).eval (z + (h : ℤ) * (m : ℤ) ^ k) := by
      nlinarith
    -- Compare Q(z + h m^k) with (1 + h m^k)^deg * Q(P) via coefficient comparison
    set Q := wooleyPsiPoly k rest
    set B : ℤ := (2 * P : ℤ) ^ (k + 1)
    have hz_shift : z + (h : ℤ) * (m : ℤ) ^ k ≤ B := by
      have h1 : (h : ℤ) * (m : ℤ) ^ k ≤ (P : ℤ) * (P : ℤ) ^ k :=
        mul_le_mul (by omega) (pow_le_pow_left₀ (by omega) (by omega) k) (pow_nonneg (by omega) k) (by omega)
      have h2 : (P : ℤ) * (P : ℤ) ^ k = (P : ℤ) ^ (k + 1) := by rw [pow_succ']
      have h3 : (2 : ℤ) ^ (k + 1) ≥ 2 := by
        calc (2 : ℤ) ^ (k + 1) ≥ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 2 := by norm_num
      have h4 : B = (2 : ℤ) ^ (k + 1) * (P : ℤ) ^ (k + 1) := by
        dsimp only [B]; rw [mul_pow]
      have h5 : (P : ℤ) ≤ (P : ℤ) ^ (k + 1) := le_self_pow₀ (by omega) (by omega)
      nlinarith
    have hQ_bound : Q.eval (z + (h : ℤ) * (m : ℤ) ^ k) ≤
        B ^ Q.natDegree * Q.eval 1 := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro i hi
      have hile : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hc := wooleyPsiPoly_coeff_nonneg k rest i
      have hB1 : 1 ≤ B := one_le_pow₀ (by omega)
      have hpow : (z + (h : ℤ) * (m : ℤ) ^ k) ^ i ≤ B ^ Q.natDegree := by
        calc (z + (h : ℤ) * (m : ℤ) ^ k) ^ i
            ≤ B ^ i := pow_le_pow_left₀ (add_nonneg (by omega) (mul_nonneg (by omega) (pow_nonneg (by omega) k))) hz_shift i
          _ ≤ B ^ Q.natDegree := pow_le_pow_right₀ hB1 hile
      simp only [one_pow, mul_one]
      calc Q.coeff i * (z + (h : ℤ) * (m : ℤ) ^ k) ^ i
          ≤ Q.coeff i * B ^ Q.natDegree := mul_le_mul_of_nonneg_left hpow hc
        _ = B ^ Q.natDegree * Q.coeff i := mul_comm _ _
    have hdeg_le : Q.natDegree ≤ k := by
      have hdl := wooleyPsiPoly_natDegree_and_leadingCoeff k rest (by omega)
        (fun q hq => (hbd q (List.mem_cons_of_mem _ hq)).1)
      have hQdeg : Q.natDegree = k - rest.length := hdl.1
      omega
    have hBdeg : B ^ Q.natDegree ≤ (2 * P : ℤ) ^ (k * (k + 1)) := by
      have hB1 : 1 ≤ B := one_le_pow₀ (by omega)
      calc B ^ Q.natDegree ≤ B ^ k := pow_le_pow_right₀ hB1 hdeg_le
        _ = (2 * P : ℤ) ^ ((k + 1) * k) := by dsimp only [B]; rw [← pow_mul]
        _ = (2 * P : ℤ) ^ (k * (k + 1)) := by rw [mul_comm (k + 1) k]
    have hQ1_le : Q.eval 1 ≤ ((2 * P : ℤ) ^ (k * (k + 1))) ^ (rest.length + 1) :=
      hrest 1 (by norm_num) (by omega)
    have hQ1_nonneg : 0 ≤ Q.eval 1 := by
      rw [Polynomial.eval_eq_sum_range]
      exact Finset.sum_nonneg (fun i _ => by
        simp only [one_pow, mul_one]; exact wooleyPsiPoly_coeff_nonneg k rest i)
    calc (wooleyPsiPoly k ((h, m) :: rest)).eval z
        ≤ Q.eval (z + (h : ℤ) * (m : ℤ) ^ k) := hle1
      _ ≤ B ^ Q.natDegree * Q.eval 1 := hQ_bound
      _ ≤ (2 * P : ℤ) ^ (k * (k + 1)) * ((2 * P : ℤ) ^ (k * (k + 1))) ^ (rest.length + 1) :=
        mul_le_mul hBdeg hQ1_le hQ1_nonneg (pow_nonneg (by omega) _)
      _ = ((2 * P : ℤ) ^ (k * (k + 1))) ^ (rest.length + 1 + 1) := by rw [← pow_succ']

/-- Upper bound on `(wooleyPsiPoly k params).derivative.eval z` as a power of `P`. -/
theorem wooleyPsiPoly_deriv_le_pow (k P : ℕ) (params : List (ℕ × ℕ))
    (hP : 2 ≤ P) (hlen : params.length ≤ k)
    (hbd : ∀ p ∈ params, 1 ≤ p.1 ∧ p.1 ≤ P ∧ 1 ≤ p.2 ∧ p.2 ≤ P)
    {z : ℤ} (hz : 1 ≤ z) (hzP : z ≤ (P : ℤ)) :
    (wooleyPsiPoly k params).derivative.eval z ≤
      (k : ℤ) * ((2 * P : ℤ) ^ (k * (k + 1))) ^ (k + 1) := by
  set Q := wooleyPsiPoly k params
  have hQdeg : Q.natDegree ≤ k := by
    have hdl := wooleyPsiPoly_natDegree_and_leadingCoeff k params hlen
      (fun q hq => (hbd q hq).1)
    have hQeq : Q.natDegree = k - params.length := hdl.1
    omega
  have h1 : Q.derivative.eval z ≤ (k : ℤ) * Q.eval z := by
    by_cases h0 : Q.natDegree = 0
    · have hQ0 : Q.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      rw [hQ0, Polynomial.eval_zero]
      have hQnonneg : 0 ≤ Q.eval z := by
        rw [Polynomial.eval_eq_sum_range]
        exact Finset.sum_nonneg (fun i _ =>
          mul_nonneg (wooleyPsiPoly_coeff_nonneg k params i) (pow_nonneg (by omega) i))
      positivity
    · rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
      have hsub : Finset.range (Q.derivative.natDegree + 1) ⊆ Finset.range Q.natDegree := by
        intro i hi
        rw [Finset.mem_range] at hi ⊢
        have := Polynomial.natDegree_derivative_lt h0
        omega
      calc ∑ i ∈ Finset.range (Q.derivative.natDegree + 1), Q.derivative.coeff i * z ^ i
          ≤ ∑ i ∈ Finset.range Q.natDegree, Q.derivative.coeff i * z ^ i := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
            intro i _ _
            rw [Polynomial.coeff_derivative]
            have hc := wooleyPsiPoly_coeff_nonneg k params (i + 1)
            have hz0 : 0 ≤ z := by omega
            positivity
        _ ≤ ∑ i ∈ Finset.range Q.natDegree, (k : ℤ) * (Q.coeff (i + 1) * z ^ (i + 1)) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            rw [Polynomial.coeff_derivative]
            have hilt : i + 1 ≤ k := by have := Finset.mem_range.mp hi; omega
            have hc := wooleyPsiPoly_coeff_nonneg k params (i + 1)
            have hpow : z ^ i ≤ z ^ (i + 1) := by
              rw [pow_succ]; nlinarith [pow_nonneg (by omega : 0 ≤ z) i]
            have hle_k : (((i : ℤ) + 1) : ℤ) * z ^ i ≤ (k : ℤ) * z ^ (i + 1) :=
              mul_le_mul (by omega) hpow (pow_nonneg (by omega) i) (by omega)
            nlinarith
        _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), (k : ℤ) * (Q.coeff i * z ^ i) := by
            rw [Finset.sum_range_succ']
            have h0c : 0 ≤ (k : ℤ) * (Q.coeff 0 * z ^ 0) := by
              have hc := wooleyPsiPoly_coeff_nonneg k params 0
              positivity
            linarith
  have h2 := wooleyPsiPoly_eval_and_deriv_le k params hP hlen hbd z (by omega) hzP
  have h3 : ((2 * P : ℤ) ^ (k * (k + 1))) ^ (params.length + 1) ≤
      ((2 * P : ℤ) ^ (k * (k + 1))) ^ (k + 1) :=
    pow_le_pow_right₀ (one_le_pow₀ (by omega)) (by omega)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 h3) (by omega))

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound
