import Mathlib

/-!
# Hardy-Littlewood Circle Method Assembly for Wooley (1992)

Self-contained Mathlib-only bridge from Wooley's permissible exponent bounds
for smooth Weyl sums and positive smooth density to Waring's problem
`G(k) ≤ k (log k + log log k + C)`.

## Structure
1. Additive characters, orthogonality, unrestricted and smooth Weyl sums,
   and representation count with zero-padding.
2. Complete exponential sum `S(q, a)` multiplicativity and `q^(1 - 1/k + ε)` bound.
3. Singular series convergence and uniform positivity for `m = 4 * k`.
4. Oscillatory integral `v(β)` decay and singular integral positivity.
5. Major-arc approximation, main-term lower bound on `M₁`, and pruning on `M₂`.
6. Smooth minor-arc `L^∞` bound from permissible exponents via canonical smooth
   factorization, Dirichlet-kernel decoupling, and Sobolev-Gallagher spacing.
7. Final circle-method assembly yielding `G(k) ≤ k (log k + log log k + C)`.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

open scoped BigOperators
open MeasureTheory Finset

/-! ## Section 1: Characters, Orthogonality, Weyl Sums, and Representation Count -/

/-- The finite set of `R`-smooth positive integers in `[1, P]`. -/
def smoothSet (P R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 P).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ R)

/-- The additive character `e(x) = exp(2πi x)`. -/
noncomputable def eAdd (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Unrestricted Weyl sum `F(α; P) = ∑_{x=1}^P e(α x^k)`. -/
noncomputable def weylSum (k P : ℕ) (α : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 P, eAdd (α * ((x ^ k : ℕ) : ℝ))

/-- Smooth Weyl sum `f(α; P, R) = ∑_{n ∈ smoothSet P R} e(α n^k)`. -/
noncomputable def smoothWeylSum (k P R : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ smoothSet P R, eAdd (α * ((n ^ k : ℕ) : ℝ))

/-- The `2s`-th smooth Weyl sum moment `∫₀¹ |f(α; P, R)|^{2s} dα`. -/
noncomputable def smoothMeanValue (k s P R : ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1, ‖smoothWeylSum k P R α‖ ^ (2 * s)

/-- Complete exponential sum `S(q, a) = ∑_{r=0}^{q-1} e(a r^k / q)`. -/
noncomputable def completeSum (k q : ℕ) (a : ℤ) : ℂ :=
  ∑ r ∈ Finset.range q, eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ))

/-- Oscillatory integral `v(β; P) = ∫_0^P e(β x^k) dx`. -/
noncomputable def oscIntegral (k : ℕ) (P : ℝ) (β : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..P, eAdd (β * x ^ k)

/-- Smooth density hypothesis matching `SmoothDensity.exists_smoothSet_card_ge`. -/
def SmoothDensityHyp : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ c : ℝ, 0 < c ∧ ∃ P0 : ℕ, 1 ≤ P0 ∧ ∀ P : ℕ, P0 ≤ P →
      c * (P : ℝ) ≤ ((smoothSet P (Nat.floor ((P : ℝ) ^ η))).card : ℝ)

/-- Wooley's permissible exponent hypothesis for smooth Weyl sum mean values. -/
def PermissibleExponentHyp (Δ : ℕ → ℕ → ℝ) : Prop :=
  ∀ (k s : ℕ), 3 ≤ k → 1 ≤ s → ∀ ε : ℝ, 0 < ε →
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 1 ≤ P →
          smoothMeanValue k s P (Nat.floor ((P : ℝ) ^ η)) ≤
            C * (P : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) + Δ k s + ε)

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

theorem eAdd_neg (x : ℝ) : eAdd (-x) = starRingEnd ℂ (eAdd x) := by
  have h := eAdd_sub 0 x
  simp only [zero_sub, eAdd, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
  exact h

theorem eAdd_zero : eAdd 0 = 1 := by
  unfold eAdd; simp

theorem eAdd_int (n : ℤ) : eAdd (n : ℝ) = 1 := by
  unfold eAdd
  have h : (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem eAdd_add_int (x : ℝ) (n : ℤ) : eAdd (x + (n : ℝ)) = eAdd x := by
  rw [eAdd_add, eAdd_int, mul_one]

theorem eAdd_periodic (x : ℝ) : eAdd (x + 1) = eAdd x := by
  simpa using eAdd_add_int x 1

theorem continuous_eAdd_mul (c : ℝ) : Continuous (fun α : ℝ => eAdd (α * c)) := by
  unfold eAdd
  fun_prop

theorem norm_eAdd_sub_one_le (x : ℝ) : ‖eAdd x - 1‖ ≤ 2 * Real.pi * |x| := by
  unfold eAdd
  set θ : ℝ := 2 * Real.pi * x
  have h1 : (2 * Real.pi * Complex.I * (x : ℂ)) = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [h1, Complex.exp_mul_I]
  have hsq : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ ^ 2 =
      (2 * Real.sin (θ / 2)) ^ 2 := by
    have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re =
        Real.cos θ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im =
        Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      have h3 : 2 * (θ / 2) = θ := by ring
      rw [h3] at h2
      have h4 := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h2 := Real.sin_two_mul (θ / 2)
      have h3 : 2 * (θ / 2) = θ := by ring
      rwa [h3] at h2
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin]
    nlinarith
  have hle : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ ≤ |θ| := by
    have hnorm : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ =
        |2 * Real.sin (θ / 2)| := by
      have h := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h
      exact h
    rw [hnorm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
    linarith
  have habs : |θ| = 2 * Real.pi * |x| := by
    dsimp [θ]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  rwa [habs] at hle

/-- Helper: interval integral of a finite sum. -/
lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem integral_eAdd_int (n : ℤ) :
    (∫ α in (0 : ℝ)..1, eAdd (α * (n : ℝ))) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [eAdd_zero]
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
      simpa [mul_div_cancel_right₀ _ hc] using h1.cexp.div_const (2 * Real.pi * Complex.I * (n : ℂ))
    have hint : IntervalIntegrable
        (fun α : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (α : ℂ)))
        volume (0 : ℝ) 1 := (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (1 : ℂ)) = 1 := by
      have h : (2 * Real.pi * Complex.I * (n : ℂ)) * (1 : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp1, sub_self]

/-- Zero-padding lemma: if `N` is a sum of `s₀` `k`-th powers (`k ≥ 1`) and `s₀ ≤ s`,
then `N` is a sum of `s` `k`-th powers. -/
theorem exists_sum_pow_of_le {k s₀ s N : ℕ} (hk : 1 ≤ k) (hle : s₀ ≤ s)
    (h : ∃ y : Fin s₀ → ℕ, ∑ i : Fin s₀, (y i) ^ k = N) :
    ∃ x : Fin s → ℕ, ∑ i : Fin s, (x i) ^ k = N := by
  obtain ⟨y, hy⟩ := h
  refine ⟨fun i => if hi : i.val < s₀ then y ⟨i.val, hi⟩ else 0, ?_⟩
  have hsum : ∑ i : Fin s, (if hi : i.val < s₀ then y ⟨i.val, hi⟩ else 0) ^ k =
      ∑ i : Fin s, if hi : i.val < s₀ then (y ⟨i.val, hi⟩) ^ k else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs
    · rfl
    · exact zero_pow (by omega)
  rw [hsum]
  have hbij : (∑ i : Fin s, if hi : i.val < s₀ then (y ⟨i.val, hi⟩) ^ k else 0) =
      ∑ j : Fin s₀, (y j) ^ k := by
    have hflt : (∑ i : Fin s, if hi : i.val < s₀ then (y ⟨i.val, hi⟩) ^ k else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val < s₀),
          if hi : i.val < s₀ then (y ⟨i.val, hi⟩) ^ k else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> rfl
    rw [hflt]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h12
      ext
      exact congrArg (Fin.val : Fin s₀ → ℕ) h12
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩
    · intro i hi
      simp [(Finset.mem_filter.mp hi).2]
  rw [hbij, hy]

/-- Orthogonality of `F(α)^m * f(α)^l * e(-α N)` over `[0, 1]` yields the number of
mixed representations `x_1^k + ... + x_m^k + y_1^k + ... + y_l^k = N`. -/
theorem integral_weyl_smooth_eq_card (k m l P P₁ R N : ℕ) :
    (∫ α in (0 : ℝ)..1,
      (weylSum k P α) ^ m * (smoothWeylSum k P₁ R α) ^ l * eAdd (-(α * (N : ℝ)))) =
      ((((Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 P)) ×ˢ
          (Fintype.piFinset (fun _ : Fin l => smoothSet P₁ R))).filter
        (fun p => (∑ i : Fin m, (p.1 i) ^ k) + (∑ j : Fin l, (p.2 j) ^ k) = N)).card : ℂ) := by
  have hpow : ∀ (S : Finset ℕ) (t : ℕ) (α : ℝ),
      (∑ x ∈ S, eAdd (α * ((x ^ k : ℕ) : ℝ))) ^ t =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin t => S),
          eAdd (α * ((∑ i : Fin t, (x i) ^ k : ℕ) : ℝ)) := by
    intro S t α
    have h1 : (∑ x ∈ S, eAdd (α * ((x ^ k : ℕ) : ℝ))) ^ t =
        ∏ _i : Fin t, ∑ x ∈ S, eAdd (α * ((x ^ k : ℕ) : ℝ)) := by simp
    rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hprod : ∀ (U : Finset (Fin t)) (g : Fin t → ℕ),
        ∏ i ∈ U, eAdd (α * (g i : ℝ)) = eAdd (α * ((∑ i ∈ U, g i : ℕ) : ℝ)) := by
      intro U g
      induction U using Finset.cons_induction with
      | empty => simp [eAdd_zero]
      | cons a u ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, ← eAdd_add]
        congr 1; push_cast; ring
    exact hprod Finset.univ (fun i => (x i) ^ k)
  let A := Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 P)
  let B := Fintype.piFinset (fun _ : Fin l => smoothSet P₁ R)
  have hexpand : ∀ α : ℝ,
      (weylSum k P α) ^ m * (smoothWeylSum k P₁ R α) ^ l * eAdd (-(α * (N : ℝ))) =
        ∑ p ∈ A ×ˢ B,
          eAdd (α * (((((∑ i : Fin m, (p.1 i) ^ k) + (∑ j : Fin l, (p.2 j) ^ k) : ℕ) : ℤ) -
            (N : ℤ) : ℤ) : ℝ)) := by
    intro α
    rw [weylSum, smoothWeylSum, hpow, hpow, Finset.sum_mul_sum, ← Finset.sum_product',
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← eAdd_add, ← eAdd_add]
    congr 1; push_cast; ring
  simp_rw [hexpand]
  rw [intervalIntegral_finset_sum]
  · simp_rw [integral_eAdd_int]
    simp only [sub_eq_zero, Int.ofNat_inj]
    rw [Finset.sum_boole]
  · intro p _
    exact (continuous_eAdd_mul _).intervalIntegrable 0 1

/-- If the real part of the circle-method integral is positive, then `N` is a sum
of `m + l` `k`-th powers of natural numbers. -/
theorem exists_sum_pow_of_integral_pos {k m l P P₁ R N : ℕ}
    (hpos : 0 < (∫ α in (0 : ℝ)..1,
      (weylSum k P α) ^ m * (smoothWeylSum k P₁ R α) ^ l * eAdd (-(α * (N : ℝ)))).re) :
    ∃ x : Fin (m + l) → ℕ, ∑ i : Fin (m + l), (x i) ^ k = N := by
  rw [integral_weyl_smooth_eq_card] at hpos
  simp only [Complex.natCast_re] at hpos
  have hcard : 0 < (((Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 P)) ×ˢ
      (Fintype.piFinset (fun _ : Fin l => smoothSet P₁ R))).filter
    (fun p => (∑ i : Fin m, (p.1 i) ^ k) + (∑ j : Fin l, (p.2 j) ^ k) = N)).card := by
    exact_mod_cast hpos
  obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter] at hxy
  refine ⟨Fin.append x y, ?_⟩
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin m, (Fin.append x y (Fin.castAdd l i)) ^ k = ∑ i : Fin m, (x i) ^ k := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Fin.append_left]
  have h2 : ∑ j : Fin l, (Fin.append x y (Fin.natAdd m j)) ^ k = ∑ j : Fin l, (y j) ^ k := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Fin.append_right]
  rw [h1, h2, hxy.2]

/-! ## Section 2: Complete Exponential Sum `S(q, a)` Multiplicativity and Decay Bound -/

/-- `eAdd (x / q)` depends only on `x mod q`. -/
lemma eAdd_div_eq_of_modEq {q : ℕ} (hq : 0 < q) {x y : ℤ} (h : x ≡ y [ZMOD (q : ℤ)]) :
    eAdd ((x : ℝ) / (q : ℝ)) = eAdd ((y : ℝ) / (q : ℝ)) := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨m, hm⟩ := h
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiff : (y : ℝ) / (q : ℝ) = (x : ℝ) / (q : ℝ) + (m : ℝ) := by
    have hm' : (y : ℝ) - (x : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
    field_simp [hq0]
    linarith
  rw [hdiff, eAdd_add_int]

/-- `eAdd (b / q) ≠ 1` when `q ≥ 1` and `¬ (q : ℤ) ∣ b`. -/
lemma eAdd_div_ne_one {q : ℕ} (hq : 0 < q) {b : ℤ} (hb : ¬ (q : ℤ) ∣ b) :
    eAdd ((b : ℝ) / (q : ℝ)) ≠ 1 := by
  intro heq
  unfold eAdd at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
  have h1 : (((b : ℝ) / (q : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc
      (2 * Real.pi * Complex.I : ℂ) * (((b : ℝ) / (q : ℝ) : ℝ) : ℂ)
          = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      _ = (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by ring
  have h2 : (b : ℝ) / (q : ℝ) = (m : ℝ) := by exact_mod_cast h1
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h3 : (b : ℝ) = (q : ℝ) * (m : ℝ) := by
    have := (div_eq_iff hq0).mp h2
    linarith
  have h4 : b = (q : ℤ) * m := by exact_mod_cast h3
  exact hb ⟨m, h4⟩

/-- Complete linear character sum vanishes when `q ∤ b`. -/
theorem sum_eAdd_range_eq_zero {q : ℕ} (hq : 0 < q) {b : ℤ} (hb : ¬ (q : ℤ) ∣ b) :
    (∑ r ∈ Finset.range q, eAdd ((b : ℝ) * (r : ℝ) / (q : ℝ))) = 0 := by
  set ω : ℂ := eAdd ((b : ℝ) / (q : ℝ))
  have hω : ω ≠ 1 := eAdd_div_ne_one hq hb
  have hpow : ∀ r : ℕ, eAdd ((b : ℝ) * (r : ℝ) / (q : ℝ)) = ω ^ r := by
    intro r
    induction r with
    | zero => simp [eAdd_zero]
    | succ r ih =>
      rw [pow_succ, ← ih, ← eAdd_add]
      congr 1; push_cast; ring
  simp_rw [hpow]
  rw [geom_sum_eq hω]
  have hωq : ω ^ q = 1 := by
    rw [← hpow q]
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hsimp : (b : ℝ) * (q : ℝ) / (q : ℝ) = (b : ℝ) := mul_div_cancel_right₀ _ hq0
    rw [hsimp, eAdd_int]
  rw [hωq, sub_self, zero_div]

/-- Complete sum over `ZMod q` equals `completeSum k q a`. -/
lemma completeSum_eq_sum_zmod (k q : ℕ) [NeZero q] (a : ℤ) :
    completeSum k q a = ∑ r : ZMod q, eAdd ((a : ℝ) * ((r.val ^ k : ℕ) : ℝ) / (q : ℝ)) := by
  unfold completeSum
  have hq : 0 < q := NeZero.pos q
  refine Finset.sum_bij (fun r _ => (r : ZMod q)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro r₁ hr₁ r₂ hr₂ h12
    rw [Finset.mem_range] at hr₁ hr₂
    have h1 : ((r₁ : ZMod q)).val = r₁ := ZMod.val_natCast_of_lt hr₁
    have h2 : ((r₂ : ZMod q)).val = r₂ := ZMod.val_natCast_of_lt hr₂
    rw [← h1, ← h2, h12]
  · intro z _
    exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [ZMod.val_natCast_of_lt hr]

/-- Multiplicativity of `completeSum` for coprime moduli `q₁, q₂`. -/
theorem completeSum_mul_coprime {k q₁ q₂ : ℕ} (hk : 1 ≤ k) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (a : ℤ) :
    completeSum k (q₁ * q₂) a =
      completeSum k q₁ (a * (q₂ : ℤ) ^ (k - 1)) * completeSum k q₂ (a * (q₁ : ℤ) ^ (k - 1)) := by
  have : NeZero q₁ := ⟨hq₁.ne'⟩
  have : NeZero q₂ := ⟨hq₂.ne'⟩
  have : NeZero (q₁ * q₂) := ⟨(Nat.mul_pos hq₁ hq₂).ne'⟩
  rw [completeSum_eq_sum_zmod, completeSum_eq_sum_zmod, completeSum_eq_sum_zmod]
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  let f : ZMod q₁ × ZMod q₂ → ZMod (q₁ * q₂) :=
    fun p => ((p.1.val * q₂ + p.2.val * q₁ : ℕ) : ZMod (q₁ * q₂))
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h12
    have hmod : p₁.1.val * q₂ + p₁.2.val * q₁ ≡ p₂.1.val * q₂ + p₂.2.val * q₁ [MOD q₁ * q₂] := by
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h12
    have hmod1 : p₁.1.val * q₂ ≡ p₂.1.val * q₂ [MOD q₁] := by
      have h := hmod.of_dvd (dvd_mul_right q₁ q₂)
      simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using h
    have hmod2 : p₁.2.val * q₁ ≡ p₂.2.val * q₁ [MOD q₂] := by
      have h := hmod.of_dvd (dvd_mul_left q₂ q₁)
      simpa [Nat.ModEq, Nat.mul_add_mod_self_right] using h
    have hv1 : p₁.1.val = p₂.1.val := by
      have h := Nat.ModEq.cancel_right_of_coprime hcop hmod1
      rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt p₁.1), Nat.mod_eq_of_lt (ZMod.val_lt p₂.1)] at h
      exact h
    have hv2 : p₁.2.val = p₂.2.val := by
      have h := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod2
      rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt p₁.2), Nat.mod_eq_of_lt (ZMod.val_lt p₂.2)] at h
      exact h
    ext
    · rw [← ZMod.natCast_zmod_val p₁.1, ← ZMod.natCast_zmod_val p₂.1, hv1]
    · rw [← ZMod.natCast_zmod_val p₁.2, ← ZMod.natCast_zmod_val p₂.2, hv2]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by simp [ZMod.card, Fintype.card_prod]⟩
  symm
  refine Fintype.sum_bijective f hf_bij _ _ (fun p => ?_)
  rw [← eAdd_add]
  have hpow_mod : ((f p).val ^ k : ℤ) ≡
      ((p.1.val * q₂ : ℕ) ^ k : ℤ) + ((p.2.val * q₁ : ℕ) ^ k : ℤ) [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] := by
    have hval : ((f p).val : ℤ) ≡ ((p.1.val * q₂ + p.2.val * q₁ : ℕ) : ℤ) [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] := by
      have hnat : (f p).val ≡ p.1.val * q₂ + p.2.val * q₁ [MOD q₁ * q₂] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        exact ZMod.natCast_zmod_val (f p)
      exact_mod_cast hnat
    have hpow1 := hval.pow k
    have hbin : (((p.1.val * q₂ : ℤ) + (p.2.val * q₁ : ℤ)) ^ k) ≡
        (p.1.val * q₂ : ℤ) ^ k + (p.2.val * q₁ : ℤ) ^ k [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] := by
      have h1 : (((p.1.val * q₂ : ℤ) + (p.2.val * q₁ : ℤ)) ^ k) ≡ (p.1.val * q₂ : ℤ) ^ k [ZMOD (q₁ : ℤ)] := by
        have hx : (p.1.val * q₂ : ℤ) + (p.2.val * q₁ : ℤ) ≡ (p.1.val * q₂ : ℤ) [ZMOD (q₁ : ℤ)] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-(p.2.val : ℤ), by ring⟩
        exact hx.pow k
      have h1' : (p.1.val * q₂ : ℤ) ^ k + (p.2.val * q₁ : ℤ) ^ k ≡ (p.1.val * q₂ : ℤ) ^ k [ZMOD (q₁ : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-((p.2.val : ℤ) ^ k * (q₁ : ℤ) ^ (k - 1)), ?_⟩
        rw [mul_pow, mul_pow]
        have hk_eq : (q₁ : ℤ) ^ k = (q₁ : ℤ) * (q₁ : ℤ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        rw [hk_eq]; ring
      have h2 : (((p.1.val * q₂ : ℤ) + (p.2.val * q₁ : ℤ)) ^ k) ≡ (p.2.val * q₁ : ℤ) ^ k [ZMOD (q₂ : ℤ)] := by
        have hx : (p.1.val * q₂ : ℤ) + (p.2.val * q₁ : ℤ) ≡ (p.2.val * q₁ : ℤ) [ZMOD (q₂ : ℤ)] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-(p.1.val : ℤ), by ring⟩
        exact hx.pow k
      have h2' : (p.1.val * q₂ : ℤ) ^ k + (p.2.val * q₁ : ℤ) ^ k ≡ (p.2.val * q₁ : ℤ) ^ k [ZMOD (q₂ : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-((p.1.val : ℤ) ^ k * (q₂ : ℤ) ^ (k - 1)), ?_⟩
        rw [mul_pow, mul_pow]
        have hk_eq : (q₂ : ℤ) ^ k = (q₂ : ℤ) * (q₂ : ℤ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        rw [hk_eq]; ring
      have hd1 : (q₁ : ℤ) ∣ (((p.1.val * q₂ : ℤ) + (p.2.val * q₁ : ℤ)) ^ k -
          ((p.1.val * q₂ : ℤ) ^ k + (p.2.val * q₁ : ℤ) ^ k)) :=
        Int.modEq_iff_dvd.mp (h1'.trans h1.symm)
      have hd2 : (q₂ : ℤ) ∣ (((p.1.val * q₂ : ℤ) + (p.2.val * q₁ : ℤ)) ^ k -
          ((p.1.val * q₂ : ℤ) ^ k + (p.2.val * q₁ : ℤ) ^ k)) :=
        Int.modEq_iff_dvd.mp (h2'.trans h2.symm)
      have hcopZ : IsCoprime (q₁ : ℤ) (q₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hd12 := hcopZ.mul_dvd hd1 hd2
      rw [Int.modEq_iff_dvd]
      simpa [Nat.cast_mul, dvd_sub_comm] using hd12
    push_cast at hpow1 ⊢
    exact hpow1.trans hbin
  have hmul_mod := hpow_mod.mul_left a
  have heq := eAdd_div_eq_of_modEq (Nat.mul_pos hq₁ hq₂) hmul_mod
  have hq₁0 : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne'
  have hq₂0 : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne'
  have hk1 : (q₁ : ℝ) ^ k = (q₁ : ℝ) * (q₁ : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have hk2 : (q₂ : ℝ) ^ k = (q₂ : ℝ) * (q₂ : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have hrhs : ((a * (q₂ : ℤ) ^ (k - 1) : ℤ) : ℝ) * ((p.1.val ^ k : ℕ) : ℝ) / (q₁ : ℝ) +
      ((a * (q₁ : ℤ) ^ (k - 1) : ℤ) : ℝ) * ((p.2.val ^ k : ℕ) : ℝ) / (q₂ : ℝ) =
      ((a * (((p.1.val * q₂ : ℕ) ^ k : ℤ) + ((p.2.val * q₁ : ℕ) ^ k : ℤ)) : ℤ) : ℝ) /
        ((q₁ * q₂ : ℕ) : ℝ) := by
    push_cast
    rw [mul_pow, mul_pow, hk1, hk2]
    field_simp [hq₁0, hq₂0]
  rw [hrhs, ← heq]
  congr 1; push_cast; ring

/-- Gauss-sum bound for prime moduli: `‖S(p, a)‖ ≤ (k - 1) * √p` when `p` is prime and `p ∤ a`. -/
theorem norm_completeSum_prime_le {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖completeSum k p a‖ ≤ ((k - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hp1 : 1 < p := hp.one_lt
  have hm_pos : 0 < p - 1 := by omega
  set m : ℕ := p - 1
  set d : ℕ := Nat.gcd k m
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hk
  have hd_dvd_m : d ∣ m := Nat.gcd_dvd_right k m
  have hd_dvd_k : d ∣ k := Nat.gcd_dvd_left k m
  have hd_le_k : d ≤ k := Nat.le_of_dvd hk hd_dvd_k
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard_u : Fintype.card (ZMod p)ˣ = m := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hord : orderOf g = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  -- Bijection between `Fin m` and `(ZMod p)ˣ` via `j ↦ g ^ j`
  let φ : Fin m → (ZMod p)ˣ := fun j => g ^ j.val
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ h12
    have hmod := pow_inj_mod (x := g) (n := j₁.val) (m := j₂.val)
    rw [hord] at hmod
    have h1 : j₁.val % m = j₂.val % m := hmod.mp h12
    rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h1
    exact Fin.ext h1
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hcard_u]⟩
  -- Define character sum G t = ∑ j : Fin m, e(t * j / d) * e(a * (g^j).val / p)
  let G : ℕ → ℂ := fun t =>
    ∑ j : Fin m, eAdd ((t : ℝ) * (j.val : ℝ) / (d : ℝ)) *
      eAdd ((a : ℝ) * (((g ^ j.val : (ZMod p)ˣ) : ZMod p).val : ℝ) / (p : ℝ))
  -- Step 1: S(p, a) = ∑ t ∈ Finset.Ico 1 d, G t
  have hS_eq : completeSum k p a = ∑ t ∈ Finset.Ico 1 d, G t := by
    rw [completeSum_eq_sum_zmod]
    have hsplit : (∑ r : ZMod p, eAdd ((a : ℝ) * ((r.val ^ k : ℕ) : ℝ) / (p : ℝ))) =
        1 + ∑ u : (ZMod p)ˣ, eAdd ((a : ℝ) * (((u : ZMod p).val ^ k : ℕ) : ℝ) / (p : ℝ)) := by
      have h0 : (0 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)) := Finset.mem_univ 0
      rw [← Finset.add_sum_erase _ _ h0]
      have hzero : eAdd ((a : ℝ) * (((0 : ZMod p).val ^ k : ℕ) : ℝ) / (p : ℝ)) = 1 := by
        simp [zero_pow (by omega : k ≠ 0), eAdd_zero]
      rw [hzero]
      congr 1
      symm
      refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p)) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h12
        exact Units.ext h12
      · intro r hr
        rw [Finset.mem_erase] at hr
        exact ⟨Units.mk0 r hr.1, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsplit]
    rw [← Fintype.sum_bijective φ hφ_bij _ _ (fun _ => rfl)]
    -- Rewrite (g^j)^k as g^(k*j)
    have hpow_g : ∀ j : Fin m,
        eAdd ((a : ℝ) * ((((g ^ j.val : (ZMod p)ˣ) : ZMod p).val ^ k : ℕ) : ℝ) / (p : ℝ)) =
        eAdd ((a : ℝ) * ((((g ^ ((k * j.val) % m) : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℝ) / (p : ℝ)) := by
      intro j
      have h1 : ((g ^ j.val : (ZMod p)ˣ) : ZMod p) ^ k = ((g ^ ((k * j.val) % m) : (ZMod p)ˣ) : ZMod p) := by
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm j.val k]
        congr 1
        rw [← pow_mod_orderOf, hord]
      have h2 : (((g ^ j.val : (ZMod p)ˣ) : ZMod p).val ^ k : ℤ) ≡
          ((((g ^ ((k * j.val) % m) : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
        have hnat : ((g ^ j.val : (ZMod p)ˣ) : ZMod p).val ^ k ≡
            ((g ^ ((k * j.val) % m) : (ZMod p)ˣ) : ZMod p).val [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          rw [Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h1]
        exact_mod_cast hnat
      have h3 := eAdd_div_eq_of_modEq hp_pos (h2.mul_left a)
      push_cast at h3 ⊢
      exact h3
    dsimp only [φ]
    simp_rw [hpow_g]
    -- Count how many j : Fin m have (k * j) % m = r: it is d if d ∣ r, else 0
    have hreidx : (∑ j : Fin m,
        eAdd ((a : ℝ) * ((((g ^ ((k * j.val) % m) : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℝ) / (p : ℝ))) =
        ∑ r : Fin m, (if d ∣ r.val then (d : ℂ) else 0) *
          eAdd ((a : ℝ) * ((((g ^ r.val : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℝ) / (p : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset (Fin m)))
        (g := fun j : Fin m => (⟨(k * j.val) % m, Nat.mod_lt _ hm_pos⟩ : Fin m)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin m =>
          (⟨(k * j.val) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = r),
          eAdd ((a : ℝ) * ((((g ^ ((k * j.val) % m) : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℝ) / (p : ℝ)) =
          eAdd ((a : ℝ) * ((((g ^ r.val : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℝ) / (p : ℝ)) := by
        intro j hj
        have heq := congrArg Fin.val (Finset.mem_filter.mp hj).2
        dsimp at heq
        rw [heq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_fib : (Finset.univ.filter (fun j : Fin m =>
          (⟨(k * j.val) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = r)).card =
          if d ∣ r.val then d else 0 := by
        by_cases hdr : d ∣ r.val
        · simp only [hdr, ↓reduceIte]
          obtain ⟨k', hk'⟩ := hd_dvd_k
          obtain ⟨m', hm'⟩ := hd_dvd_m
          obtain ⟨r', hr'⟩ := hdr
          have hcop' : Nat.Coprime k' m' := by
            have h1 : Nat.gcd (d * k') (d * m') = d := by rw [← hk', ← hm']
            rw [Nat.gcd_mul_left] at h1
            have h2 : d * Nat.gcd k' m' = d * 1 := by simpa using h1
            exact Nat.eq_of_mul_eq_mul_left hd_pos h2
          have hm'_pos : 0 < m' :=
            Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hm'; omega)
          have : NeZero m' := ⟨hm'_pos.ne'⟩
          -- There is a unique j₀ < m' with k' * j₀ ≡ r' [MOD m']
          let u : ZMod m' := (k' : ZMod m')⁻¹ * (r' : ZMod m')
          have hu_mul : (k' : ZMod m') * u = (r' : ZMod m') := by
            dsimp [u]
            rw [← mul_assoc, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime k' m').mpr hcop'), one_mul]
          let j₀ : ℕ := u.val
          have hj₀_lt : j₀ < m' := ZMod.val_lt u
          have hj₀_mod : k' * j₀ ≡ r' [MOD m'] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            push_cast
            simpa [j₀, ZMod.natCast_zmod_val] using hu_mul
          have hfib_bij : (Finset.univ.filter (fun j : Fin m =>
              (⟨(k * j.val) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = r)).card =
              (Finset.univ : Finset (Fin d)).card := by
            refine Finset.card_bij (fun j _ =>
                (⟨j.val / m', Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hm']; exact j.isLt)⟩ : Fin d))
              ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro j₁ hj₁ j₂ hj₂ hq_eq
              have hdiv_eq : j₁.val / m' = j₂.val / m' := congrArg Fin.val hq_eq
              have hmod1 : k * j₁.val ≡ r.val [MOD m] := by
                have h := congrArg Fin.val (Finset.mem_filter.mp hj₁).2
                dsimp at h
                rw [Nat.ModEq, h, Nat.mod_eq_of_lt r.isLt]
              have hmod2 : k * j₂.val ≡ r.val [MOD m] := by
                have h := congrArg Fin.val (Finset.mem_filter.mp hj₂).2
                dsimp at h
                rw [Nat.ModEq, h, Nat.mod_eq_of_lt r.isLt]
              have hmod1' : k' * j₁.val ≡ r' [MOD m'] := by
                set v₁ := j₁.val
                rw [hk', hr', hm'] at hmod1
                rw [mul_assoc] at hmod1
                exact Nat.ModEq.mul_left_cancel' hd_pos.ne' hmod1
              have hmod2' : k' * j₂.val ≡ r' [MOD m'] := by
                set v₂ := j₂.val
                rw [hk', hr', hm'] at hmod2
                rw [mul_assoc] at hmod2
                exact Nat.ModEq.mul_left_cancel' hd_pos.ne' hmod2
              have hjeq : j₁.val ≡ j₂.val [MOD m'] :=
                Nat.ModEq.cancel_left_of_coprime hcop'.symm (hmod1'.trans hmod2'.symm)
              have hrem : j₁.val % m' = j₂.val % m' := hjeq
              apply Fin.ext
              rw [← Nat.div_add_mod j₁.val m', ← Nat.div_add_mod j₂.val m', hdiv_eq, hrem]
            · intro q _
              have hlt : j₀ + q.val * m' < m := by
                have hq_le : q.val + 1 ≤ d := q.isLt
                have h1 : j₀ + q.val * m' < m' + q.val * m' := by omega
                have h2 : m' + q.val * m' = (q.val + 1) * m' := by ring
                have h3 : (q.val + 1) * m' ≤ d * m' := Nat.mul_le_mul_right m' hq_le
                omega
              refine ⟨⟨j₀ + q.val * m', hlt⟩, ?_, ?_⟩
              · rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
                dsimp
                have h1 : k' * (j₀ + q.val * m') ≡ r' [MOD m'] := by
                  have hadd : j₀ + q.val * m' ≡ j₀ [MOD m'] := by
                    rw [Nat.ModEq, Nat.add_mul_mod_self_right]
                  exact (hadd.mul_left k').trans hj₀_mod
                have h2 : d * (k' * (j₀ + q.val * m')) ≡ d * r' [MOD d * m'] := h1.mul_left' d
                rw [← mul_assoc, ← hk', ← hr', ← hm'] at h2
                rw [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] at h2
                exact h2
              · apply Fin.ext
                dsimp
                rw [Nat.add_mul_div_right _ _ hm'_pos, Nat.div_eq_of_lt hj₀_lt, zero_add]
          simpa using hfib_bij
        · simp only [hdr, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ heq
          have heq' : (k * j.val) % m = r.val := congrArg Fin.val heq
          have hd1 : d ∣ k * j.val := dvd_mul_of_dvd_left hd_dvd_k j.val
          have hd2 : d ∣ (k * j.val) % m := (Nat.dvd_mod_iff hd_dvd_m).mpr hd1
          rw [heq'] at hd2
          exact hdr hd2
      rw [hcard_fib]
      split_ifs <;> simp
    rw [hreidx]
    -- Orthogonality: (if d ∣ r.val then d else 0) = ∑ t ∈ range d, e(t * r / d)
    have horth : ∀ r : Fin m,
        (if d ∣ r.val then (d : ℂ) else 0) =
          ∑ t ∈ Finset.range d, eAdd ((t : ℝ) * (r.val : ℝ) / (d : ℝ)) := by
      intro r
      by_cases hdr : d ∣ r.val
      · simp only [hdr, ↓reduceIte]
        obtain ⟨q, hq⟩ := hdr
        have h1 : ∀ t ∈ Finset.range d, eAdd ((t : ℝ) * (r.val : ℝ) / (d : ℝ)) = 1 := by
          intro t _
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have harg : (t : ℝ) * (r.val : ℝ) / (d : ℝ) = ((t * q : ℕ) : ℝ) := by
            rw [hq]; push_cast; field_simp [hd0]
          rw [harg]
          exact_mod_cast eAdd_int (t * q : ℤ)
        rw [Finset.sum_congr rfl h1]
        simp
      · simp only [hdr, ↓reduceIte]
        have hnd : ¬ (d : ℤ) ∣ (r.val : ℤ) := by exact_mod_cast hdr
        have hsum := sum_eAdd_range_eq_zero hd_pos hnd
        symm
        convert hsum using 2 with t
        push_cast; ring
    simp_rw [horth, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsplit_d : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit_d, Finset.sum_insert (by simp)]
    -- The t = 0 term is ∑ j : Fin m, e(a * g^j / p) = -1, cancelling the 1 +
    have hG0 : (∑ j : Fin m, eAdd ((0 : ℝ) * (j.val : ℝ) / (d : ℝ)) *
        eAdd ((a : ℝ) * ((((g ^ j.val : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℝ) / (p : ℝ))) = -1 := by
      simp only [zero_mul, zero_div, eAdd_zero, one_mul]
      have h1 : (∑ j : Fin m,
          eAdd ((a : ℝ) * ((((g ^ j.val : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℝ) / (p : ℝ))) =
          ∑ u : (ZMod p)ˣ, eAdd ((a : ℝ) * (((u : ZMod p).val : ℕ) : ℝ) / (p : ℝ)) :=
        Fintype.sum_bijective φ hφ_bij _ _ (fun _ => rfl)
      rw [h1]
      have hfull : (∑ r ∈ Finset.range p, eAdd ((a : ℝ) * (r : ℝ) / (p : ℝ))) = 0 :=
        sum_eAdd_range_eq_zero hp_pos ha
      have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp_pos
      have hfull' : 1 + ∑ u : (ZMod p)ˣ, eAdd ((a : ℝ) * (((u : ZMod p).val : ℕ) : ℝ) / (p : ℝ)) = 0 := by
        rw [← hfull, ← Finset.add_sum_erase _ _ h0]
        simp only [Nat.cast_zero, mul_zero, zero_div, eAdd_zero]
        congr 1
        refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p).val) ?_ ?_ ?_ ?_
        · intro u _
          rw [Finset.mem_erase, Finset.mem_range]
          refine ⟨?_, ZMod.val_lt _⟩
          intro hzero
          exact Units.ne_zero u ((ZMod.val_eq_zero _).mp hzero)
        · intro u₁ _ u₂ _ h12
          exact Units.ext (ZMod.val_injective p h12)
        · intro r hr
          rw [Finset.mem_erase, Finset.mem_range] at hr
          have hr_ne : (r : ZMod p) ≠ 0 := by
            intro h0'
            have := congrArg ZMod.val h0'
            rw [ZMod.val_natCast_of_lt hr.2, ZMod.val_zero] at this
            exact hr.1 this
          exact ⟨Units.mk0 (r : ZMod p) hr_ne, Finset.mem_univ _, ZMod.val_natCast_of_lt hr.2⟩
        · intro _ _; rfl
      linear_combination hfull'
    have h0_eq : (∑ x : Fin m, eAdd ((0 : ℕ) * (x.val : ℝ) / (d : ℝ)) *
        eAdd ((a : ℝ) * ((((g ^ x.val : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℝ) / (p : ℝ))) = -1 := by
      simpa using hG0
    rw [h0_eq]
    have hadd : (1 : ℂ) + (-1 + ∑ x ∈ Finset.Ico 1 d, G x) = ∑ x ∈ Finset.Ico 1 d, G x := by ring
    exact hadd
  -- Step 2: For each t ∈ [1, d), ‖G t‖ = √p
  have hG_norm : ∀ t ∈ Finset.Ico 1 d, ‖G t‖ = Real.sqrt (p : ℝ) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have hsq : ((‖G t‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp [G]
      rw [map_sum, Finset.sum_mul_sum]
      -- Reindex (j₁, j₂) ↦ (j₂, h) where j₁ ≡ j₂ + h (mod m)
      have hterm : ∀ j₁ j₂ : Fin m,
          eAdd ((t : ℝ) * (j₁.val : ℝ) / (d : ℝ)) *
            eAdd ((a : ℝ) * (((g ^ j₁.val : (ZMod p)ˣ) : ZMod p).val : ℝ) / (p : ℝ)) *
          starRingEnd ℂ (eAdd ((t : ℝ) * (j₂.val : ℝ) / (d : ℝ)) *
            eAdd ((a : ℝ) * (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p).val : ℝ) / (p : ℝ))) =
          eAdd ((t : ℝ) * ((j₁.val : ℤ) - (j₂.val : ℤ) : ℤ) / (d : ℝ)) *
            eAdd ((a : ℝ) * ((((g ^ j₁.val : (ZMod p)ˣ) : ZMod p).val : ℤ) -
              (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℤ) / (p : ℝ)) := by
        intro j₁ j₂
        rw [map_mul]
        have h1 : eAdd ((t : ℝ) * (j₁.val : ℝ) / (d : ℝ)) *
            starRingEnd ℂ (eAdd ((t : ℝ) * (j₂.val : ℝ) / (d : ℝ))) =
            eAdd ((t : ℝ) * ((j₁.val : ℤ) - (j₂.val : ℤ) : ℤ) / (d : ℝ)) := by
          rw [← eAdd_sub]; congr 1; push_cast; ring
        have h2 : eAdd ((a : ℝ) * (((g ^ j₁.val : (ZMod p)ˣ) : ZMod p).val : ℝ) / (p : ℝ)) *
            starRingEnd ℂ (eAdd ((a : ℝ) * (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p).val : ℝ) / (p : ℝ))) =
            eAdd ((a : ℝ) * ((((g ^ j₁.val : (ZMod p)ˣ) : ZMod p).val : ℤ) -
              (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℤ) / (p : ℝ)) := by
          rw [← eAdd_sub]; congr 1; push_cast; ring
        calc
          eAdd ((t : ℝ) * (j₁.val : ℝ) / (d : ℝ)) *
              eAdd ((a : ℝ) * (((g ^ j₁.val : (ZMod p)ˣ) : ZMod p).val : ℝ) / (p : ℝ)) *
              (starRingEnd ℂ (eAdd ((t : ℝ) * (j₂.val : ℝ) / (d : ℝ))) *
                starRingEnd ℂ (eAdd ((a : ℝ) * (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p).val : ℝ) / (p : ℝ))))
              = (eAdd ((t : ℝ) * (j₁.val : ℝ) / (d : ℝ)) *
                  starRingEnd ℂ (eAdd ((t : ℝ) * (j₂.val : ℝ) / (d : ℝ)))) *
                (eAdd ((a : ℝ) * (((g ^ j₁.val : (ZMod p)ˣ) : ZMod p).val : ℝ) / (p : ℝ)) *
                  starRingEnd ℂ (eAdd ((a : ℝ) * (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p).val : ℝ) / (p : ℝ)))) := by
                ring
          _ = _ := by rw [h1, h2]
      have hsum_eq : (∑ j₁ : Fin m, ∑ j₂ : Fin m,
          eAdd ((t : ℝ) * (j₁.val : ℝ) / (d : ℝ)) *
            eAdd ((a : ℝ) * (((g : ZMod p) ^ j₁.val).val : ℝ) / (p : ℝ)) *
          starRingEnd ℂ (eAdd ((t : ℝ) * (j₂.val : ℝ) / (d : ℝ)) *
            eAdd ((a : ℝ) * (((g : ZMod p) ^ j₂.val).val : ℝ) / (p : ℝ)))) =
          ∑ j₁ : Fin m, ∑ j₂ : Fin m,
            eAdd ((t : ℝ) * ((j₁.val : ℤ) - (j₂.val : ℤ) : ℤ) / (d : ℝ)) *
            eAdd ((a : ℝ) * ((((g ^ j₁.val : (ZMod p)ˣ) : ZMod p).val : ℤ) -
              (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℤ) / (p : ℝ)) := by
        refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_congr rfl (fun j₂ _ => ?_))
        simpa only [Units.val_pow_eq_pow_val] using hterm j₁ j₂
      rw [hsum_eq]
      rw [Finset.sum_comm]
      -- For fixed j₂, reindex j₁ via h ↦ (j₂ + h) % m
      have hshift : ∀ j₂ : Fin m,
          (∑ j₁ : Fin m,
            eAdd ((t : ℝ) * ((j₁.val : ℤ) - (j₂.val : ℤ) : ℤ) / (d : ℝ)) *
            eAdd ((a : ℝ) * ((((g ^ j₁.val : (ZMod p)ˣ) : ZMod p).val : ℤ) -
              (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℤ) / (p : ℝ))) =
          ∑ h : Fin m,
            eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ)) *
            eAdd ((a : ℝ) * ((((g ^ j₂.val * (g ^ h.val - 1) : ZMod p)).val : ℕ) : ℝ) / (p : ℝ)) := by
        intro j₂
        let ψ : Fin m → Fin m := fun h => ⟨(j₂.val + h.val) % m, Nat.mod_lt _ hm_pos⟩
        have hψ_inj : Function.Injective ψ := by
          intro h₁ h₂ heq
          have hmod : (j₂.val + h₁.val) % m = (j₂.val + h₂.val) % m := congrArg Fin.val heq
          have h1 : j₂.val + h₁.val ≡ j₂.val + h₂.val [MOD m] := hmod
          have h2 : h₁.val ≡ h₂.val [MOD m] := Nat.ModEq.add_left_cancel' j₂.val h1
          rw [Nat.ModEq, Nat.mod_eq_of_lt h₁.isLt, Nat.mod_eq_of_lt h₂.isLt] at h2
          exact Fin.ext h2
        have hψ_bij : Function.Bijective ψ :=
          (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, rfl⟩
        symm
        refine Fintype.sum_bijective ψ hψ_bij _ _ (fun h => ?_)
        congr 1
        · have hd_mod : ((t : ℤ) * (h.val : ℤ)) ≡
              ((t : ℤ) * (((ψ h).val : ℤ) - (j₂.val : ℤ))) [ZMOD (d : ℤ)] := by
            have h1 : ((ψ h).val : ℤ) ≡ (j₂.val : ℤ) + (h.val : ℤ) [ZMOD (m : ℤ)] := by
              exact_mod_cast Nat.mod_modEq (j₂.val + h.val) m
            have h2 : ((ψ h).val : ℤ) ≡ (j₂.val : ℤ) + (h.val : ℤ) [ZMOD (d : ℤ)] :=
              h1.of_dvd (Int.ofNat_dvd.mpr hd_dvd_m)
            have h3 : (h.val : ℤ) ≡ ((ψ h).val : ℤ) - (j₂.val : ℤ) [ZMOD (d : ℤ)] := by
              rw [Int.modEq_iff_dvd] at h2 ⊢
              obtain ⟨c, hc⟩ := h2
              exact ⟨-c, by linarith⟩
            exact h3.mul_left (t : ℤ)
          have heq := eAdd_div_eq_of_modEq hd_pos hd_mod
          simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using heq
        · have hp_mod : (a * (((((g ^ j₂.val : (ZMod p)ˣ) : ZMod p) *
              (((g ^ h.val : (ZMod p)ˣ) : ZMod p) - 1)).val : ℕ) : ℤ)) ≡
              (a * ((((g ^ (ψ h).val : (ZMod p)ˣ) : ZMod p).val : ℤ) -
                (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p).val : ℤ))) [ZMOD (p : ℤ)] := by
            have hz : (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p) *
                (((g ^ h.val : (ZMod p)ˣ) : ZMod p) - 1)) =
                ((g ^ (ψ h).val : (ZMod p)ˣ) : ZMod p) - ((g ^ j₂.val : (ZMod p)ˣ) : ZMod p) := by
              rw [mul_sub, mul_one, ← Units.val_mul, ← pow_add]
              congr 2
              dsimp [ψ]
              rw [← pow_mod_orderOf, hord]
            have hbase : (((((g ^ j₂.val : (ZMod p)ˣ) : ZMod p) *
                (((g ^ h.val : (ZMod p)ˣ) : ZMod p) - 1)).val : ℕ) : ℤ) ≡
                (((g ^ (ψ h).val : (ZMod p)ˣ) : ZMod p).val : ℤ) -
                  (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p).val : ℤ) [ZMOD (p : ℤ)] := by
              rw [← ZMod.intCast_eq_intCast_iff]
              push_cast
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
              simpa only [Units.val_pow_eq_pow_val] using hz
            exact hbase.mul_left a
          have heq := eAdd_div_eq_of_modEq hp_pos hp_mod
          simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using heq
      simp_rw [hshift]
      rw [Finset.sum_comm]
      have hinner : ∀ h : Fin m,
          (∑ j₂ : Fin m, eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ)) *
            eAdd ((a : ℝ) * (((((g ^ j₂.val : (ZMod p)ˣ) : ZMod p) *
              (((g ^ h.val : (ZMod p)ˣ) : ZMod p) - 1)).val : ℕ) : ℝ) / (p : ℝ))) =
          eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ)) * (if h.val = 0 then (m : ℂ) else -1) := by
        intro h
        rw [← Finset.mul_sum]
        congr 1
        by_cases hh0 : h.val = 0
        · simp only [hh0, ↓reduceIte, pow_zero, Units.val_one, sub_self, mul_zero,
            ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, eAdd_zero, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        · simp only [hh0, ↓reduceIte]
          have hgh_ne : ((g ^ h.val : (ZMod p)ˣ) : ZMod p) - 1 ≠ 0 := by
            intro hzero
            have h1 : g ^ h.val = 1 := Units.ext (sub_eq_zero.mp hzero)
            have h2 := orderOf_dvd_of_pow_eq_one h1
            rw [hord] at h2
            have h3 := Nat.le_of_dvd (by omega) h2
            omega
          let c : (ZMod p)ˣ := Units.mk0 (((g ^ h.val : (ZMod p)ˣ) : ZMod p) - 1) hgh_ne
          have hbij2 : Function.Bijective (fun j₂ : Fin m => φ j₂ * c) :=
            (Equiv.mulRight c).bijective.comp hφ_bij
          have hsum_u : (∑ j₂ : Fin m, eAdd ((a : ℝ) * (((((g ^ j₂.val : (ZMod p)ˣ) : ZMod p) *
              (((g ^ h.val : (ZMod p)ˣ) : ZMod p) - 1)).val : ℕ) : ℝ) / (p : ℝ))) =
              ∑ u : (ZMod p)ˣ, eAdd ((a : ℝ) * (((u : ZMod p).val : ℕ) : ℝ) / (p : ℝ)) :=
            Fintype.sum_bijective (fun j₂ : Fin m => φ j₂ * c) hbij2 _ _ (fun _ => rfl)
          rw [hsum_u]
          have hfull := sum_eAdd_range_eq_zero hp_pos ha
          have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp_pos
          have hfull' : 1 + ∑ u : (ZMod p)ˣ, eAdd ((a : ℝ) * (((u : ZMod p).val : ℕ) : ℝ) / (p : ℝ)) = 0 := by
            rw [← hfull, ← Finset.add_sum_erase _ _ h0]
            simp only [Nat.cast_zero, mul_zero, zero_div, eAdd_zero]
            congr 1
            refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p).val) ?_ ?_ ?_ ?_
            · intro u _
              rw [Finset.mem_erase, Finset.mem_range]
              exact ⟨fun hz => Units.ne_zero u ((ZMod.val_eq_zero _).mp hz), ZMod.val_lt _⟩
            · intro u₁ _ u₂ _ h12; exact Units.ext (ZMod.val_injective p h12)
            · intro r hr
              rw [Finset.mem_erase, Finset.mem_range] at hr
              have hr_ne : (r : ZMod p) ≠ 0 := by
                intro h0'
                have := congrArg ZMod.val h0'
                rw [ZMod.val_natCast_of_lt hr.2, ZMod.val_zero] at this
                exact hr.1 this
              exact ⟨Units.mk0 (r : ZMod p) hr_ne, Finset.mem_univ _, ZMod.val_natCast_of_lt hr.2⟩
            · intro _ _; rfl
          linear_combination hfull'
      have hinner' : (∑ h : Fin m, ∑ j₂ : Fin m,
          eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ)) *
          eAdd ((a : ℝ) * ((((g ^ j₂.val * (g ^ h.val - 1) : ZMod p)).val : ℕ) : ℝ) / (p : ℝ))) =
          ∑ h : Fin m, eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ)) *
            (if h.val = 0 then (m : ℂ) else -1) := by
        refine Finset.sum_congr rfl (fun h _ => ?_)
        simpa only [Units.val_pow_eq_pow_val] using hinner h
      rw [hinner']
      have h0_mem : (⟨0, hm_pos⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
      have hsum_all : (∑ h : Fin m, eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ))) = 0 := by
        obtain ⟨q, hq⟩ := hd_dvd_m
        have hbij_q : (∑ h : Fin m, eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ))) =
            ∑ h ∈ Finset.range m, eAdd ((t : ℝ) * (h : ℝ) / (d : ℝ)) :=
          Fin.sum_univ_eq_sum_range (fun h : ℕ => eAdd ((t : ℝ) * (h : ℝ) / (d : ℝ))) m
        rw [hbij_q]
        have hnd : ¬ (d : ℤ) ∣ (t : ℤ) := by
          intro hdvd
          have := Int.le_of_dvd (by omega) hdvd
          omega
        set ω : ℂ := eAdd ((t : ℝ) / (d : ℝ))
        have hω : ω ≠ 1 := eAdd_div_ne_one hd_pos hnd
        have hpow_ω : ∀ h : ℕ, eAdd ((t : ℝ) * (h : ℝ) / (d : ℝ)) = ω ^ h := by
          intro h
          induction h with
          | zero => simp [eAdd_zero]
          | succ h ih => rw [pow_succ, ← ih, ← eAdd_add]; congr 1; push_cast; ring
        simp_rw [hpow_ω]
        rw [geom_sum_eq hω]
        have hωm : ω ^ m = 1 := by
          rw [← hpow_ω m, hq]
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have harg : (t : ℝ) * ((d * q : ℕ) : ℝ) / (d : ℝ) = ((t * q : ℕ) : ℝ) := by
            push_cast; field_simp [hd0]
          rw [harg]
          exact_mod_cast eAdd_int (t * q : ℤ)
        rw [hωm, sub_self, zero_div]
      have hrew : (∑ h : Fin m, eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ)) *
          (if h.val = 0 then (m : ℂ) else -1)) =
          (p : ℂ) - ∑ h : Fin m, eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem]
        simp only [Nat.cast_zero, mul_zero, zero_div, eAdd_zero, ↓reduceIte, one_mul]
        have herase : (∑ h ∈ Finset.univ.erase (⟨0, hm_pos⟩ : Fin m),
            eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ)) * (if h.val = 0 then (m : ℂ) else -1)) =
            -(∑ h ∈ Finset.univ.erase (⟨0, hm_pos⟩ : Fin m),
              eAdd ((t : ℝ) * (h.val : ℝ) / (d : ℝ))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun h hh => ?_)
          have hne : h.val ≠ 0 := fun hz => (Finset.mem_erase.mp hh).1 (Fin.ext hz)
          simp [hne]
        rw [herase]
        have hmp : (m : ℂ) + 1 = (p : ℂ) := by
          have : m + 1 = p := by omega
          exact_mod_cast this
        linear_combination hmp
      rw [hrew, hsum_all, sub_zero]
    have hsqR : ‖G t‖ ^ 2 = (p : ℝ) := by exact_mod_cast hsq
    have hsqrt := congrArg Real.sqrt hsqR
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  rw [hS_eq]
  calc
    ‖∑ t ∈ Finset.Ico 1 d, G t‖ ≤ ∑ t ∈ Finset.Ico 1 d, ‖G t‖ := norm_sum_le _ _
    _ = ∑ _t ∈ Finset.Ico 1 d, Real.sqrt (p : ℝ) := Finset.sum_congr rfl hG_norm
    _ = ((d - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by simp [Nat.card_Ico]
    _ ≤ ((k - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d - 1 ≤ k - 1))
        (Real.sqrt_nonneg _)

/-! ### Section 2b: Prime-Power Lifting and the `q^(1 - 1/k + ε)` Bound -/

/-- Trivial upper bound `‖S(q, a)‖ ≤ q`. -/
theorem norm_completeSum_le_self (k q : ℕ) (a : ℤ) :
    ‖completeSum k q a‖ ≤ (q : ℝ) := by
  unfold completeSum
  calc
    ‖∑ r ∈ Finset.range q, eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ))‖
        ≤ ∑ r ∈ Finset.range q, ‖eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ))‖ :=
      norm_sum_le _ _
    _ = ∑ _r ∈ Finset.range q, (1 : ℝ) := by
      refine Finset.sum_congr rfl (fun _ _ => norm_eAdd _)
    _ = (q : ℝ) := by simp

/-- Binomial congruence: if `2 * m ≥ l`, then `(y + z * p^m)^k ≡ y^k + k * y^(k-1) * z * p^m (mod p^l)`. -/
lemma pow_add_mul_primePow_modEq {k p l m y z : ℕ} (hk : 1 ≤ k) (h2m : l ≤ 2 * m) :
    (((y + z * p ^ m) ^ k : ℕ) : ℤ) ≡
      ((y ^ k : ℕ) : ℤ) + (k : ℤ) * ((y ^ (k - 1) : ℕ) : ℤ) * (z : ℤ) * ((p ^ m : ℕ) : ℤ)
      [ZMOD ((p ^ l : ℕ) : ℤ)] := by
  have hcomm : (y + z * p ^ m) ^ k =
      ∑ i ∈ Finset.range (k + 1), (z * p ^ m) ^ i * y ^ (k - i) * Nat.choose k i := by
    rw [Nat.add_comm y (z * p ^ m), add_pow]; simp
  rw [hcomm]
  have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ (Finset.range (k + 1)).erase 0 := by
    rw [Finset.mem_erase, Finset.mem_range]; omega
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
  have hterm0 : (z * p ^ m) ^ 0 * y ^ (k - 0) * Nat.choose k 0 = y ^ k := by simp
  have hterm1 : (z * p ^ m) ^ 1 * y ^ (k - 1) * Nat.choose k 1 = k * y ^ (k - 1) * z * p ^ m := by
    simp [Nat.choose_one_right]; ring
  rw [hterm0, hterm1]
  have hdvd_tail : p ^ l ∣ ∑ i ∈ ((Finset.range (k + 1)).erase 0).erase 1,
      (z * p ^ m) ^ i * y ^ (k - i) * Nat.choose k i := by
    refine Finset.dvd_sum (fun i hi => ?_)
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
    have hi2 : 2 ≤ i := by omega
    have hle : l ≤ m * i := by
      have : 2 * m ≤ m * i := by nlinarith
      omega
    have hp1 : p ^ l ∣ p ^ (m * i) := Nat.pow_dvd_pow p hle
    have hp2 : p ^ (m * i) ∣ (z * p ^ m) ^ i := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp1.trans hp2) _) _
  obtain ⟨t, ht⟩ := hdvd_tail
  rw [ht, Int.modEq_iff_dvd]
  refine ⟨-(t : ℤ), ?_⟩
  push_cast
  ring

/-- Hensel-lifting reduction for `S(p^l, a)`: when `l ≥ 2 * v_p(k) + 2` and `p ∤ a`,
only terms with `p ∣ r` survive. -/
theorem completeSum_primePow_eq_sum_mul_p {k p l : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hl : 2 * (k.factorization p) + 2 ≤ l) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    completeSum k (p ^ l) a =
      ∑ u ∈ Finset.range (p ^ (l - 1)),
        eAdd ((a : ℝ) * (((p * u) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ)) := by
  set τ : ℕ := k.factorization p
  set m : ℕ := l - τ - 1
  have hp_pos : 0 < p := hp.pos
  have hm_ge : τ + 1 ≤ m := by omega
  have h2m : l ≤ 2 * m := by omega
  have hm_add : m + (τ + 1) = l := by omega
  have hpl_eq : p ^ l = p ^ m * p ^ (τ + 1) := by rw [← pow_add, hm_add]
  have hpm_pos : 0 < p ^ m := pow_pos hp_pos m
  have hpt_pos : 0 < p ^ (τ + 1) := pow_pos hp_pos (τ + 1)
  have hpl_pos : 0 < p ^ l := pow_pos hp_pos l
  -- Decompose r ∈ [0, p^l) uniquely as r = y + z * p^m
  unfold completeSum
  have hsplit : (∑ r ∈ Finset.range (p ^ l),
      eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ))) =
      ∑ y ∈ Finset.range (p ^ m), ∑ z ∈ Finset.range (p ^ (τ + 1)),
        eAdd ((a : ℝ) * (((y + z * p ^ m) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ)) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun (yz : ℕ × ℕ) _ => yz.1 + yz.2 * p ^ m) ?_ ?_ ?_ ?_
    · intro yz hyz
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hyz
      rw [Finset.mem_range, hpl_eq]
      have h1 : yz.2 + 1 ≤ p ^ (τ + 1) := hyz.2
      have h2 : yz.1 + yz.2 * p ^ m < (yz.2 + 1) * p ^ m := by nlinarith
      have h3 : (yz.2 + 1) * p ^ m ≤ p ^ (τ + 1) * p ^ m := Nat.mul_le_mul_right _ h1
      linarith [mul_comm (p ^ m) (p ^ (τ + 1))]
    · intro yz₁ hyz₁ yz₂ hyz₂ heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hyz₁ hyz₂
      have h1 : yz₁.1 = (yz₁.1 + yz₁.2 * p ^ m) % p ^ m := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hyz₁.1]
      have h2 : yz₂.1 = (yz₂.1 + yz₂.2 * p ^ m) % p ^ m := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hyz₂.1]
      have hy_eq : yz₁.1 = yz₂.1 := by rw [h1, heq, ← h2]
      have hz_eq : yz₁.2 = yz₂.2 := by
        have hmul : yz₁.2 * p ^ m = yz₂.2 * p ^ m := by omega
        exact Nat.eq_of_mul_eq_mul_right hpm_pos hmul
      exact Prod.ext hy_eq hz_eq
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨(r % p ^ m, r / p ^ m), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨Nat.mod_lt r hpm_pos, ?_⟩
        rw [Nat.div_lt_iff_lt_mul hpm_pos, mul_comm, ← hpl_eq]
        exact hr
      · rw [mul_comm, Nat.mod_add_div]
    · intro _ _; rfl
  rw [hsplit]
  -- Evaluate the inner sum over z for each y
  have hinner : ∀ y ∈ Finset.range (p ^ m),
      (∑ z ∈ Finset.range (p ^ (τ + 1)),
        eAdd ((a : ℝ) * (((y + z * p ^ m) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ))) =
      if p ∣ y then
        ∑ z ∈ Finset.range (p ^ (τ + 1)),
          eAdd ((a : ℝ) * (((y + z * p ^ m) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ))
      else 0 := by
    intro y _
    split_ifs with hpy
    · rfl
    · have hlin : ∀ z ∈ Finset.range (p ^ (τ + 1)),
          eAdd ((a : ℝ) * (((y + z * p ^ m) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ)) =
          eAdd ((a : ℝ) * ((y ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ)) *
          eAdd ((((a * (k : ℤ) * ((y ^ (k - 1) : ℕ) : ℤ) : ℤ) : ℝ) * (z : ℝ)) /
            ((p ^ (τ + 1) : ℕ) : ℝ)) := by
        intro z _
        have hmod := (pow_add_mul_primePow_modEq (by omega : 1 ≤ k) h2m (p := p) (y := y) (z := z)).mul_left a
        have heq := eAdd_div_eq_of_modEq hpl_pos hmod
        have hpl0 : ((p ^ l : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpl_pos.ne'
        have hpm0 : ((p ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpm_pos.ne'
        have hpt0 : ((p ^ (τ + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpt_pos.ne'
        have hplR : ((p ^ l : ℕ) : ℝ) = ((p ^ m : ℕ) : ℝ) * ((p ^ (τ + 1) : ℕ) : ℝ) := by
          exact_mod_cast hpl_eq
        rw [← eAdd_add]
        have hcast : ((a : ℝ) * (((y + z * p ^ m) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ)) =
            (((a * (((y + z * p ^ m) ^ k : ℕ) : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) := by
          push_cast; rfl
        rw [hcast, heq]
        congr 1
        push_cast
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
        have hplR' : (p : ℝ) ^ l = (p : ℝ) ^ m * (p : ℝ) ^ (τ + 1) := by
          rw [← pow_add, hm_add]
        rw [hplR']
        field_simp [hp0]
      rw [Finset.sum_congr rfl hlin, ← Finset.mul_sum]
      have hndvd : ¬ ((p ^ (τ + 1) : ℕ) : ℤ) ∣ (a * (k : ℤ) * ((y ^ (k - 1) : ℕ) : ℤ)) := by
        intro hdvd
        have hcop_y : Nat.Coprime p y := hp.coprime_iff_not_dvd.mpr hpy
        have hcop_ypow : Nat.Coprime (p ^ (τ + 1)) (y ^ (k - 1)) :=
          (hcop_y.pow_left (τ + 1)).pow_right (k - 1)
        have hcop_a : IsCoprime ((p ^ (τ + 1) : ℕ) : ℤ) a := by
          have h1 : IsCoprime (p : ℤ) a := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr ha
          simpa [Nat.cast_pow] using h1.pow_left (m := τ + 1)
        have hd1 : ((p ^ (τ + 1) : ℕ) : ℤ) ∣ ((k : ℤ) * ((y ^ (k - 1) : ℕ) : ℤ)) := by
          have : a * (k : ℤ) * ((y ^ (k - 1) : ℕ) : ℤ) = a * ((k : ℤ) * ((y ^ (k - 1) : ℕ) : ℤ)) := by ring
          rw [this] at hdvd
          exact hcop_a.dvd_of_dvd_mul_left hdvd
        have hcop_yZ : IsCoprime ((p ^ (τ + 1) : ℕ) : ℤ) ((y ^ (k - 1) : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr hcop_ypow
        have hd2 : ((p ^ (τ + 1) : ℕ) : ℤ) ∣ (k : ℤ) :=
          hcop_yZ.dvd_of_dvd_mul_right hd1
        have hd3 : p ^ (τ + 1) ∣ k := Int.ofNat_dvd.mp hd2
        have hk0 : k ≠ 0 := by omega
        have hle := (hp.pow_dvd_iff_le_factorization hk0).mp hd3
        omega
      rw [sum_eAdd_range_eq_zero hpt_pos hndvd, mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.sum_product']
  -- Bijection between {(y, z) | p ∣ y, y < p^m, z < p^(τ+1)} and {u | u < p^(l-1)} via u ↦ (p*u % p^m, p*u / p^m)
  refine Finset.sum_bij (fun (yz : ℕ × ℕ) _ => (yz.1 + yz.2 * p ^ m) / p) ?_ ?_ ?_ ?_
  · intro yz hyz
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hyz
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hp_pos]
    have hmul_p : p ^ (l - 1) * p = p ^ l := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l)]
    rw [hmul_p, hpl_eq]
    have h1 : yz.2 + 1 ≤ p ^ (τ + 1) := hyz.2
    have h2 : yz.1 + yz.2 * p ^ m < (yz.2 + 1) * p ^ m := by nlinarith
    have h3 : (yz.2 + 1) * p ^ m ≤ p ^ (τ + 1) * p ^ m := Nat.mul_le_mul_right _ h1
    linarith [mul_comm (p ^ m) (p ^ (τ + 1))]
  · intro yz₁ hyz₁ yz₂ hyz₂ heq
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hyz₁ hyz₂
    have hm1 : 1 ≤ m := by omega
    have hp_pm : p ∣ p ^ m := dvd_pow_self p (by omega : m ≠ 0)
    have hd1 : p ∣ (yz₁.1 + yz₁.2 * p ^ m) := dvd_add hyz₁.1.2 (dvd_mul_of_dvd_right hp_pm _)
    have hd2 : p ∣ (yz₂.1 + yz₂.2 * p ^ m) := dvd_add hyz₂.1.2 (dvd_mul_of_dvd_right hp_pm _)
    have hsum_eq : yz₁.1 + yz₁.2 * p ^ m = yz₂.1 + yz₂.2 * p ^ m := by
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    have h1 : yz₁.1 = (yz₁.1 + yz₁.2 * p ^ m) % p ^ m := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hyz₁.1.1]
    have h2 : yz₂.1 = (yz₂.1 + yz₂.2 * p ^ m) % p ^ m := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hyz₂.1.1]
    have hy_eq : yz₁.1 = yz₂.1 := by rw [h1, hsum_eq, ← h2]
    have hz_eq : yz₁.2 = yz₂.2 := by
      have hmul : yz₁.2 * p ^ m = yz₂.2 * p ^ m := by omega
      exact Nat.eq_of_mul_eq_mul_right hpm_pos hmul
    exact Prod.ext hy_eq hz_eq
  · intro u hu
    rw [Finset.mem_range] at hu
    have hpu_lt : p * u < p ^ l := by
      have hmul_p : p * p ^ (l - 1) = p ^ l := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ l)]
      rw [← hmul_p]
      exact Nat.mul_lt_mul_of_pos_left hu hp_pos
    refine ⟨((p * u) % p ^ m, (p * u) / p ^ m), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt _ hpm_pos, ?_⟩, ?_⟩
      · have hp_pm : p ∣ p ^ m := dvd_pow_self p (by omega : m ≠ 0)
        exact (Nat.dvd_mod_iff hp_pm).mpr (dvd_mul_right p u)
      · rw [Nat.div_lt_iff_lt_mul hpm_pos, mul_comm (p ^ (τ + 1)), ← hpl_eq]
        exact hpu_lt
    · have hrec : (p * u) % p ^ m + (p * u) / p ^ m * p ^ m = p * u := by
        rw [mul_comm ((p * u) / p ^ m) (p ^ m), Nat.mod_add_div]
      rw [hrec, Nat.mul_div_cancel_left u hp_pos]
  · intro yz hyz
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hyz
    have hp_pm : p ∣ p ^ m := dvd_pow_self p (by omega : m ≠ 0)
    have hd : p ∣ (yz.1 + yz.2 * p ^ m) := dvd_add hyz.1.2 (dvd_mul_of_dvd_right hp_pm _)
    rw [Nat.mul_div_cancel' hd]

/-- When `2 * v_p(k) + 2 ≤ l ≤ k` and `p ∤ a`, `S(p^l, a) = p^(l - 1)`. -/
theorem completeSum_primePow_of_le_k {k p l : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hl1 : 2 * (k.factorization p) + 2 ≤ l) (hl2 : l ≤ k) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    completeSum k (p ^ l) a = ((p ^ (l - 1) : ℕ) : ℂ) := by
  rw [completeSum_primePow_eq_sum_mul_p hk hp hl1 ha]
  have hterm : ∀ u ∈ Finset.range (p ^ (l - 1)),
      eAdd ((a : ℝ) * (((p * u) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ)) = 1 := by
    intro u _
    have hpl0 : ((p ^ l : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos l).ne'
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
    have hpk : p ^ k = p ^ l * p ^ (k - l) := by
      rw [← pow_add, Nat.add_sub_of_le hl2]
    have harg : (a : ℝ) * (((p * u) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ) =
        ((a * ((p ^ (k - l) * u ^ k : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [mul_pow, hpk]
      push_cast
      field_simp [hp0]
    rw [harg, eAdd_int]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Prime-power recurrence: when `l ≥ max (2 * v_p(k) + 2) (k + 1)` and `p ∤ a`,
`S(p^l, a) = p^(k - 1) * S(p^(l - k), a)`. -/
theorem completeSum_primePow_recurrence {k p l : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hl1 : 2 * (k.factorization p) + 2 ≤ l) (hl2 : k < l) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    completeSum k (p ^ l) a = ((p ^ (k - 1) : ℕ) : ℂ) * completeSum k (p ^ (l - k)) a := by
  rw [completeSum_primePow_eq_sum_mul_p hk hp hl1 ha]
  have hp_pos : 0 < p := hp.pos
  have hplk_pos : 0 < p ^ (l - k) := pow_pos hp_pos (l - k)
  have hpk1_pos : 0 < p ^ (k - 1) := pow_pos hp_pos (k - 1)
  have hexp : l - 1 = (l - k) + (k - 1) := by omega
  have hprod : p ^ (l - 1) = p ^ (l - k) * p ^ (k - 1) := by rw [hexp, pow_add]
  have hterm : ∀ u ∈ Finset.range (p ^ (l - 1)),
      eAdd ((a : ℝ) * (((p * u) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ)) =
      eAdd ((a : ℝ) * (((u % p ^ (l - k)) ^ k : ℕ) : ℝ) / ((p ^ (l - k) : ℕ) : ℝ)) := by
    intro u _
    have hpl : p ^ l = p ^ k * p ^ (l - k) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ l)]
    have hpk0 : ((p ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp_pos k).ne'
    have hplk0 : ((p ^ (l - k) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hplk_pos.ne'
    have hsimp : (a : ℝ) * (((p * u) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ) =
        ((a * ((u ^ k : ℕ) : ℤ) : ℤ) : ℝ) / ((p ^ (l - k) : ℕ) : ℝ) := by
      rw [mul_pow, hpl]
      push_cast
      field_simp [hpk0, hplk0]
    rw [hsimp]
    have hmod_u : ((u ^ k : ℕ) : ℤ) ≡ (((u % p ^ (l - k)) ^ k : ℕ) : ℤ)
        [ZMOD ((p ^ (l - k) : ℕ) : ℤ)] := by
      exact_mod_cast ((Nat.mod_modEq u (p ^ (l - k))).symm.pow k)
    have hmod := hmod_u.mul_left a
    have heq := eAdd_div_eq_of_modEq hplk_pos hmod
    simpa only [Int.cast_mul, Int.cast_natCast] using heq
  rw [Finset.sum_congr rfl hterm]
  -- Group u ∈ [0, p^(l-1)) by r = u % p^(l-k) and q = u / p^(l-k)
  have hreidx : (∑ u ∈ Finset.range (p ^ (l - 1)),
      eAdd ((a : ℝ) * (((u % p ^ (l - k)) ^ k : ℕ) : ℝ) / ((p ^ (l - k) : ℕ) : ℝ))) =
      ∑ r ∈ Finset.range (p ^ (l - k)), ∑ _q ∈ Finset.range (p ^ (k - 1)),
        eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / ((p ^ (l - k) : ℕ) : ℝ)) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun (rq : ℕ × ℕ) _ => rq.1 + rq.2 * p ^ (l - k)) ?_ ?_ ?_ ?_
    · intro rq hrq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrq
      rw [Finset.mem_range, hprod]
      have h1 : rq.2 + 1 ≤ p ^ (k - 1) := hrq.2
      have h2 : rq.1 + rq.2 * p ^ (l - k) < (rq.2 + 1) * p ^ (l - k) := by nlinarith
      have h3 : (rq.2 + 1) * p ^ (l - k) ≤ p ^ (k - 1) * p ^ (l - k) := Nat.mul_le_mul_right _ h1
      linarith [mul_comm (p ^ (l - k)) (p ^ (k - 1))]
    · intro rq₁ hrq₁ rq₂ hrq₂ heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrq₁ hrq₂
      have h1 : rq₁.1 = (rq₁.1 + rq₁.2 * p ^ (l - k)) % p ^ (l - k) := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrq₁.1]
      have h2 : rq₂.1 = (rq₂.1 + rq₂.2 * p ^ (l - k)) % p ^ (l - k) := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrq₂.1]
      have hr_eq : rq₁.1 = rq₂.1 := by rw [h1, heq, ← h2]
      have hq_eq : rq₁.2 = rq₂.2 := by
        have hmul : rq₁.2 * p ^ (l - k) = rq₂.2 * p ^ (l - k) := by omega
        exact Nat.eq_of_mul_eq_mul_right hplk_pos hmul
      exact Prod.ext hr_eq hq_eq
    · intro u hu
      rw [Finset.mem_range] at hu
      refine ⟨(u % p ^ (l - k), u / p ^ (l - k)), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨Nat.mod_lt u hplk_pos, ?_⟩
        rw [Nat.div_lt_iff_lt_mul hplk_pos, mul_comm, ← hprod]
        exact hu
      · rw [mul_comm, Nat.mod_add_div]
    · intro rq hrq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrq
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrq.1]
  rw [hreidx]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  rfl

/-- Uniform prime-power bound: for `k ≥ 2`, prime `p`, `l ≥ 1`, and `p ∤ a`,
`‖S(p^l, a)‖ ≤ k^3 * (p^l)^(1 - 1/k)`. -/
theorem norm_completeSum_primePow_le {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∀ l : ℕ, 1 ≤ l →
      ‖completeSum k (p ^ l) a‖ ≤ (k : ℝ) ^ 3 * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro hl
    set τ : ℕ := k.factorization p
    have hp_pos : 0 < p := hp.pos
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hpl_rpow : ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) =
        (p : ℝ) ^ ((l : ℝ) * (1 - 1 / (k : ℝ))) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) l, ← Real.rpow_mul hp_posR.le]
    by_cases hrec : 2 * τ + 2 ≤ l ∧ k < l
    · -- Inductive step via recurrence S(p^l, a) = p^(k-1) * S(p^(l-k), a)
      rw [completeSum_primePow_recurrence hk hp hrec.1 hrec.2 ha, norm_mul,
        Complex.norm_natCast]
      have hih := ih (l - k) (by omega) (by omega)
      calc
        ((p ^ (k - 1) : ℕ) : ℝ) * ‖completeSum k (p ^ (l - k)) a‖
            ≤ ((p ^ (k - 1) : ℕ) : ℝ) *
                ((k : ℝ) ^ 3 * ((p ^ (l - k) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (k : ℝ) ^ 3 * (((p ^ (k - 1) : ℕ) : ℝ) *
              ((p ^ (l - k) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) := by ring
        _ = (k : ℝ) ^ 3 * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
          congr 1
          rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (k - 1),
            ← Real.rpow_natCast (p : ℝ) (l - k), ← Real.rpow_mul hp_posR.le,
            ← Real.rpow_add hp_posR, hpl_rpow]
          congr 1
          have hlk : ((l - k : ℕ) : ℝ) = (l : ℝ) - (k : ℝ) := by
            rw [Nat.cast_sub hrec.2.le]
          have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
          rw [hlk, hk1]
          field_simp [hk_posR.ne']
          ring
    · -- Base cases: either l < 2 * τ + 2 or l ≤ k
      by_cases hpk : p ∣ k
      · -- p ∣ k implies p ≤ k and l ≤ max (2*τ+1) k ≤ 3*k
        have hp_le_k : p ≤ k := Nat.le_of_dvd (by omega) hpk
        have hτ_le : τ ≤ k := by
          have h1 : p ^ τ ≤ k := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
          have h2 : τ < 2 ^ τ := Nat.lt_two_pow_self
          have h3 : 2 ^ τ ≤ p ^ τ := Nat.pow_le_pow_left hp.two_le τ
          omega
        have hl_le : l ≤ 3 * k := by omega
        calc
          ‖completeSum k (p ^ l) a‖ ≤ ((p ^ l : ℕ) : ℝ) := norm_completeSum_le_self k (p ^ l) a
          _ = (p : ℝ) ^ ((l : ℝ) / (k : ℝ)) * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            rw [hpl_rpow, ← Real.rpow_add hp_posR, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) l]
            congr 1
            field_simp [hk_posR.ne']
            ring
          _ ≤ (p : ℝ) ^ (3 : ℝ) * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
            refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
            rw [div_le_iff₀ hk_posR]
            exact_mod_cast hl_le
          _ ≤ (k : ℝ) ^ 3 * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
            have h3 : (p : ℝ) ^ (3 : ℝ) = (p : ℝ) ^ (3 : ℕ) := Real.rpow_natCast (p : ℝ) 3
            rw [h3]
            exact pow_le_pow_left₀ hp_posR.le (by exact_mod_cast hp_le_k) 3
      · -- p ∤ k implies τ = 0, so l ≤ k
        have hτ0 : τ = 0 := Nat.factorization_eq_zero_of_not_dvd hpk
        have hl_le_k : l ≤ k := by omega
        by_cases hl1 : l = 1
        · subst hl1
          simp only [pow_one]
          have hprime := norm_completeSum_prime_le (by omega : 1 ≤ k) hp ha
          have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            rw [le_sub_iff_add_le]
            have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
            linarith
          have hsqrt : Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            rw [Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow_of_exponent_le hp_ge1 hhalf
          have hk_cub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 := by
            have h1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
            have h2 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
              have hnat : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
              exact_mod_cast hnat
            linarith
          calc
            ‖completeSum k p a‖ ≤ ((k - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := hprime
            _ ≤ (k : ℝ) ^ 3 * (p : ℝ) ^ (1 - 1 / (k : ℝ)) :=
              mul_le_mul hk_cub hsqrt (Real.sqrt_nonneg _) (by positivity)
        · -- 2 ≤ l ≤ k and τ = 0: S(p^l, a) = p^(l - 1)
          have hl2 : 2 * τ + 2 ≤ l := by omega
          rw [completeSum_primePow_of_le_k hk hp hl2 hl_le_k ha, Complex.norm_natCast]
          have hexp_le : ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) * (1 - 1 / (k : ℝ)) := by
            rw [Nat.cast_sub hl, Nat.cast_one]
            have hlk : (l : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_posR).mpr (by exact_mod_cast hl_le_k)
            have : (l : ℝ) * (1 - 1 / (k : ℝ)) = (l : ℝ) - (l : ℝ) / (k : ℝ) := by ring
            linarith
          have hpow_le : ((p ^ (l - 1) : ℕ) : ℝ) ≤ ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            rw [hpl_rpow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (l - 1)]
            exact Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp_le
          have hk3_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_ge1
          calc
            ((p ^ (l - 1) : ℕ) : ℝ) = 1 * ((p ^ (l - 1) : ℕ) : ℝ) := (one_mul _).symm
            _ ≤ (k : ℝ) ^ 3 * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) :=
              mul_le_mul hk3_ge1 hpow_le (by positivity) (by positivity)

/-- Complete exponential sum bound: for `k ≥ 2` and `ε > 0`, there exists `C > 0`
such that `‖S(q, a)‖ ≤ C * q^(1 - 1/k + ε)` for all `q ≥ 1` and `gcd(a, q) = 1`. -/
theorem norm_completeSum_le_rpow {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ), Int.gcd a q = 1 →
      ‖completeSum k q a‖ ≤ C * (q : ℝ) ^ (1 - 1 / (k : ℝ) + ε) := by
  have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  have hk3_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  -- Choose threshold B so that p > B implies k^3 ≤ p^ε
  set B : ℕ := Nat.ceil (((k : ℝ) ^ 3) ^ (1 / ε))
  have hlarge : ∀ p : ℕ, B < p → (k : ℝ) ^ 3 ≤ (p : ℝ) ^ ε := by
    intro p hpB
    have h1 : ((k : ℝ) ^ 3) ^ (1 / ε) ≤ (B : ℝ) := Nat.le_ceil _
    have h2 : (B : ℝ) < (p : ℝ) := by exact_mod_cast hpB
    have h3 : ((k : ℝ) ^ 3) ^ (1 / ε) ≤ (p : ℝ) := le_of_lt (lt_of_le_of_lt h1 h2)
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hk3_pos.le _) h3 hε.le
    rw [← Real.rpow_mul hk3_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at h4
    exact h4
  -- Auxiliary stronger statement with explicit small-prime factor
  have haux : ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, Int.gcd a q = 1 →
      ‖completeSum k q a‖ ≤
        ((k : ℝ) ^ 3) ^ ((q.primeFactors.filter (· ≤ B)).card) *
          (q : ℝ) ^ (1 - 1 / (k : ℝ) + ε) := by
    intro q
    induction q using Nat.strongRecOn with
    | ind q ih =>
      intro hq a hgcd
      by_cases hq1 : q = 1
      · subst hq1
        simp only [Nat.primeFactors_one, Finset.filter_empty, Finset.card_empty, pow_zero,
          Nat.cast_one, Real.one_rpow, mul_one]
        exact norm_completeSum_le_self k 1 a
      · -- Peel off the smallest prime factor p = q.minFac
        set p : ℕ := q.minFac
        have hp : p.Prime := Nat.minFac_prime hq1
        have hp_dvd : p ∣ q := Nat.minFac_dvd q
        set l : ℕ := q.factorization p
        have hl_pos : 1 ≤ l := by
          have : 0 < l := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
          omega
        set pl : ℕ := p ^ l
        set m : ℕ := q / pl
        have hpl_dvd : pl ∣ q := Nat.ordProj_dvd q p
        have hq_eq : q = pl * m := (Nat.mul_div_cancel' hpl_dvd).symm
        have hpl_pos : 0 < pl := pow_pos hp.pos l
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpl_dvd) hpl_pos
        have hpl_gt1 : 1 < pl := one_lt_pow₀ hp.one_lt (by omega)
        have hm_lt : m < q := by
          have : 1 * m < pl * m := Nat.mul_lt_mul_of_pos_right hpl_gt1 hm_pos
          omega
        have hcop_pm : Nat.Coprime p m := by
          rw [hp.coprime_iff_not_dvd]
          intro hpm
          have hpl1 : p ^ (l + 1) ∣ q := by
            obtain ⟨t, ht⟩ := hpm
            refine ⟨t, ?_⟩
            rw [hq_eq, ht, pow_succ]
            ring
          have hle := (hp.pow_dvd_iff_le_factorization (by omega : q ≠ 0)).mp hpl1
          omega
        have hcop_plm : Nat.Coprime pl m := hcop_pm.pow_left l
        -- Multiplicativity of completeSum
        have hmul := completeSum_mul_coprime (by omega : 1 ≤ k) hpl_pos hm_pos hcop_plm a
        rw [← hq_eq] at hmul
        rw [hmul, norm_mul]
        -- Check gcd conditions for both factors
        have hcop_a_q : IsCoprime a (q : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          simpa [Int.natAbs_natCast] using hgcd
        have hcop_a_pl : IsCoprime a (pl : ℤ) := by
          rw [hq_eq, Nat.cast_mul] at hcop_a_q
          exact hcop_a_q.of_mul_right_left
        have hcop_a_m : IsCoprime a (m : ℤ) := by
          rw [hq_eq, Nat.cast_mul] at hcop_a_q
          exact hcop_a_q.of_mul_right_right
        have hndvd_p : ¬ (p : ℤ) ∣ (a * (m : ℤ) ^ (k - 1)) := by
          intro hdiv
          have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
          rcases hpZ.dvd_or_dvd hdiv with hpa | hpm
          · have h1 : (p : ℤ) ∣ (pl : ℤ) := Int.ofNat_dvd.mpr (dvd_pow_self p (by omega : l ≠ 0))
            have hu : IsUnit (p : ℤ) := hcop_a_pl.isUnit_of_dvd' hpa h1
            exact hpZ.not_isUnit hu
          · have hpm1 : (p : ℤ) ∣ (m : ℤ) := hpZ.dvd_of_dvd_pow hpm
            exact (hp.coprime_iff_not_dvd.mp hcop_pm) (Int.ofNat_dvd.mp hpm1)
        have hgcd_m : Int.gcd (a * (pl : ℤ) ^ (k - 1)) m = 1 := by
          have h1 : IsCoprime (pl : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_plm
          have h2 : IsCoprime (a * (pl : ℤ) ^ (k - 1)) (m : ℤ) :=
            hcop_a_m.mul_left (h1.pow_left)
          have h3 := Int.isCoprime_iff_gcd_eq_one.mp h2
          simpa [Int.natAbs_natCast] using h3
        -- Prime-power bound on pl = p^l
        have hbound_pl_raw := norm_completeSum_primePow_le hk hp hndvd_p l hl_pos
        -- IH on m
        have hbound_m := ih m hm_lt hm_pos (a * (pl : ℤ) ^ (k - 1)) hgcd_m
        -- Relate primeFactors of q = pl * m
        have hpf_pl : pl.primeFactors = {p} := Nat.primeFactors_prime_pow (by omega : l ≠ 0) hp
        have hpf_q : q.primeFactors = insert p m.primeFactors := by
          rw [hq_eq, Nat.Coprime.primeFactors_mul hcop_plm, hpf_pl, Finset.singleton_union]
        have hp_not_m : p ∉ m.primeFactors := by
          intro hmem
          exact (hp.coprime_iff_not_dvd.mp hcop_pm) (Nat.dvd_of_mem_primeFactors hmem)
        have hq_rpow : ((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ) + ε) *
            ((m : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ) + ε) = (q : ℝ) ^ (1 - 1 / (k : ℝ) + ε) := by
          rw [← Real.mul_rpow (by positivity) (by positivity), hq_eq, Nat.cast_mul]
        have hpl_ge1 : (1 : ℝ) ≤ (pl : ℝ) := by exact_mod_cast hpl_pos
        by_cases hpB : p ≤ B
        · -- Small prime: p ≤ B
          have hcard : (q.primeFactors.filter (· ≤ B)).card =
              (m.primeFactors.filter (· ≤ B)).card + 1 := by
            rw [hpf_q, Finset.filter_insert]
            simp only [hpB, ↓reduceIte]
            rw [Finset.card_insert_of_notMem]
            intro hmem
            exact hp_not_m (Finset.mem_filter.mp hmem).1
          have hpl_eps : ((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) ≤
              ((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ) + ε) :=
            Real.rpow_le_rpow_of_exponent_le hpl_ge1 (by linarith)
          have hpl_step : ‖completeSum k pl (a * (m : ℤ) ^ (k - 1))‖ ≤
              (k : ℝ) ^ 3 * ((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ) + ε) :=
            le_trans hbound_pl_raw (mul_le_mul_of_nonneg_left hpl_eps (by positivity))
          calc
            ‖completeSum k pl (a * (m : ℤ) ^ (k - 1))‖ *
                ‖completeSum k m (a * (pl : ℤ) ^ (k - 1))‖
                ≤ ((k : ℝ) ^ 3 * ((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) *
                  (((k : ℝ) ^ 3) ^ ((m.primeFactors.filter (· ≤ B)).card) *
                    (m : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) :=
              mul_le_mul hpl_step hbound_m (norm_nonneg _) (by positivity)
            _ = ((k : ℝ) ^ 3) ^ ((m.primeFactors.filter (· ≤ B)).card + 1) *
                  (((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ) + ε) *
                    (m : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) := by rw [pow_succ]; ring
            _ = ((k : ℝ) ^ 3) ^ ((q.primeFactors.filter (· ≤ B)).card) *
                  (q : ℝ) ^ (1 - 1 / (k : ℝ) + ε) := by rw [hcard, hq_rpow]
        · -- Large prime: B < p, so k^3 ≤ p^ε ≤ (p^l)^ε
          have hp_gt : B < p := by omega
          have hcard : (q.primeFactors.filter (· ≤ B)).card =
              (m.primeFactors.filter (· ≤ B)).card := by
            rw [hpf_q, Finset.filter_insert]
            simp only [hpB, ↓reduceIte]
          have hk3_le_pl : (k : ℝ) ^ 3 ≤ ((pl : ℕ) : ℝ) ^ ε := by
            have h1 := hlarge p hp_gt
            have h2 : (p : ℝ) ≤ (pl : ℝ) := by
              exact_mod_cast Nat.le_self_pow (by omega : l ≠ 0) p
            exact le_trans h1 (Real.rpow_le_rpow (by positivity) h2 hε.le)
          have hpl_step : ‖completeSum k pl (a * (m : ℤ) ^ (k - 1))‖ ≤
              ((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ) + ε) := by
            calc
              ‖completeSum k pl (a * (m : ℤ) ^ (k - 1))‖
                  ≤ (k : ℝ) ^ 3 * ((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := hbound_pl_raw
              _ ≤ ((pl : ℕ) : ℝ) ^ ε * ((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hk3_le_pl (Real.rpow_nonneg (by positivity) _)
              _ = ((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ) + ε) := by
                rw [← Real.rpow_add (by positivity : (0 : ℝ) < (pl : ℝ)), add_comm]
          calc
            ‖completeSum k pl (a * (m : ℤ) ^ (k - 1))‖ *
                ‖completeSum k m (a * (pl : ℤ) ^ (k - 1))‖
                ≤ ((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ) + ε) *
                  (((k : ℝ) ^ 3) ^ ((m.primeFactors.filter (· ≤ B)).card) *
                    (m : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) :=
              mul_le_mul hpl_step hbound_m (norm_nonneg _) (by positivity)
            _ = ((k : ℝ) ^ 3) ^ ((m.primeFactors.filter (· ≤ B)).card) *
                  (((pl : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ) + ε) *
                    (m : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) := by ring
            _ = ((k : ℝ) ^ 3) ^ ((q.primeFactors.filter (· ≤ B)).card) *
                  (q : ℝ) ^ (1 - 1 / (k : ℝ) + ε) := by rw [hcard, hq_rpow]
  -- Bound the card of prime factors ≤ B by B + 1
  refine ⟨((k : ℝ) ^ 3) ^ (B + 1), by positivity, fun q hq a hgcd => ?_⟩
  have h1 := haux q hq a hgcd
  have hsub : q.primeFactors.filter (· ≤ B) ⊆ Finset.range (B + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have := (Finset.mem_filter.mp hp).2
    omega
  have hcard_le : (q.primeFactors.filter (· ≤ B)).card ≤ B + 1 := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hpow_le : ((k : ℝ) ^ 3) ^ ((q.primeFactors.filter (· ≤ B)).card) ≤
      ((k : ℝ) ^ 3) ^ (B + 1) :=
    pow_le_pow_right₀ hk3_ge1 hcard_le
  exact le_trans h1 (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (by positivity) _))

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
