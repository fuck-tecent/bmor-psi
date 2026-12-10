import Mathlib

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Core Circle-Method Definitions and Phase Lemmas -/

/-- Standard additive character `e(x) = exp(2 * pi * i * x)`. -/
def ePhase (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ePhase_neg (x : ℝ) : ePhase (-x) = (ePhase x)⁻¹ := by
  unfold ePhase
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * (ePhase y)⁻¹ := by
  rw [sub_eq_add_neg, ePhase_add, ePhase_neg]

lemma star_ePhase (x : ℝ) : conj (ePhase x) = ePhase (-x) := by
  unfold ePhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma ePhase_int (m : ℤ) : ePhase (m : ℝ) = 1 := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma ePhase_nat (n : ℕ) : ePhase (n : ℝ) = 1 := by
  simpa using ePhase_int (n : ℤ)

lemma ePhase_add_int (x : ℝ) (m : ℤ) : ePhase (x + (m : ℝ)) = ePhase x := by
  rw [ePhase_add, ePhase_int, mul_one]

lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase
  fun_prop

lemma norm_ePhase_sub_le (x y : ℝ) : ‖ePhase x - ePhase y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : ePhase x - ePhase y = ePhase y * (ePhase (x - y) - 1) := by
    rw [mul_sub, mul_one, ← ePhase_add]
    congr 1
    ring
  rw [h1, norm_mul, norm_ePhase, one_mul]
  let t : ℝ := 2 * Real.pi * (x - y)
  have he : ePhase (x - y) - 1 = Complex.exp ((t : ℂ) * Complex.I) - 1 := by
    unfold ePhase
    congr 2
    dsimp only [t]
    push_cast
    ring
  rw [he]
  have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
    have hsin : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
      have hf : Complex.exp ((t : ℂ) * Complex.I) - 1 =
          Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        · congr 1
          push_cast
          ring
        · have hz : (((t / 2 : ℝ) : ℂ) * Complex.I + ((-(t / 2) : ℝ) : ℂ) * Complex.I) = 0 := by
            push_cast
            ring
          rw [hz, Complex.exp_zero]
      rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hdiff : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I) =
          (2 : ℂ) * Complex.I * (Real.sin (t / 2) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        rw [← Complex.ofReal_sin]
        ring
      rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hsin]
    have hs := Real.abs_sin_le_abs (x := t / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
    linarith
  refine hnorm.trans_eq ?_
  dsimp only [t]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

lemma intervalIntegral_ePhase_int (a : ℝ) (m : ℤ) :
    ∫ t in a..(a + 1), ePhase ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  have hrew : ∫ t in a..(a + 1), ePhase ((m : ℝ) * t) =
      ∫ t in a..(a + 1), Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (t : ℂ)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    unfold ePhase
    congr 1
    push_cast
    ring
  rw [hrew]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hm
    rw [integral_exp_mul_complex hc]
    have hper : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (a : ℂ)) := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((a + 1 : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (a : ℂ) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]
    simp [hm]

lemma intervalIntegral_ePhase_sub_nat (a : ℝ) (k n : ℕ) :
    ∫ t in a..(a + 1), ePhase (((k : ℝ) - (n : ℝ)) * t) = if k = n then 1 else 0 := by
  have h := intervalIntegral_ePhase_int a ((k : ℤ) - (n : ℤ))
  have hcast : (((k : ℤ) - (n : ℤ) : ℤ) : ℝ) = (k : ℝ) - (n : ℝ) := by push_cast; ring
  rw [hcast] at h
  rw [h]
  by_cases hkn : k = n
  · simp [hkn]
  · have hne : (k : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hkn, hne]

/-! ## Generating Functions, Major Arcs, and Singular Series Definitions -/

/-- von Mangoldt quadratic exponential sum over `1 .. P`. -/
def T_sum (P : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 P, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)

/-- Prime-only quadratic exponential sum over primes in `[5, P]`. -/
def S_prime (P : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ (Icc 5 P).filter Nat.Prime, (Real.log (n : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)

/-- Discrete singular-integral kernel `sum_{m=1}^N (sqrt m - sqrt (m-1)) e(beta m)`. -/
def W_kernel (N : ℕ) (β : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 N,
    ((Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) : ℝ) : ℂ) * ePhase (β * (m : ℝ))

/-- Reduced quadratic Gauss sum modulo `q`. -/
def G_gauss (q a : ℕ) : ℂ :=
  ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q),
    ePhase ((a : ℝ) * (r : ℝ) ^ 2 / (q : ℝ))

/-- Local term `A(q, N)` of the singular series for five prime squares. -/
def A_sing (q N : ℕ) : ℂ :=
  (((Nat.totient q : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ *
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      G_gauss q a ^ 5 * ePhase (-((a : ℝ) * (N : ℝ) / (q : ℝ)))

/-- Truncated singular series `S_Q(N) = sum_{q=1}^Q A(q, N)`. -/
def S_sing (Q N : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 Q, A_sing q N

/-- Individual major arc around `a / q` with half-width `Q / N`. -/
def majorArc (Q N q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - (Q : ℝ) / (N : ℝ)) ((a : ℝ) / (q : ℝ) + (Q : ℝ) / (N : ℝ))

/-- Index set of reduced fractions `a / q` with `1 <= q <= Q`, `0 <= a < q`, `(a, q) = 1`. -/
def majorIndex (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 Q).biUnion (fun q => ((range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a)))

/-- Union of all major arcs. -/
def majorUnion (Q N : ℕ) : Set ℝ :=
  ⋃ x ∈ majorIndex Q, majorArc Q N x.1 x.2

/-- Minor-arc complement inside `[-Q/N, 1 - Q/N]`. -/
def minorSet (Q N : ℕ) : Set ℝ :=
  Set.Icc (-(Q : ℝ) / (N : ℝ)) (1 - (Q : ℝ) / (N : ℝ)) \ majorUnion Q N

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma continuous_T_sum (P : ℕ) : Continuous (T_sum P) := by
  unfold T_sum
  refine continuous_sum_finset _ _ (fun n _ => ?_)
  exact continuous_const.mul (continuous_ePhase.comp (by fun_prop))

lemma continuous_S_prime (P : ℕ) : Continuous (S_prime P) := by
  unfold S_prime
  refine continuous_sum_finset _ _ (fun n _ => ?_)
  exact continuous_const.mul (continuous_ePhase.comp (by fun_prop))

lemma continuous_W_kernel (N : ℕ) : Continuous (W_kernel N) := by
  unfold W_kernel
  refine continuous_sum_finset _ _ (fun m _ => ?_)
  exact continuous_const.mul (continuous_ePhase.comp (by fun_prop))

lemma T_sum_periodic (P : ℕ) (α : ℝ) : T_sum P (α + 1) = T_sum P α := by
  unfold T_sum
  refine Finset.sum_congr rfl (fun n _ => ?_)
  congr 1
  have h : (α + 1) * (n : ℝ) ^ 2 = α * (n : ℝ) ^ 2 + ((n ^ 2 : ℕ) : ℝ) := by push_cast; ring
  rw [h, ePhase_add, ePhase_nat, mul_one]

lemma S_prime_periodic (P : ℕ) (α : ℝ) : S_prime P (α + 1) = S_prime P α := by
  unfold S_prime
  refine Finset.sum_congr rfl (fun n _ => ?_)
  congr 1
  have h : (α + 1) * (n : ℝ) ^ 2 = α * (n : ℝ) ^ 2 + ((n ^ 2 : ℕ) : ℝ) := by push_cast; ring
  rw [h, ePhase_add, ePhase_nat, mul_one]

/-! ## Part 1: Modulo-24 Local Obstruction -/

lemma prime_ge_five_sq_mod24 {p : ℕ} (hp5 : 5 ≤ p) (hp : p.Prime) : p ^ 2 % 24 = 1 := by
  have hnd2 : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hnd3 : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hm2 : p % 2 ≠ 0 := by omega
  have hm3 : p % 3 ≠ 0 := by omega
  have hr : p % 24 < 24 := Nat.mod_lt p (by decide)
  have hpow : p ^ 2 % 24 = (p % 24) ^ 2 % 24 := by
    rw [pow_two, pow_two, Nat.mul_mod]
  rw [hpow]
  have hr2 : (p % 24) % 2 ≠ 0 := by omega
  have hr3 : (p % 24) % 3 ≠ 0 := by omega
  interval_cases (p % 24) <;> omega

theorem five_prime_squares_mod24 :
    ∀ (p₁ p₂ p₃ p₄ p₅ : ℕ),
      5 ≤ p₁ → 5 ≤ p₂ → 5 ≤ p₃ → 5 ≤ p₄ → 5 ≤ p₅ →
      p₁.Prime → p₂.Prime → p₃.Prime → p₄.Prime → p₅.Prime →
      (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2) % 24 = 5 := by
  intro p₁ p₂ p₃ p₄ p₅ h1 h2 h3 h4 h5 hp1 hp2 hp3 hp4 hp5
  have m1 := prime_ge_five_sq_mod24 h1 hp1
  have m2 := prime_ge_five_sq_mod24 h2 hp2
  have m3 := prime_ge_five_sq_mod24 h3 hp3
  have m4 := prime_ge_five_sq_mod24 h4 hp4
  have m5 := prime_ge_five_sq_mod24 h5 hp5
  omega

/-! ## Circle Extraction for Five Prime Squares -/

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b :=
      (hf i (mem_insert_self i s)).intervalIntegrable a b
    have hfs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      (continuous_sum_finset s f (fun j hj => hf j (mem_insert_of_mem hj))).intervalIntegrable a b
    have hcongr : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x
      exact Finset.sum_insert hi
    rw [hcongr, intervalIntegral.integral_add hfi hfs, Finset.sum_insert hi,
      ih (fun j hj => hf j (mem_insert_of_mem hj))]

lemma integral_S_prime_five_eq_rep (P N : ℕ) (a : ℝ) :
    (∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)) =
      ∑ p₁ ∈ (Icc 5 P).filter Nat.Prime,
        ∑ p₂ ∈ (Icc 5 P).filter Nat.Prime,
          ∑ p₃ ∈ (Icc 5 P).filter Nat.Prime,
            ∑ p₄ ∈ (Icc 5 P).filter Nat.Prime,
              ∑ p₅ ∈ (Icc 5 P).filter Nat.Prime,
                if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N then
                  ((Real.log p₁ * Real.log p₂ * Real.log p₃ * Real.log p₄ * Real.log p₅ : ℝ) : ℂ)
                else 0 := by
  let F := (Icc 5 P).filter Nat.Prime
  let f : ℕ → ℝ → ℂ := fun p α => (Real.log (p : ℝ) : ℂ) * ePhase (α * (p : ℝ) ^ 2)
  have hexpand5 : ∀ (g : ℕ → ℂ) (c : ℂ),
      (∑ p ∈ F, g p) ^ 5 * c =
        ∑ p₁ ∈ F, ∑ p₂ ∈ F, ∑ p₃ ∈ F, ∑ p₄ ∈ F, ∑ p₅ ∈ F,
          g p₁ * g p₂ * g p₃ * g p₄ * g p₅ * c := by
    intro g c
    have hpow : (∑ p ∈ F, g p) ^ 5 * c =
        (∑ p₁ ∈ F, g p₁) * ((∑ p₂ ∈ F, g p₂) * ((∑ p₃ ∈ F, g p₃) *
          ((∑ p₄ ∈ F, g p₄) * ((∑ p₅ ∈ F, g p₅) * c)))) := by ring
    rw [hpow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p₁ _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p₂ _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p₃ _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p₄ _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p₅ _ => by ring)
  have hexp : ∀ α : ℝ,
      S_prime P α ^ 5 * ePhase (-(N : ℝ) * α) =
        ∑ p₁ ∈ F, ∑ p₂ ∈ F, ∑ p₃ ∈ F, ∑ p₄ ∈ F, ∑ p₅ ∈ F,
          ((Real.log p₁ * Real.log p₂ * Real.log p₃ * Real.log p₄ * Real.log p₅ : ℝ) : ℂ) *
            ePhase ((((p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 : ℕ) : ℝ) - (N : ℝ)) * α) := by
    intro α
    change (∑ p ∈ F, f p α) ^ 5 * ePhase (-(N : ℝ) * α) = _
    rw [hexpand5]
    refine Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ =>
      Finset.sum_congr rfl (fun p₃ _ => Finset.sum_congr rfl (fun p₄ _ =>
        Finset.sum_congr rfl (fun p₅ _ => ?_)))))
    dsimp only [f]
    have hph : ePhase (α * (p₁ : ℝ) ^ 2) * ePhase (α * (p₂ : ℝ) ^ 2) *
        ePhase (α * (p₃ : ℝ) ^ 2) * ePhase (α * (p₄ : ℝ) ^ 2) *
        ePhase (α * (p₅ : ℝ) ^ 2) * ePhase (-(N : ℝ) * α) =
        ePhase ((((p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 : ℕ) : ℝ) - (N : ℝ)) * α) := by
      rw [← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add]
      congr 1
      push_cast
      ring
    rw [← hph]
    push_cast
    ring
  have hcont_term : ∀ p₁ p₂ p₃ p₄ p₅ : ℕ,
      Continuous (fun α : ℝ =>
        ((Real.log p₁ * Real.log p₂ * Real.log p₃ * Real.log p₄ * Real.log p₅ : ℝ) : ℂ) *
          ePhase ((((p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 : ℕ) : ℝ) - (N : ℝ)) * α)) := by
    intro p₁ p₂ p₃ p₄ p₅
    exact continuous_const.mul (continuous_ePhase.comp (by fun_prop))
  rw [intervalIntegral.integral_congr (fun α _ => hexp α)]
  rw [intervalIntegral_finset_sum_aux _ _ _ _ (fun p₁ _ =>
    continuous_sum_finset _ _ (fun p₂ _ => continuous_sum_finset _ _ (fun p₃ _ =>
      continuous_sum_finset _ _ (fun p₄ _ => continuous_sum_finset _ _ (fun p₅ _ =>
        hcont_term p₁ p₂ p₃ p₄ p₅)))))]
  refine Finset.sum_congr rfl (fun p₁ _ => ?_)
  rw [intervalIntegral_finset_sum_aux _ _ _ _ (fun p₂ _ =>
    continuous_sum_finset _ _ (fun p₃ _ => continuous_sum_finset _ _ (fun p₄ _ =>
      continuous_sum_finset _ _ (fun p₅ _ => hcont_term p₁ p₂ p₃ p₄ p₅))))]
  refine Finset.sum_congr rfl (fun p₂ _ => ?_)
  rw [intervalIntegral_finset_sum_aux _ _ _ _ (fun p₃ _ =>
    continuous_sum_finset _ _ (fun p₄ _ => continuous_sum_finset _ _ (fun p₅ _ =>
      hcont_term p₁ p₂ p₃ p₄ p₅)))]
  refine Finset.sum_congr rfl (fun p₃ _ => ?_)
  rw [intervalIntegral_finset_sum_aux _ _ _ _ (fun p₄ _ =>
    continuous_sum_finset _ _ (fun p₅ _ => hcont_term p₁ p₂ p₃ p₄ p₅))]
  refine Finset.sum_congr rfl (fun p₄ _ => ?_)
  rw [intervalIntegral_finset_sum_aux _ _ _ _ (fun p₅ _ => hcont_term p₁ p₂ p₃ p₄ p₅)]
  refine Finset.sum_congr rfl (fun p₅ _ => ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral_ePhase_sub_nat]
  split_ifs <;> simp

theorem exists_five_prime_squares_of_integral_re_pos (P N : ℕ) (hPN : P ≤ N) (a : ℝ)
    (hpos : 0 < (∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)).re) :
    ∃ p₁ ∈ Icc 5 N, ∃ p₂ ∈ Icc 5 N, ∃ p₃ ∈ Icc 5 N, ∃ p₄ ∈ Icc 5 N, ∃ p₅ ∈ Icc 5 N,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ p₅.Prime ∧
      p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N := by
  rw [integral_S_prime_five_eq_rep] at hpos
  have hne : (∑ p₁ ∈ (Icc 5 P).filter Nat.Prime,
      ∑ p₂ ∈ (Icc 5 P).filter Nat.Prime,
        ∑ p₃ ∈ (Icc 5 P).filter Nat.Prime,
          ∑ p₄ ∈ (Icc 5 P).filter Nat.Prime,
            ∑ p₅ ∈ (Icc 5 P).filter Nat.Prime,
              if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N then
                ((Real.log p₁ * Real.log p₂ * Real.log p₃ * Real.log p₄ * Real.log p₅ : ℝ) : ℂ)
              else 0) ≠ 0 := by
    intro hz
    rw [hz] at hpos
    simp at hpos
  obtain ⟨p₁, hp1, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨p₂, hp2, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨p₃, hp3, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨p₄, hp4, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  obtain ⟨p₅, hp5, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
  have hsum : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N := by
    by_contra h
    exact h5 (by simp [h])
  have hmem : ∀ {p : ℕ}, p ∈ (Icc 5 P).filter Nat.Prime → p ∈ Icc 5 N ∧ p.Prime := by
    intro p hp
    obtain ⟨hI, hpr⟩ := mem_filter.mp hp
    obtain ⟨h5p, hle⟩ := mem_Icc.mp hI
    exact ⟨mem_Icc.mpr ⟨h5p, hle.trans hPN⟩, hpr⟩
  exact ⟨p₁, (hmem hp1).1, p₂, (hmem hp2).1, p₃, (hmem hp3).1, p₄, (hmem hp4).1, p₅, (hmem hp5).1,
    (hmem hp1).2, (hmem hp2).2, (hmem hp3).2, (hmem hp4).2, (hmem hp5).2, hsum⟩

/-! ## Harmonic Sum and Divisor Moment Bounds -/

lemma harmonic_Icc_le (Y : ℕ) :
    (∑ d ∈ Icc 1 Y, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (max 1 (Y : ℝ)) := by
  induction Y with
  | zero =>
    simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hsplit : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hpos : (0 : ℝ) < (n : ℝ) := by linarith
        have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hpos1.ne' hpos.ne']
        have hx : (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hpos hpos1
        have hlog := Real.one_sub_inv_le_log_of_pos (x := ((n + 1 : ℕ) : ℝ) / (n : ℝ))
          (div_pos hpos1 hpos)
        have hcalc : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
          rw [inv_div]
          field_simp [hpos.ne', hpos1.ne']
          push_cast
          ring
        linarith
      have hm1 : max 1 (n : ℝ) = (n : ℝ) := max_eq_right hnR
      have hm2 : max 1 ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (show 1 ≤ n + 1 by omega))
      rw [hm1] at ih
      rw [hm2]
      linarith

lemma lcm_harmonic_cube_le (Y : ℕ) :
    (∑ d ∈ Icc 1 Y, ∑ e ∈ Icc 1 Y, (1 : ℝ) / (Nat.lcm d e : ℝ)) ≤
      (1 + Real.log (max 1 (Y : ℝ))) ^ 3 := by
  classical
  let I := Icc 1 Y
  let T : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  have hd (d e : ℕ) : (d / d.gcd e) * d.gcd e = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have he (d e : ℕ) : (e / d.gcd e) * d.gcd e = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have hrep (d e : ℕ) (hd0 : 0 < d) :
      d.gcd e * (d / d.gcd e) * (e / d.gcd e) = Nat.lcm d e := by
    have hg0 : 0 < d.gcd e := Nat.gcd_pos_of_pos_left e hd0
    apply Nat.eq_of_mul_eq_mul_left hg0
    calc d.gcd e * (d.gcd e * (d / d.gcd e) * (e / d.gcd e))
        = ((d / d.gcd e) * d.gcd e) * ((e / d.gcd e) * d.gcd e) := by ring
      _ = d * e := by rw [hd, he]
      _ = d.gcd e * Nat.lcm d e := (Nat.gcd_mul_lcm d e).symm
  let W : ℕ × ℕ × ℕ → ℝ := fun z => (1 / (z.1 : ℝ)) * (1 / (z.2.1 : ℝ)) * (1 / (z.2.2 : ℝ))
  have hinj : Function.Injective T := by
    rintro ⟨d, e⟩ ⟨a, b⟩ h
    exact Prod.ext
      (by simpa only [T, hd] using congrArg (fun z : ℕ × ℕ × ℕ => z.2.1 * z.1) h)
      (by simpa only [T, he] using congrArg (fun z : ℕ × ℕ × ℕ => z.2.2 * z.1) h)
  have hsub : (I ×ˢ I).image T ⊆ I ×ˢ (I ×ˢ I) := by
    intro z hz
    obtain ⟨⟨d, e⟩, hde, rfl⟩ := mem_image.mp hz
    obtain ⟨hd', he'⟩ := mem_product.mp hde
    obtain ⟨hd1, hdY⟩ := mem_Icc.mp hd'
    obtain ⟨he1, heY⟩ := mem_Icc.mp he'
    have hg := Nat.gcd_pos_of_pos_left e hd1
    have hgd := Nat.le_of_dvd hd1 (Nat.gcd_dvd_left d e)
    have hge := Nat.le_of_dvd he1 (Nat.gcd_dvd_right d e)
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨hg, hgd.trans hdY⟩, mem_product.mpr ⟨?_, ?_⟩⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hgd hg, (Nat.div_le_self ..).trans hdY⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hge hg, (Nat.div_le_self ..).trans heY⟩
  have hbound := Finset.sum_le_sum_of_injOn (f := fun z : ℕ × ℕ => (1 : ℝ) / (Nat.lcm z.1 z.2 : ℝ))
    (g := W) T hinj.injOn hsub
    (by
      rintro ⟨d, e⟩ hz
      have h := hrep d e (mem_Icc.mp (mem_product.mp hz).1).1
      change 1 / (Nat.lcm d e : ℝ) ≤
        1 / ((T (d, e)).1 : ℝ) * (1 / ((T (d, e)).2.1 : ℝ)) * (1 / ((T (d, e)).2.2 : ℝ))
      rw [← h]
      simp [T, Nat.cast_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc])
    (by intro z _ _; dsimp [W]; positivity)
  calc (∑ d ∈ I, ∑ e ∈ I, (1 : ℝ) / (Nat.lcm d e : ℝ))
      = ∑ z ∈ I ×ˢ I, (1 : ℝ) / (Nat.lcm z.1 z.2 : ℝ) :=
        (Finset.sum_product I I (fun z : ℕ × ℕ => (1 : ℝ) / (Nat.lcm z.1 z.2 : ℝ))).symm
    _ ≤ ∑ z ∈ I ×ˢ (I ×ˢ I), W z := hbound
    _ = (∑ d ∈ I, (1 : ℝ) / (d : ℝ)) ^ 3 := by
        simp only [W, Finset.sum_product, Finset.sum_mul, Finset.mul_sum, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (1 + Real.log (max 1 (Y : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (harmonic_Icc_le Y) 3

/-- Polylogarithmic second moment of the divisor function. -/
theorem divisor_sq_sum_le (Y : ℕ) :
    (∑ m ∈ Icc 1 Y, (m.divisors.card : ℝ) ^ 2) ≤ (Y : ℝ) * (1 + Real.log (max 1 (Y : ℝ))) ^ 3 := by
  classical
  let I := Icc 1 Y
  let P := I ×ˢ I
  let c : ℕ → ℕ × ℕ → ℝ := fun r z => if z.1 ∣ r ∧ z.2 ∣ r then 1 else 0
  have hrep (r : ℕ) (hr : r ∈ I) : (r.divisors.card : ℝ) ^ 2 = ∑ z ∈ P, c r z := by
    obtain ⟨hr0, hrY⟩ := mem_Icc.mp hr
    have hs : P.filter (fun z => z.1 ∣ r ∧ z.2 ∣ r) = r.divisors ×ˢ r.divisors := by
      ext ⟨a, b⟩
      simp only [P, I, mem_filter, mem_product, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, ha, hb⟩; exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩
      · rintro ⟨⟨ha, _⟩, ⟨hb, _⟩⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos ha hr0, (Nat.le_of_dvd hr0 ha).trans hrY⟩,
          ⟨Nat.pos_of_dvd_of_pos hb hr0, (Nat.le_of_dvd hr0 hb).trans hrY⟩⟩, ha, hb⟩
    simp [c, hs, card_product, pow_two]
  have hcount (z : ℕ × ℕ) (hz : z ∈ P) :
      (∑ r ∈ I, c r z) ≤ (Y : ℝ) * (1 / (Nat.lcm z.1 z.2 : ℝ)) := by
    have hd := (mem_Icc.mp (mem_product.mp hz).1).1
    have he := (mem_Icc.mp (mem_product.mp hz).2).1
    have hinter : (I.filter (fun r => z.1 ∣ r ∧ z.2 ∣ r)).card = Y / Nat.lcm z.1 z.2 := by
      rw [← Nat.card_multiples' Y (Nat.lcm z.1 z.2)]
      congr 1; ext r
      simp only [I, mem_filter, mem_Icc, mem_range, Nat.lcm_dvd_iff]; omega
    have hnum : (∑ r ∈ I, c r z) = ((Y / Nat.lcm z.1 z.2 : ℕ) : ℝ) := by
      simp [c, hinter]
    rw [hnum, mul_one_div]
    apply (le_div_iff₀ (by exact_mod_cast Nat.lcm_pos hd he)).mpr
    exact_mod_cast Nat.div_mul_le_self Y (Nat.lcm z.1 z.2)
  calc (∑ r ∈ I, (r.divisors.card : ℝ) ^ 2)
      = ∑ r ∈ I, ∑ z ∈ P, c r z := sum_congr rfl hrep
    _ = ∑ z ∈ P, ∑ r ∈ I, c r z := Finset.sum_comm
    _ ≤ ∑ z ∈ P, (Y : ℝ) * (1 / (Nat.lcm z.1 z.2 : ℝ)) := sum_le_sum hcount
    _ = (Y : ℝ) * (∑ d ∈ I, ∑ e ∈ I, (1 : ℝ) / (Nat.lcm d e : ℝ)) := by
        rw [← mul_sum, Finset.sum_product]
    _ ≤ (Y : ℝ) * (1 + Real.log (max 1 (Y : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_left (lcm_harmonic_cube_le Y) (Nat.cast_nonneg Y)

/-- Classic divisor power bound `d(n) <= C * n^gamma` for any `gamma > 0`. -/
theorem card_divisors_le_rpow (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ γ := by
  let B : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / γ)) + 1
  let M : ℝ := max 1 (2 / (γ * Real.log 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨M ^ B, pow_pos hMpos B, ?_⟩
  intro n hn1
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      have := Nat.card_divisors hn0
      simpa [Finsupp.prod, Nat.support_factorization] using this
    rw [hnat]
    push_cast
    rfl
  have hrpow : (n : ℝ) ^ γ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ γ := by
    have hprod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    have hprod_rpow : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ s, 0 ≤ f x) →
        (∏ x ∈ s, f x) ^ γ = ∏ x ∈ s, (f x) ^ γ := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a (mem_insert_self a s))
            (Finset.prod_nonneg (fun x hx => hf x (mem_insert_of_mem hx))),
          ih (fun x hx => hf x (mem_insert_of_mem hx))]
    conv_lhs => rw [← hprod]
    rw [Nat.cast_prod, hprod_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    push_cast
    rfl
  have hquot : (n.divisors.card : ℝ) / (n : ℝ) ^ γ =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ γ := by
    rw [hcard, hrpow, Finset.prod_div_distrib]
  have hterm_large : ∀ p ∈ n.primeFactors, B ≤ p →
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ γ ≤ 1 := by
    intro p hp hBp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp_ge : (2 : ℝ) ^ (1 / γ) ≤ (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / γ) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / γ)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((2 : ℝ) ^ (1 / γ)) : ℝ) ≤ (B : ℝ) := by
        dsimp only [B]
        push_cast
        linarith
      exact h1.trans (h2.trans (by exact_mod_cast hBp))
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ γ := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / γ)) ^ γ := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hγ.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) hp_ge hγ.le
    have hpow2 : ∀ e : ℕ, ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
      intro e
      induction e with
      | zero => norm_num
      | succ k ihk =>
        push_cast at ihk ⊢
        rw [pow_succ]
        have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
    have hden_pos : (0 : ℝ) < ((p : ℝ) ^ (n.factorization p)) ^ γ := by positivity
    rw [div_le_one hden_pos]
    calc ((n.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n.factorization p) := hpow2 _
      _ ≤ ((p : ℝ) ^ γ) ^ (n.factorization p) := pow_le_pow_left₀ (by norm_num) h2le _
      _ = ((p : ℝ) ^ (n.factorization p)) ^ γ := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ γ), ← Real.rpow_mul hp_pos.le,
            ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul hp_pos.le, mul_comm]
  have hterm_all : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ γ ≤ M := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have he1 : 1 ≤ n.factorization p := by
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact Nat.Prime.factorization_pos_of_dvd hp_prime hn0 hdvd
    have heR : (1 : ℝ) ≤ (n.factorization p : ℝ) := by exact_mod_cast he1
    have hden_pos : (0 : ℝ) < ((p : ℝ) ^ (n.factorization p)) ^ γ := by positivity
    have hden_ge : γ * Real.log 2 * (n.factorization p : ℝ) ≤ ((p : ℝ) ^ (n.factorization p)) ^ γ := by
      have h1 : ((2 : ℝ) ^ (n.factorization p)) ^ γ ≤ ((p : ℝ) ^ (n.factorization p)) ^ γ :=
        Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by norm_num) hp2 _) hγ.le
      have h2 : ((2 : ℝ) ^ (n.factorization p)) ^ γ = Real.exp (γ * Real.log 2 * (n.factorization p : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
          Real.rpow_def_of_pos (by norm_num)]
        congr 1
        ring
      have h3 := Real.add_one_le_exp (γ * Real.log 2 * (n.factorization p : ℝ))
      linarith
    have hnum_le : ((n.factorization p + 1 : ℕ) : ℝ) ≤ 2 * (n.factorization p : ℝ) := by
      push_cast
      linarith
    rw [div_le_iff₀ hden_pos]
    calc ((n.factorization p + 1 : ℕ) : ℝ) ≤ 2 * (n.factorization p : ℝ) := hnum_le
      _ = (2 / (γ * Real.log 2)) * (γ * Real.log 2 * (n.factorization p : ℝ)) := by
          field_simp [hγ.ne', hlog2.ne']
      _ ≤ M * (γ * Real.log 2 * (n.factorization p : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ M * ((p : ℝ) ^ (n.factorization p)) ^ γ :=
          mul_le_mul_of_nonneg_left hden_ge hMpos.le
  have hprod_le : (n.divisors.card : ℝ) / (n : ℝ) ^ γ ≤ M ^ B := by
    have hprod_mono : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
        (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (mem_insert_self a s))
          (ih (fun x hx => hf x (mem_insert_of_mem hx)) (fun x hx => hfg x (mem_insert_of_mem hx)))
          (Finset.prod_nonneg (fun x hx => hf x (mem_insert_of_mem hx)))
          ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))
    rw [hquot, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < B)]
    have hsmall : (∏ p ∈ n.primeFactors.filter (fun p => p < B),
        ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ γ) ≤ M ^ B := by
      calc _ ≤ ∏ _p ∈ n.primeFactors.filter (fun p => p < B), M :=
            hprod_mono _ _ _ (fun _ _ => by positivity)
              (fun p hp => hterm_all p (mem_filter.mp hp).1)
        _ = M ^ (n.primeFactors.filter (fun p => p < B)).card := by rw [Finset.prod_const]
        _ ≤ M ^ B := by
            refine pow_le_pow_right₀ hM1 ?_
            have hsub : n.primeFactors.filter (fun p => p < B) ⊆ range B := by
              intro p hp
              exact mem_range.mpr (mem_filter.mp hp).2
            exact (card_le_card hsub).trans (by simp)
    have hbig : (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < B),
        ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ γ) ≤ 1 := by
      calc _ ≤ ∏ _p ∈ n.primeFactors.filter (fun p => ¬ p < B), (1 : ℝ) :=
            hprod_mono _ _ _ (fun _ _ => by positivity)
              (fun p hp => hterm_large p (mem_filter.mp hp).1 (not_lt.mp (mem_filter.mp hp).2))
        _ = 1 := by simp
    have hsmall_nn : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => p < B),
        ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ γ :=
      Finset.prod_nonneg (fun p _ => by positivity)
    have hbig_nn : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < B),
        ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ γ :=
      Finset.prod_nonneg (fun p _ => by positivity)
    calc (∏ p ∈ n.primeFactors.filter (fun p => p < B),
            ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ γ) *
          (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < B),
            ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ γ)
        ≤ M ^ B * 1 := mul_le_mul hsmall hbig hbig_nn (by positivity)
      _ = M ^ B := mul_one _
  have hrpos : (0 : ℝ) < (n : ℝ) ^ γ := Real.rpow_pos_of_pos (by exact_mod_cast hn1) γ
  exact (div_le_iff₀ hrpos).mp hprod_le

/-! ## Hua's Fourth-Moment Lemma -/

lemma square_energy_card_le (P : ℕ) (hP : 1 ≤ P) :
    ((((Icc 1 P ×ˢ Icc 1 P) ×ˢ (Icc 1 P ×ˢ Icc 1 P)).filter
      (fun z => z.1.1 ^ 2 + z.1.2 ^ 2 = z.2.1 ^ 2 + z.2.2 ^ 2)).card : ℝ) ≤
      3 * (P : ℝ) ^ 2 * (1 + 2 * Real.log (P : ℝ)) ^ 3 := by
  classical
  let Q := ((Icc 1 P ×ˢ Icc 1 P) ×ˢ (Icc 1 P ×ˢ Icc 1 P)).filter
    (fun z => z.1.1 ^ 2 + z.1.2 ^ 2 = z.2.1 ^ 2 + z.2.2 ^ 2)
  let Qeq := Q.filter (fun z => z.1.1 = z.2.1)
  let Qlt := Q.filter (fun z => z.1.1 < z.2.1)
  let Qgt := Q.filter (fun z => z.2.1 < z.1.1)
  have hQsub : Q ⊆ Qeq ∪ Qlt ∪ Qgt := by
    intro z hz
    rcases lt_trichotomy z.1.1 z.2.1 with h | h | h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz, h⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz, h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, h⟩)
  have hcard_split : Q.card ≤ Qeq.card + Qlt.card + Qgt.card := by
    calc Q.card ≤ (Qeq ∪ Qlt ∪ Qgt).card := card_le_card hQsub
      _ ≤ (Qeq ∪ Qlt).card + Qgt.card := card_union_le _ _
      _ ≤ Qeq.card + Qlt.card + Qgt.card := Nat.add_le_add_right (card_union_le _ _) _
  have hQeq : Qeq.card ≤ P ^ 2 := by
    have hinj : Set.InjOn (fun z : (ℕ × ℕ) × (ℕ × ℕ) => (z.1.1, z.1.2)) (Qeq : Set _) := by
      intro z hz w hw heq
      obtain ⟨hzQ, hz1⟩ := mem_filter.mp hz
      obtain ⟨hwQ, hw1⟩ := mem_filter.mp hw
      have hze := (mem_filter.mp hzQ).2
      have hwe := (mem_filter.mp hwQ).2
      have hz2 : z.1.2 = z.2.2 := by
        have hsq : z.1.2 ^ 2 = z.2.2 ^ 2 := by rw [hz1] at hze; omega
        nlinarith
      have hw2 : w.1.2 = w.2.2 := by
        have hsq : w.1.2 ^ 2 = w.2.2 ^ 2 := by rw [hw1] at hwe; omega
        nlinarith
      have h11 : z.1.1 = w.1.1 := congrArg Prod.fst heq
      have h12 : z.1.2 = w.1.2 := congrArg Prod.snd heq
      ext <;> omega
    have hsub : Qeq.image (fun z => (z.1.1, z.1.2)) ⊆ Icc 1 P ×ˢ Icc 1 P := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
    calc Qeq.card = (Qeq.image (fun z => (z.1.1, z.1.2))).card := (card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 P ×ˢ Icc 1 P).card := card_le_card hsub
      _ = P ^ 2 := by simp [Nat.card_Icc, pow_two]
  have hQlt_bound : (Qlt.card : ℝ) ≤ ∑ m ∈ Icc 1 (P ^ 2), (m.divisors.card : ℝ) ^ 2 := by
    let T : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ × ℕ :=
      fun z => (z.2.1 ^ 2 - z.1.1 ^ 2, z.2.1 - z.1.1, z.1.2 - z.2.2)
    let Target := (Icc 1 (P ^ 2)).biUnion (fun m =>
      (m.divisors ×ˢ m.divisors).image (fun uv => (m, uv.1, uv.2)))
    have hinj : Set.InjOn T (Qlt : Set _) := by
      intro z hz w hw hT
      obtain ⟨hzQ, hzlt⟩ := mem_filter.mp hz
      obtain ⟨hwQ, hwlt⟩ := mem_filter.mp hw
      have hze := (mem_filter.mp hzQ).2
      have hwe := (mem_filter.mp hwQ).2
      have hz2gt : z.2.2 < z.1.2 := by nlinarith
      have hw2gt : w.2.2 < w.1.2 := by nlinarith
      have hm_eq : z.2.1 ^ 2 - z.1.1 ^ 2 = w.2.1 ^ 2 - w.1.1 ^ 2 := congrArg Prod.fst hT
      have hu_eq : z.2.1 - z.1.1 = w.2.1 - w.1.1 := congrArg (fun x => x.2.1) hT
      have hv_eq : z.1.2 - z.2.2 = w.1.2 - w.2.2 := congrArg (fun x => x.2.2) hT
      have hzfac1 : (z.2.1 - z.1.1) * (z.2.1 + z.1.1) = z.2.1 ^ 2 - z.1.1 ^ 2 := by
        zify [hzlt.le, Nat.pow_le_pow_left hzlt.le 2]; ring
      have hwfac1 : (w.2.1 - w.1.1) * (w.2.1 + w.1.1) = w.2.1 ^ 2 - w.1.1 ^ 2 := by
        zify [hwlt.le, Nat.pow_le_pow_left hwlt.le 2]; ring
      have hsum1 : z.2.1 + z.1.1 = w.2.1 + w.1.1 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < z.2.1 - z.1.1 by omega)
        rw [hzfac1, hm_eq, ← hwfac1, hu_eq]
      have hzsq2 : z.1.2 ^ 2 - z.2.2 ^ 2 = z.2.1 ^ 2 - z.1.1 ^ 2 := by
        zify [hzlt.le, hz2gt.le, Nat.pow_le_pow_left hzlt.le 2, Nat.pow_le_pow_left hz2gt.le 2]
        have : (z.1.1 : ℤ) ^ 2 + (z.1.2 : ℤ) ^ 2 = (z.2.1 : ℤ) ^ 2 + (z.2.2 : ℤ) ^ 2 := by
          exact_mod_cast hze
        linarith
      have hwsq2 : w.1.2 ^ 2 - w.2.2 ^ 2 = w.2.1 ^ 2 - w.1.1 ^ 2 := by
        zify [hwlt.le, hw2gt.le, Nat.pow_le_pow_left hwlt.le 2, Nat.pow_le_pow_left hw2gt.le 2]
        have : (w.1.1 : ℤ) ^ 2 + (w.1.2 : ℤ) ^ 2 = (w.2.1 : ℤ) ^ 2 + (w.2.2 : ℤ) ^ 2 := by
          exact_mod_cast hwe
        linarith
      have hzfac2 : (z.1.2 - z.2.2) * (z.1.2 + z.2.2) = z.1.2 ^ 2 - z.2.2 ^ 2 := by
        zify [hz2gt.le, Nat.pow_le_pow_left hz2gt.le 2]; ring
      have hwfac2 : (w.1.2 - w.2.2) * (w.1.2 + w.2.2) = w.1.2 ^ 2 - w.2.2 ^ 2 := by
        zify [hw2gt.le, Nat.pow_le_pow_left hw2gt.le 2]; ring
      have hsum2 : z.1.2 + z.2.2 = w.1.2 + w.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < z.1.2 - z.2.2 by omega)
        rw [hzfac2, hzsq2, hm_eq, ← hwsq2, ← hwfac2, hv_eq]
      ext <;> omega
    have hsub : Qlt.image T ⊆ Target := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      obtain ⟨hzQ, hzlt⟩ := mem_filter.mp hz
      obtain ⟨hzbox, hze⟩ := mem_filter.mp hzQ
      obtain ⟨hz1, hz2⟩ := mem_product.mp hzbox
      obtain ⟨hz11, hz12⟩ := mem_product.mp hz1
      obtain ⟨hz21, hz22⟩ := mem_product.mp hz2
      have hz2gt : z.2.2 < z.1.2 := by nlinarith
      have hm_pos : 1 ≤ z.2.1 ^ 2 - z.1.1 ^ 2 := by
        have : z.1.1 ^ 2 < z.2.1 ^ 2 := Nat.pow_lt_pow_left hzlt (by norm_num)
        omega
      have hm_le : z.2.1 ^ 2 - z.1.1 ^ 2 ≤ P ^ 2 :=
        (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (mem_Icc.mp hz21).2 2)
      have hu_dvd : z.2.1 - z.1.1 ∣ z.2.1 ^ 2 - z.1.1 ^ 2 := by
        refine ⟨z.2.1 + z.1.1, ?_⟩
        zify [hzlt.le, Nat.pow_le_pow_left hzlt.le 2]; ring
      have hv_dvd : z.1.2 - z.2.2 ∣ z.2.1 ^ 2 - z.1.1 ^ 2 := by
        refine ⟨z.1.2 + z.2.2, ?_⟩
        zify [hzlt.le, hz2gt.le, Nat.pow_le_pow_left hzlt.le 2, Nat.pow_le_pow_left hz2gt.le 2]
        have : (z.1.1 : ℤ) ^ 2 + (z.1.2 : ℤ) ^ 2 = (z.2.1 : ℤ) ^ 2 + (z.2.2 : ℤ) ^ 2 := by
          exact_mod_cast hze
        linarith
      refine mem_biUnion.mpr ⟨z.2.1 ^ 2 - z.1.1 ^ 2, mem_Icc.mpr ⟨hm_pos, hm_le⟩, ?_⟩
      refine mem_image.mpr ⟨(z.2.1 - z.1.1, z.1.2 - z.2.2), ?_, rfl⟩
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu_dvd, by omega⟩,
        Nat.mem_divisors.mpr ⟨hv_dvd, by omega⟩⟩
    have hcard_nat : Qlt.card ≤ ∑ m ∈ Icc 1 (P ^ 2), m.divisors.card ^ 2 := by
      calc Qlt.card = (Qlt.image T).card := (card_image_of_injOn hinj).symm
        _ ≤ Target.card := card_le_card hsub
        _ ≤ ∑ m ∈ Icc 1 (P ^ 2),
              ((m.divisors ×ˢ m.divisors).image (fun uv => (m, uv.1, uv.2))).card :=
            card_biUnion_le
        _ ≤ ∑ m ∈ Icc 1 (P ^ 2), (m.divisors ×ˢ m.divisors).card :=
            Finset.sum_le_sum (fun m _ => card_image_le)
        _ = ∑ m ∈ Icc 1 (P ^ 2), m.divisors.card ^ 2 := by
            simp [card_product, pow_two]
    exact_mod_cast hcard_nat
  have hQgt_eq : Qgt.card = Qlt.card := by
    let sw : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun z => (z.2, z.1)
    refine Finset.card_bij (fun z _ => sw z) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzQ, hgt⟩ := mem_filter.mp hz
      obtain ⟨hzbox, hze⟩ := mem_filter.mp hzQ
      obtain ⟨h1, h2⟩ := mem_product.mp hzbox
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hze.symm⟩, hgt⟩
    · intro z _ w _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro z hz
      obtain ⟨hzQ, hlt⟩ := mem_filter.mp hz
      obtain ⟨hzbox, hze⟩ := mem_filter.mp hzQ
      obtain ⟨h1, h2⟩ := mem_product.mp hzbox
      exact ⟨sw z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hze.symm⟩, hlt⟩, rfl⟩
  have hdiv := divisor_sq_sum_le (P ^ 2)
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hP2 : (1 : ℝ) ≤ ((P ^ 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_pow 2 P hP)
  have hlogP2 : Real.log (max 1 ((P ^ 2 : ℕ) : ℝ)) = 2 * Real.log (P : ℝ) := by
    rw [max_eq_right hP2, Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hlogP2, Nat.cast_pow] at hdiv
  have hlog_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP1
  have h1le : (1 : ℝ) ≤ (1 + 2 * Real.log (P : ℝ)) ^ 3 :=
    one_le_pow₀ (by linarith)
  have hcard_R : (Q.card : ℝ) ≤ (Qeq.card : ℝ) + (Qlt.card : ℝ) + (Qgt.card : ℝ) := by
    exact_mod_cast hcard_split
  have hQeqR : (Qeq.card : ℝ) ≤ (P : ℝ) ^ 2 := by exact_mod_cast hQeq
  have hQgtR : (Qgt.card : ℝ) = (Qlt.card : ℝ) := by exact_mod_cast hQgt_eq
  nlinarith

theorem fourth_moment_bound (P : ℕ) (hP : 1 ≤ P) (w : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hw : ∀ n ∈ Icc 1 P, 0 ≤ w n ∧ w n ≤ L) (a : ℝ) :
    (∫ α in a..(a + 1), ‖∑ n ∈ Icc 1 P, (w n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ^ 4) ≤
      L ^ 4 * (3 * (P : ℝ) ^ 2 * (1 + 2 * Real.log (P : ℝ)) ^ 3) := by
  let I := Icc 1 P
  let F : ℝ → ℂ := fun α => ∑ n ∈ I, (w n : ℂ) * ePhase (α * (n : ℝ) ^ 2)
  have hF_sq : ∀ α : ℝ, ((‖F α‖ ^ 4 : ℝ) : ℂ) =
      ∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ n₃ ∈ I, ∑ n₄ ∈ I,
        ((w n₁ * w n₂ * w n₃ * w n₄ : ℝ) : ℂ) *
          ePhase ((((n₁ ^ 2 + n₂ ^ 2 : ℕ) : ℝ) - ((n₃ ^ 2 + n₄ ^ 2 : ℕ) : ℝ)) * α) := by
    intro α
    have hns : ((‖F α‖ ^ 4 : ℝ) : ℂ) = (F α * F α) * (conj (F α) * conj (F α)) := by
      have h1 : ((‖F α‖ ^ 2 : ℝ) : ℂ) = F α * conj (F α) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      calc ((‖F α‖ ^ 4 : ℝ) : ℂ) = (((‖F α‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by push_cast; ring
        _ = (F α * conj (F α)) ^ 2 := by rw [h1]
        _ = (F α * F α) * (conj (F α) * conj (F α)) := by ring
    rw [hns]
    have hconj : conj (F α) = ∑ n ∈ I, (w n : ℂ) * ePhase (-(α * (n : ℝ) ^ 2)) := by
      dsimp only [F]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [map_mul, Complex.conj_ofReal, star_ePhase]
    rw [hconj]
    dsimp only [F]
    have hexpand : ∀ (A B C D : ℕ → ℂ),
        (∑ n₁ ∈ I, A n₁) * (∑ n₂ ∈ I, B n₂) * ((∑ n₃ ∈ I, C n₃) * (∑ n₄ ∈ I, D n₄)) =
          ∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ n₃ ∈ I, ∑ n₄ ∈ I, A n₁ * B n₂ * C n₃ * D n₄ := by
      intro A B C D
      rw [Finset.sum_mul I A (∑ n₂ ∈ I, B n₂), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n₁ _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n₂ _ => ?_)
      rw [Finset.sum_mul I C (∑ n₄ ∈ I, D n₄), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n₃ _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n₄ _ => ?_)
      ring
    rw [hexpand]
    refine Finset.sum_congr rfl (fun n₁ _ => Finset.sum_congr rfl (fun n₂ _ =>
      Finset.sum_congr rfl (fun n₃ _ => Finset.sum_congr rfl (fun n₄ _ => ?_))))
    have hph : ePhase (α * (n₁ : ℝ) ^ 2) * ePhase (α * (n₂ : ℝ) ^ 2) *
        ePhase (-(α * (n₃ : ℝ) ^ 2)) * ePhase (-(α * (n₄ : ℝ) ^ 2)) =
        ePhase ((((n₁ ^ 2 + n₂ ^ 2 : ℕ) : ℝ) - ((n₃ ^ 2 + n₄ ^ 2 : ℕ) : ℝ)) * α) := by
      rw [← ePhase_add, ← ePhase_add, ← ePhase_add]
      congr 1
      push_cast
      ring
    calc
      (w n₁ : ℂ) * ePhase (α * (n₁ : ℝ) ^ 2) * ((w n₂ : ℂ) * ePhase (α * (n₂ : ℝ) ^ 2)) *
          ((w n₃ : ℂ) * ePhase (-(α * (n₃ : ℝ) ^ 2))) *
          ((w n₄ : ℂ) * ePhase (-(α * (n₄ : ℝ) ^ 2)))
        = ((w n₁ * w n₂ * w n₃ * w n₄ : ℝ) : ℂ) *
            (ePhase (α * (n₁ : ℝ) ^ 2) * ePhase (α * (n₂ : ℝ) ^ 2) *
              ePhase (-(α * (n₃ : ℝ) ^ 2)) * ePhase (-(α * (n₄ : ℝ) ^ 2))) := by
            push_cast
            ring
      _ = _ := by rw [hph]
  have hcont_term : ∀ n₁ n₂ n₃ n₄ : ℕ,
      Continuous (fun α : ℝ =>
        ((w n₁ * w n₂ * w n₃ * w n₄ : ℝ) : ℂ) *
          ePhase ((((n₁ ^ 2 + n₂ ^ 2 : ℕ) : ℝ) - ((n₃ ^ 2 + n₄ ^ 2 : ℕ) : ℝ)) * α)) := by
    intro n₁ n₂ n₃ n₄
    exact continuous_const.mul (continuous_ePhase.comp (by fun_prop))
  have hEqC : ((∫ α in a..(a + 1), ‖F α‖ ^ 4 : ℝ) : ℂ) =
      ∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ n₃ ∈ I, ∑ n₄ ∈ I,
        if n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2 then
          ((w n₁ * w n₂ * w n₃ * w n₄ : ℝ) : ℂ)
        else 0 := by
    rw [← intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_congr (fun α _ => hF_sq α)]
    rw [intervalIntegral_finset_sum_aux _ _ _ _ (fun n₁ _ =>
      continuous_sum_finset _ _ (fun n₂ _ => continuous_sum_finset _ _ (fun n₃ _ =>
        continuous_sum_finset _ _ (fun n₄ _ => hcont_term n₁ n₂ n₃ n₄))))]
    refine Finset.sum_congr rfl (fun n₁ _ => ?_)
    rw [intervalIntegral_finset_sum_aux _ _ _ _ (fun n₂ _ =>
      continuous_sum_finset _ _ (fun n₃ _ => continuous_sum_finset _ _ (fun n₄ _ =>
        hcont_term n₁ n₂ n₃ n₄)))]
    refine Finset.sum_congr rfl (fun n₂ _ => ?_)
    rw [intervalIntegral_finset_sum_aux _ _ _ _ (fun n₃ _ =>
      continuous_sum_finset _ _ (fun n₄ _ => hcont_term n₁ n₂ n₃ n₄))]
    refine Finset.sum_congr rfl (fun n₃ _ => ?_)
    rw [intervalIntegral_finset_sum_aux _ _ _ _ (fun n₄ _ => hcont_term n₁ n₂ n₃ n₄)]
    refine Finset.sum_congr rfl (fun n₄ _ => ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral_ePhase_sub_nat]
    split_ifs <;> simp
  have hEqR : (∫ α in a..(a + 1), ‖F α‖ ^ 4) =
      ∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ n₃ ∈ I, ∑ n₄ ∈ I,
        if n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2 then w n₁ * w n₂ * w n₃ * w n₄ else 0 := by
    have := congrArg Complex.re hEqC
    simpa [apply_ite Complex.re] using this
  rw [hEqR]
  have hle_ind :
      (∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ n₃ ∈ I, ∑ n₄ ∈ I,
        if n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2 then w n₁ * w n₂ * w n₃ * w n₄ else 0) ≤
      L ^ 4 * ((((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
        (fun z => z.1.1 ^ 2 + z.1.2 ^ 2 = z.2.1 ^ 2 + z.2.2 ^ 2)).card : ℝ) := by
    have hprod_eq :
        ((((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
          (fun z => z.1.1 ^ 2 + z.1.2 ^ 2 = z.2.1 ^ 2 + z.2.2 ^ 2)).card : ℝ) =
        ∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ n₃ ∈ I, ∑ n₄ ∈ I,
          if n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2 then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl (fun n₁ _ => Finset.sum_congr rfl (fun n₂ _ =>
        Finset.sum_congr rfl (fun n₃ _ => Finset.sum_congr rfl (fun n₄ _ => ?_))))
      split_ifs <;> simp
    rw [hprod_eq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun n₁ h1 => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n₂ h2 => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n₃ h3 => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n₄ h4 => ?_)
    split_ifs
    · rw [mul_one]
      have b1 := hw n₁ h1
      have b2 := hw n₂ h2
      have b3 := hw n₃ h3
      have b4 := hw n₄ h4
      have h12 : w n₁ * w n₂ ≤ L * L := mul_le_mul b1.2 b2.2 b2.1 hL
      have h34 : w n₃ * w n₄ ≤ L * L := mul_le_mul b3.2 b4.2 b4.1 hL
      calc w n₁ * w n₂ * w n₃ * w n₄ = (w n₁ * w n₂) * (w n₃ * w n₄) := by ring
        _ ≤ (L * L) * (L * L) := mul_le_mul h12 h34 (mul_nonneg b3.1 b4.1) (mul_nonneg hL hL)
        _ = L ^ 4 := by ring
    · simp
  exact hle_ind.trans (mul_le_mul_of_nonneg_left (square_energy_card_le P hP) (pow_nonneg hL 4))

theorem fourth_moment_T_sum (P : ℕ) (hP : 2 ≤ P) (a : ℝ) :
    (∫ α in a..(a + 1), ‖T_sum P α‖ ^ 4) ≤
      (Real.log (P : ℝ)) ^ 4 * (3 * (P : ℝ) ^ 2 * (1 + 2 * Real.log (P : ℝ)) ^ 3) := by
  have hL : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  exact fourth_moment_bound P (by omega) ArithmeticFunction.vonMangoldt (Real.log (P : ℝ)) hL
    (fun n hn => ⟨ArithmeticFunction.vonMangoldt_nonneg,
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1)
          (by exact_mod_cast (mem_Icc.mp hn).2))⟩) a

theorem fourth_moment_S_prime (P : ℕ) (hP : 5 ≤ P) (a : ℝ) :
    (∫ α in a..(a + 1), ‖S_prime P α‖ ^ 4) ≤
      (Real.log (P : ℝ)) ^ 4 * (3 * (P : ℝ) ^ 2 * (1 + 2 * Real.log (P : ℝ)) ^ 3) := by
  let w : ℕ → ℝ := fun n => if 5 ≤ n ∧ n.Prime then Real.log (n : ℝ) else 0
  have hSeq : ∀ α : ℝ, S_prime P α = ∑ n ∈ Icc 1 P, (w n : ℂ) * ePhase (α * (n : ℝ) ^ 2) := by
    intro α
    unfold S_prime
    rw [Finset.sum_filter]
    symm
    rw [← Finset.sum_subset (show Icc 5 P ⊆ Icc 1 P from Icc_subset_Icc (by omega) le_rfl)]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      have h5 : 5 ≤ n := (mem_Icc.mp hn).1
      dsimp only [w]
      by_cases hp : n.Prime <;> simp [h5, hp]
    · intro n _ hn5
      have hnot5 : ¬ 5 ≤ n := by
        intro h5
        exact hn5 (mem_Icc.mpr ⟨h5, (mem_Icc.mp ‹n ∈ Icc 1 P›).2⟩)
      simp [w, hnot5]
  simp_rw [hSeq]
  have hL : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  refine fourth_moment_bound P (by omega) w (Real.log (P : ℝ)) hL ?_ a
  intro n hn
  dsimp only [w]
  split_ifs with h
  · exact ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)),
      Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1)
        (by exact_mod_cast (mem_Icc.mp hn).2)⟩
  · exact ⟨le_rfl, hL⟩

/-! ## Prime-Only vs von Mangoldt Transfer -/

lemma norm_pow_five_sub_le (z w : ℂ) :
    ‖z ^ 5 - w ^ 5‖ ≤ 5 * ‖z - w‖ * (‖z‖ ^ 4 + ‖w‖ ^ 4) := by
  have hfac : z ^ 5 - w ^ 5 =
      (z - w) * (z ^ 4 + z ^ 3 * w + z ^ 2 * w ^ 2 + z * w ^ 3 + w ^ 4) := by ring
  rw [hfac, norm_mul]
  let M : ℝ := max ‖z‖ ‖w‖
  have hMnn : 0 ≤ M := le_trans (norm_nonneg z) (le_max_left _ _)
  have hzM : ‖z‖ ≤ M := le_max_left _ _
  have hwM : ‖w‖ ≤ M := le_max_right _ _
  have hM4 : M ^ 4 ≤ ‖z‖ ^ 4 + ‖w‖ ^ 4 := by
    rcases le_total ‖z‖ ‖w‖ with h | h
    · have : M = ‖w‖ := max_eq_right h
      rw [this]
      linarith [pow_nonneg (norm_nonneg z) 4]
    · have : M = ‖z‖ := max_eq_left h
      rw [this]
      linarith [pow_nonneg (norm_nonneg w) 4]
  have hsum : ‖z ^ 4 + z ^ 3 * w + z ^ 2 * w ^ 2 + z * w ^ 3 + w ^ 4‖ ≤ 5 * M ^ 4 := by
    have t1 : ‖z ^ 4‖ ≤ M ^ 4 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hzM 4
    have t2 : ‖z ^ 3 * w‖ ≤ M ^ 4 := by
      rw [norm_mul, norm_pow]
      calc ‖z‖ ^ 3 * ‖w‖ ≤ M ^ 3 * M := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzM 3) hwM
            (norm_nonneg _) (pow_nonneg hMnn 3)
        _ = M ^ 4 := by ring
    have t3 : ‖z ^ 2 * w ^ 2‖ ≤ M ^ 4 := by
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖z‖ ^ 2 * ‖w‖ ^ 2 ≤ M ^ 2 * M ^ 2 := mul_le_mul
            (pow_le_pow_left₀ (norm_nonneg _) hzM 2) (pow_le_pow_left₀ (norm_nonneg _) hwM 2)
            (pow_nonneg (norm_nonneg _) 2) (pow_nonneg hMnn 2)
        _ = M ^ 4 := by ring
    have t4 : ‖z * w ^ 3‖ ≤ M ^ 4 := by
      rw [norm_mul, norm_pow]
      calc ‖z‖ * ‖w‖ ^ 3 ≤ M * M ^ 3 := mul_le_mul hzM (pow_le_pow_left₀ (norm_nonneg _) hwM 3)
            (pow_nonneg (norm_nonneg _) 3) hMnn
        _ = M ^ 4 := by ring
    have t5 : ‖w ^ 4‖ ≤ M ^ 4 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hwM 4
    have tri : ∀ a b c d e : ℂ, ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
      intro a b c d e
      linarith [norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d,
        norm_add_le (a + b) c, norm_add_le a b]
    linarith [tri (z ^ 4) (z ^ 3 * w) (z ^ 2 * w ^ 2) (z * w ^ 3) (w ^ 4)]
  calc ‖z - w‖ * ‖z ^ 4 + z ^ 3 * w + z ^ 2 * w ^ 2 + z * w ^ 3 + w ^ 4‖
      ≤ ‖z - w‖ * (5 * M ^ 4) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ ‖z - w‖ * (5 * (‖z‖ ^ 4 + ‖w‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = 5 * ‖z - w‖ * (‖z‖ ^ 4 + ‖w‖ ^ 4) := by ring

lemma norm_T_sub_S_prime_le (P : ℕ) (hP : 5 ≤ P) (α : ℝ) :
    ‖T_sum P α - S_prime P α‖ ≤ 4 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2 := by
  have hdiff : T_sum P α - S_prime P α =
      ∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) := by
    have hS : S_prime P α =
        ∑ n ∈ (Icc 1 P).filter (fun n => 5 ≤ n ∧ n.Prime),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) := by
      unfold S_prime
      have hset : (Icc 5 P).filter Nat.Prime = (Icc 1 P).filter (fun n => 5 ≤ n ∧ n.Prime) := by
        ext n
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h5, hle⟩, hp⟩
          exact ⟨⟨by omega, hle⟩, h5, hp⟩
        · rintro ⟨⟨_, hle⟩, h5, hp⟩
          exact ⟨⟨h5, hle⟩, hp⟩
      rw [hset]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hp : n.Prime := (mem_filter.mp hn).2.2
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hS]
    unfold T_sum
    have hpart := Finset.sum_filter_add_sum_filter_not (Icc 1 P) (fun n => 5 ≤ n ∧ n.Prime)
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2))
    exact (eq_sub_of_add_eq' hpart).symm
  rw [hdiff]
  have htri : ‖∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)),
      (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤
      ∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)), ArithmeticFunction.vonMangoldt n := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine htri.trans ?_
  let Bsmall := Icc 1 4
  let Bpp := (Icc 1 P).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  have hsub : ((Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime))).filter
      (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ Bsmall ∪ Bpp := by
    intro n hn
    obtain ⟨h1, hne⟩ := mem_filter.mp hn
    obtain ⟨hI, hnot⟩ := mem_filter.mp h1
    have hpp : IsPrimePow n := by
      by_contra hnp
      exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, hnp])
    by_cases h5 : 5 ≤ n
    · have hnp : ¬ n.Prime := fun hp => hnot ⟨h5, hp⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hI, hpp, hnp⟩)
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hI).1, by omega⟩)
  have hsum_le : (∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)),
      ArithmeticFunction.vonMangoldt n) ≤
      (∑ n ∈ Bsmall, ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ Bpp, ArithmeticFunction.vonMangoldt n) := by
    calc _ = ∑ n ∈ ((Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime))).filter
            (fun n => ArithmeticFunction.vonMangoldt n ≠ 0), ArithmeticFunction.vonMangoldt n := by
            symm
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun n _ => ?_)
            by_cases h : ArithmeticFunction.vonMangoldt n = 0 <;> simp [h]
      _ ≤ ∑ n ∈ Bsmall ∪ Bpp, ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ _ := by
            have hui := Finset.sum_union_inter (s₁ := Bsmall) (s₂ := Bpp)
              (f := ArithmeticFunction.vonMangoldt)
            have hinter : 0 ≤ ∑ n ∈ Bsmall ∩ Bpp, ArithmeticFunction.vonMangoldt n :=
              Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            linarith
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP1
  have hsmall_le : (∑ n ∈ Bsmall, ArithmeticFunction.vonMangoldt n) ≤ 4 * Real.log (P : ℝ) := by
    calc (∑ n ∈ Bsmall, ArithmeticFunction.vonMangoldt n)
        ≤ ∑ _n ∈ Bsmall, Real.log (P : ℝ) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
          have hnP : n ≤ P := (mem_Icc.mp hn).2.trans (by omega)
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnP))
      _ = 4 * Real.log (P : ℝ) := by simp [Bsmall, Nat.card_Icc]
  have hBpp_card : Bpp.card ≤ Nat.sqrt P * Nat.log 2 P := by
    let pairs := (Icc 2 (Nat.sqrt P)) ×ˢ (Icc 2 (Nat.log 2 P))
    have hsurj : Bpp ⊆ pairs.image (fun pk => pk.1 ^ pk.2) := by
      intro n hn
      obtain ⟨hI, hpp, hnp⟩ := mem_filter.mp hn
      obtain ⟨p, k, hp_nat, hk_pos, rfl⟩ := hpp
      have hp : p.Prime := Nat.prime_iff.mpr hp_nat
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1
        exact hnp (by simpa using hp)
      have hp2 : 2 ≤ p := hp.two_le
      have hpk_le : p ^ k ≤ P := (mem_Icc.mp hI).2
      have hp_sq : p ≤ Nat.sqrt P := by
        rw [Nat.le_sqrt]
        exact (Nat.pow_le_pow_right hp.pos hk2).trans_eq' (by ring) |>.trans hpk_le
      have hk_log : k ≤ Nat.log 2 P := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        exact (Nat.pow_le_pow_left hp2 k).trans hpk_le
      exact mem_image.mpr ⟨(p, k), mem_product.mpr ⟨mem_Icc.mpr ⟨hp2, hp_sq⟩,
        mem_Icc.mpr ⟨hk2, hk_log⟩⟩, rfl⟩
    calc Bpp.card ≤ (pairs.image (fun pk => pk.1 ^ pk.2)).card := card_le_card hsurj
      _ ≤ pairs.card := card_image_le
      _ = (Icc 2 (Nat.sqrt P)).card * (Icc 2 (Nat.log 2 P)).card := card_product _ _
      _ ≤ Nat.sqrt P * Nat.log 2 P := Nat.mul_le_mul (by rw [Nat.card_Icc]; omega)
          (by rw [Nat.card_Icc]; omega)
  have hlog2_le : (Nat.log 2 P : ℝ) ≤ 2 * Real.log (P : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 P) ≤ (P : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
      linarith
    nlinarith
  have hsqrt_le : (Nat.sqrt P : ℝ) ≤ Real.sqrt (P : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), pow_two]
    exact_mod_cast Nat.sqrt_le P
  have hBpp_le : (∑ n ∈ Bpp, ArithmeticFunction.vonMangoldt n) ≤
      2 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by
    calc (∑ n ∈ Bpp, ArithmeticFunction.vonMangoldt n)
        ≤ ∑ _n ∈ Bpp, Real.log (P : ℝ) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hI := (mem_filter.mp hn).1
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hI).1)
              (by exact_mod_cast (mem_Icc.mp hI).2))
      _ = (Bpp.card : ℝ) * Real.log (P : ℝ) := by simp
      _ ≤ ((Nat.sqrt P : ℝ) * (Nat.log 2 P : ℝ)) * Real.log (P : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hlogP_nn
          exact_mod_cast hBpp_card
      _ ≤ (Real.sqrt (P : ℝ) * (2 * Real.log (P : ℝ))) * Real.log (P : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hlogP_nn
          exact mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by ring
  have hsqrt5 : (2 : ℝ) ≤ Real.sqrt (P : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast (show 4 ≤ P by omega)
  have hsmall_absorb : 4 * Real.log (P : ℝ) ≤ 2 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2 := by
    have h1 : Real.log (P : ℝ) ≤ (Real.log (P : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hBpp_absorb : 2 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 ≤
      2 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (P : ℝ)]
  linarith

theorem integral_S_prime_sub_T_sum_le (P N : ℕ) (hP : 5 ≤ P) (a : ℝ) :
    ‖(∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)) -
      (∫ α in a..(a + 1), T_sum P α ^ 5 * ePhase (-(N : ℝ) * α))‖ ≤
      960 * (P : ℝ) ^ ((5 : ℝ) / 2) * (Real.log (P : ℝ) + 1) ^ 9 := by
  have hintS : IntervalIntegrable (fun α => S_prime P α ^ 5 * ePhase (-(N : ℝ) * α))
      volume a (a + 1) :=
    (((continuous_S_prime P).pow 5).mul (continuous_ePhase.comp (by fun_prop))).intervalIntegrable _ _
  have hintT : IntervalIntegrable (fun α => T_sum P α ^ 5 * ePhase (-(N : ℝ) * α))
      volume a (a + 1) :=
    (((continuous_T_sum P).pow 5).mul (continuous_ePhase.comp (by fun_prop))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hintS hintT]
  have hle : ‖∫ α in a..(a + 1), (S_prime P α ^ 5 * ePhase (-(N : ℝ) * α) -
        T_sum P α ^ 5 * ePhase (-(N : ℝ) * α))‖ ≤
      ∫ α in a..(a + 1), (20 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2) *
        (‖S_prime P α‖ ^ 4 + ‖T_sum P α‖ ^ 4) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : a ≤ a + 1)).trans ?_
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ ?_
    · exact (((continuous_S_prime P).pow 5).mul (continuous_ePhase.comp (by fun_prop)) |>.sub
        (((continuous_T_sum P).pow 5).mul (continuous_ePhase.comp (by fun_prop)))).norm.intervalIntegrable _ _
    · exact (continuous_const.mul ((((continuous_S_prime P).norm.pow 4).add
        ((continuous_T_sum P).norm.pow 4)))).intervalIntegrable _ _
    · intro α _
      rw [← sub_mul, norm_mul, norm_ePhase, mul_one]
      have h1 := norm_pow_five_sub_le (S_prime P α) (T_sum P α)
      have h2 : ‖S_prime P α - T_sum P α‖ ≤ 4 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2 := by
        rw [norm_sub_rev]
        exact norm_T_sub_S_prime_le P hP α
      have hnn : 0 ≤ ‖S_prime P α‖ ^ 4 + ‖T_sum P α‖ ^ 4 := by positivity
      calc ‖S_prime P α ^ 5 - T_sum P α ^ 5‖
          ≤ 5 * ‖S_prime P α - T_sum P α‖ * (‖S_prime P α‖ ^ 4 + ‖T_sum P α‖ ^ 4) := h1
        _ ≤ 5 * (4 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2) *
              (‖S_prime P α‖ ^ 4 + ‖T_sum P α‖ ^ 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hnn
        _ = (20 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2) *
              (‖S_prime P α‖ ^ 4 + ‖T_sum P α‖ ^ 4) := by ring
  refine hle.trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun α => ‖S_prime P α‖ ^ 4)
      (g := fun α => ‖T_sum P α‖ ^ 4)
      (((continuous_S_prime P).norm.pow 4).intervalIntegrable _ _)
      (((continuous_T_sum P).norm.pow 4).intervalIntegrable _ _)]
  have h4S := fourth_moment_S_prime P hP a
  have h4T := fourth_moment_T_sum P (by omega) a
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hlog_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  have h4comb : (∫ α in a..(a + 1), ‖S_prime P α‖ ^ 4) + (∫ α in a..(a + 1), ‖T_sum P α‖ ^ 4) ≤
      48 * (P : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) ^ 7 := by
    have hlog4 : (Real.log (P : ℝ)) ^ 4 ≤ (Real.log (P : ℝ) + 1) ^ 4 :=
      pow_le_pow_left₀ hlog_nn (by linarith) 4
    have hlog3 : (1 + 2 * Real.log (P : ℝ)) ^ 3 ≤ 8 * (Real.log (P : ℝ) + 1) ^ 3 := by
      have h1 : 1 + 2 * Real.log (P : ℝ) ≤ 2 * (Real.log (P : ℝ) + 1) := by linarith
      calc (1 + 2 * Real.log (P : ℝ)) ^ 3 ≤ (2 * (Real.log (P : ℝ) + 1)) ^ 3 :=
            pow_le_pow_left₀ (by linarith) h1 3
        _ = 8 * (Real.log (P : ℝ) + 1) ^ 3 := by ring
    have hprod : (Real.log (P : ℝ)) ^ 4 * (3 * (P : ℝ) ^ 2 * (1 + 2 * Real.log (P : ℝ)) ^ 3) ≤
        24 * (P : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) ^ 7 := by
      calc (Real.log (P : ℝ)) ^ 4 * (3 * (P : ℝ) ^ 2 * (1 + 2 * Real.log (P : ℝ)) ^ 3)
          ≤ (Real.log (P : ℝ) + 1) ^ 4 * (3 * (P : ℝ) ^ 2 * (8 * (Real.log (P : ℝ) + 1) ^ 3)) :=
            mul_le_mul hlog4 (mul_le_mul_of_nonneg_left hlog3 (by positivity)) (by positivity) (by positivity)
        _ = 24 * (P : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) ^ 7 := by ring
    linarith
  have hrpow : Real.sqrt (P : ℝ) * (P : ℝ) ^ 2 = (P : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_add hPpos]
    norm_num
  calc (20 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2) *
        ((∫ α in a..(a + 1), ‖S_prime P α‖ ^ 4) + (∫ α in a..(a + 1), ‖T_sum P α‖ ^ 4))
      ≤ (20 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2) *
          (48 * (P : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) ^ 7) :=
        mul_le_mul_of_nonneg_left h4comb (by positivity)
    _ = 960 * (Real.sqrt (P : ℝ) * (P : ℝ) ^ 2) * (Real.log (P : ℝ) + 1) ^ 9 := by ring
    _ = 960 * (P : ℝ) ^ ((5 : ℝ) / 2) * (Real.log (P : ℝ) + 1) ^ 9 := by rw [hrpow]

end

end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
