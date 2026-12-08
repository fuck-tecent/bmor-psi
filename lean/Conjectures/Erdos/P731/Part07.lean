import Mathlib
import Conjectures.Erdos.P731.Part00

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.PrimePower ===
section
/-!
# The least nondivisor is a prime power

This file proves basic facts about `A n` and the paper's Lemma
*The least nondivisor is a prime power* (`lem:prime-power`):
for every `n`, the integer `A n` is a prime power.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- `B n > 0` for every `n`. -/
lemma B_pos (n : ℕ) : 0 < B n := Nat.centralBinom_pos n

/-- `B n ≠ 0`. -/
lemma B_ne_zero (n : ℕ) : B n ≠ 0 := (B_pos n).ne'

/-- `B n + 1` does not divide `B n`, hence witnesses that `nonDivisors n` is nonempty. -/
lemma nonDivisors_nonempty (n : ℕ) : (nonDivisors n).Nonempty := by
  refine ⟨B n + 1, ?_, ?_⟩
  · exact Nat.le_add_left 1 (B n)
  · intro h
    have := Nat.le_of_dvd (B_pos n) h
    omega

/-- `A n` belongs to `nonDivisors n`: it is `≥ 1` and does not divide `B n`. -/
lemma A_mem (n : ℕ) : A n ∈ nonDivisors n :=
  Nat.sInf_mem (nonDivisors_nonempty n)

/-- `A n` does not divide `B n`. -/
lemma A_not_dvd (n : ℕ) : ¬ (A n ∣ B n) := (A_mem n).2

/-- `A n` is minimal among positive nondivisors. -/
lemma A_min (n : ℕ) {m : ℕ} (hm : m ∈ nonDivisors n) : A n ≤ m :=
  Nat.sInf_le hm

/-- `A n ≥ 1`. -/
lemma one_le_A (n : ℕ) : 1 ≤ A n := (A_mem n).1

/-- `A n ≥ 2` (since `1 ∣ B n`). -/
lemma two_le_A (n : ℕ) : 2 ≤ A n := by
  have h1 := one_le_A n
  have h2 := A_not_dvd n
  rcases Nat.lt_or_ge (A n) 2 with h | h
  · have : A n = 1 := by omega
    rw [this] at h2
    exact absurd (one_dvd _) h2
  · exact h

/-
**Lemma (least nondivisor is a prime power).**
For every `n`, `A n` is a prime power `p ^ k` with `p` prime and `k ≥ 1`.
-/
theorem A_isPrimePow (n : ℕ) : ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ A n = p ^ k := by
  -- Let $m = A n$. We know $m \geq 2$, $m$ does not divide $B n$, and $m$ is minimal among positive integers not dividing $B n$.
  set m := A n
  have hm_ge_two : 2 ≤ m := by
    exact two_le_A n
  have hm_not_dvd : ¬(m ∣ B n) := by
    exact A_not_dvd n
  have hm_min : ∀ k, 1 ≤ k → k < m → k ∣ B n := by
    exact fun k hk₁ hk₂ => Classical.not_not.1 fun hk₃ => hk₂.not_ge <| Nat.sInf_le ⟨ hk₁, hk₃ ⟩;
  -- Since $m$ does not divide $B n$ and both $m$ and $B n$ are positive, by `Nat.factorization_le_iff_dvd` there is a prime $p$ with $m.factorization p > (B n).factorization p$.
  obtain ⟨p, hp_prime, hp_factor⟩ : ∃ p, Nat.Prime p ∧ m.factorization p > (B n).factorization p := by
    contrapose! hm_not_dvd;
    exact Nat.factorization_le_iff_dvd ( by positivity ) ( by exact Nat.ne_of_gt ( B_pos n ) ) |>.1 fun p => by by_cases hp : Nat.Prime p <;> aesop;
  -- Set $a = m.factorization p$; then $a \geq 1$ and $p$ is prime (factorization support consists of primes).
  set a := m.factorization p
  have ha_ge_one : 1 ≤ a := by
    grind +extAll
  have hp_prime : Nat.Prime p := by
    assumption
  have hp_a_not_dvd : ¬(p ^ a ∣ B n) := by
    rw [ Nat.Prime.pow_dvd_iff_le_factorization ] <;> aesop
  have hp_a_dvd_m : p ^ a ∣ m := by
    exact Nat.ordProj_dvd _ _
  have hp_a_le_m : p ^ a ≤ m := by
    exact Nat.le_of_dvd ( by positivity ) hp_a_dvd_m
  have hp_a_ge_one : 1 ≤ p ^ a := by
    exact Nat.one_le_pow _ _ hp_prime.pos
  have hp_a_mem_nonDivisors : p ^ a ∈ nonDivisors n := by
    exact ⟨ hp_a_ge_one, hp_a_not_dvd ⟩
  have hp_a_le_A : p ^ a ≤ A n := by
    exact hp_a_le_m
  have hp_a_eq_A : p ^ a = A n := by
    exact le_antisymm hp_a_le_A ( Nat.sInf_le hp_a_mem_nonDivisors )
  use p, a
  aesop

end Erdos731
end

-- === Erdos731.Prob ===
section
/-!
# Basic properties of the dyadic block average `PP`

Elementary counting facts about `PP X E = #(E ∩ [X,2X)) / X`, used throughout
the downstream deductions (nonconcentration, no scalar center, etc.).
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-
`[X, 2X)` has exactly `X` integers.
-/
lemma ncard_Ico_two_mul (X : ℕ) : (Set.Ico X (2 * X)).ncard = X := by
  rw [ Set.ncard_eq_toFinset_card' ] ; norm_num [ two_mul ]

/-
`PP` is nonnegative.
-/
lemma PP_nonneg (X : ℕ) (E : Set ℕ) : 0 ≤ PP X E := by
  exact div_nonneg ( Nat.cast_nonneg _ ) ( Nat.cast_nonneg _ )

/-
Monotonicity of `PP` in the event.
-/
lemma PP_mono (X : ℕ) {E E' : Set ℕ} (h : E ⊆ E') : PP X E ≤ PP X E' := by
  unfold PP;
  gcongr;
  exact Set.Finite.subset ( Set.finite_Ico X ( 2 * X ) ) fun x hx => hx.2

/-
Complementary events sum to `1` on a dyadic block (for `X ≥ 1`).
Here `E` and `Eᶜ` partition `[X, 2X)`.
-/
lemma PP_add_compl (X : ℕ) (hX : 1 ≤ X) (E : Set ℕ) :
    PP X E + PP X Eᶜ = 1 := by
  unfold PP;
  rw [ ← add_div, div_eq_iff ] <;> norm_cast <;> try linarith;
  rw [ ← Set.ncard_union_eq ];
  · rw [ show E ∩ Set.Ico X ( 2 * X ) ∪ Eᶜ ∩ Set.Ico X ( 2 * X ) = Set.Ico X ( 2 * X ) by ext; by_cases h : ‹_› ∈ E <;> aesop ] ; simp +decide [ two_mul, Set.ncard_eq_toFinset_card' ];
  · exact Set.disjoint_left.mpr fun x hx₁ hx₂ => hx₂.1 hx₁.1

/-
Subadditivity of `PP`.
-/
lemma PP_union_le (X : ℕ) (E E' : Set ℕ) :
    PP X (E ∪ E') ≤ PP X E + PP X E' := by
  by_cases hX : X = 0 <;> simp +decide [ hX, PP ];
  rw [ ← add_div, div_le_div_iff_of_pos_right ] <;> norm_cast;
  · convert Set.ncard_union_le _ _ using 2 ; ext ; aesop;
  · positivity

/-
If a set has positive `PP`, it meets `[X, 2X)`.
-/
lemma exists_of_PP_pos (X : ℕ) {E : Set ℕ} (h : 0 < PP X E) :
    ∃ n, n ∈ E ∧ X ≤ n ∧ n < 2 * X := by
  contrapose! h;
  unfold PP;
  rw [ show E ∩ Set.Ico X ( 2 * X ) = ∅ by ext n; aesop ] ; norm_num

end Erdos731
end

-- === Erdos731.LargeSieveGallagher ===
section
/-!
# The log-free additive large sieve (Gallagher's Sobolev method)

The file `LargeSieveMV.lean` proves the additive large sieve for δ-spaced points
with the constant `N + δ⁻¹(log δ⁻¹ + 4)`, which carries a **logarithmic loss**
in the spacing.  This file removes that logarithmic loss, proving the additive
large sieve with a constant of the shape `C·N + δ⁻¹` (an absolute constant times
`N`, plus the **exact** `δ⁻¹`), via Gallagher's elementary Sobolev/`L²` method
(P. X. Gallagher, *The large sieve*, Mathematika 14 (1967)).

This is the 'sharp additive large sieve (`δ⁻¹`, no log)' in its log-free form:
the `δ⁻¹` term is exact and there is no logarithmic factor.  (The fully sharp
constant `N + δ⁻¹` of Selberg / Montgomery–Vaughan requires the Beurling–Selberg
extremal majorant; Gallagher's method gives the log-free bound with the exact
`δ⁻¹` spacing term at the cost of a bounded constant in front of `N`.)

The proof:

* `tp` — a trigonometric polynomial `∑_{m∈F} b m · e(m x)` with integer
  frequencies (so it is `1`-periodic).
* `integral_e_orthogonality` — `∫₀¹ e(k x) dx = [k = 0]` for `k : ℤ`.
* `integral_normSq_tp` — Parseval: `∫₀¹ ‖tp‖² = ∑_{m∈F} ‖b m‖²`.
* `deriv_tp` — the derivative is again a trig polynomial.
* `integral_normSq_deriv_tp` — `∫₀¹ ‖(tp)'‖² = ∑_{m∈F} (2π m)² ‖b m‖²`.
* `sobolev_pointwise` — the pointwise Sobolev inequality at each sample point.
* `sum_intervalIntegral_le` — δ-spaced points give disjoint arcs, so the sample
  integrals sum to at most the full period integral.
* `largeSieve_gallagher` — the resulting log-free additive large sieve.
-/

namespace Erdos731.LargeSieve

open scoped BigOperators
open Real Complex MeasureTheory intervalIntegral

private lemma continuous_finset_sum' {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    convert (hf i (Finset.mem_insert_self i s)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))) using 1
    funext x
    simp [Finset.sum_insert hi]

private lemma intervalIntegral_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hint : ∀ (t : Finset ι), (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj iht =>
      have := (ht j (Finset.mem_insert_self j t)).add (iht (fun k hk => ht k (Finset.mem_insert_of_mem hk)))
      simpa [Finset.sum_insert hj] using this
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (hint s (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- A trigonometric polynomial with integer frequencies:
`tp F b x = ∑_{m ∈ F} b m · e(m x)`.  Being a sum of characters with integer
frequency, it is `1`-periodic. -/
noncomputable def tp (F : Finset ℤ) (b : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ F, b m * e ((m : ℝ) * x)

/-
**Orthogonality of characters.** `∫₀¹ e(k x) dx = 1` if `k = 0`, else `0`.
-/
lemma integral_e_orthogonality (k : ℤ) :
    (∫ x in (0:ℝ)..1, e ((k : ℝ) * x)) = if k = 0 then 1 else 0 := by
  split_ifs <;> simp_all +decide;
  · unfold e; norm_num;
  · unfold e;
    have := @integral_exp_mul_complex 0 k;
    rw [ this ( by norm_num [ Complex.ext_iff, Real.pi_ne_zero, * ] ) ] ; norm_num [ Complex.exp_ne_zero, * ];
    exact sub_eq_zero_of_eq ( Complex.exp_eq_one_iff.mpr ⟨ k, by ring ⟩ )

/-
`tp F b` is `1`-periodic.
-/
lemma tp_periodic (F : Finset ℤ) (b : ℤ → ℂ) : Function.Periodic (tp F b) 1 := by
  intro x
  unfold tp
  simp [e];
  exact Finset.sum_congr rfl fun i hi => congr_arg _ ( Complex.exp_eq_exp_iff_exists_int.mpr ⟨ i, by ring ⟩ )

/-
**Parseval on `[0,1]`.** `∫₀¹ ‖tp F b‖² = ∑_{m∈F} ‖b m‖²`.
-/
lemma integral_normSq_tp (F : Finset ℤ) (b : ℤ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖tp F b x‖ ^ 2) = ∑ m ∈ F, ‖b m‖ ^ 2 := by
  -- Expand the square of the norm using the definition of `tp`.
  have h_expand : ∫ x in (0:ℝ)..1, ‖tp F b x‖ ^ 2 = ∫ x in (0:ℝ)..1, (∑ m ∈ F, ∑ n ∈ F, b m * starRingEnd ℂ (b n) * e ((m - n : ℤ) * x)) := by
    convert intervalIntegral.integral_ofReal.symm using 1;
    refine' intervalIntegral.integral_congr fun x _ => _;
    have h_expand : ‖tp F b x‖ ^ 2 = (∑ m ∈ F, b m * e ((m : ℝ) * x)) * (∑ n ∈ F, starRingEnd ℂ (b n) * e (-(n : ℝ) * x)) := by
      have h_expand : ‖tp F b x‖ ^ 2 = (∑ m ∈ F, b m * e ((m : ℝ) * x)) * starRingEnd ℂ (∑ m ∈ F, b m * e ((m : ℝ) * x)) := by
        rw [ Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow ];
        rfl;
      convert h_expand using 2;
      simp +decide [ Complex.ext_iff, Complex.exp_re, Complex.exp_im, e ];
    convert h_expand.symm using 1 ; norm_num [ Finset.mul_sum _ _ _, Finset.sum_mul, mul_assoc, mul_left_comm, sub_mul, e_add ];
    · exact Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring_nf );
    · norm_cast;
  -- By Fubini's theorem, we can interchange the order of summation and integration.
  have h_fubini : ∫ x in (0:ℝ)..1, (∑ m ∈ F, ∑ n ∈ F, b m * starRingEnd ℂ (b n) * e ((m - n : ℤ) * x)) = ∑ m ∈ F, ∑ n ∈ F, b m * starRingEnd ℂ (b n) * ∫ x in (0:ℝ)..1, e ((m - n : ℤ) * x) := by
    rw [ intervalIntegral_finset_sum' ];
    · refine' Finset.sum_congr rfl fun i hi => _;
      rw [ intervalIntegral_finset_sum' ];
      · norm_num;
      · exact fun j hj => Continuous.intervalIntegrable ( by exact Continuous.mul ( continuous_const ) ( Complex.continuous_exp.comp ( by continuity ) ) ) _ _;
    · exact fun _ _ => Continuous.intervalIntegrable ( by exact continuous_finset_sum' _ fun _ _ => Continuous.mul ( continuous_const.mul continuous_const ) <| Complex.continuous_exp.comp <| by continuity ) _ _;
  convert congr_arg Complex.re h_expand using 1;
  rw [ h_fubini, Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [ integral_e_orthogonality ] ] ; norm_num [ Complex.normSq, Complex.sq_norm ];
  simp +decide [ sub_eq_zero];
  exact Finset.sum_congr rfl fun x hx => by rw [ Finset.sum_eq_single x ] <;> aesop;

/-
The derivative of a trig polynomial is again a trig polynomial.
-/
lemma hasDerivAt_tp (F : Finset ℤ) (b : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (tp F b)
      (∑ m ∈ F, b m * (2 * Real.pi * Complex.I * (m : ℝ)) * e ((m : ℝ) * x)) x := by
  have hterm : ∀ m ∈ F, HasDerivAt (fun t : ℝ => b m * e ((m : ℝ) * t))
      (b m * (2 * Real.pi * Complex.I * (m : ℝ)) * e ((m : ℝ) * x)) x := by
    intro m _
    have hlin : HasDerivAt (fun t : ℝ => (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))
        ((2 : ℂ) * Real.pi * Complex.I * (m : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ((2 : ℂ) * Real.pi * Complex.I * (m : ℂ))
    have hexp := (HasDerivAt.scomp x (Complex.hasDerivAt_exp _) hlin).const_mul (b m)
    refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [e, mul_assoc, mul_left_comm, mul_comm]
    · simp [e, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
  have hsum := HasDerivAt.sum hterm
  have hfun : (∑ i ∈ F, fun t => b i * e ((i : ℝ) * t)) = tp F b := by
    funext t
    simp [tp, Finset.sum_apply]
  exact hfun ▸ hsum

/-
The derivative, packaged as a trig polynomial with coefficients
`b m · (2π i m)`.
-/
lemma deriv_tp (F : Finset ℤ) (b : ℤ → ℂ) (x : ℝ) :
    deriv (tp F b) x = tp F (fun m => b m * (2 * Real.pi * Complex.I * (m : ℝ))) x :=
  (hasDerivAt_tp F b x).deriv

/-
**Parseval for the derivative.** `∫₀¹ ‖(tp F b)'‖² = ∑_{m∈F} (2π m)² ‖b m‖²`.
-/
lemma integral_normSq_deriv_tp (F : Finset ℤ) (b : ℤ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖deriv (tp F b) x‖ ^ 2)
      = ∑ m ∈ F, (2 * Real.pi * (m : ℝ)) ^ 2 * ‖b m‖ ^ 2 := by
  rw [ intervalIntegral.integral_congr fun x hx => by rw [ deriv_tp ] ];
  convert integral_normSq_tp F ( fun m => b m * ( 2 * Real.pi * Complex.I * m ) ) using 2 ; norm_num [ mul_pow, mul_assoc, mul_comm, mul_left_comm, Complex.norm_exp, Complex.norm_natCast, Complex.norm_intCast ]

/-
**Pointwise Sobolev inequality.** For a `C¹` function `f : ℝ → ℂ` and a
sample point `θ`, averaging the fundamental theorem of calculus over the interval
`[θ - δ/2, θ + δ/2]` of length `δ > 0` gives
`‖f θ‖² ≤ δ⁻¹ ∫_{θ-δ/2}^{θ+δ/2} ‖f‖² + 2 ∫_{θ-δ/2}^{θ+δ/2} ‖f‖ · ‖f'‖`.
-/
lemma sobolev_pointwise (f : ℝ → ℂ) (hf : ∀ x, DifferentiableAt ℝ f x)
    (hf' : Continuous (deriv f)) (θ δ : ℝ) (hδ : 0 < δ) :
    ‖f θ‖ ^ 2 ≤ δ⁻¹ * (∫ t in (θ - δ/2)..(θ + δ/2), ‖f t‖ ^ 2)
        + 2 * (∫ t in (θ - δ/2)..(θ + δ/2), ‖f t‖ * ‖deriv f t‖) := by
  -- Apply the fundamental theorem of calculus to the interval [θ - δ/2, θ + δ/2].
  have h_ftc : ∀ t ∈ Set.Icc (θ - δ / 2) (θ + δ / 2), ‖f θ‖ ^ 2 ≤ ‖f t‖ ^ 2 + 2 * ∫ u in (min t θ)..(max t θ), ‖f u‖ * ‖deriv f u‖ := by
    intro t ht;
    -- By the fundamental theorem of calculus, we have:
    have h_ftc : ‖f θ‖^2 - ‖f t‖^2 = 2 * (∫ u in t..θ, Complex.re (star (f u) * deriv f u)) := by
      rw [ intervalIntegral.integral_eq_sub_of_hasDerivAt ];
      rotate_right;
      use fun x => ‖f x‖ ^ 2 / 2;
      · ring;
      · intro x hx;
        convert HasDerivAt.div_const ( HasDerivAt.norm_sq ( hf x |> DifferentiableAt.hasDerivAt ) ) 2 using 1 ; norm_num [ Complex.normSq, Complex.sq_norm ] ; ring;
      · apply_rules [ Continuous.intervalIntegrable ];
        exact Complex.continuous_re.comp ( Continuous.mul ( Complex.continuous_conj.comp ( show Continuous f from continuous_iff_continuousAt.mpr fun x => DifferentiableAt.continuousAt ( hf x ) ) ) hf' );
    cases le_total t θ <;> simp_all +decide [ intervalIntegral ];
    · -- Apply the triangle inequality to the integral.
      have h_triangle : |∫ u in Set.Ioc t θ, Complex.re (star (f u) * deriv f u)| ≤ ∫ u in Set.Ioc t θ, ‖f u‖ * ‖deriv f u‖ := by
        refine' le_trans ( MeasureTheory.norm_integral_le_integral_norm ( _ : ℝ → ℝ ) ) ( MeasureTheory.integral_mono_of_nonneg _ _ _ );
        · exact Filter.Eventually.of_forall fun x => norm_nonneg _;
        · exact Continuous.integrableOn_Ioc ( by exact Continuous.mul ( continuous_norm.comp ( show Continuous f from continuous_iff_continuousAt.mpr fun x => DifferentiableAt.continuousAt ( hf x ) ) ) ( continuous_norm.comp hf' ) );
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with u hu using le_trans ( Complex.abs_re_le_norm _ ) ( by simp +decide [ Complex.normSq, Complex.norm_def ] );
      norm_num [ Complex.mul_re, Complex.mul_im ] at * ; linarith [ abs_le.mp h_triangle ];
    · -- Apply the triangle inequality to the integral.
      have h_triangle : |∫ x in Set.Ioc θ t, Complex.re (star (f x) * deriv f x)| ≤ ∫ x in Set.Ioc θ t, ‖f x‖ * ‖deriv f x‖ := by
        refine' le_trans ( MeasureTheory.norm_integral_le_integral_norm ( _ : ℝ → ℝ ) ) ( MeasureTheory.integral_mono_of_nonneg _ _ _ );
        · exact Filter.Eventually.of_forall fun x => norm_nonneg _;
        · exact Continuous.integrableOn_Ioc ( by exact Continuous.mul ( continuous_norm.comp ( show Continuous f from continuous_iff_continuousAt.mpr fun x => DifferentiableAt.continuousAt ( hf x ) ) ) ( continuous_norm.comp hf' ) );
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using le_trans ( Complex.abs_re_le_norm _ ) ( by simp +decide [ Complex.normSq, Complex.norm_def ] );
      norm_num [ Complex.mul_re, Complex.mul_im ] at * ; linarith [ abs_le.mp h_triangle ];
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hnorm_cont : Continuous (fun u => ‖f u‖ * ‖deriv f u‖) :=
    (continuous_norm.comp hf_cont).mul (continuous_norm.comp hf')
  have h_mm_cont : Continuous (fun t => ∫ u in (min t θ)..(max t θ), ‖f u‖ * ‖deriv f u‖) := by
    have h_cont : Continuous (fun t => ∫ u in (0 : ℝ)..t, ‖f u‖ * ‖deriv f u‖) :=
      intervalIntegral.continuous_primitive (fun a b => hnorm_cont.intervalIntegrable a b) 0
    have h_eq : ∀ t : ℝ, (∫ u in (min t θ)..(max t θ), ‖f u‖ * ‖deriv f u‖) =
        (∫ u in (0 : ℝ)..(max t θ), ‖f u‖ * ‖deriv f u‖) - (∫ u in (0 : ℝ)..(min t θ), ‖f u‖ * ‖deriv f u‖) := by
      intro t
      rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals
        (hnorm_cont.intervalIntegrable _ _) (hnorm_cont.intervalIntegrable _ _)]
    simp_rw [h_eq]
    exact (h_cont.comp (continuous_id.max continuous_const)).sub (h_cont.comp (continuous_id.min continuous_const))
  have hnorm2_cont : Continuous (fun t => ‖f t‖ ^ 2) := hf_cont.norm.pow 2
  have h_integral_bound : ∫ t in (θ - δ / 2)..(θ + δ / 2), ‖f t‖ ^ 2 + 2 * ∫ u in (min t θ)..(max t θ), ‖f u‖ * ‖deriv f u‖ ≥ δ * ‖f θ‖ ^ 2 := by
    refine le_trans ?_ (intervalIntegral.integral_mono_on (by linarith) ((continuous_const : Continuous fun _ : ℝ => ‖f θ‖ ^ 2).intervalIntegrable _ _) ?_ h_ftc)
    · simp only [intervalIntegral.integral_const, smul_eq_mul]
      nlinarith
    · exact (hnorm2_cont.add (continuous_const.mul h_mm_cont)).intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add
    (hnorm2_cont.intervalIntegrable (μ := MeasureTheory.volume) (θ - δ / 2) (θ + δ / 2))
    (((continuous_const : Continuous (fun _ : ℝ => (2 : ℝ))).mul h_mm_cont).intervalIntegrable (θ - δ / 2) (θ + δ / 2))
  simp only [Pi.add_apply, Pi.mul_apply] at hadd
  rw [hadd] at h_integral_bound
  · rw [intervalIntegral.integral_const_mul] at h_integral_bound
    have h_integral_deriv_bound : ∫ t in (θ - δ / 2)..(θ + δ / 2), ∫ u in (min t θ)..(max t θ), ‖f u‖ * ‖deriv f u‖ ≤
        ∫ t in (θ - δ / 2)..(θ + δ / 2), ∫ u in (θ - δ / 2)..(θ + δ / 2), ‖f u‖ * ‖deriv f u‖ := by
      refine intervalIntegral.integral_mono_on (by linarith) (h_mm_cont.intervalIntegrable _ _)
        ((continuous_const : Continuous fun _ : ℝ => ∫ u in (θ - δ / 2)..(θ + δ / 2), ‖f u‖ * ‖deriv f u‖).intervalIntegrable _ _) ?_
      intro x hx
      refine intervalIntegral.integral_mono_interval
        (le_min hx.1 (by linarith)) (le_trans (min_le_left x θ) (le_max_left x θ))
        (max_le hx.2 (by linarith)) (Filter.Eventually.of_forall fun u =>
          mul_nonneg (norm_nonneg (f u)) (norm_nonneg (deriv f u)))
        (hnorm_cont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_integral_deriv_bound
    have h_len : θ + δ / 2 - (θ - δ / 2) = δ := by ring
    rw [h_len] at h_integral_deriv_bound
    nlinarith [inv_mul_cancel_left₀ hδ.ne' (∫ t in θ - δ / 2..θ + δ / 2, ‖f t‖ ^ 2),
      inv_mul_cancel_left₀ hδ.ne' (∫ t in θ - δ / 2..θ + δ / 2, ‖f t‖ * ‖deriv f t‖)]

/-
**Disjointness of δ-arcs.** For a nonnegative `1`-periodic integrable
function `g` and δ-spaced points `θ` (`0 < δ ≤ 1`), the sample-interval integrals
sum to at most the integral over one full period.
-/
set_option maxHeartbeats 1600000 in
lemma sum_intervalIntegral_le (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hper : Function.Periodic g 1) (hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (R : ℕ) (θ : Fin R → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsp : ∀ r s, r ≠ s → δ ≤ nid (θ r - θ s)) :
    (∑ r, ∫ t in (θ r - δ/2)..(θ r + δ/2), g t) ≤ ∫ t in (0:ℝ)..1, g t := by
  -- Since $g$ is periodic with period 1, we can rewrite the integral as $\int_{0}^{1} \sum_{r} \mathbf{1}_{\{t \in [\theta_r - \delta/2, \theta_r + \delta/2)\}} g(t) \, dt$.
  have h_integral_rewrite : ∫ t in (0 : ℝ)..1, ∑ r : Fin R, (if (t - (θ r - δ / 2)) - ⌊t - (θ r - δ / 2)⌋ < δ then g t else 0) ≤ ∫ t in (0 : ℝ)..1, g t := by
    have h_integral_rewrite : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑ r : Fin R, (if (t - (θ r - δ / 2)) - ⌊t - (θ r - δ / 2)⌋ < δ then (1 : ℝ) else 0) ≤ 1 := by
      intro t ht
      have h_unique : ∀ r s : Fin R, r ≠ s → ¬((t - (θ r - δ / 2)) - ⌊t - (θ r - δ / 2)⌋ < δ ∧ (t - (θ s - δ / 2)) - ⌊t - (θ s - δ / 2)⌋ < δ) := by
        intros r s hrs h; specialize hsp r s hrs; simp_all +decide [ nid ] ;
        -- Since $|θ r - θ s - round (θ r - θ s)| ≥ δ$, we have $|θ r - θ s - k| ≥ δ$ for any integer $k$.
        have h_abs : ∀ k : ℤ, |θ r - θ s - k| ≥ δ := by
          intro k; exact le_trans hsp (by
          convert round_le ( θ r - θ s ) k using 1);
        contrapose! h_abs;
        use ⌊t - (θ s - δ / 2)⌋ - ⌊t - (θ r - δ / 2)⌋;
        rw [ abs_lt ] ; constructor <;> push_cast <;> linarith [ Int.fract_add_floor ( t - ( θ r - δ / 2 ) ), Int.fract_add_floor ( t - ( θ s - δ / 2 ) ), Int.fract_nonneg ( t - ( θ r - δ / 2 ) ), Int.fract_lt_one ( t - ( θ r - δ / 2 ) ), Int.fract_nonneg ( t - ( θ s - δ / 2 ) ), Int.fract_lt_one ( t - ( θ s - δ / 2 ) ) ] ;
      have hcard : (Finset.univ.filter (fun r : Fin R => (t - (θ r - δ / 2)) - ⌊t - (θ r - δ / 2)⌋ < δ)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun r hr s hs => ?_
        by_contra hrs
        exact h_unique r s hrs ⟨(Finset.mem_filter.mp hr).2, (Finset.mem_filter.mp hs).2⟩
      rw [Finset.sum_boole]
      exact_mod_cast hcard
    rw [ intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one ];
    refine' MeasureTheory.integral_mono_of_nonneg _ _ _;
    · exact Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith [ hg x ] ;
    · exact hgi 0 1 |> fun h => h.1;
    · rw [ Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc ];
      filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.mp (MeasureTheory.measure_singleton (1 : ℝ))] with x hx_ne hx_ioc
      have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 hx_ne⟩
      have hsum_le : (∑ r : Fin R, if (x - (θ r - δ / 2)) - ⌊x - (θ r - δ / 2)⌋ < δ then (1 : ℝ) else 0) ≤ 1 :=
        h_integral_rewrite x hx_ioo
      calc (∑ r : Fin R, if (x - (θ r - δ / 2)) - ⌊x - (θ r - δ / 2)⌋ < δ then g x else 0)
          = (∑ r : Fin R, if (x - (θ r - δ / 2)) - ⌊x - (θ r - δ / 2)⌋ < δ then (1 : ℝ) else 0) * g x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> ring
        _ ≤ 1 * g x := mul_le_mul_of_nonneg_right hsum_le (hg x)
        _ = g x := one_mul _
  -- By Fubini's theorem, we can interchange the order of summation and integration.
  have h_fubini : ∫ t in (0 : ℝ)..1, ∑ r : Fin R, (if (t - (θ r - δ / 2)) - ⌊t - (θ r - δ / 2)⌋ < δ then g t else 0) = ∑ r : Fin R, ∫ t in (0 : ℝ)..1, (if (t - (θ r - δ / 2)) - ⌊t - (θ r - δ / 2)⌋ < δ then g t else 0) := by
    rw [ intervalIntegral_finset_sum' ];
    intro r _; specialize hgi 0 1; simp_all +decide [ intervalIntegrable_iff ] ;
    refine' hgi.mono' _ _;
    · exact MeasureTheory.AEStronglyMeasurable.indicator ( hgi.aestronglyMeasurable ) ( measurableSet_lt ( measurable_fract.comp ( measurable_id.sub measurable_const ) ) measurable_const );
    · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by split_ifs <;> simp +decide [ *, abs_of_nonneg ] ;
  -- By the periodicity of $g$, we can rewrite the integral over $[0, 1]$ as an integral over $[\theta_r - \delta/2, \theta_r + \delta/2]$.
  have h_periodic_integral : ∀ r : Fin R, ∫ t in (0 : ℝ)..1, (if (t - (θ r - δ / 2)) - ⌊t - (θ r - δ / 2)⌋ < δ then g t else 0) = ∫ t in (θ r - δ / 2)..(θ r + δ / 2), g t := by
    intro r
    have hp : Function.Periodic
        (fun t : ℝ => if (t - (θ r - δ / 2)) - ⌊t - (θ r - δ / 2)⌋ < δ then g t else 0) 1 := by
      intro t
      change (if Int.fract (t + 1 - (θ r - δ / 2)) < δ then g (t + 1) else 0) =
        (if Int.fract (t - (θ r - δ / 2)) < δ then g t else 0)
      rw [show t + 1 - (θ r - δ / 2) = t - (θ r - δ / 2) + 1 by ring,
        Int.fract_add_one, hper t]
    have h_periodic_integral : ∫ t in (0 : ℝ)..1, (if (t - (θ r - δ / 2)) - ⌊t - (θ r - δ / 2)⌋ < δ then g t else 0) = ∫ t in (θ r - δ / 2)..(θ r - δ / 2 + 1), (if (t - (θ r - δ / 2)) - ⌊t - (θ r - δ / 2)⌋ < δ then g t else 0) := by
      simpa only [zero_add] using hp.intervalIntegral_add_eq 0 (θ r - δ / 2)
    rw [h_periodic_integral, intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1
    ext x
    simp only [Set.indicator, Set.mem_Ioo]
    by_cases hx1 : θ r - δ / 2 < x
    · by_cases hx2 : x < θ r + δ / 2
      · have hx3 : x < θ r - δ / 2 + 1 := by linarith
        have hfl : (⌊x - (θ r - δ / 2)⌋ : ℝ) = 0 := by
          exact_mod_cast Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
        simp only [if_pos (And.intro hx1 hx3), if_pos (And.intro hx1 hx2), hfl]
        rw [if_pos (by linarith)]
      · by_cases hx3 : x < θ r - δ / 2 + 1
        · have hfl : (⌊x - (θ r - δ / 2)⌋ : ℝ) = 0 := by
            exact_mod_cast Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
          simp only [if_pos (And.intro hx1 hx3), if_neg (not_and_of_not_right _ hx2), hfl]
          rw [if_neg (by linarith)]
        · rw [if_neg (by tauto), if_neg (by tauto)]
    · rw [if_neg (by tauto), if_neg (by tauto)]
  aesop

/-
`tp F b` is continuous.
-/
lemma continuous_tp (F : Finset ℤ) (b : ℤ → ℂ) : Continuous (tp F b) := by
  refine' continuous_finset_sum' _ _;
  exact fun _ _ => continuous_const.mul <| Complex.continuous_exp.comp <| by continuity;

/-
`tp F b` is differentiable.
-/
lemma differentiable_tp (F : Finset ℤ) (b : ℤ → ℂ) : Differentiable ℝ (tp F b) := by
  exact fun x => ( hasDerivAt_tp F b x |> HasDerivAt.differentiableAt )

/-
The derivative of `tp F b` is continuous.
-/
lemma continuous_deriv_tp (F : Finset ℤ) (b : ℤ → ℂ) : Continuous (deriv (tp F b)) := by
  convert ( continuous_tp F fun m => b m * ( 2 * Real.pi * Complex.I * ( m : ℝ ) ) ) using 1;
  exact funext fun x => deriv_tp F b x

set_option maxHeartbeats 1200000 in
/-
**Gallagher's log-free additive large sieve (core form).**  For a trig
polynomial `tp F b` whose integer frequencies all satisfy `|m| ≤ K`, sampled at
δ-spaced points `θ` (`0 < δ ≤ 1`), the values are controlled with the **log-free**
constant `δ⁻¹ + 4π K` (the `δ⁻¹` term is exact, and `K` is the frequency
half-width, so `4πK ≈ 2πN` for a window of `N` frequencies).  This is Gallagher's
Sobolev-method additive large sieve, free of the logarithmic loss present in
`largeSieve_MV`.
-/
theorem largeSieve_gallagher_core (F : Finset ℤ) (b : ℤ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ m ∈ F, |(m : ℝ)| ≤ K)
    (R : ℕ) (θ : Fin R → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsp : ∀ r s, r ≠ s → δ ≤ nid (θ r - θ s)) :
    (∑ r, ‖tp F b (θ r)‖ ^ 2)
      ≤ (δ⁻¹ + 4 * Real.pi * K) * ∑ m ∈ F, ‖b m‖ ^ 2 := by
  revert hF;
  -- Using the Sobolev inequality and the disjointness of δ-arcs, we obtain
  intro hF
  have h_sum : ∑ r, ‖tp F b (θ r)‖ ^ 2 ≤ δ⁻¹ * (∫ t in (0:ℝ)..1, ‖tp F b t‖ ^ 2) + 2 * (∫ t in (0:ℝ)..1, ‖tp F b t‖ * ‖deriv (tp F b) t‖) := by
    refine' le_trans _ ( add_le_add ( mul_le_mul_of_nonneg_left ( sum_intervalIntegral_le _ _ _ _ _ _ _ _ _ _ ) ( inv_nonneg.mpr hδ.le ) ) ( mul_le_mul_of_nonneg_left ( sum_intervalIntegral_le _ _ _ _ _ _ _ _ _ _ ) zero_le_two ) );
    any_goals assumption;
    any_goals intro x; positivity;
    · convert Finset.sum_le_sum fun r _ => sobolev_pointwise ( tp F b ) ( fun x => differentiable_tp F b x ) ( continuous_deriv_tp F b ) ( θ r ) δ hδ using 1 ; norm_num [ Finset.mul_sum _ _ _, Finset.sum_add_distrib ];
    · exact fun x => by simp +decide [ tp_periodic F b x ] ;
    · exact fun _ _ => Continuous.intervalIntegrable ( by exact Continuous.pow ( by exact continuous_norm.comp ( continuous_tp F b ) ) _ ) _ _;
    · simp +decide [ tp, deriv_tp ];
      simp +decide [ mul_add, Complex.exp_add, e ];
      norm_num [ show ∀ x : ℤ, Complex.exp ( 2 * Real.pi * Complex.I * x ) = 1 from fun x => by rw [ Complex.exp_eq_one_iff ] ; use x; ring ];
    · exact fun _ _ => Continuous.intervalIntegrable ( by exact Continuous.mul ( continuous_tp F b |> Continuous.norm ) ( continuous_deriv_tp F b |> Continuous.norm ) ) _ _;
  -- Using the Cauchy-Schwarz inequality, we obtain
  have h_cauchy_schwarz : ∫ t in (0:ℝ)..1, ‖tp F b t‖ * ‖deriv (tp F b) t‖ ≤ Real.sqrt (∫ t in (0:ℝ)..1, ‖tp F b t‖ ^ 2) * Real.sqrt (∫ t in (0:ℝ)..1, ‖deriv (tp F b) t‖ ^ 2) := by
    have h_cauchy_schwarz : ∀ (f g : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) → ContinuousOn g (Set.Icc 0 1) → (∫ t in (0:ℝ)..1, f t * g t) ^ 2 ≤ (∫ t in (0:ℝ)..1, f t ^ 2) * (∫ t in (0:ℝ)..1, g t ^ 2) := by
      intros f g hf hg;
      -- By the properties of the integral, we can pull the constant out of the integral.
      have h_integral_const : ∫ t in (0:ℝ)..1, (f t - (∫ u in (0:ℝ)..1, f u * g u) / (∫ u in (0:ℝ)..1, g u ^ 2) * g t) ^ 2 ≥ 0 := by
        exact intervalIntegral.integral_nonneg ( by norm_num ) fun x hx => sq_nonneg _;
      by_cases h : ∫ u in ( 0 : ℝ )..1, g u ^ 2 = 0 <;> simp_all +decide [ sub_sq, mul_pow, mul_assoc, mul_comm, mul_left_comm, div_eq_inv_mul ];
      · rw [ intervalIntegral.integral_of_le zero_le_one ] at *;
        rw [ MeasureTheory.integral_eq_zero_iff_of_nonneg ( fun x => sq_nonneg _ ) ] at h;
        · exact MeasureTheory.integral_eq_zero_of_ae ( h.mono fun x hx => by aesop );
        · exact ContinuousOn.integrableOn_Icc ( hg.pow 2 ) |> fun h => h.mono_set <| Set.Ioc_subset_Icc_self;
      · rw [ intervalIntegral.integral_add, intervalIntegral.integral_sub ] at h_integral_const;
        · norm_num [ ← mul_assoc, ← sq ] at *;
          nlinarith [ mul_inv_cancel₀ h, mul_inv_cancel₀ ( pow_ne_zero 2 h ), show 0 ≤ ∫ u in ( 0 : ℝ )..1, f u ^ 2 from intervalIntegral.integral_nonneg ( by norm_num ) fun _ _ => sq_nonneg _, show 0 ≤ ∫ u in ( 0 : ℝ )..1, g u ^ 2 from intervalIntegral.integral_nonneg ( by norm_num ) fun _ _ => sq_nonneg _ ];
        · exact ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]; fun_prop)
        · exact ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]; fun_prop)
        · exact ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]; fun_prop)
        · exact ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]; fun_prop)
    rw [ ← Real.sqrt_mul <| intervalIntegral.integral_nonneg ( by norm_num ) fun _ _ => sq_nonneg _ ];
    refine' Real.le_sqrt_of_sq_le ( h_cauchy_schwarz _ _ _ _ );
    · exact Continuous.continuousOn ( by exact continuous_norm.comp ( continuous_tp F b ) );
    · exact Continuous.continuousOn ( by exact continuous_norm.comp ( continuous_deriv_tp F b ) );
  -- Using the Parseval identity, we obtain
  have h_parseval : ∫ t in (0:ℝ)..1, ‖tp F b t‖ ^ 2 = ∑ m ∈ F, ‖b m‖ ^ 2 ∧ ∫ t in (0:ℝ)..1, ‖deriv (tp F b) t‖ ^ 2 ≤ (2 * Real.pi * K) ^ 2 * ∑ m ∈ F, ‖b m‖ ^ 2 := by
    rw [ integral_normSq_deriv_tp ];
    rw [ Finset.mul_sum _ _ _ ];
    exact ⟨ integral_normSq_tp F b, Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ( by simpa [ mul_pow ] using mul_le_mul_of_nonneg_left ( pow_le_pow_left₀ ( by positivity ) ( hF m hm ) 2 ) ( by positivity ) ) ( by positivity ) ⟩;
  -- Substitute the Parseval identity into the Cauchy-Schwarz inequality.
  have h_subst : ∫ t in (0:ℝ)..1, ‖tp F b t‖ * ‖deriv (tp F b) t‖ ≤ Real.sqrt (∑ m ∈ F, ‖b m‖ ^ 2) * Real.sqrt ((2 * Real.pi * K) ^ 2 * ∑ m ∈ F, ‖b m‖ ^ 2) := by
    exact h_cauchy_schwarz.trans ( mul_le_mul ( Real.sqrt_le_sqrt <| by linarith ) ( Real.sqrt_le_sqrt <| by linarith ) ( Real.sqrt_nonneg _ ) <| Real.sqrt_nonneg _ );
  refine le_trans h_sum ?_;
  rw [ h_parseval.1, Real.sqrt_mul ( by positivity ), Real.sqrt_sq ( by positivity ) ] at *;
  nlinarith [ Real.pi_pos, mul_nonneg Real.pi_pos.le hK, Real.sqrt_nonneg ( ∑ m ∈ F, ‖b m‖ ^ 2 ), Real.mul_self_sqrt ( show 0 ≤ ∑ m ∈ F, ‖b m‖ ^ 2 by exact Finset.sum_nonneg fun _ _ => sq_nonneg _ ), inv_pos.mpr hδ, mul_inv_cancel₀ hδ.ne' ]

/-
**Gallagher's log-free additive large sieve (window form).**  For an
exponential sum with frequencies in a window `[M, M+N)` of `N` consecutive
integers, sampled at δ-spaced points `θ` (`0 < δ ≤ 1`):
`∑_r ‖∑_{n∈[M,M+N)} b n · e(n θ_r)‖² ≤ (δ⁻¹ + 2π N) · ∑_{n∈[M,M+N)} ‖b n‖²`.
This is the additive large sieve with the **exact `δ⁻¹` spacing term and no
logarithmic loss** (contrast `largeSieve_MV`, which loses a `log δ⁻¹`).  Obtained
from `largeSieve_gallagher_core` by centering the frequency window (an integer
phase shift, which leaves each `‖·‖` unchanged), giving frequency half-width
`≤ N/2`.
-/
theorem largeSieve_gallagher (M : ℤ) (N : ℕ) (b : ℤ → ℂ)
    (R : ℕ) (θ : Fin R → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsp : ∀ r s, r ≠ s → δ ≤ nid (θ r - θ s)) :
    (∑ r, ‖∑ n ∈ Finset.Ico M (M + N), b n * e ((n : ℝ) * θ r)‖ ^ 2)
      ≤ (δ⁻¹ + 2 * Real.pi * N) * ∑ n ∈ Finset.Ico M (M + N), ‖b n‖ ^ 2 := by
  set c : ℤ := M + ( N / 2 : ℤ );
  -- Define the shifted window and coefficients.
  set F' : Finset ℤ := Finset.Ico (-(N / 2 : ℤ)) (N - (N / 2 : ℤ))
  set b' : ℤ → ℂ := fun m => b (m + c);
  convert largeSieve_gallagher_core F' b' ( N / 2 ) ( by positivity ) ( fun m hm => ?_ ) R θ δ hδ hδ1 hsp using 1;
  · -- By definition of $F'$ and $b'$, we can rewrite the sum over $F'$ as a sum over the original interval.
    have h_sum_eq : ∀ r, ∑ n ∈ Finset.Ico M (M + N), b n * e (n * θ r) = e (c * θ r) * ∑ m ∈ F', b' m * e (m * θ r) := by
      intro r
      have h_sum_eq : ∑ n ∈ Finset.Ico M (M + N), b n * e (n * θ r) = ∑ m ∈ F', b (m + c) * e ((m + c) * θ r) := by
        refine' Finset.sum_bij ( fun n hn => n - c ) _ _ _ _ <;> norm_num;
        · grind;
        · exact fun x hx => ⟨ x + c, ⟨ by linarith [ Finset.mem_Ico.mp hx, Int.mul_ediv_add_emod N 2, Int.emod_nonneg N two_ne_zero, Int.emod_lt_of_pos N two_pos ], by linarith [ Finset.mem_Ico.mp hx, Int.mul_ediv_add_emod N 2, Int.emod_nonneg N two_ne_zero, Int.emod_lt_of_pos N two_pos ] ⟩, by ring ⟩;
      rw [ h_sum_eq, Finset.mul_sum _ _ _ ] ; congr ; ext ; ring_nf;
      unfold b' e; ring_nf;
      simpa only [ mul_assoc, ← Complex.exp_add ] using by push_cast; ring_nf;
    simp_all +decide [ mul_comm, tp ];
    norm_num [ norm_e ];
  · rw [ show ( Finset.Ico M ( M + N ) : Finset ℤ ) = Finset.image ( fun m : ℤ => m + c ) F' from ?_, Finset.sum_image ] <;> norm_num ; ring;
    ext ; norm_num;
    grind;
  · rw [ le_div_iff₀ ] <;> norm_cast;
    cases abs_cases m <;> linarith [ Finset.mem_Ico.mp hm, Int.mul_ediv_add_emod N 2, Int.emod_nonneg N two_ne_zero, Int.emod_lt_of_pos N two_pos ]

end Erdos731.LargeSieve
end
