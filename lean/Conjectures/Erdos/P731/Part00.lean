import Mathlib

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.ChebyshevUniform ===
section
/-!
# A uniform Chebyshev upper bound on the prime counting function

The first-moment / saddle-point layer of the paper (`lem:prime-mean`,
`prop:higher-powers`, arXiv:2606.29062) uses the Chebyshev upper bound

  `π(t) ≪ t / log t`  for **all** `t ≥ 2`,

with a single absolute constant, not merely in asymptotic form.  Mathlib supplies
the asymptotic statement `Chebyshev.eventually_primeCounting_le`, which only holds
for `x` beyond some (non-explicit) threshold.  Here we upgrade it to a genuinely
uniform bound valid for every real `x ≥ 2`, by absorbing the finite initial
segment `[2, x₀]` into the constant.  This is exactly the input the saddle-point
summation `S(u) = ∑_{p ≤ e^u} 2^{-⌊L/log p⌋}` needs when it partitions the primes
by digit depth.
-/

namespace Erdos731

open Chebyshev Nat Filter Real

/-
**Uniform Chebyshev upper bound.**  There is an absolute constant `C > 0` such
that the prime counting function satisfies `π(⌊x⌋) ≤ C · x / log x` for every real
`x ≥ 2`.  Unlike `Chebyshev.eventually_primeCounting_le`, this holds for *all*
`x ≥ 2`, not just eventually.
-/
theorem primeCounting_le_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * (x / Real.log x) := by
  -- Using `Chebyshev.eventually_primeCounting_le` with `ε = 1`, obtain ` hx₀ `).
  have htab : ∃ x₀, x₀ ≥ 2 ∧ ∀ x ≥ x₀, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x := by
    have := @Chebyshev.eventually_primeCounting_le ( 1 : ℝ ) ( by norm_num );
    rw [ Filter.eventually_atTop ] at this; rcases this with ⟨ x₀, hx₀ ⟩ ; exact ⟨ Max.max x₀ 2, le_max_right _ _, fun x hx => hx₀ x <| le_trans ( le_max_left _ _ ) hx ⟩ ;
  obtain ⟨ x₀, hx₀ ⟩ := htab; use Max.max ( Real.log 4 + 1 ) ( ( Nat.primeCounting ⌊x₀⌋₊ : ℝ ) + 1 ) ; refine ⟨ by positivity, fun x hx => ?_ ⟩ ; by_cases hx' : x ≥ x₀ <;> simp_all +decide [ mul_div_assoc ] ;
  · exact le_trans ( hx₀.2 x hx' ) ( mul_le_mul_of_nonneg_right ( le_max_left _ _ ) ( div_nonneg ( by linarith ) ( Real.log_nonneg ( by linarith ) ) ) );
  · refine' le_trans _ ( le_mul_of_one_le_right _ _ );
    · exact le_max_of_le_right ( le_add_of_le_of_nonneg ( Nat.cast_le.mpr <| Nat.monotone_primeCounting <| Nat.floor_mono hx'.le ) zero_le_one );
    · positivity;
    · rw [ one_le_div ( Real.log_pos ( by linarith ) ) ] ; linarith [ Real.log_le_sub_one_of_pos ( by linarith : 0 < x ) ]

end Erdos731
end

-- === Erdos731.Defs ===
section
/-!
# Erdős Problem 731 under dyadic regularity: core definitions

This file sets up the basic objects of the paper
*'A Resolution of Erdős Problem 731 under Dyadic Regularity'* (arXiv:2606.29062).

* `B n = Nat.centralBinom n = (2n).choose n` is the central binomial coefficient.
* `A n` is the least positive integer not dividing `B n`.
* `Ldef X = Real.log (2 * X)`, `cval = Real.log 2`, `sval X = √(cval * Ldef X)`.
* `u0 X`, `calF X` are the centering `u₀ = s + ½log(2s)` and the scale
  `𝓕_X = exp u₀ = √2 · c^{1/4} · L^{1/4} · exp √(cL)`.
* `F` is the global density-tight scale and `dyadicRegular f` the block-smoothness class.

All logarithms are natural.  We follow the paper's conventions
(`Introduction`, subsection *Main results*).
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- The central binomial coefficient `B_n = (2n choose n)`. -/
def B (n : ℕ) : ℕ := Nat.centralBinom n

/-- The set of positive integers not dividing `B n`.  Used to define `A n`. -/
def nonDivisors (n : ℕ) : Set ℕ := {m | 1 ≤ m ∧ ¬ (m ∣ B n)}

/-- `A n = min { m ≥ 1 : m ∤ B_n }`, the least positive integer that does **not**
divide the central binomial coefficient `B_n`.  (Erdős Problem 731.) -/
noncomputable def A (n : ℕ) : ℕ := sInf (nonDivisors n)

/-- The constant `c = log 2`. -/
noncomputable def cval : ℝ := Real.log 2

/-- On the dyadic block `[X, 2X)` the paper writes `L = log (2X)`. -/
noncomputable def Ldef (X : ℝ) : ℝ := Real.log (2 * X)

/-- `s = √(cL)`. -/
noncomputable def sval (X : ℝ) : ℝ := Real.sqrt (cval * Ldef X)

/-- The centering `u₀ = s + ½ log (2s)`. -/
noncomputable def u0 (X : ℝ) : ℝ := sval X + (1/2) * Real.log (2 * sval X)

/-- The dyadic scale `𝓕_X = exp(u₀)`. -/
noncomputable def calF (X : ℝ) : ℝ := Real.exp (u0 X)

/-- The global density-tight scale `F(n)`:
`F 1 = 1`, and for `n ≥ 2`,
`F n = √2 · (log 2)^{1/4} · (log n)^{1/4} · exp √((log 2)·log n)`. -/
noncomputable def F (n : ℕ) : ℝ :=
  if n ≤ 1 then 1
  else Real.sqrt 2 * (Real.log 2) ^ (1/4 : ℝ) * (Real.log n) ^ (1/4 : ℝ)
        * Real.exp (Real.sqrt (Real.log 2 * Real.log n))

/-- A positive function `f` on the positive integers is *dyadically regular* if
`sup_{X ≤ m,n < 2X} |log f(m) − log f(n)| → 0` as `X → ∞`
(Definition, *Dyadic regularity*). -/
def dyadicRegular (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 < f n) ∧
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ m n : ℕ, X ≤ m → m < 2 * X → X ≤ n → n < 2 * X →
      |Real.log (f m) - Real.log (f n)| ≤ ε

/-- Upper natural density of a set `E ⊆ ℕ`:
`d̄(E) = limsup_N #(E ∩ [1,N]) / N`. -/
noncomputable def upperDensity (E : Set ℕ) : ℝ :=
  Filter.limsup (fun N : ℕ => ((E ∩ Set.Icc 1 N).ncard : ℝ) / N) Filter.atTop

/-- Tightness in natural density: `R n = O_dens(1)` means
`lim_{C→∞} d̄ {n : |R n| > C} = 0` (Definition `def:Odens`). -/
def Odens (R : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun C : ℝ => upperDensity {n | C < |R n|}) Filter.atTop (nhds 0)

/-- A sequence `g` *converges to `1` in natural density* if for every `ε > 0`,
`#{n ≤ N : |g n − 1| > ε} = o(N)`. -/
def tendstoOneInDensity (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => ε < |g n - 1|)).card : ℝ) / N)
      Filter.atTop (nhds 0)

/-- Dyadic block probability `ℙ_X(E) = (1/X) #{X ≤ n < 2X : n ∈ E}`. -/
noncomputable def PP (X : ℕ) (E : Set ℕ) : ℝ :=
  ((E ∩ Set.Ico X (2 * X)).ncard : ℝ) / X

end Erdos731
end

-- === Erdos731.LargeSieve ===
section
/-!
# Toward the additive large sieve

This file develops, from scratch, verified analytic building blocks toward the
**Montgomery–Vaughan additive large sieve inequality**, one of the two classical
foundations (together with the uniform prime number theorem) that the paper's
mesoscopic tail bounds rest on and that is **absent** from the Mathlib version
used here.

The end goal (`largeSieve_dual`) is the dual form of the analytic large sieve:
for `δ`-spaced real points `θ₁,…,θ_R` (spacing measured by the
nearest-integer distance `nid`) and complex coefficients `c₁,…,c_R`,
`∑_{M < n ≤ M+N} |∑_r c_r e(n θ_r)|² ≤ (N + δ⁻¹) ∑_r |c_r|²`.

The building blocks proved here are:

* `two_nid_le_abs_sin` — the Jordan-type inequality `2‖α‖ ≤ |sin(π α)|`.
* `abs_geom_exp_le` — the geometric-sum bound
  `|∑_{n∈[M,M+N)} e(nα)| ≤ 1/(2‖α‖)` for `α ∉ ℤ`.
-/

namespace Erdos731.LargeSieve

open scoped BigOperators
open Real Complex

/-- Nearest-integer distance `‖x‖ = min over integers of |x - k|`. -/
noncomputable def nid (x : ℝ) : ℝ := |x - round x|

/-- The additive character `e(θ) = exp(2πiθ)`. -/
noncomputable def e (θ : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)

lemma nid_nonneg (x : ℝ) : 0 ≤ nid x := abs_nonneg _

lemma nid_le_half (x : ℝ) : nid x ≤ 1 / 2 := by
  have := abs_sub_round x
  simpa [nid] using this

/-
**Jordan-type inequality**: `2‖α‖ ≤ |sin(π α)|`.
-/
lemma two_nid_le_abs_sin (α : ℝ) : 2 * nid α ≤ |Real.sin (Real.pi * α)| := by
  -- Set β = α - round α so that β ∈ [-1/2,1/2], and nid α = |β|. By periodicity, sin(π(α+k)) = (-1)^k sin(πα) so |sin(π(α+k))| = |sin(πα)|. Without loss of generality, assume β ≥ 0 v β ≤ 0.
  set β := α - round α with hβ
  have hβ_range : β ∈ Set.Icc (-1 / 2) (1 / 2) := by
    constructor <;> linarith [ abs_le.mp ( abs_sub_round α ) ]
  have hβ_abs : nid α = abs β := by
    grind +locals
  have h_sin : abs (Real.sin (Real.pi * α)) = abs (Real.sin (Real.pi * β)) := by
    rw [ mul_sub, Real.sin_sub ];
    norm_num [ mul_comm Real.pi, Real.sin_add, Real.cos_add ];
  -- By oddness of sin(πβ), we can assume β ≥ 0.
  have h_sin_nonneg : ∀ β : ℝ, 0 ≤ β ∧ β ≤ 1 / 2 → 2 * β ≤ abs (Real.sin (Real.pi * β)) := by
    intro β hβ; rw [ abs_of_nonneg ( Real.sin_nonneg_of_nonneg_of_le_pi ( by nlinarith [ Real.pi_pos ] ) ( by nlinarith [ Real.pi_pos ] ) ) ] ; exact le_trans ( by ring_nf; norm_num [ Real.pi_pos.ne' ] ) ( Real.mul_le_sin ( by nlinarith [ Real.pi_pos ] ) ( by nlinarith [ Real.pi_pos ] ) ) ;
  cases abs_cases β <;> simp_all +decide;
  · simpa only [ abs_of_nonneg ( sub_nonneg.mpr ‹_› ) ] using h_sin_nonneg _ ( sub_nonneg.mpr ‹_› ) ( by norm_num at *; linarith );
  · convert h_sin_nonneg ( - ( α - round α ) ) ( by linarith ) ( by linarith ) using 1 <;> ring_nf;
    rw [ ← abs_neg ] ; rw [ ← Real.sin_neg ] ; ring_nf;

/-
**Geometric-sum bound**: for `α ∉ ℤ`,
`|∑_{n∈[M,M+N)} e(nα)| ≤ 1/(2‖α‖)`.
-/
lemma abs_geom_exp_le (M N : ℕ) (α : ℝ) (h : nid α ≠ 0) :
    ‖(∑ n ∈ Finset.Ico M (M + N), e (n * α))‖ ≤ 1 / (2 * nid α) := by
  -- The sum of a geometric series $\sum_{n=M}^{M+N-1} z^n$ is given by $\frac{z^N - z^M}{z - 1}$ when $z \neq 1$.
  have h_geo_series : ∑ n ∈ Finset.Ico M (M + N), e (n * α) = (e ((M + N) * α) - e (M * α)) / (e α - 1) := by
    rw [ eq_div_iff ];
    · convert Finset.sum_range_sub ( fun n => e ( ( M + n ) * α ) ) N using 1 <;> norm_num [ add_mul, Finset.sum_Ico_eq_sum_range ];
      simp +decide [ ← add_assoc, Finset.sum_mul _ _ _, e ];
      rw [ ← Finset.sum_sub_distrib ] ; congr ; ext ; ring_nf ; norm_num [ ← Complex.exp_add ] ; ring_nf;
    · contrapose! h; simp_all +decide [ sub_eq_iff_eq_add];
      -- Since $e(\alpha) = 1$, we have $\alpha \in \mathbb{Z}$.
      have h_alpha_int : ∃ k : ℤ, α = k := by
        rw [ e, Complex.exp_eq_one_iff ] at h ; obtain ⟨ k, hk ⟩ := h ; exact ⟨ k, by norm_num [ Complex.ext_iff ] at hk ; nlinarith [ Real.pi_pos ] ⟩;
      unfold nid; aesop;
  -- Since $|z| = 1$, we have $|z^N - z^M| \leq 2$.
  have h_abs : ‖e ((M + N) * α) - e (M * α)‖ ≤ 2 := by
    convert norm_sub_le ( e ( ( M + N ) * α ) ) ( e ( M * α ) ) using 1 ; norm_num [ e ];
    norm_num [ Complex.norm_exp ];
  -- Since $|z - 1| = 2|\sin(\pi \alpha)|$, we have $|z - 1| \geq 4 \cdot \text{nid}(\alpha)$.
  have h_abs_z_minus_one : ‖e α - 1‖ ≥ 4 * nid α := by
    -- Since $|z - 1| = 2|\sin(\pi \alpha)|$, we have $|z - 1| = 2|\sin(\pi \alpha)|$.
    have h_abs_z_minus_one : ‖e α - 1‖ = 2 * |Real.sin (Real.pi * α)| := by
      unfold e; norm_num [ Complex.norm_def, Complex.normSq, Complex.exp_re, Complex.exp_im ] ; ring_nf;
      rw [ Real.sqrt_eq_iff_mul_self_eq ] <;> norm_num <;> ring_nf <;> norm_num [ Real.sin_sq, Real.cos_sq ] <;> ring_nf;
      nlinarith [ Real.cos_sq' ( Real.pi * α * 2 ) ];
    linarith [ two_nid_le_abs_sin α ];
  rw [ h_geo_series, norm_div ];
  rw [ div_le_div_iff₀ ] <;> nlinarith [ show 0 < nid α from lt_of_le_of_ne ( nid_nonneg α ) h.symm ]

/-- `e(x)·e(y) = e(x+y)`. -/
lemma e_add (x y : ℝ) : e x * e y = e (x + y) := by
  unfold e
  rw [← Complex.exp_add]
  ring_nf
  push_cast
  ring_nf

/-- `conj (e x) = e (-x)`. -/
lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast; ring

/-- `‖e x‖ = 1`. -/
lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  norm_num

/-- The kernel `K(a) = ∑_{n∈[M,M+N)} e(n·a)`. -/
noncomputable def kernel (M N : ℕ) (a : ℝ) : ℂ := ∑ n ∈ Finset.Ico M (M + N), e (n * a)

/-- Diagonal value of the kernel: `K(0) = N`. -/
lemma kernel_zero (M N : ℕ) : kernel M N 0 = (N : ℂ) := by
  unfold kernel
  simp [e, Nat.card_Ico]

/-- Off-diagonal bound on the kernel: `‖K(a)‖ ≤ 1/(2‖a‖)` when `a ∉ ℤ`. -/
lemma norm_kernel_le (M N : ℕ) (a : ℝ) (h : nid a ≠ 0) :
    ‖kernel M N a‖ ≤ 1 / (2 * nid a) := abs_geom_exp_le M N a h

/-- The kernel is (conjugate-)symmetric: `‖K(a)‖ = ‖K(-a)‖`. -/
lemma norm_kernel_neg (M N : ℕ) (a : ℝ) : ‖kernel M N (-a)‖ = ‖kernel M N a‖ := by
  unfold kernel
  rw [← norm_star]
  congr 1
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [star_def, conj_e]
  congr 1
  ring

/-- `nid` is even. -/
lemma nid_neg (a : ℝ) : nid (-a) = nid a := by
  unfold nid
  rw [abs_sub_round_eq_min, abs_sub_round_eq_min]
  by_cases h : Int.fract a = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h, min_comm]; ring_nf

/-
**The analytic heart of the additive large sieve (Schur / row-sum bound).**
Given any real bound `Δ` on every row sum `∑_s ‖K(θ_r-θ_s)‖` of the kernel
Gram matrix, the exponential-sum energy is controlled:
`∑_{M≤n<M+N} |∑_r c_r e(n θ_r)|² ≤ Δ · ∑_r |c_r|²`.
-/
theorem largeSieve_rowbound (M N R : ℕ) (θ : Fin R → ℝ) (c : Fin R → ℂ) (Δ : ℝ)
    (hΔ : ∀ r, ∑ s, ‖kernel M N (θ r - θ s)‖ ≤ Δ) :
    (∑ n ∈ Finset.Ico M (M + N), ‖∑ r, c r * e (n * θ r)‖ ^ 2)
      ≤ Δ * ∑ r, ‖c r‖ ^ 2 := by
  -- By Fubini's theorem, we can interchange the order of summation.
  have h_fubini : ∑ n ∈ Finset.Ico M (M + N), ‖∑ r, (c r) * (e (n * (θ r)))‖ ^ 2 = (∑ r, ∑ s, (c r) * (starRingEnd ℂ (c s)) * (kernel M N ((θ r) - (θ s)))).re := by
    -- By Fubini's theorem, we can interchange the order of summation in the double sum.
    have h_fubini : ∑ n ∈ Finset.Ico M (M + N), ‖∑ r, (c r) * (e (n * (θ r)))‖ ^ 2 = (∑ n ∈ Finset.Ico M (M + N), (∑ r, (c r) * (e (n * (θ r)))) * (∑ s, (starRingEnd ℂ (c s)) * (e (-n * (θ s))))).re := by
      have h_fubini : ∀ n ∈ Finset.Ico M (M + N), ‖∑ r, (c r) * (e (n * (θ r)))‖ ^ 2 = (∑ r, (c r) * (e (n * (θ r)))) * (∑ s, (starRingEnd ℂ (c s)) * (e (-n * (θ s)))) := by
        intro n hn;
        have h_sum_rearrange : ‖∑ r : Fin R, c r * e (n * θ r)‖ ^ 2 = (∑ r : Fin R, c r * e (n * θ r)) * starRingEnd ℂ (∑ r : Fin R, c r * e (n * θ r)) := by
          rw [ Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow ];
        convert h_sum_rearrange using 2;
        simp +decide [ e, Complex.ext_iff, Complex.exp_re, Complex.exp_im ];
      rw [ ← Finset.sum_congr rfl h_fubini ] ; norm_cast;
    convert h_fubini using 3 ; simp +decide [ Finset.mul_sum _ _ _, mul_assoc, mul_comm, mul_left_comm] ; ring_nf;
    rw [ Finset.sum_comm, Finset.sum_congr rfl ] ; rw [ Finset.sum_comm ] ; simp +decide [ kernel, Finset.mul_sum _ _ _, mul_assoc, mul_comm, e_add ] ;
    exact fun _ => Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring_nf );
  -- By the AM-GM inequality, we have $\|c_r\| \|c_s\| \leq \frac{\|c_r\|^2 + \|c_s\|^2}{2}$.
  have h_amgm : ∀ r s, ‖c r‖ * ‖c s‖ ≤ (‖c r‖^2 + ‖c s‖^2) / 2 := by
    exact fun r s => by linarith only [ sq_nonneg ( ‖c r‖ - ‖c s‖ ) ] ;
  -- By the properties of the absolute value and the triangle inequality, we can bound the real part of the sum.
  have h_bound : (∑ r, ∑ s, (c r) * (starRingEnd ℂ (c s)) * (kernel M N ((θ r) - (θ s)))).re ≤ ∑ r, ∑ s, (‖c r‖^2 + ‖c s‖^2) / 2 * ‖kernel M N ((θ r) - (θ s))‖ := by
    refine' le_trans _ ( Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ( h_amgm r s ) ( norm_nonneg _ ) );
    refine' le_trans ( Complex.re_le_norm _ ) _;
    exact le_trans ( norm_sum_le _ _ ) ( Finset.sum_le_sum fun i _ => le_trans ( norm_sum_le _ _ ) ( Finset.sum_le_sum fun j _ => by simp +decide ) );
  -- By the properties of the absolute value and the triangle inequality, we can bound the sum.
  have h_sum_bound : ∑ r, ∑ s, (‖c r‖^2 + ‖c s‖^2) / 2 * ‖kernel M N ((θ r) - (θ s))‖ ≤ ∑ r, ‖c r‖^2 * (∑ s, ‖kernel M N ((θ r) - (θ s))‖) := by
    norm_num [ Finset.sum_add_distrib, add_mul, Finset.mul_sum _ _ _, div_mul_eq_mul_div ];
    norm_num [ Finset.sum_add_distrib, ← Finset.sum_div _ _ _, norm_kernel_neg ];
    rw [ ← Finset.sum_comm ] ; ring_nf; norm_num;
    rw [ show ( ∑ x : Fin R, ∑ x_1 : Fin R, ‖c x_1‖ ^ 2 * ‖kernel M N ( θ x - θ x_1 )‖ ) = ∑ x : Fin R, ∑ x_1 : Fin R, ‖c x_1‖ ^ 2 * ‖kernel M N ( θ x_1 - θ x )‖ from Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [ ← norm_kernel_neg ] ; ring_nf ] ; linarith;
  exact h_fubini.symm ▸ h_bound.trans ( h_sum_bound.trans ( by rw [ Finset.mul_sum _ _ _ ] ; exact Finset.sum_le_sum fun i _ => by nlinarith only [ hΔ i, show 0 ≤ ‖c i‖ ^ 2 by positivity ] ) )

/-
**Additive large sieve (spacing form).**  For `δ`-spaced points
(`nid(θ_r-θ_s) ≥ δ > 0` for `r ≠ s`), the energy is bounded by
`(N + max_r ∑_{s≠r} 1/(2‖θ_r-θ_s‖)) · ∑_r |c_r|²`.  The remaining arithmetic
input — bounding the spacing sum `∑_{s≠r} 1/(2‖θ_r-θ_s‖)` by `δ⁻¹`
(Selberg's majorant) — is the only piece not proved here.
-/
theorem largeSieve_spacing (M N R : ℕ) (θ : Fin R → ℝ) (c : Fin R → ℂ)
    (Δ : ℝ)
    (hΔ : ∀ r, (N : ℝ) + ∑ s ∈ Finset.univ.erase r, 1 / (2 * nid (θ r - θ s)) ≤ Δ)
    (hsp : ∀ r s, r ≠ s → nid (θ r - θ s) ≠ 0) :
    (∑ n ∈ Finset.Ico M (M + N), ‖∑ r, c r * e (n * θ r)‖ ^ 2)
      ≤ Δ * ∑ r, ‖c r‖ ^ 2 := by
  convert largeSieve_rowbound M N R θ c Δ _ using 2;
  intro r;
  refine' le_trans _ ( hΔ r );
  rw [ ← Finset.sum_erase_add _ _ ( Finset.mem_univ r ), add_comm ];
  exact add_le_add ( by simp +decide [ kernel_zero ] ) ( Finset.sum_le_sum fun s hs => norm_kernel_le M N _ <| hsp _ _ <| by aesop )

end Erdos731.LargeSieve
end

-- === Erdos731.RiemannSum ===
section
/-!
# A quantitative Riemann-sum estimate for Lipschitz functions

For an `L`-Lipschitz function `φ : ℝ → ℝ`, the left-endpoint Riemann sum over `p`
equal subintervals of a unit interval `[x₀, x₀+1]` approximates the integral with
error at most `L/p`:

  `|(1/p) ∑_{k<p} φ(x₀ + k/p) − ∫_{x₀}^{x₀+1} φ| ≤ L/p`.

This is the analytic core behind the per-coset 'bracket' bound
(`eq:strip-mean-explicit`) of the moving-base strip variance theorem
(arXiv:2606.29062, `sec:strip`): a discrete average of a smooth minorant over an
arithmetic progression of spacing `1/p` is within `O(1/p)` of its integral.
-/

namespace Erdos731

open scoped BigOperators
open MeasureTheory intervalIntegral

/-
A function satisfying the pointwise Lipschitz bound `|φ x − φ y| ≤ L|x−y|`
is continuous.
-/
lemma continuous_of_lipschitz_bound {φ : ℝ → ℝ} {L : ℝ} (_hL0 : 0 ≤ L)
    (hL : ∀ x y, |φ x - φ y| ≤ L * |x - y|) : Continuous φ := by
  rw [ Metric.continuous_iff ];
  exact fun x ε hε => ⟨ ε / ( Max.max L 1 ), by positivity, fun y hy => lt_of_le_of_lt ( hL _ _ ) <| by rw [ Real.dist_eq ] at *; nlinarith [ abs_nonneg ( y - x ), le_max_left L 1, le_max_right L 1, mul_div_cancel₀ ε ( by positivity : ( Max.max L 1 ) ≠ 0 ) ] ⟩

/-
**Quantitative Riemann-sum estimate.**  For an `L`-Lipschitz `φ`, the
left-endpoint Riemann sum with `p ≥ 1` nodes of spacing `1/p` starting at `x₀`
approximates the integral over `[x₀, x₀+1]` with error `≤ L/p`.
-/
theorem riemann_sum_lipschitz_le (φ : ℝ → ℝ) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |φ x - φ y| ≤ L * |x - y|) (p : ℕ) (hp : 0 < p) (x0 : ℝ) :
    |(1 / (p : ℝ)) * ∑ k ∈ Finset.range p, φ (x0 + (k : ℝ) / (p : ℝ))
        - ∫ t in x0..(x0 + 1), φ t| ≤ L / (p : ℝ) := by
  -- By the properties of the integral, we can split the integral into a sum of integrals over each subinterval.
  have h_split : ∫ t in (x0)..(x0 + 1), φ t = ∑ k ∈ Finset.range p, ∫ t in (x0 + k / p)..(x0 + (k + 1) / p), φ t := by
    symm;
    convert intervalIntegral.sum_integral_adjacent_intervals _ <;> norm_num [ hp.ne' ];
    exact fun k hk => Continuous.intervalIntegrable ( by exact continuous_of_lipschitz_bound hL0 hL ) _ _;
  -- By the properties of the integral, we can bound the difference between the Riemann sum and the integral.
  have h_bound : ∀ k ∈ Finset.range p, |∫ t in (x0 + k / p)..(x0 + (k + 1) / p), φ t - φ (x0 + k / p)| ≤ L / p ^ 2 := by
    intro k hk; rw [ intervalIntegral.integral_of_le ( by gcongr ; linarith ) ] ; refine' le_trans ( MeasureTheory.norm_integral_le_integral_norm ( _ : ℝ → ℝ ) ) _ ; norm_num [ add_div, hp.ne' ] ; ring_nf;
    refine' le_trans ( MeasureTheory.setIntegral_mono_on _ _ measurableSet_Ioc fun x hx => hL _ _ ) _;
    · exact Continuous.integrableOn_Ioc ( by exact Continuous.abs ( by exact Continuous.sub ( continuous_of_lipschitz_bound hL0 hL ) continuous_const ) );
    · exact Continuous.integrableOn_Ioc ( by continuity );
    · rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ abs_of_nonneg ] ; linarith [ hx.1, hx.2 ] ] ; rw [ ← intervalIntegral.integral_of_le ( by linarith [ inv_pos.mpr ( by positivity : 0 < ( p : ℝ ) ) ] ) ] ; norm_num ; ring_nf ; norm_num [ hp.ne' ] ;
      exact mul_le_of_le_one_right ( by positivity ) ( by norm_num );
  convert Finset.abs_sum_le_sum_abs _ _ |> le_trans <| Finset.sum_le_sum h_bound using 1;
  · rw [ Finset.mul_sum _ _ _, h_split, Finset.sum_congr rfl fun i hi => intervalIntegral.integral_sub ?_ ?_ ] <;> norm_num;
    · rw [ ← abs_sub_comm ] ; congr ; ext ; ring;
    · apply_rules [ Continuous.intervalIntegrable ];
      exact continuous_of_lipschitz_bound hL0 hL;
  · simp +decide [ sq, hp.ne', div_eq_mul_inv, mul_left_comm]

end Erdos731
end
