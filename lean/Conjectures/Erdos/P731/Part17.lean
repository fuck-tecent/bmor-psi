import Mathlib
import Conjectures.Erdos.P731.Part02
import Conjectures.Erdos.P731.Part15

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.PrimeCountingInterval ===
section
/-!
# Prime counting in intervals from the classical PNT (`lem:strip-prime-count`)

The moving-base strip variance theorem (arXiv:2606.29062, `sec:strip`) opens with
the *prime count in the strip* `lem:strip-prime-count`:

  `|𝒫_d| = π(P₊) − π(P₋) = (1 − 2^{−(β−α)} + o(1)) · P₊ / log P₊`.

This file derives, from the classical Prime Number Theorem
(`RequestProject.PNT.tendsto_primeCounting_mul_log_div_id`), the general
'prime count in a moving interval' asymptotic that underlies it: if the two
endpoints `g x ≤ f x` both tend to infinity, their ratio tends to `ρ`, and their
log-ratio tends to `1`, then

  `(π(⌊f x⌋) − π(⌊g x⌋)) · log(f x) / f x → 1 − ρ`.

The strip case (`strip_primeCounting_tendsto`) is the specialization to the strip
endpoints `P₋ = exp(L/(d+β))`, `P₊ = exp(L/(d+α))` under the saddle relation
`L = c d²`, where `P₋/P₊ → 2^{−(β−α)}`.
-/

namespace Erdos731

open Filter Topology
open RequestProject.PNT

/-- **The classical PNT precomposed with a diverging function.**  If `f → ∞`,
then `π(⌊f x⌋) · log(f x) / f x → 1`. -/
lemma tendsto_primeCounting_comp {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊f x⌋₊ : ℝ) * Real.log (f x) / f x)
      atTop (𝓝 1) :=
  RequestProject.PNT.tendsto_primeCounting_mul_log_div_id.comp hf

/-
**Prime count in a moving interval.**  Let `g x ≤ f x` be two endpoints with
`f → ∞`, `g → ∞`, `g/f → ρ`, and log-ratio `log g / log f → 1`.  Then the number
of primes in `(g x, f x]`, normalized by `f x / log f x`, tends to `1 − ρ`:
`(π(⌊f x⌋) − π(⌊g x⌋)) · log(f x) / f x → 1 − ρ`.
-/
theorem primeCounting_interval_tendsto {f g : ℝ → ℝ} {ρ : ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop)
    (hratio : Tendsto (fun x => g x / f x) atTop (𝓝 ρ))
    (hlog : Tendsto (fun x => Real.log (g x) / Real.log (f x)) atTop (𝓝 1)) :
    Tendsto
      (fun x : ℝ =>
        ((Nat.primeCounting ⌊f x⌋₊ : ℝ) - (Nat.primeCounting ⌊g x⌋₊ : ℝ))
          * Real.log (f x) / f x)
      atTop (𝓝 (1 - ρ)) := by
  -- Use the fact that `P(g x) * Real.log (f x) / f x` tends to `ρ`.
  have h_term2 : Filter.Tendsto (fun x => (Nat.primeCounting ⌊g x⌋₊ : ℝ) * Real.log (f x) / f x) Filter.atTop (nhds ρ) := by
    have h_term2 : Filter.Tendsto (fun x => (Nat.primeCounting ⌊g x⌋₊ : ℝ) * Real.log (g x) / g x * (g x / f x) * (Real.log (f x) / Real.log (g x))) Filter.atTop (nhds ρ) := by
      convert Filter.Tendsto.mul ( Filter.Tendsto.mul ( tendsto_primeCounting_comp hg ) hratio ) ( hlog.inv₀ one_ne_zero ) using 2 <;> norm_num;
    refine h_term2.congr' ?_;
    filter_upwards [ hf.eventually_gt_atTop 0, hg.eventually_gt_atTop 0, hlog.eventually_ne one_ne_zero ] with x hx₁ hx₂ hx₃ using by rw [ div_mul_div_cancel₀ ( by aesop ) ] ; rw [ div_mul_div_comm ] ; rw [ div_eq_div_iff ] <;> ring_nf <;> aesop;
  convert Filter.Tendsto.sub ( tendsto_primeCounting_comp hf ) h_term2 using 2 ; ring

/-
**Prime count in the strip** (`lem:strip-prime-count`).  With the strip
endpoints `P₊ = exp(L/(d+α))`, `P₋ = exp(L/(d+β))` and the saddle relation
`L = c d²` (so we parametrize by `d → ∞`), the count of primes in `(P₋, P₊]`,
normalized by `P₊ / log P₊`, tends to `1 − 2^{−(β−α)}`.
-/
theorem strip_primeCounting_tendsto (α β : ℝ) (hαβ : α < β) :
    Tendsto
      (fun d : ℝ =>
        let Pp := StripParameters.Pplus (Real.log 2 * d ^ 2) d α
        let Pm := StripParameters.Pminus (Real.log 2 * d ^ 2) d β
        ((Nat.primeCounting ⌊Pp⌋₊ : ℝ) - (Nat.primeCounting ⌊Pm⌋₊ : ℝ))
          * Real.log Pp / Pp)
      atTop (𝓝 (1 - (2 : ℝ) ^ (-(β - α)))) := by
  convert primeCounting_interval_tendsto _ _ _ _ using 3;
  · -- We'll use the fact that $P_+(c d^2, d, \alpha)$ tends to infinity as $d$ tends to infinity.
    have hP_plus_inf : Filter.Tendsto (fun d : ℝ => Real.log 2 * d^2 / (d + α)) Filter.atTop Filter.atTop := by
      refine' Filter.tendsto_atTop_atTop.mpr fun x => _;
      exact ⟨ Max.max ( 2 * |x| + 2 * |α| + 1 ) 2, fun a ha => by rw [ le_div_iff₀ ] <;> cases abs_cases x <;> cases abs_cases α <;> nlinarith [ le_max_left ( 2 * |x| + 2 * |α| + 1 ) 2, le_max_right ( 2 * |x| + 2 * |α| + 1 ) 2, Real.log_two_gt_d9, mul_le_mul_of_nonneg_left ( show ( 1 : ℝ ) ≤ a by linarith [ le_max_left ( 2 * |x| + 2 * |α| + 1 ) 2, le_max_right ( 2 * |x| + 2 * |α| + 1 ) 2 ] ) ( Real.log_nonneg one_le_two ) ] ⟩;
    exact Real.tendsto_exp_atTop.comp hP_plus_inf;
  · -- Since $d^2 / (d + β)$ grows like $d$, and $Real.log 2$ is a positive constant, their product tends to infinity.
    have h_exp_growth : Filter.Tendsto (fun d : ℝ => d^2 / (d + β)) Filter.atTop Filter.atTop := by
      refine' Filter.tendsto_atTop.mpr _;
      intro b; filter_upwards [ Filter.eventually_gt_atTop ( |b| + |β| + 1 ) ] with x hx using by rw [ le_div_iff₀ ] <;> cases abs_cases b <;> cases abs_cases β <;> nlinarith;
    convert Real.tendsto_exp_atTop.comp ( h_exp_growth.const_mul_atTop ( Real.log_pos one_lt_two ) ) using 2 ; norm_num [ StripParameters.Pminus ] ; ring;
  · convert Erdos731.StripParameters.strip_ratio_tendsto α β using 1;
  · unfold StripParameters.Pminus StripParameters.Pplus; norm_num [ Real.log_exp ] ;
    -- Simplify the expression inside the limit.
    suffices h_simplify : Filter.Tendsto (fun x : ℝ => (x + α) / (x + β)) Filter.atTop (nhds 1) by
      refine h_simplify.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0, Filter.eventually_gt_atTop ( -α ) ] with x hx₁ hx₂ using by rw [ div_div_div_comm ] ; norm_num [ hx₁.ne', hx₂.ne', ne_of_gt ( Real.log_pos one_lt_two ) ] );
    erw [ Metric.tendsto_nhds ];
    exact fun ε εpos => Filter.eventually_atTop.mpr ⟨ ⌈ε⁻¹ * ( |α - β| + 1 ) ⌉₊ + |β| + 1, fun x hx => abs_lt.mpr ⟨ by cases abs_cases ( α - β ) <;> cases abs_cases β <;> nlinarith [ Nat.le_ceil ( ε⁻¹ * ( |α - β| + 1 ) ), mul_inv_cancel₀ ( ne_of_gt εpos ), div_mul_cancel₀ ( x + α ) ( by linarith : ( x + β ) ≠ 0 ) ], by cases abs_cases ( α - β ) <;> cases abs_cases β <;> nlinarith [ Nat.le_ceil ( ε⁻¹ * ( |α - β| + 1 ) ), mul_inv_cancel₀ ( ne_of_gt εpos ), div_mul_cancel₀ ( x + α ) ( by linarith : ( x + β ) ≠ 0 ) ] ⟩ ⟩

end Erdos731
end

-- === Erdos731.UniformPNT ===
section
/-!
# Wiring in the Prime Number Theorem: dyadic-block (uniform) corollaries

The classical Prime Number Theorem is proved unconditionally, from scratch, in
`RequestProject/PNT/` (`RequestProject.PNT.tendsto_theta_div_id`,
`tendsto_psi_div_id`, `tendsto_primeCounting_mul_log_div_id`).  Until now that
development was *not imported* by any `Erdos731/` file.

This file imports it and derives the **dyadic-block form** of the PNT — the shape
in which the mesoscopic (dyadic) analysis of the paper consumes prime counting.
The key outputs are:

* `theta_dyadic_tendsto` — `(θ(2X) − θ(X)) / X → 1`: the amount of
  Chebyshev weight of the primes in a dyadic block `[X, 2X)` is asymptotic to
  `X`.
* `psi_dyadic_tendsto` — the same for the second Chebyshev function `ψ`.
* `theta_isLittleO` and the two-sided Chebyshev bounds
  `theta_eventually_ge` / `theta_eventually_le` — `θ(x) ≍ x`, i.e. eventually
  `x/2 ≤ θ(x) ≤ 2x`, a convenient uniform form of the PNT for use as an input
  to the first-moment and strip-variance estimates.
-/

namespace Erdos731

open Filter Topology
open RequestProject.PNT

/-
`x ↦ 2x` tends to `atTop`.
-/
lemma tendsto_two_mul_atTop : Tendsto (fun x : ℝ => 2 * x) atTop atTop := by
  exact Filter.tendsto_id.const_mul_atTop zero_lt_two

/-
`θ(2X)/(2X) → 1` (the PNT precomposed with the dilation `X ↦ 2X`).
-/
lemma tendsto_theta_two_mul_div :
    Tendsto (fun X : ℝ => Chebyshev.theta (2 * X) / (2 * X)) atTop (𝓝 1) := by
  convert RequestProject.PNT.tendsto_theta_div_id.comp tendsto_two_mul_atTop using 1 <;> rfl

/-
**Dyadic-block PNT (θ form).**  `(θ(2X) − θ(X)) / X → 1`.
-/
theorem theta_dyadic_tendsto :
    Tendsto (fun X : ℝ => (Chebyshev.theta (2 * X) - Chebyshev.theta X) / X)
      atTop (𝓝 1) := by
  convert Tendsto.congr' ( Filter.eventuallyEq_of_mem ( Filter.Ioi_mem_atTop ( 0 : ℝ ) ) fun X hX ↦ ?_ ) ( ( tendsto_theta_two_mul_div.const_mul 2 ) |> Tendsto.sub <| tendsto_theta_div_id ) using 2 ; ring;
  ring

/-
`ψ(2X)/(2X) → 1`.
-/
lemma tendsto_psi_two_mul_div :
    Tendsto (fun X : ℝ => Chebyshev.psi (2 * X) / (2 * X)) atTop (𝓝 1) := by
  convert RequestProject.PNT.tendsto_psi_div_id.comp tendsto_two_mul_atTop using 1 <;> rfl

/-
**Dyadic-block PNT (ψ form).**  `(ψ(2X) − ψ(X)) / X → 1`.
-/
theorem psi_dyadic_tendsto :
    Tendsto (fun X : ℝ => (Chebyshev.psi (2 * X) - Chebyshev.psi X) / X)
      atTop (𝓝 1) := by
  -- We can rewrite the limit expression using the fact that multiplication by a nonzero constant preserves limits.
  have h_const_mul : Filter.Tendsto (fun X : ℝ => 2 * (Chebyshev.psi (2 * X) / (2 * X)) - (Chebyshev.psi X / X)) Filter.atTop (nhds (2 * 1 - 1)) := by
    convert Filter.Tendsto.sub ( tendsto_const_nhds.mul tendsto_psi_two_mul_div ) ( RequestProject.PNT.tendsto_psi_div_id ) using 2;
  convert h_const_mul.congr' _ using 2;
  · norm_num;
  · filter_upwards [ Filter.eventually_gt_atTop 0 ] with X hX using by ring;

/-
**Chebyshev upper bound.**  Eventually `θ(x) ≤ 2 x`.
-/
theorem theta_eventually_le : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x ≤ 2 * x := by
  have h_theta_le : ∀ᶠ x in atTop, Chebyshev.theta x / x < 2 := by
    have h_tendsto : Filter.Tendsto (fun x : ℝ => Chebyshev.theta x / x) Filter.atTop (nhds 1) := by
      convert tendsto_theta_div_id using 1
    exact h_tendsto.eventually ( gt_mem_nhds <| by norm_num );
  filter_upwards [ h_theta_le, Filter.eventually_gt_atTop 0 ] with x hx₁ hx₂ using by rw [ div_lt_iff₀ hx₂ ] at hx₁; linarith;

/-
**Chebyshev lower bound.**  Eventually `x / 2 ≤ θ(x)`.
-/
theorem theta_eventually_ge : ∀ᶠ x : ℝ in atTop, x / 2 ≤ Chebyshev.theta x := by
  have h_eventually : ∀ᶠ x : ℝ in atTop, 1 / 2 < Chebyshev.theta x / x := by
    convert RequestProject.PNT.tendsto_theta_div_id.eventually ( lt_mem_nhds <| show 1 > 1 / 2 by norm_num ) using 1;
  filter_upwards [ h_eventually, Filter.eventually_gt_atTop 0 ] with x hx₁ hx₂ using by rw [ lt_div_iff₀ hx₂ ] at hx₁; linarith;

end Erdos731
end

-- === Erdos731.FirstMomentAggregate ===
section
/-!
# The first-moment counter in blockwise (`avg`) form

The first conjunct of `MesoscopicMoments` (the Markov / first-moment input,
`lem:prime-mean` + `prop:higher-powers`) asks for a nonnegative counter `g` on
the dyadic block that dominates the lower event `{A ≤ t}` and has small mean
`𝔼_X g`.  The natural such counter is the union-bound counter

  `firstMomentCounter t n = ∑_{q ≤ t prime power} 𝟙[q ∤ B n]`,

whose block mean is *exactly* the sum of the per-prime-power missing
probabilities:

  `𝔼_X (firstMomentCounter t) = ∑_{q ≤ t prime power} ℙ_X(q ∤ B)`.

This file proves that identity (`avg_firstMomentCounter`), together with
nonnegativity (`firstMomentCounter_nonneg`) and the domination of the lower
event (`eventAle_subset_firstMomentCounter_ge_one`).  These package the
first-moment layer into precisely the blockwise shape the first conjunct of
`MesoscopicMoments` consumes: they reduce that conjunct to the arithmetic bound
`∑_{q ≤ t} ℙ_X(q ∤ B) ≤ c₂ e^{-2z}` (the saddle-point summation over primes plus
`prop:higher-powers`), which is the remaining analytic content.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- The union-bound first-moment counter: the number of prime powers `q ≤ t`
that fail to divide `B n`. -/
noncomputable def firstMomentCounter (t : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ primePowersUpTo ⌊t⌋₊, (if ¬ (q ∣ B n) then (1 : ℝ) else 0)

/-
The first-moment counter is nonnegative.
-/
lemma firstMomentCounter_nonneg (t : ℝ) (n : ℕ) : 0 ≤ firstMomentCounter t n := by
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num;

/-
The lower-tail event `{A ≤ t}` is dominated by the counter: on it the
counter is at least `1`.
-/
theorem eventAle_subset_firstMomentCounter_ge_one (t : ℝ) :
    eventAle t ⊆ {n | 1 ≤ firstMomentCounter t n} := by
  intro n hn; specialize hn; rw [ eventAle_iff_primePow ] at hn; obtain ⟨ p, k, hp, hk, hpt, hnk ⟩ := hn; simp_all +decide [ firstMomentCounter ] ;
  refine' le_trans _ ( Finset.single_le_sum ( fun x _ => by positivity ) ( show p ^ k ∈ primePowersUpTo ⌊t⌋₊ from _ ) ) <;> simp_all +decide [ primePowersUpTo ];
  exact ⟨ ⟨ one_lt_pow₀ hp.one_lt ( by linarith ), Nat.le_floor <| mod_cast hpt ⟩, hp.isPrimePow.pow ( by linarith ) ⟩

/-
**Block mean of the first-moment counter.**  For `X ≥ 1`, the block mean of
the counter is exactly the sum over prime powers `q ≤ t` of the missing
probabilities `ℙ_X(q ∤ B)`.
-/
theorem avg_firstMomentCounter (X : ℕ) (t : ℝ) :
    avg X (firstMomentCounter t)
      = ∑ q ∈ primePowersUpTo ⌊t⌋₊, PP X {n | ¬ (q ∣ B n)} := by
  convert Finset.sum_congr rfl fun q hq => ?_ using 1;
  rotate_left;
  use fun q => avg X ( fun n => if ¬q ∣ B n then 1 else 0 );
  · convert PP_eq_avg_indicator X { n | ¬q ∣ B n } |> Eq.symm using 1;
    grind;
  · unfold avg firstMomentCounter; simp +decide [ Finset.sum_div _ _ _ ] ;
    exact Finset.sum_comm

/-- **The first-moment (Markov) conjunct of `MesoscopicMoments`, modulo the
arithmetic sum bound.**  If the sum of per-prime-power missing probabilities up
to the lower threshold `calF X · e^{-z}` is `≤ c₂ e^{-2z}`, then the existential
first-moment input required by `MesoscopicMoments` holds, witnessed by
`firstMomentCounter`.  This isolates the *entire* remaining content of the
first-moment layer as the single arithmetic estimate `hsum` (the saddle-point
summation over primes together with `prop:higher-powers`). -/
theorem firstMoment_input_of_sum_bound (X : ℕ) (z c₂ : ℝ)
    (hsum : ∑ q ∈ primePowersUpTo ⌊calF X * Real.exp (-z)⌋₊,
              PP X {n | ¬ (q ∣ B n)} ≤ c₂ * Real.exp (-2 * z)) :
    ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧
        eventAle (calF X * Real.exp (-z)) ⊆ {n | 1 ≤ g n} ∧
        avg X g ≤ c₂ * Real.exp (-2 * z) := by
  refine ⟨firstMomentCounter (calF X * Real.exp (-z)),
    firstMomentCounter_nonneg _,
    eventAle_subset_firstMomentCounter_ge_one _, ?_⟩
  rw [avg_firstMomentCounter]
  exact hsum

end Erdos731
end

-- === Erdos731.FirstMomentSharp ===
section
/-!
# The sharp per-prime carry-word bound (`lem:carry-word`, `k = 1`)

The union-bound file `FirstMomentBound.lean` proves the crude per-prime density
bound `PP_missing_prime_le`, whose right-hand side `((p+1)/2)^D / X` carries an
extra factor of order `p` relative to the sharp bound of the paper: taking `D`
minimal with `p^D ≥ 2X` gives `((p+1)/2)^D / X ≍ p · ρ_p^{d_p}`.

This file proves the **sharp** form (`lem:carry-word` with `k = 1`), the version
that can actually be summed over primes in `lem:prime-mean`.  The mechanism is
the paper's residue-class counting: `p ∤ B n` forces the *first* `m` base-`p`
digits of `n` to lie in `{0,…,⌊(p-1)/2⌋}`, i.e. `n mod p^m` to lie in one of the
`((p+1)/2)^m` admissible residue classes mod `p^m`; and an interval of `X`
consecutive integers meets each class at most `X/p^m + 1` times.  Taking
`p^m ≤ 2X` yields

  `PP_X(p ∤ B) ≤ 3 · ((p+1)/2)^m / p^m = 3 ρ_p^m`.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-
**Interval residue-class count.**  Among the `X` consecutive integers
`n ∈ [X, 2X)`, at most `X/q + 1` are congruent to a fixed residue `r` modulo a
positive modulus `q`.
-/
lemma count_residue_in_block (X q r : ℕ) (hq : 1 ≤ q) :
    ((Finset.Ico X (2 * X)).filter (fun n => n % q = r)).card ≤ X / q + 1 := by
  by_contra h_contra;
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s ⊆ Finset.Ico X (2 * X) ∧ s.card = X / q + 2 ∧ ∀ n ∈ s, n % q = r := by
    obtain ⟨ s, hs ⟩ := Finset.exists_subset_card_eq ( by linarith : X / q + 2 ≤ Finset.card ( Finset.filter ( fun n => n % q = r ) ( Finset.Ico X ( 2 * X ) ) ) );
    exact ⟨ s, Finset.Subset.trans hs.1 ( Finset.filter_subset _ _ ), hs.2, fun n hn => Finset.mem_filter.mp ( hs.1 hn ) |>.2 ⟩;
  have h_distinct : ∀ n ∈ s, ∀ m ∈ s, n ≠ m → |(n - X : ℤ) - (m - X : ℤ)| ≥ q := by
    intros n hn m hm hnm
    have h_diff : (n - m : ℤ) % q = 0 := by
      exact Int.emod_eq_zero_of_dvd ⟨ n / q - m / q, by linarith [ Int.emod_add_mul_ediv n q, Int.emod_add_mul_ediv m q, hs.2.2 n hn, hs.2.2 m hm ] ⟩;
    exact Int.le_of_dvd ( abs_pos.mpr ( sub_ne_zero.mpr ( by simpa [ sub_eq_iff_eq_add ] using hnm ) ) ) ( by simpa [ abs_mul ] using Int.dvd_of_emod_eq_zero h_diff );
  -- Since there are $X/q + 2$ elements in $s$, and each element is at least $q$ apart from the others, the total length of the interval covered by $s$ is at least $ (X/q + 1) * q$.
  have h_total_length : (Finset.image (fun n : ℕ => (n - X : ℤ) / q) s).card ≥ X / q + 2 := by
    rw [ Finset.card_image_of_injOn, hs.2.1 ];
    intros n hn m hm hnm;
    exact Classical.not_not.1 fun h => absurd ( h_distinct n hn m hm h ) ( by cases abs_cases ( ( n : ℤ ) - X - ( m - X ) ) <;> nlinarith [ Int.mul_ediv_add_emod ( n - X ) q, Int.mul_ediv_add_emod ( m - X ) q, Int.emod_nonneg ( n - X ) ( by positivity : ( q : ℤ ) ≠ 0 ), Int.emod_lt_of_pos ( n - X ) ( by positivity : ( q : ℤ ) > 0 ), Int.emod_nonneg ( m - X ) ( by positivity : ( q : ℤ ) ≠ 0 ), Int.emod_lt_of_pos ( m - X ) ( by positivity : ( q : ℤ ) > 0 ) ] );
  have h_total_length : (Finset.image (fun n : ℕ => (n - X : ℤ) / q) s) ⊆ Finset.Ico 0 (X / q + 1) := by
    exact Finset.image_subset_iff.mpr fun n hn => Finset.mem_Ico.mpr ⟨ Int.ediv_nonneg ( sub_nonneg.mpr <| Nat.cast_le.mpr <| Finset.mem_Ico.mp ( hs.1 hn ) |>.1 ) <| Nat.cast_nonneg _, Int.ediv_lt_of_lt_mul ( by positivity ) <| by linarith [ Finset.mem_Ico.mp ( hs.1 hn ) |>.2, Nat.div_add_mod X q, Nat.mod_lt X hq ] ⟩;
  have := Finset.card_le_card h_total_length; simp_all +decide ;
  grind +extAll

/-
**Digit leading stays restricted.**  If every base-`p` digit of `n` is
`< p/2` (i.e. `2 d < p`), then the same holds for `n mod p^m`, whose base-`p`
digits are a leading of those of `n`.
-/
lemma restricted_digits_mod {p : ℕ} (hp : 2 ≤ p) (m n : ℕ)
    (h : ∀ d ∈ Nat.digits p n, 2 * d < p) :
    ∀ d ∈ Nat.digits p (n % p ^ m), 2 * d < p := by
  induction' m with m ih generalizing n <;> simp_all +decide [ Nat.pow_succ'];
  · norm_num [ Nat.mod_one ];
  · by_cases hn : n % ( p * p ^ m ) = 0;
    · aesop;
    · rw [ Nat.digits_def' ];
      · have h_digits : Nat.digits p (n % (p * p ^ m) / p) = Nat.digits p ((n / p) % p ^ m) := by
          rw [ Nat.mod_mul ];
          rw [ Nat.add_mul_div_left _ _ ( by positivity ) ];
          rw [ Nat.div_eq_of_lt ( Nat.mod_lt _ ( by positivity ) ), zero_add ];
        cases n <;> simp_all +decide;
        exact ih _ h.2;
      · linarith;
      · exact Nat.pos_of_ne_zero hn

/-
**The sharp per-prime carry-word bound.**  For a prime `p`, a block
`[X, 2X)` with `X ≥ 1`, and any `m` with `p^m ≤ 2X`, the block probability that
`p ∤ B n` is at most `3 · ((p+1)/2)^m / p^m` (three times `ρ_p^m`).
-/
theorem PP_missing_prime_le_sharp (X : ℕ) (hX : 1 ≤ X) {p : ℕ} (hp : p.Prime)
    (m : ℕ) (hm : p ^ m ≤ 2 * X) :
    PP X {n | ¬ (p ∣ B n)} ≤ 3 * ((((p + 1) / 2) ^ m : ℕ) : ℝ) / ((p ^ m : ℕ) : ℝ) := by
  -- Let $T$ be the set of $n \in [X, 2X)$ such that $p \nmid B(n)$.
  set T := ((Finset.Ico X (2 * X)).filter (fun n => ¬ (p ∣ B n))) with hT_def;
  have h_card_T : T.card ≤ ((p + 1) / 2) ^ m * (X / p ^ m + 1) := by
    have h_card_T : T.card ≤ Finset.sum ((Finset.range (p ^ m)).filter (fun r => ∀ d ∈ Nat.digits p r, 2 * d < p)) (fun r => ((Finset.Ico X (2 * X)).filter (fun n => n % p ^ m = r)).card) := by
      have h_card_T : T ⊆ Finset.biUnion ((Finset.range (p ^ m)).filter (fun r => ∀ d ∈ Nat.digits p r, 2 * d < p)) (fun r => Finset.filter (fun n => n % p ^ m = r) (Finset.Ico X (2 * X))) := by
        intro n hn; simp_all +decide ;
        exact ⟨ Nat.mod_lt _ ( pow_pos hp.pos _ ), restricted_digits_mod hp.two_le m n ( prime_not_dvd_centralBinom_iff_digits hp n |>.1 hn.2 ) ⟩;
      exact le_trans ( Finset.card_le_card h_card_T ) ( Finset.card_biUnion_le );
    refine le_trans h_card_T <| le_trans ( Finset.sum_le_sum fun x hx => show Finset.card _ ≤ X / p ^ m + 1 from ?_ ) ?_;
    · convert count_residue_in_block X ( p ^ m ) x ( Nat.one_le_pow _ _ hp.pos ) using 1;
    · have := restricted_digit_card p hp.two_le m; simp_all +decide [ Finset.sum_const] ;
  -- By definition of $PP$, we have $PP X {n | ¬ p ∣ B n} = T.card / X$.
  have h_PP_def : PP X {n | ¬ p ∣ B n} = (T.card : ℝ) / X := by
    unfold PP;
    rw [ ← Set.ncard_coe_finset ] ; congr ; aesop;
  rw [ h_PP_def, div_le_div_iff₀ ] <;> norm_cast;
  · nlinarith [ Nat.zero_le ( ( ( p + 1 ) / 2 ) ^ m ), Nat.zero_le ( X / p ^ m ), Nat.div_mul_le_self X ( p ^ m ), pow_pos hp.pos m ];
  · exact pow_pos hp.pos _

end Erdos731
end
