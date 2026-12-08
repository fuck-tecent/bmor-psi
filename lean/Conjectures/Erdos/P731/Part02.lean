import Mathlib

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripIncidenceCore ===
section
/-!
# Core estimates for packet incidence and packet energy (`sec:strip`)

Two self-contained analytic building blocks of the moving-base strip variance
theorem (arXiv:2606.29062, `sec:strip`):

* `deriv_lower_bound_int_dist` — the mean-value-theorem separation estimate that
  drives the incidence lemmas (`lem:packet-incidence`, `lem:terminal-incidence`):
  if `|f'| ≥ g > 0` on `[lo, hi]`, then any two points `a, b` there have
  `g · |a − b| ≤ |f a − f b|`.  Applied with the packet profile
  `f(t) = a/t^r + b/t^{r+1}` and the derivative lower bound of
  `packet_deriv_lower`, this converts a small frequency gap into a small gap
  between the contributing primes.

* `dyadic_geom_tail_le` — the dyadic geometric summation bound behind `eq:Tj`:
  for `0 < ε ≤ 1`,
  `∑_{i=0}^m (1 + ε·2^i)⁻¹ ≤ 3 + log₂(1/ε)`,
  i.e. the sum of a dyadically-sampled `(1 + εM)⁻¹` grows only logarithmically in
  `1/ε`.  Since `(1 + εM)^{-R} ≤ (1 + εM)⁻¹` for `R ≥ 1`, this dominates the
  packet-energy tail sums `T_j = ∑_M √(M U_j(M))`.
-/

namespace Erdos731.IncidenceCore

open scoped BigOperators

/-
**Mean-value separation** (core of `lem:packet-incidence`,
`lem:terminal-incidence`).  If `f` is differentiable on `[lo, hi]` with
`|f'(t)| ≥ g` throughout, then for any `a, b ∈ [lo, hi]`,
`g · |a − b| ≤ |f a − f b|`.
-/
theorem deriv_lower_bound_int_dist (f f' : ℝ → ℝ) (lo hi g : ℝ)
    (hderiv : ∀ t ∈ Set.Icc lo hi, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Icc lo hi, g ≤ |f' t|)
    {a b : ℝ} (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) :
    g * |a - b| ≤ |f a - f b| := by
  cases eq_or_ne a b <;> simp_all +decide;
  cases' lt_or_gt_of_ne ‹_› with h h;
  · obtain ⟨c, hc⟩ : ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) := by
      apply_rules [ exists_deriv_eq_slope ];
      · exact continuousOn_of_forall_continuousAt fun x hx => HasDerivAt.continuousAt ( hderiv x ( by linarith [ hx.1 ] ) ( by linarith [ hx.2 ] ) );
      · exact fun x hx => ( hderiv x ( by linarith [ hx.1 ] ) ( by linarith [ hx.2 ] ) |> HasDerivAt.differentiableAt |> DifferentiableAt.differentiableWithinAt );
    have := hbound c ( by linarith [ hc.1.1 ] ) ( by linarith [ hc.1.2 ] ) ; rw [ hderiv c ( by linarith [ hc.1.1 ] ) ( by linarith [ hc.1.2 ] ) |> HasDerivAt.deriv ] at hc ; rw [ eq_div_iff ] at hc <;> cases abs_cases ( a - b ) <;> cases abs_cases ( f a - f b ) <;> cases abs_cases ( f' c ) <;> nlinarith;
  · obtain ⟨c, hc⟩ : ∃ c ∈ Set.Ioo b a, deriv f c = (f a - f b) / (a - b) := by
      have := exists_deriv_eq_slope f h;
      exact this ( continuousOn_of_forall_continuousAt fun x hx => HasDerivAt.continuousAt ( hderiv x ( by linarith [ hx.1 ] ) ( by linarith [ hx.2 ] ) ) ) ( fun x hx => DifferentiableAt.differentiableWithinAt ( hderiv x ( by linarith [ hx.1 ] ) ( by linarith [ hx.2 ] ) |> HasDerivAt.differentiableAt ) );
    have := hbound c ( by linarith [ hc.1.1 ] ) ( by linarith [ hc.1.2 ] ) ; rw [ hderiv c ( by linarith [ hc.1.1 ] ) ( by linarith [ hc.1.2 ] ) |> HasDerivAt.deriv ] at hc ; rw [ eq_div_iff ] at hc <;> cases abs_cases ( a - b ) <;> cases abs_cases ( f a - f b ) <;> cases abs_cases ( f' c ) <;> nlinarith;

/-
**Dyadic geometric tail bound** (core of `eq:Tj`).  For `0 < ε ≤ 1`,
`∑_{i=0}^m (1 + ε·2^i)⁻¹ ≤ 3 + log₂(1/ε)`.
-/
theorem dyadic_geom_tail_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (1 + ε * 2 ^ i)⁻¹ ≤ 3 + Real.logb 2 (1 / ε) := by
  -- For indices $i$ with $2^i > 1 / \epsilon$, bound each term by $ (\epsilon \cdot 2^i)^{-1} = \epsilon^{-1} \cdot 2^{-i}$.
  have h_tail_bound : (∑ i ∈ Finset.Ico (Nat.floor (Real.logb 2 (1 / ε)) + 1) (m + 1), (1 + ε * 2 ^ i)⁻¹) ≤ (ε⁻¹ * 2) / 2 ^ (Nat.floor (Real.logb 2 (1 / ε)) + 1) := by
    -- For indices $i$ with $2^i > 1 / \epsilon$, we have $ (1 + \epsilon \cdot 2^i)^{-1} \leq (\epsilon \cdot 2^i)^{-1} = \epsilon^{-1} \cdot 2^{-i}$.
    have h_tail_bound : ∀ i ≥ Nat.floor (Real.logb 2 (1 / ε)) + 1, (1 + ε * 2 ^ i)⁻¹ ≤ ε⁻¹ * 2⁻¹ ^ i := by
      field_simp;
      intro i hi; ring_nf; norm_num [ hε.ne' ] ;
      norm_num [ mul_assoc, ← mul_pow ];
    refine le_trans ( Finset.sum_le_sum fun i hi => h_tail_bound i <| Finset.mem_Ico.mp hi |>.1 ) ?_;
    rw [ Finset.sum_Ico_eq_sum_range ];
    norm_num [ pow_add, ← Finset.mul_sum _ _ _, ← Finset.sum_mul ] ; ring_nf ; norm_num [ hε.ne' ] ;
    rw [ geom_sum_eq ] <;> ring_nf <;> norm_num [ hε.ne' ];
    positivity;
  -- Combine the bounds for the two parts of the sum.
  have h_combined_bound : (∑ i ∈ Finset.range (m + 1), (1 + ε * 2 ^ i)⁻¹) ≤ (Nat.floor (Real.logb 2 (1 / ε)) + 1) + (ε⁻¹ * 2) / 2 ^ (Nat.floor (Real.logb 2 (1 / ε)) + 1) := by
    by_cases hm : m + 1 ≤ Nat.floor (Real.logb 2 (1 / ε)) + 1;
    · refine' le_trans ( Finset.sum_le_sum fun i hi => inv_le_one_of_one_le₀ <| le_add_of_nonneg_right <| by positivity ) _ ; norm_num;
      norm_num [ Real.logb_div ] at *;
      exact le_add_of_le_of_nonneg ( mod_cast Nat.succ_le_succ hm ) ( by positivity );
    · rw [ ← Finset.sum_range_add_sum_Ico _ ( by linarith : ⌊Real.logb 2 ( 1 / ε ) ⌋₊ + 1 ≤ m + 1 ) ];
      exact add_le_add ( le_trans ( Finset.sum_le_sum fun _ _ => inv_le_one_of_one_le₀ <| by nlinarith [ pow_pos ( zero_lt_two' ℝ ) ‹_› ] ) <| by norm_num ) h_tail_bound;
  -- Simplify the expression for the combined bound further.
  suffices h_combined_bound_simplified' : (ε⁻¹ * 2) / 2 ^ (Nat.floor (Real.logb 2 (1 / ε)) + 1) ≤ 2 by
    linarith [ Nat.floor_le ( show 0 ≤ Real.logb 2 ( 1 / ε ) by exact Real.logb_nonneg ( by norm_num ) ( by rw [ le_div_iff₀ hε ] ; linarith ) ) ];
  rw [ div_le_iff₀ ( by positivity ) ];
  have := Nat.lt_floor_add_one ( Real.logb 2 ( 1 / ε ) ) ; rw [ Real.logb_lt_iff_lt_rpow ] at this <;> norm_cast at * ; norm_num at *;
  · linarith;
  · positivity

/-
**Incidence count from a derivative lower bound** (conclusion of
`lem:packet-incidence` and `lem:terminal-incidence`).  If `f` is differentiable
on `[lo, hi]` with `|f'| ≥ g > 0`, then any finite set `S` of integers in
`[lo, hi]` whose `f`-values all lie within distance `w` of a common target has
`#S ≤ 2w/g + 1`: they occupy an interval of length `≤ 2w/g`.
-/
theorem incidence_count_le (f f' : ℝ → ℝ) (lo hi g w : ℝ) (hg : 0 < g) (hw : 0 ≤ w)
    (hderiv : ∀ t ∈ Set.Icc lo hi, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Icc lo hi, g ≤ |f' t|)
    (target : ℝ) (S : Finset ℤ)
    (hSrange : ∀ p ∈ S, (p : ℝ) ∈ Set.Icc lo hi)
    (hSclose : ∀ p ∈ S, |f (p : ℝ) - target| ≤ w) :
    (S.card : ℝ) ≤ 2 * w / g + 1 := by
  by_cases hS_nonempty : S.Nonempty;
  · -- Let $a := S.min' hS_nonempty$ and $b := S.max' hS_nonempty$.
    set a := S.min' hS_nonempty
    set b := S.max' hS_nonempty;
    -- Key length bound: $ (b : ℝ) - a ≤ 2 * w / g$.
    have h_length_bound : (b : ℝ) - a ≤ 2 * w / g := by
      have h_length_bound : g * |(b : ℝ) - a| ≤ |f b - f a| := by
        apply deriv_lower_bound_int_dist f f' lo hi g hderiv hbound (hSrange b (Finset.max'_mem S hS_nonempty)) (hSrange a (Finset.min'_mem S hS_nonempty));
      rw [ le_div_iff₀' hg ];
      cases abs_cases ( ( b : ℝ ) - a ) <;> cases abs_cases ( f b - f a ) <;> nlinarith [ abs_le.mp ( hSclose b ( Finset.max'_mem _ _ ) ), abs_le.mp ( hSclose a ( Finset.min'_mem _ _ ) ) ];
    -- Since $S \subseteq \text{Finset.Icc } a b$, we have $S.card \leq (\text{Finset.Icc } a b).card$.
    have h_card_le : S.card ≤ (Finset.Icc a b).card := by
      exact Finset.card_le_card fun x hx => Finset.mem_Icc.mpr ⟨ Finset.min'_le _ _ hx, Finset.le_max' _ _ hx ⟩;
    norm_num at *;
    linarith [ show ( S.card : ℝ ) ≤ ( b + 1 - a ).toNat by exact_mod_cast h_card_le, show ( b + 1 - a : ℝ ) ≤ 2 * w / g + 1 by linarith, show ( Int.toNat ( b + 1 - a ) : ℝ ) ≤ b + 1 - a by exact_mod_cast Int.toNat_of_nonneg ( by linarith [ show ( a : ℤ ) ≤ b by exact_mod_cast Finset.min'_le _ _ ( Finset.max'_mem _ hS_nonempty ) ] ) |> le_of_eq ];
  · rw [ Finset.not_nonempty_iff_eq_empty.mp hS_nonempty ] ; norm_num ; positivity

/-- **Power-weight dyadic tail bound** (the form used for `T_j = ∑_M √(M·U_j(M))`).
For `0 < ε ≤ 1` and any exponent `R ≥ 1`, since `(1 + ε·2^i)^{-R} ≤ (1 + ε·2^i)⁻¹`,
the packet-energy tail sum still grows only logarithmically:
`∑_{i=0}^m ((1 + ε·2^i)^R)⁻¹ ≤ 3 + log₂(1/ε)`. -/
theorem dyadic_geom_pow_tail_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (R : ℕ) (hR : 1 ≤ R)
    (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), ((1 + ε * 2 ^ i) ^ R)⁻¹ ≤ 3 + Real.logb 2 (1 / ε) := by
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (dyadic_geom_tail_le ε hε hε1 m)
  have hx : (0 : ℝ) < 1 + ε * 2 ^ i := by positivity
  have hx1 : (1 : ℝ) ≤ 1 + ε * 2 ^ i := by nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) i]
  have hle : 1 + ε * 2 ^ i ≤ (1 + ε * 2 ^ i) ^ R := by
    calc (1 : ℝ) + ε * 2 ^ i = (1 + ε * 2 ^ i) ^ 1 := (pow_one _).symm
      _ ≤ (1 + ε * 2 ^ i) ^ R := pow_le_pow_right₀ hx1 hR
  gcongr

/-
**Derivative of the two-term packet profile** (`lem:packet-incidence`).
The packet profile `f(t) = a/t^r + b/t^{r+1}` has derivative
`f'(t) = -(r·a/t^{r+1} + (r+1)·b/t^{r+2})` at every `t ≠ 0`.  Together with
`packet_deriv_lower` (a lower bound on `|f'|`) this feeds `incidence_count_le`
to count the primes contributing to one `X⁻¹`-arc.
-/
theorem packet_hasDerivAt (a b : ℝ) (r : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => a / s ^ r + b / s ^ (r + 1))
      (-((r : ℝ) * a / t ^ (r + 1) + ((r : ℝ) + 1) * b / t ^ (r + 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ => a / s ^ r) (-((r : ℝ) * a / t ^ (r + 1))) t := by
    have hd := ((hasDerivAt_pow r t).inv (pow_ne_zero r ht)).const_mul a
    refine hd.congr_deriv ?_
    cases r with
    | zero => simp
    | succ k => simp; field_simp; ring
  have h2 : HasDerivAt (fun s : ℝ => b / s ^ (r + 1)) (-(((r : ℝ) + 1) * b / t ^ (r + 2))) t := by
    have hd := ((hasDerivAt_pow (r + 1) t).inv (pow_ne_zero (r + 1) ht)).const_mul b
    refine hd.congr_deriv ?_
    simp; field_simp; ring
  convert h1.add h2 using 1
  ring

end Erdos731.IncidenceCore
end

-- === Erdos731.StripMinorantScale ===
section
/-!
# The smooth-minorant scale `A_d` (`eq:Ad`, `sec:smoothing`)

In the construction of the positive smooth minorants `φ_j` of the moving-base
strip variance theorem (arXiv:2606.29062, `sec:smoothing`), one fixes an absolute
`0 < η ≤ 10⁻²` and sets

  `ε_j = η / (100 (j+1)²)`,  `a_j = ∫₀¹ φ_j = 1/2 − 4 ε_j`,

and defines the base scale of the product minorant `w_p = ∏_{j=1}^d φ_j(·/p^j)` as

  `A_d = ∏_{j=1}^d a_j`.

This file formalizes the two-sided scale bound `eq:Ad`:

  `C_η · 2^{-d} ≤ A_d ≤ 2^{-d}`

for an absolute constant `C_η > 0` independent of `d`.  The upper bound is
immediate from `a_j ≤ 1/2`; the lower bound uses `∑_j ε_j < ∞`
(via the telescoping bound `1/(j+1)² ≤ 1/j − 1/(j+1)`) together with the
Weierstrass product inequality `∏(1 − x_j) ≥ 1 − ∑ x_j`.
-/

namespace Erdos731.StripMinorant

open scoped BigOperators

/-- The smoothing scale `ε_j = η / (100 (j+1)²)`. -/
noncomputable def epsj (eta : ℝ) (j : ℕ) : ℝ := eta / (100 * ((j : ℝ) + 1) ^ 2)

/-- The single-factor mass `a_j = 1/2 − 4 ε_j = ∫₀¹ φ_j`. -/
noncomputable def aj (eta : ℝ) (j : ℕ) : ℝ := 1 / 2 - 4 * epsj eta j

/-- The base scale `A_d = ∏_{j=1}^d a_j`. -/
noncomputable def Ad (eta : ℝ) (d : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 d, aj eta j

/-- `ε_j ≥ 0` for `η ≥ 0`. -/
lemma epsj_nonneg {eta : ℝ} (h : 0 ≤ eta) (j : ℕ) : 0 ≤ epsj eta j := by
  unfold epsj; positivity

/-- Each factor is at most `1/2`. -/
lemma aj_le_half {eta : ℝ} (h : 0 ≤ eta) (j : ℕ) : aj eta j ≤ 1 / 2 := by
  unfold aj
  have := epsj_nonneg h j
  linarith

/-
Each factor is nonnegative when `0 ≤ η ≤ 1/100`.
-/
lemma aj_nonneg {eta : ℝ} (_h0 : 0 ≤ eta) (h1 : eta ≤ 1 / 100) (j : ℕ) :
    0 ≤ aj eta j := by
  exact sub_nonneg_of_le ( by rw [ epsj ] ; rw [ mul_div, div_le_div_iff₀ ] <;> nlinarith [ show ( j : ℝ ) ^ 2 + j + 1 ≥ 1 by nlinarith ] )

/-
**Telescoping bound for the smoothing weights.**
`∑_{j=1}^d 1/(j+1)² ≤ 1`.
-/
lemma sum_inv_sq_le_one (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 1 := by
  -- For each $j \geq 1$, $1/((j:ℝ)+1)^2 \leq 1/(j:ℝ) - 1/((j:ℝ)+1)$ because the RHS equals $1/((j:ℝ)*((j:ℝ)+1))$ and $ (j:ℝ)*((j:ℝ)+1) \leq ((j:ℝ)+1)^2$. Therefore, $\sum_{j=1}^d 1/((j:ℝ)+1)^2 \leq \sum_{j=1}^d (1/(j:ℝ) - 1/((j:ℝ)+1))$.
  have h_bound : ∑ j ∈ Finset.Icc 1 d, (1 / ((j : ℝ) + 1) ^ 2) ≤ ∑ j ∈ Finset.Icc 1 d, (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
    exact Finset.sum_le_sum fun i hi => by rw [ div_sub_div, div_le_div_iff₀ ] <;> ring_nf <;> norm_cast <;> nlinarith [ Finset.mem_Icc.mp hi ] ;
  -- The sum $\sum_{j=1}^d (1/(j:ℝ) - 1/((j:ℝ)+1))$ telescopes to $1 - 1/((d:ℝ)+1)$.
  have h_telescope : ∑ j ∈ Finset.Icc 1 d, (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) = 1 - 1 / ((d : ℝ) + 1) := by
    exact Nat.recOn d ( by norm_num ) fun n ih => by norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at * ; linarith;
  exact h_bound.trans <| h_telescope ▸ sub_le_self _ <| by positivity;

/-
**Total smoothing mass is small.** `∑_{j=1}^d 8 ε_j ≤ 8 η / 100`.
-/
lemma sum_eps_le {eta : ℝ} (_h0 : 0 ≤ eta) (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, 8 * epsj eta j ≤ 8 * eta / 100 := by
  convert mul_le_mul_of_nonneg_left ( sum_inv_sq_le_one d ) ( show 0 ≤ ( 8 *eta ) / 100 by positivity ) using 1 ; ring_nf!;
  · rw [ Finset.mul_sum _ _ _ ] ; rw [ Finset.sum_mul ] ; congr ; ext ; unfold epsj ; ring_nf;
    grind;
  · ring

/-
**The two-sided scale bound `eq:Ad`.**
There is an absolute constant `C_η > 0`, independent of `d`, with
`C_η · (1/2)^d ≤ A_d ≤ (1/2)^d` for every `d`.
-/
theorem Ad_bounds {eta : ℝ} (h0 : 0 < eta) (h1 : eta ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      C * (1 / 2) ^ d ≤ Ad eta d ∧ Ad eta d ≤ (1 / 2) ^ d := by
  refine' ⟨ 1 - 8 * eta / 100, _, _ ⟩;
  · linarith;
  · intro d
    have h_prod : Ad eta d = (1 / 2) ^ d * ∏ j ∈ Finset.Icc 1 d, (1 - 8 * epsj eta j) := by
      convert Finset.prod_mul_distrib ( f := fun _ => 1 / 2 ) ( g := fun j => 1 - 8 * epsj eta j ) using 1 ; norm_num [ Ad, aj ];
      exacts [ Finset.prod_congr rfl fun _ _ => by ring, by rw [ Finset.prod_const, Finset.card_eq_sum_ones ] ; norm_num ]
    generalize_proofs at *; (
    -- By the Weierstrass product inequality, we have $\prod_{j=1}^d (1 - 8 \epsilon_j) \geq 1 - \sum_{j=1}^d 8 \epsilon_j$.
    have h_weierstrass : ∏ j ∈ Finset.Icc 1 d, (1 - 8 * epsj eta j) ≥ 1 - ∑ j ∈ Finset.Icc 1 d, 8 * epsj eta j := by
      have h_weierstrass : ∀ {s : Finset ℕ} {x : ℕ → ℝ}, (∀ j ∈ s, 0 ≤ x j ∧ x j ≤ 1) → ∏ j ∈ s, (1 - x j) ≥ 1 - ∑ j ∈ s, x j := by
        intros s x hx; induction s using Finset.induction <;> norm_num at *;
        rw [ Finset.prod_insert ‹_›, Finset.sum_insert ‹_› ] ; nlinarith [ ‹ ( ∀ j ∈ _, 0 ≤ x j ∧ x j ≤ 1 ) → 1 ≤ ∏ j ∈ _, ( 1 - x j ) + ∑ j ∈ _, x j › hx.2, hx.1.1, hx.1.2, show ∏ j ∈ ‹Finset ℕ›, ( 1 - x j ) ≤ 1 from Finset.prod_le_one₀ ( fun _ _ => sub_nonneg.2 <| hx.2 _ ‹_› |>.2 ) fun _ _ => sub_le_self _ <| hx.2 _ ‹_› |>.1 ] ;
      generalize_proofs at *; (
      exact h_weierstrass fun j hj => ⟨ mul_nonneg ( by norm_num ) ( epsj_nonneg h0.le j ), by unfold epsj; rw [ mul_div, div_le_iff₀ ] <;> nlinarith [ show ( j : ℝ ) ≥ 1 by norm_cast; linarith [ Finset.mem_Icc.mp hj ] ] ⟩ ;)
    generalize_proofs at *; (
    constructor <;> nlinarith [ pow_pos ( by norm_num : ( 0 : ℝ ) < 1 / 2 ) d, sum_eps_le h0.le d, show ∏ j ∈ Finset.Icc 1 d, ( 1 - 8 * epsj eta j ) ≤ 1 from Finset.prod_le_one₀ ( fun _ _ => sub_nonneg.mpr <| by rw [ epsj ] ; rw [ mul_div, div_le_iff₀ ] <;> nlinarith [ show ( ↑‹ℕ› : ℝ ) ≥ 1 by norm_cast; linarith [ Finset.mem_Icc.mp ‹_› ] ] ) fun _ _ => sub_le_self _ <| by rw [ epsj ] ; positivity ]))

/-
**`A_d` is positive.**  Immediate from the lower bound of `Ad_bounds`.
-/
theorem Ad_pos {eta : ℝ} (h0 : 0 < eta) (h1 : eta ≤ 1 / 100) (d : ℕ) :
    0 < Ad eta d := by
  obtain ⟨ C, hC0, hC ⟩ := Ad_bounds h0 h1;
  exact lt_of_lt_of_le ( by positivity ) ( hC d |>.1 )

/-
**The logarithmic scale of `A_d`** (`log A_d = -c d + O(1)`, `eq:strip-scale-consequences`).
With `c = log 2`, there is an absolute constant `C₀` (independent of `d`) with
`-(log 2)·d + C₀ ≤ log A_d ≤ -(log 2)·d` for all `d`.
-/
theorem log_Ad_bounds {eta : ℝ} (h0 : 0 < eta) (h1 : eta ≤ 1 / 100) :
    ∃ C₀ : ℝ, ∀ d : ℕ,
      -(Real.log 2 * d) + C₀ ≤ Real.log (Ad eta d) ∧
      Real.log (Ad eta d) ≤ -(Real.log 2 * d) := by
  -- Apply the bounds from `Ad_bounds`.
  obtain ⟨C, hC_pos, hC⟩ := Ad_bounds h0 h1;
  refine' ⟨ Real.log C, fun d => _ ⟩;
  have := hC d;
  constructor;
  · convert Real.log_le_log ( by positivity ) this.1 using 1 ; norm_num [ Real.log_mul, hC_pos.ne', Real.log_div ] ; ring;
  · exact le_trans ( Real.log_le_log ( Ad_pos h0 h1 d ) this.2 ) ( by norm_num [ Real.log_rpow, Real.log_div ] ; ring_nf; norm_num )

end Erdos731.StripMinorant
end

-- === Erdos731.StripPacketGeometry ===
section
/-!
# Packet frequency geometry (`lem:canonical-lifts`, `eq:packet-center`)

In the moving-base strip variance theorem (arXiv:2606.29062, `sec:strip`), the
truncated minorant `W_p` has Fourier frequencies

  `θ_{p,𝐦} = ∑_{j=1}^d m_j / p^j,   |m_j| ≤ K.`

Two elementary geometric facts about these frequencies drive the packet
decomposition and incidence analysis:

* **Canonical-lift bound** (`lem:canonical-lifts`): every frequency satisfies
  `|θ_{p,𝐦}| ≤ K/(p−1)`, so for `p ≥ P₋` with `K/P₋ → 0` all frequencies lie in a
  tiny neighbourhood of `0` (inside `(−1/8,1/8)`), where circular distance equals
  ordinary real distance.

* **Packet-center expansion** (`eq:packet-center`): when the leading nonzero
  coordinates are `m_r = a`, `m_{r+1} = b` (and `m_1=⋯=m_{r-1}=0`),
  `|θ_{p,𝐦} − (a/p^r + b/p^{r+1})| ≤ 2K/p^{r+2}`, because the remaining tail is a
  geometric series.

Both are proved here over the reals with `p` a real base `> 1`.
-/

namespace Erdos731.PacketGeometry

open scoped BigOperators

/-
**Canonical-lift bound** (`lem:canonical-lifts`).  If `p > 1` and every
coefficient satisfies `|m j| ≤ K`, then the frequency
`θ = ∑_{j=1}^d m j / p^j` satisfies `|θ| ≤ K/(p−1)`.
-/
theorem theta_abs_le (p K : ℝ) (hp : 1 < p) (hK : 0 ≤ K) (d : ℕ) (m : ℕ → ℝ)
    (hm : ∀ j, |m j| ≤ K) :
    |∑ j ∈ Finset.Icc 1 d, m j / p ^ j| ≤ K / (p - 1) := by
  -- Prove that the sum of $p^{-j}$ is bounded above by $\frac{1}{p-1}$.
  have sum_bound : ∑ j ∈ Finset.Icc 1 d, (1 / p : ℝ) ^ j ≤ 1 / (p - 1) := by
    erw [ geom_sum_Ico ] <;> norm_num;
    · rw [ div_le_iff_of_neg ] <;> nlinarith [ inv_pos.mpr ( by positivity : 0 < p ), inv_pos.mpr ( by positivity : 0 < p ^ ( d + 1 ) ), mul_inv_cancel₀ ( by positivity : p ≠ 0 ), mul_inv_cancel₀ ( by positivity : p ^ ( d + 1 ) ≠ 0 ), mul_inv_cancel₀ ( by linarith : ( p - 1 ) ≠ 0 ), pow_le_pow_right₀ hp.le ( by linarith : d + 1 ≥ 1 ) ];
    · linarith;
  refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) _;
  simp only [abs_div, abs_of_pos (pow_pos (zero_lt_one.trans hp) _)] at sum_bound ⊢
  have hp_nonneg : 0 ≤ p := zero_le_one.trans hp.le
  refine le_trans (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (hm i) (pow_nonneg hp_nonneg i)) ?_
  simpa [div_eq_mul_inv, one_div, Finset.mul_sum] using mul_le_mul_of_nonneg_left sum_bound hK

/-
**Packet-center expansion** (`eq:packet-center`).  Suppose `p > 1`,
`|m j| ≤ K` for all `j`, the lower coordinates vanish (`m j = 0` for
`1 ≤ j < r`), and `r + 1 ≤ d`.  Then the frequency
`θ = ∑_{j=1}^d m j / p^j` differs from its two-term center
`m r / p^r + m (r+1) / p^{r+1}` by at most `2K/p^{r+2}`:
`|θ − (m r/p^r + m (r+1)/p^{r+1})| ≤ 2K/p^{r+2}`.
-/
theorem theta_packet_center (p K : ℝ) (hp : 2 ≤ p) (hK : 0 ≤ K) (d r : ℕ)
    (hr : 1 ≤ r) (hrd : r + 1 ≤ d) (m : ℕ → ℝ) (hm : ∀ j, |m j| ≤ K)
    (hlow : ∀ j, 1 ≤ j → j < r → m j = 0) :
    |(∑ j ∈ Finset.Icc 1 d, m j / p ^ j)
        - (m r / p ^ r + m (r + 1) / p ^ (r + 1))| ≤ 2 * K / p ^ (r + 2) := by
  -- We can split the sum into three parts: the sum from 1 to r-1, the term for j=r, and the term for j=r+1.
  have h_split : ∑ j ∈ Finset.Icc 1 d, m j / p ^ j = (∑ j ∈ Finset.Icc 1 (r - 1), m j / p ^ j) + (m r / p ^ r) + (m (r + 1) / p ^ (r + 1)) + (∑ j ∈ Finset.Icc (r + 2) d, m j / p ^ j) := by
    erw [ Finset.sum_Ico_eq_sub _ _, Finset.sum_Ico_eq_sub _ _, Finset.sum_Ico_eq_sub _ _ ] <;> norm_num [ Finset.sum_range_succ ];
    · cases r <;> simp_all +decide [ Finset.sum_range_succ ] ; ring;
    · linarith;
  -- Since $m j = 0$ for $1 \leq j < r$, the first sum is zero.
  have h_first_sum : ∑ j ∈ Finset.Icc 1 (r - 1), m j / p ^ j = 0 := by
    exact Finset.sum_eq_zero fun x hx => by rw [ hlow x ( Finset.mem_Icc.mp hx |>.1 ) ( lt_of_le_of_lt ( Finset.mem_Icc.mp hx |>.2 ) ( Nat.pred_lt ( ne_bot_of_gt hr ) ) ) ] ; ring;
  -- The remaining sum is bounded by the geometric series $\sum_{j=r+2}^\infty \frac{K}{p^j}$.
  have h_geo_series : abs (∑ j ∈ Finset.Icc (r + 2) d, m j / p ^ j) ≤ K * (∑ j ∈ Finset.Icc (r + 2) d, (1 / p) ^ j) := by
    have hp0 : 0 ≤ p := by linarith
    rw [Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_div, abs_of_nonneg (pow_nonneg hp0 i), div_eq_mul_inv, one_div, inv_pow]
    exact mul_le_mul_of_nonneg_right (hm i) (inv_nonneg.mpr (pow_nonneg hp0 i))
  -- The geometric series $\sum_{j=r+2}^\infty \frac{1}{p^j}$ sums to $\frac{1}{p^{r+2}} \cdot \frac{1}{1 - 1/p} = \frac{1}{p^{r+2}} \cdot \frac{p}{p-1} = \frac{1}{p^{r+1}(p-1)}$.
  have h_geo_series_sum : ∑ j ∈ Finset.Icc (r + 2) d, (1 / p) ^ j ≤ (1 / p) ^ (r + 2) * (p / (p - 1)) := by
    erw [ geom_sum_Ico ];
    · field_simp;
      rw [ ← neg_div_neg_eq ] ; ring_nf ; norm_num;
      exact mul_nonneg ( mul_nonneg ( inv_nonneg.2 ( by positivity ) ) ( inv_nonneg.2 ( by positivity ) ) ) ( inv_nonneg.2 ( by linarith ) );
    · grind;
    · linarith;
  -- Since $p \geq 2$, we have $\frac{p}{p-1} \leq 2$.
  have h_frac_le_two : p / (p - 1) ≤ 2 := by
    rw [ div_le_iff₀ ] <;> linarith;
  simp_all +decide [ div_eq_mul_inv ];
  exact h_geo_series.trans ( by nlinarith [ show 0 ≤ K * ( p ^ ( r + 2 ) ) ⁻¹ by positivity ] )

/-
**Packet derivative lower bound** (`eq:derivative-lower`).
For the two-term profile `f(t) = a/t^r + b/t^{r+1}` the derivative magnitude
`|f'(t)| = |r·a/t^{r+1} + (r+1)·b/t^{r+2}|` is bounded below on `[P₋, P₊]`.
Assuming `|a| ≥ 1`, `P₋ > 0`, `P₋ ≤ t ≤ P₊`, and the smallness condition
`(r+1)|b| ≤ ½ r |a| P₋` (which holds because `|b| ≤ K` and `K/P₋ → 0`), one has
`|r·a/t^{r+1} + (r+1)·b/t^{r+2}| ≥ r|a|P₋ / (2 P₊^{r+2})`.
This is the derivative lower bound driving the mean-value-theorem incidence
argument (`lem:packet-incidence`).
-/
theorem packet_deriv_lower (a b Pm Pp t : ℝ) (r : ℕ) (hr : 1 ≤ r)
    (ha : 1 ≤ |a|) (hPm : 0 < Pm) (ht1 : Pm ≤ t) (ht2 : t ≤ Pp)
    (hb : ((r : ℝ) + 1) * |b| ≤ (1 / 2) * r * |a| * Pm) :
    (r : ℝ) * |a| * Pm / (2 * Pp ^ (r + 2))
      ≤ |(r : ℝ) * a / t ^ (r + 1) + ((r : ℝ) + 1) * b / t ^ (r + 2)| := by
  -- Combine the terms over a common denominator:
  have h_common_denom : |(r * a / t ^ (r + 1) + (r + 1) * b / t ^ (r + 2))| = |(r * a * t + (r + 1) * b) / t ^ (r + 2)| := by
    grind;
  -- Lower bound the numerator: |r*a*t + (r+1)*b| ≥ r*|a|*t - (r+1)*|b|
  have h_num_bound : |r * a * t + (r + 1) * b| ≥ r * |a| * t - (r + 1) * |b| := by
    cases abs_cases a <;> cases abs_cases b <;> cases abs_cases ( r * a * t + ( r + 1 ) * b ) <;> nlinarith [ show ( r : ℝ ) ≥ 1 by norm_cast, show ( 0 : ℝ ) ≤ r * t by exact mul_nonneg ( Nat.cast_nonneg _ ) ( by linarith ) ];
  -- Substitute the bounds into the inequality:
  have h_subst_bounds : |(r * a * t + (r + 1) * b) / t ^ (r + 2)| ≥ (1 / 2) * r * |a| * Pm / Pp ^ (r + 2) := by
    rw [ abs_div, abs_of_nonneg ( by exact pow_nonneg ( by linarith ) _ : ( 0 : ℝ ) ≤ t ^ ( r + 2 ) ) ];
    gcongr;
    · exact pow_pos ( by linarith ) _;
    · nlinarith [ show ( r : ℝ ) ≥ 1 by norm_cast, show ( |a| : ℝ ) ≥ 1 by norm_cast, show ( t : ℝ ) ≥ Pm by linarith, show ( Pm : ℝ ) > 0 by positivity, mul_le_mul_of_nonneg_left ht1 ( show ( 0 : ℝ ) ≤ r * |a| by positivity ) ];
    · linarith;
  convert h_subst_bounds.le using 1 ; ring

end Erdos731.PacketGeometry
end

-- === Erdos731.StripParameters ===
section
/-!
# Strip parameter asymptotics (`eq:Ppm`, `lem:strip-prime-count`)

In the moving-base strip variance theorem (arXiv:2606.29062, `sec:strip`), the
strip endpoints are

  `P₊ = exp(L/(d+α))`,  `P₋ = exp(L/(d+β))`,

with `d ≈ √(L/c)` (the saddle relation `L ≈ c d²`).  The prime count in the strip
`𝒫_d = (P₋, P₊]` (`lem:strip-prime-count`) begins with the elementary
observation

  `log(P₊/P₋) = L(β−α)/((d+α)(d+β)) → c(β−α)`,

so that `P₋/P₊ → 2^{−(β−α)}` (since `c = log 2`).  This file formalizes exactly
those two facts: the exact algebraic identity for `log(P₊/P₋)` and its limit
under the saddle relation, plus the consequent limit of `P₋/P₊`.
-/

namespace Erdos731.StripParameters

open scoped BigOperators
open Filter Topology

/-- The upper strip endpoint `P₊ = exp(L/(d+α))`. -/
noncomputable def Pplus (L d α : ℝ) : ℝ := Real.exp (L / (d + α))

/-- The lower strip endpoint `P₋ = exp(L/(d+β))`. -/
noncomputable def Pminus (L d β : ℝ) : ℝ := Real.exp (L / (d + β))

/-- **Exact log-ratio identity.**  For `d + α ≠ 0` and `d + β ≠ 0`,
`log(P₊/P₋) = L/(d+α) − L/(d+β) = L(β−α)/((d+α)(d+β))`. -/
lemma log_Pplus_div_Pminus (L d α β : ℝ) (hα : d + α ≠ 0) (hβ : d + β ≠ 0) :
    Real.log (Pplus L d α / Pminus L d β)
      = L * (β - α) / ((d + α) * (d + β)) := by
  unfold Pplus Pminus
  rw [← Real.exp_sub, Real.log_exp]
  field_simp
  ring

/-
**The strip log-ratio limit.**  Under the saddle relation `L = c d²`, as the
saddle scale `d → ∞`,
`log(P₊/P₋) = c d² (β−α)/((d+α)(d+β)) → c(β−α)`.
-/
lemma strip_log_ratio_tendsto (c α β : ℝ) :
    Filter.Tendsto (fun d : ℝ => (c * d ^ 2) * (β - α) / ((d + α) * (d + β)))
      Filter.atTop (nhds (c * (β - α))) := by
  -- Divide numerator and denominator by $d^2$.
  suffices h_div : Filter.Tendsto (fun d => c * (β - α) / ((1 + α / d) * (1 + β / d))) Filter.atTop (nhds (c * (β - α))) by
    refine h_div.congr' ?_;
    filter_upwards [ Filter.eventually_gt_atTop 0 ] with d hd;
    field_simp
  have ht1 : Filter.Tendsto (fun d : ℝ => 1 + α / d) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  have ht2 : Filter.Tendsto (fun d : ℝ => 1 + β / d) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  have ht := (tendsto_const_nhds (x := c * (β - α))).div (ht1.mul ht2) (by norm_num)
  convert ht using 2
  norm_num

/-
**The strip endpoint-ratio limit.**  Under the saddle relation `L = c d²`
with `c = log 2`, `P₋/P₊ → 2^{−(β−α)}` as `d → ∞`.
-/
lemma strip_ratio_tendsto (α β : ℝ) :
    Filter.Tendsto
      (fun d : ℝ =>
        Pminus (Real.log 2 * d ^ 2) d β / Pplus (Real.log 2 * d ^ 2) d α)
      Filter.atTop (nhds ((2 : ℝ) ^ (-(β - α)))) := by
  convert Filter.Tendsto.congr' _ ( Real.continuous_exp.continuousAt.tendsto.comp ( ( Filter.Tendsto.neg <| strip_log_ratio_tendsto ( Real.log 2 ) α β ) ) ) using 1;
  · rw [ Real.rpow_def_of_pos ( by positivity ), mul_comm ];
    ring_nf;
  · filter_upwards [ Filter.eventually_gt_atTop ( |α| + |β| ) ] with d hd;
    unfold Pplus Pminus; rw [ ← Real.exp_sub ] ; ring_nf;
    grind

/-- **Parameter-ledger prime-power lower bound** (`prop:parameter-ledger`).
For a strip prime `p` with `log p ≥ L/(d+β)` (i.e. `p > P₋`) and `d + β > 0`,
`0 ≤ d + 1`, once the boundary factor satisfies `log 2 ≤ (1−β)L/(d+β)`, we have
`L + log 2 ≤ (d+1) log p`.  With `L = log(2X)` this is `p^{d+1} > 4X`, the fact
that every Kummer condition above level `d` is automatic on the dyadic block. -/
lemma strip_prime_pow_lower (L d p β : ℝ) (hdβ : 0 < d + β) (hd1 : 0 ≤ d + 1)
    (hp : L / (d + β) ≤ Real.log p)
    (hbig : Real.log 2 ≤ (1 - β) * L / (d + β)) :
    L + Real.log 2 ≤ (d + 1) * Real.log p := by
  have hmul : (d + 1) * (L / (d + β)) ≤ (d + 1) * Real.log p :=
    mul_le_mul_of_nonneg_left hp hd1
  have hid : (d + 1) * (L / (d + β)) = L + (1 - β) * L / (d + β) := by
    field_simp; ring
  rw [hid] at hmul
  linarith

end Erdos731.StripParameters
end
