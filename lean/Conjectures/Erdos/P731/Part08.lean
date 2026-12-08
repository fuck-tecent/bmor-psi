import Mathlib
import Conjectures.Erdos.P731.Part00
import Conjectures.Erdos.P731.Part01
import Conjectures.Erdos.P731.Part02

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.LargeSieveMV ===
section
/-!
# The additive large sieve for δ-spaced points (Montgomery–Vaughan form)

Building on the general dual/row-sum form of the additive large sieve
(`Erdos731.LargeSieve.largeSieve_spacing`), this file specializes to
**δ-spaced points** and proves an unconditional additive large sieve
inequality

`∑_{M<n≤M+N} |∑_r c_r e(n θ_r)|² ≤ (N + δ⁻¹(log δ⁻¹ + 4)) · ∑_r |c_r|²`

for points whose pairwise nearest-integer distance is at least `δ`.

The main results are:

* `nid_eq_min_fract` — `‖x‖ = min(⟨x⟩, 1-⟨x⟩)` (nearest-integer distance via
  the fractional part).
* `delta_sep_count` — the geometric counting bound: at most `2t/δ + 2` of the
  δ-spaced points lie within nearest-integer distance `t` of a fixed point.
* `spacing_sum_le` — the resulting bound on the kernel row-sum
  `∑_{s≠r} 1/(2‖θ_r-θ_s‖) ≤ δ⁻¹(log δ⁻¹ + 4)`.
* `largeSieve_MV` — the δ-spaced additive large sieve inequality itself.

The constant carries a `log δ⁻¹` loss relative to the sharp Montgomery–Vaughan
constant `δ⁻¹` (whose optimality requires the Beurling–Selberg extremal
majorant); the `δ⁻¹`-order (independent of the number of points) is what makes
this the genuine large sieve.
-/

namespace Erdos731.LargeSieve

open scoped BigOperators
open Real Complex

/-- The nearest-integer distance expressed via the fractional part. -/
lemma nid_eq_min_fract (x : ℝ) : nid x = min (Int.fract x) (1 - Int.fract x) := by
  unfold nid
  rw [abs_sub_round_eq_min]

/-
**Geometric counting bound.** For δ-spaced points `θ` (pairwise
nearest-integer distance `≥ δ`) and `0 ≤ t ≤ 1/2`, at most `2t/δ + 2` of the
points `s ≠ r` satisfy `‖θ_r - θ_s‖ ≤ t`.
-/
lemma delta_sep_count (δ : ℝ) (hδ : 0 < δ) (R : ℕ) (θ : Fin R → ℝ)
    (hsp : ∀ r s, r ≠ s → δ ≤ nid (θ r - θ s)) (r : Fin R) (t : ℝ)
    (ht : 0 ≤ t) :
    (((Finset.univ.erase r).filter (fun s => nid (θ r - θ s) ≤ t)).card : ℝ)
      ≤ 2 * t / δ + 2 := by
  by_cases h_nontrivial : ∃ s : Fin R, s ≠ r ∧ nid (θ r - θ s) ≤ t;
  · -- Define the map `φ s := ⌊ ν s / δ ⌋ : ℤ`. Since `-t ≤ ν s ≤ t` and `δ > 0`, we have `-t/δ ≤ ν s / δ ≤ t/δ`, so `φ s ∈ Finset.Icc ⌊-t/δ⌋ ⌊t/δ⌋`.
    obtain ⟨s₀, hs₀_ne_r, hs₀_le_t⟩ : ∃ s₀ : Fin R, s₀ ≠ r ∧ nid (θ r - θ s₀) ≤ t := h_nontrivial
    set ν := fun s : Fin R => θ r - θ s - round (θ r - θ s)
    set φ := fun s : Fin R => ⌊ν s / δ⌋
    have h_φ_bounds : ∀ s ∈ Finset.univ.erase r, nid (θ r - θ s) ≤ t → φ s ∈ Finset.Icc ⌊-t / δ⌋ ⌊t / δ⌋ := by
      intros s hs hs_le_t
      have h_ν_bounds : -t ≤ ν s ∧ ν s ≤ t := by
        exact abs_le.mp ( le_trans ( by aesop ) hs_le_t );
      exact Finset.mem_Icc.mpr ⟨ Int.floor_mono <| by rw [ div_le_div_iff_of_pos_right hδ ] ; linarith, Int.floor_mono <| by rw [ div_le_div_iff_of_pos_right hδ ] ; linarith ⟩;
    -- The map `φ` is injective on the filtered set.
    have h_φ_inj : ∀ s s' : Fin R, s ≠ s' → s ≠ r → s' ≠ r → nid (θ r - θ s) ≤ t → nid (θ r - θ s') ≤ t → φ s ≠ φ s' := by
      intros s s' hs_ne_s' hs_ne_r hs'_ne_r hs_le_t hs'_le_t hφ_eq
      have h_diff : |ν s - ν s'| < δ := by
        rw [ Int.floor_eq_iff ] at hφ_eq;
        rw [ le_div_iff₀, div_lt_iff₀ ] at hφ_eq <;> try linarith;
        rw [ abs_lt ] ; constructor <;> nlinarith [ show ( φ s' : ℝ ) = ⌊ν s' / δ⌋ from rfl, Int.floor_le ( ν s' / δ ), Int.lt_floor_add_one ( ν s' / δ ), mul_div_cancel₀ ( ν s' ) hδ.ne' ] ;
      have h_diff_nid : nid (θ s - θ s') = nid (ν s' - ν s) := by
        have h_shift : ν s' - ν s =
            (θ s - θ s') + ((round (θ r - θ s) - round (θ r - θ s') : ℤ) : ℝ) := by
          dsimp only [ν]
          push_cast
          ring
        unfold nid
        rw [h_shift, round_add_intCast, Int.cast_add]
        congr 1
        ring
      have h_diff_nid_le : nid (ν s' - ν s) ≤ |ν s' - ν s| := by
        exact round_le ( ν s' - ν s ) 0 |> le_trans <| by norm_num;
      exact absurd ( hsp s s' hs_ne_s' ) ( by linarith [ abs_sub_comm ( ν s ) ( ν s' ) ] );
    -- Therefore, `card(filter) ≤ card (Finset.Icc ⌊-t/δ⌋ ⌊t/δ⌋) = ⌊t/δ⌋ - ⌊-t/δ⌋ + 1`.
    have h_card_filter : (Finset.filter (fun s => nid (θ r - θ s) ≤ t) (Finset.univ.erase r)).card ≤ (Finset.Icc ⌊-t / δ⌋ ⌊t / δ⌋).card := by
      have h_card_filter : (Finset.image φ (Finset.filter (fun s => nid (θ r - θ s) ≤ t) (Finset.univ.erase r))).card ≤ (Finset.Icc ⌊-t / δ⌋ ⌊t / δ⌋).card := by
        exact Finset.card_le_card <| Finset.image_subset_iff.mpr fun s hs => h_φ_bounds s ( Finset.mem_filter.mp hs |>.1 ) ( Finset.mem_filter.mp hs |>.2 );
      rwa [ Finset.card_image_of_injOn fun s hs s' hs' h => by contrapose! h; aesop ] at h_card_filter;
    refine le_trans ( Nat.cast_le.mpr h_card_filter ) ?_ ; norm_num [ neg_div ];
    rw [ show ⌊- ( t / δ ) ⌋ = -⌈t / δ⌉ by rw [ Int.floor_neg ] ] ; ring_nf;
    linarith [ Int.floor_le ( t * δ⁻¹ ), Int.lt_floor_add_one ( t * δ⁻¹ ), Int.le_ceil ( t * δ⁻¹ ), Int.ceil_lt_add_one ( t * δ⁻¹ ), show ( Int.toNat ( 1 + ⌊t * δ⁻¹⌋ + ⌈t * δ⁻¹⌉ ) : ℝ ) ≤ 1 + ⌊t * δ⁻¹⌋ + ⌈t * δ⁻¹⌉ by exact_mod_cast Int.toNat_of_nonneg ( by positivity ) |> le_of_eq ];
  · rw [ Finset.card_eq_zero.mpr ] <;> norm_num;
    · positivity;
    · exact fun s hs => not_le.mp fun h => h_nontrivial ⟨ s, hs, h ⟩

/-
**Abstract sum-from-counting bound.** If `g` takes values in `[δ, 1/2]` on a finite set `F`, and
the number of points with `g ≤ t` is at most `2t/δ + 2` for every `t ≥ 0`, then
`∑_{s∈F} 1/g s ≤ (2/δ) (1 + H_{|F|-2})`, where `H` is the harmonic sum. Proved by strong
induction removing the point of maximal `g` value; the `+2` offset in the counting bound is exactly
absorbed by the two largest terms.
-/
lemma sum_inv_le_of_count {α : Type*} [DecidableEq α] (δ : ℝ) (hδ : 0 < δ)
    (F : Finset α) (g : α → ℝ)
    (hg : ∀ s ∈ F, δ ≤ g s ∧ g s ≤ 1 / 2)
    (hcount : ∀ t : ℝ, 0 ≤ t → ((F.filter (fun s => g s ≤ t)).card : ℝ) ≤ 2 * t / δ + 2) :
    ∑ s ∈ F, 1 / g s
      ≤ (2 / δ) * (1 + ∑ j ∈ Finset.range (F.card - 2), (1 / (j + 1) : ℝ)) := by
  induction' F using Finset.strongInduction with F ih;
  by_cases hF : F = ∅;
  · simp +decide [ hF ] ; positivity;
  · obtain ⟨s, hs⟩ : ∃ s ∈ F, ∀ t ∈ F, g t ≤ g s := by
      exact Finset.exists_max_image _ _ ( Finset.nonempty_of_ne_empty hF );
    have h_g_s_ge : g s ≥ (F.card - 2) * δ / 2 := by
      have := hcount ( g s ) ( by linarith [ hg s hs.1 ] );
      rw [ show ( Finset.filter ( fun t => g t ≤ g s ) F ) = F from Finset.filter_true_of_mem fun t ht => hs.2 t ht ] at this ; rw [ div_add', le_div_iff₀ ] at this <;> nlinarith [ hg s hs.1 ];
    by_cases hF_card : F.card ≤ 2;
    · interval_cases _ : F.card <;> simp_all +decide;
      · rw [ Finset.card_eq_one ] at *;
        rcases ‹∃ a, F = { a } › with ⟨ a, rfl ⟩ ; simp_all +decide;
        rw [ inv_eq_one_div, div_le_div_iff₀ ] <;> linarith;
      · rw [ Finset.card_eq_two ] at *;
        rcases ‹∃ x y, x ≠ y ∧ F = { x, y } › with ⟨ x, y, hxy, rfl ⟩ ; simp +decide [ *];
        rw [ inv_add_inv, div_le_div_iff₀ ] <;> nlinarith [ hg x ( by simp +decide ), hg y ( by simp +decide ) ];
    · have h_sum_erase : ∑ s ∈ F.erase s, 1 / g s ≤ 2 / δ * (1 + ∑ j ∈ Finset.range (F.card - 3), 1 / (j + 1 : ℝ)) := by
        convert ih ( F.erase s ) ( Finset.erase_ssubset hs.1 ) ( fun t ht => hg t ( Finset.mem_of_mem_erase ht ) ) ( fun t ht => ?_ ) using 1;
        · grind;
        · exact le_trans ( mod_cast Finset.card_mono <| Finset.filter_subset_filter _ <| Finset.erase_subset _ _ ) ( hcount t ht );
      have h_sum_s : 1 / g s ≤ 2 / ((F.card - 2) * δ) := by
        rw [ div_le_div_iff₀ ] <;> nlinarith [ show ( F.card : ℝ ) ≥ 3 by norm_cast; linarith, hg s hs.1 ];
      convert add_le_add h_sum_erase h_sum_s using 1;
      · rw [ Finset.sum_erase_add _ _ hs.1 ];
      · rw [ show F.card - 2 = F.card - 3 + 1 by omega, Finset.sum_range_succ ] ; ring_nf;
        rw [ Nat.cast_sub ( by linarith ) ] ; push_cast ; ring_nf;
        rw [ show ( - ( δ * 2 ) + δ * F.card : ℝ ) = δ * ( -2 + F.card ) by ring ] ; norm_num ; ring

/-
**Row-sum (spacing) bound.** For δ-spaced points, the kernel row-sum is
`∑_{s≠r} 1/(2‖θ_r-θ_s‖) ≤ δ⁻¹ (log δ⁻¹ + 4)`.
-/
lemma spacing_sum_le (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (R : ℕ) (θ : Fin R → ℝ)
    (hsp : ∀ r s, r ≠ s → δ ≤ nid (θ r - θ s)) (r : Fin R) :
    ∑ s ∈ Finset.univ.erase r, 1 / (2 * nid (θ r - θ s))
      ≤ (1 / δ) * (Real.log (1 / δ) + 4) := by
  -- Apply `sum_inv_le_of_count` to the set `F := Finset.univ.erase r` and the function `g s := nid (θ r - θ s)`.
  set F := Finset.univ.erase r
  set g : Fin R → ℝ := fun s => nid (θ r - θ s)
  have hF : F.card ≤ 1 / δ + 2 := by
    have := delta_sep_count δ hδ R θ hsp r ( 1 / 2 ) ( by norm_num );
    rw [ Finset.filter_true_of_mem fun s hs => by linarith [ nid_le_half ( θ r - θ s ) ] ] at this ; ring_nf at * ; aesop;
  -- Apply `sum_inv_le_of_count` to the set `F := Finset.univ.erase r` and the function `g s := nid (θ r - θ s)` with the given conditions.
  have h_sum_inv_le_of_count : ∑ s ∈ F, 1 / g s ≤ (2 / δ) * (1 + ∑ j ∈ Finset.range (F.card - 2), (1 / (j + 1) : ℝ)) := by
    apply sum_inv_le_of_count δ hδ F g;
    · exact fun s hs => ⟨ hsp r s ( Ne.symm <| Finset.ne_of_mem_erase hs ), nid_le_half _ ⟩;
    · exact fun t ht => delta_sep_count δ hδ R θ hsp r t ht;
  -- Bound the harmonic sum: $\sum_{j=0}^{F.card-3} \frac{1}{j+1} \leq 1 + \log(F.card-2)$.
  have h_harmonic_bound : ∑ j ∈ Finset.range (F.card - 2), (1 / (j + 1) : ℝ) ≤ 1 + Real.log (F.card - 2) := by
    have h_harmonic_bound : ∀ n : ℕ, n ≥ 1 → ∑ j ∈ Finset.range n, (1 / (j + 1) : ℝ) ≤ 1 + Real.log n := by
      intro n hn; induction' hn with n hn ih <;> norm_num [ Finset.sum_range_succ ] at *;
      rw [ show ( n : ℝ ) + 1 = n * ( 1 + ( n : ℝ ) ⁻¹ ) by nlinarith only [ mul_inv_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ], Real.log_mul ( by positivity ) ( by positivity ) ];
      nlinarith [ inv_pos.mpr ( by positivity : 0 < ( n : ℝ ) * ( 1 + ( n : ℝ ) ⁻¹ ) ), mul_inv_cancel₀ ( by positivity : ( n : ℝ ) * ( 1 + ( n : ℝ ) ⁻¹ ) ≠ 0 ), Real.log_inv ( 1 + ( n : ℝ ) ⁻¹ ), Real.log_le_sub_one_of_pos ( inv_pos.mpr ( by positivity : 0 < ( 1 + ( n : ℝ ) ⁻¹ ) ) ), mul_inv_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ), mul_inv_cancel₀ ( by positivity : ( 1 + ( n : ℝ ) ⁻¹ ) ≠ 0 ) ];
    by_cases h : 1 ≤ F.card - 2 <;> simp_all +decide;
    · convert h_harmonic_bound ( F.card - 2 ) h using 1 ; rw [ Nat.cast_sub ] <;> norm_num ; omega;
    · rcases n : Finset.card F with ( _ | _ | _ | n ) <;> simp_all +decide;
      · positivity;
      · norm_num;
  -- Bound the logarithm: $\log(F.card-2) \leq \log(1/\delta)$.
  have h_log_bound : Real.log (F.card - 2) ≤ Real.log (1 / δ) := by
    by_cases hF_card : F.card ≤ 2;
    · interval_cases _ : F.card <;> norm_num at *;
      · rw [ ← Real.log_inv ] ; gcongr ; nlinarith [ mul_inv_cancel₀ hδ.ne' ];
      · exact Real.log_nonpos hδ.le ( by linarith );
      · exact Real.log_nonpos hF ( by linarith );
    · exact Real.log_le_log ( sub_pos.mpr <| mod_cast lt_of_not_ge hF_card ) <| by linarith;
  simp_all +decide [ div_eq_mul_inv];
  rw [ ← Finset.sum_mul _ _ _ ] ; nlinarith [ inv_pos.mpr hδ, mul_inv_cancel₀ hδ.ne', Real.log_le_sub_one_of_pos hδ ]

/-- **The additive large sieve for δ-spaced points (Montgomery–Vaughan form).**
For points `θ` whose pairwise nearest-integer distance is at least `δ`
(`0 < δ ≤ 1/2`) and complex coefficients `c`,
`∑_{M≤n<M+N} |∑_r c_r e(n θ_r)|² ≤ (N + δ⁻¹(log δ⁻¹ + 4)) ∑_r |c_r|²`. -/
theorem largeSieve_MV (M N R : ℕ) (θ : Fin R → ℝ) (c : Fin R → ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hsp : ∀ r s, r ≠ s → δ ≤ nid (θ r - θ s)) :
    (∑ n ∈ Finset.Ico M (M + N), ‖∑ r, c r * e (n * θ r)‖ ^ 2)
      ≤ ((N : ℝ) + (1 / δ) * (Real.log (1 / δ) + 4)) * ∑ r, ‖c r‖ ^ 2 := by
  apply largeSieve_spacing M N R θ c
    ((N : ℝ) + (1 / δ) * (Real.log (1 / δ) + 4))
  · intro r
    have h := spacing_sum_le δ hδ hδ2 R θ hsp r
    linarith
  · intro r s hrs
    have := hsp r s hrs
    have : (0 : ℝ) < nid (θ r - θ s) := lt_of_lt_of_le hδ this
    exact ne_of_gt this

end Erdos731.LargeSieve
end

-- === Erdos731.StripVarianceComponents ===
section
/-!
# Elementary components of the strip variance theorem (`sec:strip`)

This file proves two self-contained named ingredients of the moving-base strip
variance theorem (`thm:strip-variance`):

* `sum_periodic_consec`, `sum_periodic_multiple`, `incomplete_period_avg` —
  Lemma `lem:incomplete-period` (averaging a nonnegative periodic function over
  an incomplete number of periods): if `w ≥ 0` is `q`-periodic then the block
  average over any interval of `X` consecutive integers differs from the
  complete-period mean by at most `4 (q/X)` times that mean.
* `digit_sum_eq_zero`, `theta_freq_injective` — Lemma `lem:frequency-injectivity`:
  base-`p` digit uniqueness, giving that the frequency map
  `m ↦ ∑_j m_j / p^j` is injective modulo `1` for `|m_j| ≤ K` when `2K < p`.
-/

namespace Erdos731

open scoped BigOperators

/-
Summing a `q`-periodic function over any `q` consecutive integers gives the
same value (the sum over a complete residue system).
-/
lemma sum_periodic_consec (q : ℕ) (w : ℕ → ℝ) (hper : ∀ n, w (n + q) = w n) (a : ℕ) :
    ∑ n ∈ Finset.Ico a (a + q), w n = ∑ r ∈ Finset.range q, w r := by
  induction' a with a ih;
  · norm_num;
  · rw [ Finset.sum_Ico_eq_sub _ ] at *;
    · simp_all +decide [ Nat.succ_add, Finset.sum_range_succ ];
    · linarith;
    · linarith

/-
Summing a `q`-periodic function over `m` complete periods gives `m` times the
period mass.
-/
lemma sum_periodic_multiple (q m : ℕ) (w : ℕ → ℝ) (hper : ∀ n, w (n + q) = w n) (a : ℕ) :
    ∑ n ∈ Finset.Ico a (a + m * q), w n = m * ∑ r ∈ Finset.range q, w r := by
  induction' m with k hk generalizing a <;> simp_all +decide [ Nat.succ_mul];
  convert congr_arg₂ ( · + · ) ( hk a ) ( sum_periodic_consec q w hper ( a + k * q ) ) using 1 <;> ring_nf;
  rw [ Finset.sum_Ico_consecutive ] <;> nlinarith

/-
**`lem:incomplete-period`.**  For a nonnegative `q`-periodic weight `w`, the
average over any interval `[a, a+X)` of `X` consecutive integers differs from the
complete-period mean `w̄_q = (1/q) ∑_{r<q} w r` by at most `4 (q/X) w̄_q`.
-/
lemma incomplete_period_avg (q X : ℕ) (hq : 0 < q) (hX : 0 < X) (a : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hper : ∀ n, w (n + q) = w n) :
    |(1 / (X : ℝ)) * ∑ n ∈ Finset.Ico a (a + X), w n
        - (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, w r|
      ≤ 4 * ((q : ℝ) / X) * ((1 / (q : ℝ)) * ∑ r ∈ Finset.range q, w r) := by
  -- By summing over the complete periods and the remainder, we can express the sum over the interval $[a, a+X)$ in terms of the complete period sum $Q$ and the remainder fraction.
  have h_sum : ∑ n ∈ Finset.Ico a (a + X), w n = (X / q : ℕ) * ∑ r ∈ Finset.range q, w r + ∑ n ∈ Finset.Ico (a + (X / q : ℕ) * q) (a + X), w n := by
    rw [ ← Finset.sum_Ico_consecutive ];
    congr! 1;
    · convert sum_periodic_multiple q ( X / q ) w hper a using 1;
    · grind;
    · linarith [ Nat.div_mul_le_self X q ];
  have h_remainder : ∑ n ∈ Finset.Ico (a + (X / q : ℕ) * q) (a + X), w n ≤ ∑ r ∈ Finset.range q, w r := by
    convert sum_periodic_consec q w hper ( a + X / q * q ) |> le_of_eq |> le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( Finset.Ico_subset_Ico_right ?_ ) fun _ _ _ => hw _ ) using 1;
    linarith [ Nat.div_add_mod X q, Nat.mod_lt X hq ];
  rw [ abs_le ] ; constructor <;> simp_all +decide [ div_eq_mul_inv ];
  · field_simp;
    have := Nat.div_add_mod X q; have := Nat.mod_lt X hq; norm_num at *; nlinarith [ show ( 0 : ℝ ) ≤ ∑ r ∈ Finset.range q, w r from Finset.sum_nonneg fun _ _ => hw _, show ( 0 : ℝ ) ≤ ∑ n ∈ Finset.Ico ( a + X / q * q ) ( a + X ), w n from Finset.sum_nonneg fun _ _ => hw _, show ( X : ℝ ) ≤ q * ( X / q : ℕ ) + q by norm_cast; linarith ] ;
  · field_simp;
    nlinarith [ show ( X : ℝ ) ≥ ( X / q : ℕ ) * q by exact_mod_cast Nat.div_mul_le_self X q, show ( ∑ n ∈ Finset.range q, w n ) ≥ 0 by exact Finset.sum_nonneg fun _ _ => hw _ ]

/-
**Base-`p` digit uniqueness.**  If `∑_{i<d} g i · p^i = 0` with every digit
`|g i| < p` (and `p ≥ 1`), then all digits vanish.
-/
lemma digit_sum_eq_zero (p : ℤ) (hp : 1 ≤ p) :
    ∀ (d : ℕ) (g : ℕ → ℤ), (∀ i, i < d → |g i| < p) →
      ∑ i ∈ Finset.range d, g i * p ^ i = 0 → ∀ i, i < d → g i = 0 := by
  intro d g hg hd i hi;
  induction' i using Nat.strong_induction_on with i ih generalizing d g;
  rcases d with ( _ | d ) <;> simp_all +decide [ Finset.sum_range_succ' ];
  -- Since $p \mid g(0)$ and $|g(0)| < p$, we have $g(0) = 0$.
  have hg0 : g 0 = 0 := by
    have hg0 : p ∣ g 0 := by
      exact ⟨ - ( ∑ k ∈ Finset.range d, g ( k + 1 ) * p ^ k ), by { rw [ show g 0 = - ( ∑ k ∈ Finset.range d, g ( k + 1 ) * p ^ ( k + 1 ) ) by linarith ] ; simp +decide [ pow_succ', mul_assoc, mul_comm, Finset.mul_sum _ _ _ ] } ⟩;
    exact Classical.not_not.1 fun h => by have := Int.le_of_dvd ( abs_pos.2 h ) ( by simpa ) ; linarith [ hg 0 bot_le, abs_lt.mp ( hg 0 bot_le ) ] ;
  specialize ih ( i - 1 ) ; rcases i with ( _ | i ) <;> simp_all +decide [ pow_succ, ← mul_assoc, ← Finset.sum_mul _ _ _ ] ;
  specialize ih ( d ) ( fun i => g ( i + 1 ) ) ; aesop

/-
**`lem:frequency-injectivity`.**  For `0 < p` with `2K < p`, if two integer
digit vectors `m, m'` with `|m j|, |m' j| ≤ K` give the same frequency
`∑_{j=1}^d m_j / p^j` modulo `1`, then `m j = m' j` for all `1 ≤ j ≤ d`.
-/
lemma theta_freq_injective (p : ℤ) (hp : 0 < p) (K : ℤ) (hK : 2 * K < p) (d : ℕ)
    (m m' : ℕ → ℤ) (hm : ∀ j, |m j| ≤ K) (hm' : ∀ j, |m' j| ≤ K)
    (hcong : ∃ k : ℤ,
      ∑ j ∈ Finset.Icc 1 d, ((m j - m' j : ℤ) : ℝ) / (p : ℝ) ^ j = (k : ℝ)) :
    ∀ j, 1 ≤ j → j ≤ d → m j = m' j := by
  -- Set `g i := h (d - i)`. Then `∑ i ∈ range d, g i * p^i = k * p^d`.
  obtain ⟨k, hk⟩ := hcong
  set g : ℕ → ℤ := fun i => (m (d - i) - m' (d - i));
  -- Then `∑ i ∈ range d, g i * p^i = k * p^d`.
  have h_sum : ∑ i ∈ Finset.range d, g i * p ^ i = k * p ^ d := by
    have h_sum : ∑ j ∈ Finset.Icc 1 d, (m j - m' j : ℝ) * p ^ (d - j) = k * p ^ d := by
      rw [ ← hk, Finset.sum_mul _ _ _ ];
      refine Finset.sum_congr rfl fun x hx => ?_;
      rw [ div_mul_eq_mul_div, eq_div_iff ] <;> first | positivity | rw [ show ( p : ℝ ) ^ d = p ^ ( d - x ) * p ^ x by rw [ ← pow_add, Nat.sub_add_cancel ( Finset.mem_Icc.mp hx |>.2 ) ] ] ; push_cast ; ring;
    erw [ Finset.sum_Ico_eq_sub _ _ ] at h_sum <;> norm_num at *;
    rw [ ← @Int.cast_inj ℝ ] ; push_cast ; rw [ ← h_sum ] ; rw [ ← Finset.sum_flip ] ;
    simp +decide [ Finset.sum_range_succ, g ];
    exact Finset.sum_congr rfl fun x hx => by rw [ Nat.sub_sub_self ( Finset.mem_range_le hx ) ] ;
  -- Since $|g_i| \leq 2K < p$, we can apply `digit_sum_eq_zero` to conclude that $g_i = 0$ for all $i < d$.
  have h_g_zero : ∀ i < d, g i = 0 := by
    apply digit_sum_eq_zero p (by linarith [abs_le.mp (hm 0), abs_le.mp (hm' 0)]) d g (fun i hi => by
      exact abs_lt.mpr ⟨ by linarith [ abs_le.mp ( hm ( d - i ) ), abs_le.mp ( hm' ( d - i ) ) ], by linarith [ abs_le.mp ( hm ( d - i ) ), abs_le.mp ( hm' ( d - i ) ) ] ⟩) (by
    have h_digit_sum : |∑ i ∈ Finset.range d, g i * p ^ i| < p ^ d := by
      have h_abs : ∀ i ∈ Finset.range d, |g i * p ^ i| ≤ (p - 1) * p ^ i := by
        simp +zetaDelta at *;
        exact fun i hi => by rw [ abs_of_pos hp ] ; exact mul_le_mul_of_nonneg_right ( by cases abs_cases ( m ( d - i ) - m' ( d - i ) ) <;> linarith [ abs_le.mp ( hm ( d - i ) ), abs_le.mp ( hm' ( d - i ) ) ] ) ( by positivity ) ;
      refine' lt_of_le_of_lt ( Finset.abs_sum_le_sum_abs _ _ ) ( lt_of_le_of_lt ( Finset.sum_le_sum h_abs ) _ );
      rw [ ← Finset.mul_sum _ _ _, mul_comm ];
      nlinarith [ geom_sum_mul_neg p d, pow_pos hp d ];
    nlinarith [ abs_lt.mp h_digit_sum, show k = 0 by nlinarith [ abs_lt.mp h_digit_sum, pow_pos hp d ] ]);
  intro j hj₁ hj₂; specialize h_g_zero ( d - j ) ( Nat.sub_lt ( by linarith ) ( by linarith ) ) ; simp_all +decide ;
  grind

end Erdos731
end

-- === Erdos731.StripSaddleComparison ===
section
/-!
# The saddle comparison identity (`lem:saddle-comparison`, `eq:logM`)

In the proof of the threshold theorem (arXiv:2606.29062, `sec:threshold-proof`),
the exponent of `M_d` is first written in the 'raw' form (`eq:logM-raw`)

  `log M_d = L/(d+α) − c·d − log(L/(d+α)) + O(1)`

(with `c = log 2`), and is then compared with the *saddle* form (`eq:logM`)

  `log M_d = u − cL/u − log u + O(1)`,

where `d = ⌊L/u⌋+1`, so that `L/u ≤ d ≤ L/u + 1`.

This file proves the purely analytic bridge between these two expressions:
uniformly whenever `u²/L` stays in a fixed compact subinterval of `(0,∞)`,

  `|(L/(d+α) − c·d − log(L/(d+α))) − (u − cL/u − log u)| = O(1)`.

This is exactly the elementary estimate at the heart of `lem:saddle-comparison`
(the substitution `d = L/u + δ`, `0 < δ ≤ 1`, together with
`L/(d+α) = u + O(1)`, `c·d = cL/u + O(1)`, `log(L/(d+α)) = log u + o(1)`).
It requires no prime number theorem input; combined with the already-proven
saddle limit `Erdos731.saddle_g_limit` and the scale bound
`Erdos731.StripMinorant.log_Ad_bounds` it yields the `M_d ≍ e^{±2z}` comparison.

The three difference terms are each bounded (with `c = log 2`, `t = δ + α ∈ (0,2]`):
* `L/(d+α) − u = −t u²/(L + t u)`, of size `≤ 2·(u²/L)`;
* `c·d − cL/u = c·δ`, of size `≤ c`;
* `log(L/(d+α)) − log u = −log(1 + t u/L)`, of size `≤ log(1 + 2√(u²/L))`.
-/

namespace Erdos731

open Real

/-
**The saddle comparison bridge (`eq:logM-raw` ⇒ `eq:logM`).**
Let `K ≥ 1`.  There is a constant `C` (depending only on `K`) such that for all
reals `u ≥ 2`, `L ≥ 1`, `α ∈ [0,1]` with `u² ≤ K·L` and `L ≤ K·u²`, and all real
`d` with `L/u ≤ d ≤ L/u + 1`,

  `|(L/(d+α) − (log 2)·d − log(L/(d+α))) − (u − (log 2)·L/u − log u)| ≤ C`.
-/
theorem saddle_logM_bridge (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, ∀ u L α : ℝ, 2 ≤ u → 1 ≤ L → 0 ≤ α → α ≤ 1 →
      u ^ 2 ≤ K * L → L ≤ K * u ^ 2 → ∀ d : ℝ, L / u ≤ d → d ≤ L / u + 1 →
      |(L / (d + α) - Real.log 2 * d - Real.log (L / (d + α)))
        - (u - Real.log 2 * L / u - Real.log u)| ≤ C := by
  -- Let's choose the constant $C = 2K + \log 2 + \log(1 + 2K)$.
  use 2 * K + Real.log 2 + Real.log (1 + 2 * K);
  intros u L α hu hL hα₁ hα₂ huL hLu d hd₁ hd₂
  set t := d + α - L / u with ht
  have ht_nonneg : 0 ≤ t := by
    linarith
  have ht_le_two : t ≤ 2 := by
    linarith
  have h_pos : 0 < d + α ∧ 0 < u ∧ 0 < L := by
    exact ⟨ by linarith [ div_pos ( zero_lt_one.trans_le hL ) ( zero_lt_two.trans_le hu ) ], by linarith, by linarith ⟩;
  -- Term 1: $|L/(d+α) - u| = u² t/(L + u t) ≤ 2K$.
  have h_term1 : |L / (d + α) - u| ≤ 2 * K := by
    rw [ abs_le ];
    constructor <;> nlinarith [ mul_div_cancel₀ L h_pos.1.ne', mul_div_cancel₀ L h_pos.2.1.ne', mul_pos h_pos.1 h_pos.2.1, mul_pos h_pos.1 h_pos.2.2, mul_pos h_pos.2.1 h_pos.2.2, mul_le_mul_of_nonneg_left huL h_pos.1.le, mul_le_mul_of_nonneg_left hLu h_pos.1.le ];
  -- Term 2: $|\log(L/(d+α)) - \log(u)| \leq \log(1 + 2K)$.
  have h_term3 : |Real.log (L / (d + α)) - Real.log u| ≤ Real.log (1 + 2 * K) := by
    -- Using the properties of logarithms, we can rewrite the expression inside the absolute value.
    have h_log_prop : Real.log (L / (d + α)) - Real.log u = -Real.log (1 + u * t / L) := by
      rw [ ← Real.log_div ( by exact ne_of_gt <| div_pos h_pos.2.2 h_pos.1 ) ( by exact ne_of_gt h_pos.2.1 ) ];
      rw [ ← Real.log_inv, inv_eq_one_div, div_div ];
      grind;
    rw [ h_log_prop, abs_neg, abs_of_nonneg ( Real.log_nonneg <| by nlinarith [ show 0 ≤ u * t / L by exact div_nonneg ( mul_nonneg h_pos.2.1.le ht_nonneg ) h_pos.2.2.le ] ) ];
    exact Real.log_le_log ( by exact add_pos_of_pos_of_nonneg zero_lt_one ( div_nonneg ( mul_nonneg h_pos.2.1.le ht_nonneg ) h_pos.2.2.le ) ) ( by rw [ add_le_add_iff_left, div_le_iff₀ ] <;> nlinarith );
  -- Term 2: $|\log 2 \cdot d - \log 2 \cdot L/u| \leq \log 2$.
  have h_term2 : |Real.log 2 * d - Real.log 2 * L / u| ≤ Real.log 2 := by
    rw [ abs_le ] ; constructor <;> ring_nf at * <;> nlinarith [ Real.log_pos one_lt_two ] ;
  grind

/-- **Saddle comparison (`lem:saddle-comparison`, `eq:logM`).**
The threshold-proof step that turns the 'raw' exponent form `eq:logM-raw`
(`|log M_d − (L/(d+α) − c·d − log(L/(d+α)))| ≤ Craw`, whose only ingredient is
the strip prime-count / uniform PNT input) into the 'saddle' form `eq:logM`
(`|log M_d − (u − cL/u − log u)| ≤ C + Craw`), uniformly whenever `u²/L` stays
in a fixed compact range (`u² ≤ K·L`, `L ≤ K·u²`) and `L/u ≤ d ≤ L/u + 1`
(as produced by the choice `d = ⌊L/u⌋ + 1`).  The purely analytic content — the
`O(1)` distance between the two exponents — is the PNT-free bridge
`saddle_logM_bridge`; here it is combined with the raw form by the triangle
inequality, so the only remaining input for `log M_d = u − cL/u − log u + O(1)`
is exactly `eq:logM-raw`. -/
theorem saddle_logM_comparison (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, ∀ u L α d logMd Craw : ℝ,
      2 ≤ u → 1 ≤ L → 0 ≤ α → α ≤ 1 →
      u ^ 2 ≤ K * L → L ≤ K * u ^ 2 → L / u ≤ d → d ≤ L / u + 1 →
      |logMd - (L / (d + α) - Real.log 2 * d - Real.log (L / (d + α)))| ≤ Craw →
      |logMd - (u - Real.log 2 * L / u - Real.log u)| ≤ C + Craw := by
  obtain ⟨C, hC⟩ := saddle_logM_bridge K hK
  refine ⟨C, ?_⟩
  intro u L α d logMd Craw hu hL hα0 hα1 huL hLu hd1 hd2 hraw
  have hb := hC u L α hu hL hα0 hα1 huL hLu d hd1 hd2
  have htri :
      |logMd - (u - Real.log 2 * L / u - Real.log u)|
        ≤ |logMd - (L / (d + α) - Real.log 2 * d - Real.log (L / (d + α)))|
          + |(L / (d + α) - Real.log 2 * d - Real.log (L / (d + α)))
              - (u - Real.log 2 * L / u - Real.log u)| := by
    have := abs_sub_le logMd
      (L / (d + α) - Real.log 2 * d - Real.log (L / (d + α)))
      (u - Real.log 2 * L / u - Real.log u)
    linarith
  linarith

/-
**`M_d ≍ e^{∓2z}` (`lem:saddle-comparison`, `eq:M-asymp`, logarithmic form).**
With the saddle relation `cL = s²` (`c = log 2`, i.e. `L = s²/log 2`) and
`u = saddleU z s`, the parameter-ledger hypotheses (compact range `u² ≤ K·L`,
`L ≤ K·u²` and the floor bound `L/u ≤ d ≤ L/u + 1` from `d = ⌊L/u⌋ + 1`)
together with the raw exponent input `eq:logM-raw` yield
`|log M_d + 2z| ≤ C`, i.e. `M_d ≍ e^{-2z}` for the lower edge (`u = u₀ − z`).
The upper edge `M_d ≍ e^{+2z}` follows by applying the same statement with `z`
replaced by `-z` in the saddle argument.  This combines the PNT-free bridge
`saddle_logM_comparison` with the quantitative saddle asymptotic
`saddle_g_quantitative`; the only remaining input is the raw form.
-/
theorem saddle_Md_asymp (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, ∀ s z α d logMd Craw : ℝ,
      100 ≤ s → 1 ≤ z → z ≤ Real.sqrt s → 0 ≤ α → α ≤ 1 →
      2 ≤ saddleU z s →
      (saddleU z s) ^ 2 ≤ K * (s ^ 2 / Real.log 2) →
      (s ^ 2 / Real.log 2) ≤ K * (saddleU z s) ^ 2 →
      (s ^ 2 / Real.log 2) / saddleU z s ≤ d →
      d ≤ (s ^ 2 / Real.log 2) / saddleU z s + 1 →
      |logMd - ((s ^ 2 / Real.log 2) / (d + α) - Real.log 2 * d
          - Real.log ((s ^ 2 / Real.log 2) / (d + α)))| ≤ Craw →
      |logMd + 2 * z| ≤ C + Craw := by
  -- By combining the results from the saddle logM bridge and the quantitative saddle asymptotic theorem, we can express $M_d$ in terms of $e^{-2z}$.
  obtain ⟨C₁, hC₁⟩ := saddle_logM_comparison K hK
  obtain ⟨C₂, hC₂pos, hC₂⟩ := saddle_g_quantitative;
  use C₁ + C₂ * 9 + Real.log 2;
  intro s z α d logMd Craw hs hz1 hzs hα0 hα1 hu2 hK1 hK2 hd1 hd2 hraw
  have h_log_bound : (Real.log s + z) ^ 2 / s ≤ 9 := by
    have h_log_bound : Real.log s ≤ 2 * Real.sqrt s := by
      have := Real.log_le_sub_one_of_pos ( by positivity : 0 < Real.sqrt s );
      rw [ Real.log_sqrt ( by positivity ) ] at this ; linarith;
    rw [ div_le_iff₀ ] <;> nlinarith only [ hs, hz1, hzs, h_log_bound, Real.sqrt_nonneg s, Real.sq_sqrt ( show 0 ≤ s by linarith ), Real.log_nonneg ( show 1 ≤ s by linarith ) ];
  have h_combined : |logMd - (saddleU z s - s^2 / saddleU z s - Real.log (saddleU z s))| ≤ C₁ + Craw ∧ |(saddleU z s - s^2 / saddleU z s - Real.log (saddleU z s)) - (Real.log 2 - 2 * z)| ≤ C₂ * 9 := by
    apply And.intro;
    · convert hC₁ ( saddleU z s ) ( s ^ 2 / Real.log 2 ) α d logMd Craw hu2 _ hα0 hα1 hK1 hK2 hd1 hd2 hraw using 1;
      · rw [ mul_div_cancel₀ _ ( by positivity ) ];
      · rw [ le_div_iff₀ ( Real.log_pos one_lt_two ) ] ; nlinarith [ Real.log_le_sub_one_of_pos zero_lt_two ];
    · exact le_trans ( hC₂ s z hs hz1 hzs ) ( by rw [ mul_div_assoc ] ; exact mul_le_mul_of_nonneg_left h_log_bound hC₂pos.le );
  exact abs_le.mpr ⟨ by linarith [ abs_le.mp h_combined.1, abs_le.mp h_combined.2, Real.log_nonneg one_le_two ], by linarith [ abs_le.mp h_combined.1, abs_le.mp h_combined.2, Real.log_nonneg one_le_two ] ⟩

/-
Exponentiating a logarithmic saddle estimate gives the corresponding
multiplicative two-sided estimate.
-/
theorem exp_sandwich_of_log_sub_abs_le (M t C : ℝ)
    (hM : 0 < M)
    (hlog : |Real.log M - t| ≤ C) :
    Real.exp (-C) * Real.exp t ≤ M ∧
      M ≤ Real.exp C * Real.exp t := by
  simp_all +decide [ ← Real.exp_add, abs_le ];
  exact ⟨ by rw [ ← Real.exp_log hM ] ; exact Real.exp_le_exp.mpr ( by linarith ), by rw [ ← Real.exp_log hM ] ; exact Real.exp_le_exp.mpr ( by linarith ) ⟩

/-
Lower-edge form: `|log M + 2z| ≤ C` implies
`e⁻ᶜ e⁻²ᶻ ≤ M ≤ eᶜ e⁻²ᶻ`.
-/
theorem lower_saddle_exp_sandwich (M z C : ℝ)
    (hM : 0 < M)
    (hlog : |Real.log M + 2 * z| ≤ C) :
    Real.exp (-C) * Real.exp (-2 * z) ≤ M ∧
      M ≤ Real.exp C * Real.exp (-2 * z) := by
  convert exp_sandwich_of_log_sub_abs_le M (-2 * z) C hM
    (by simpa using hlog) using 1

/-
Upper-edge form: `|log M - 2z| ≤ C` implies
`e⁻ᶜ e²ᶻ ≤ M ≤ eᶜ e²ᶻ`.
-/
theorem upper_saddle_exp_sandwich (M z C : ℝ)
    (hM : 0 < M)
    (hlog : |Real.log M - 2 * z| ≤ C) :
    Real.exp (-C) * Real.exp (2 * z) ≤ M ∧
      M ≤ Real.exp C * Real.exp (2 * z) := by
  convert exp_sandwich_of_log_sub_abs_le M (2 * z) C hM hlog using 1

end Erdos731
end

-- === Erdos731.StripPacketEnergy ===
section
/-!
# Packet-energy coefficient bounds (`eq:Uj-bound`, `eq:Tj`)

Two self-contained numerical ingredients of the packet-energy assembly of the
moving-base strip variance theorem (arXiv:2606.29062, `sec:strip`,
'Packet energy and completion').  Both are stated abstractly in terms of the
Fourier-coefficient decay `eq:fourier-decay`
`|b_{j,m}| ≪ (1+|m|)^{-1} (1 + ε_j|m|)^{-R}`.

* `dyadic_coeff_energy_le` — `eq:Uj-bound`: for a coefficient sequence with that
  decay, the dyadic block energy `∑_{M ≤ m < 2M} |b_m|²` is at most
  `C²/(M (1 + εM)^{2R})`.  (Combined with `U_j(M) = a_j^{-1} ∑ |b_m|²` this is
  the paper's `U_j(M) ≪ M^{-1}(1+ε_jM)^{-2R}`.)

* `Tj_sum_le` — `eq:Tj`: summing the resulting per-scale weights
  `√(M·U_j(M)) ≪ (1+ε·2^i)^{-R}` over dyadic scales `M = 2^i` grows only
  logarithmically, `T_j ≪ 1 + log(1/ε)`, via `dyadic_geom_pow_tail_le`.
-/

namespace Erdos731.PacketEnergy

open scoped BigOperators

/-
**`eq:Uj-bound`.**  If `|b m| ≤ C / ((1+m)·(1+εm)^R)` for all `m`, then the
dyadic block energy over `M ≤ m < 2M` is at most `C² / (M·(1+εM)^{2R})`.
-/
theorem dyadic_coeff_energy_le (b : ℕ → ℝ) (C ε : ℝ) (hε : 0 < ε)
    (R : ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hb : ∀ m, |b m| ≤ C / ((1 + (m : ℝ)) * (1 + ε * (m : ℝ)) ^ R)) :
    ∑ m ∈ Finset.Ico M (2 * M), (b m) ^ 2
      ≤ C ^ 2 / ((M : ℝ) * (1 + ε * (M : ℝ)) ^ (2 * R)) := by
  -- Applying the bound from `hb` to each term in the sum.
  have h_term_bound : ∀ m ∈ Finset.Ico M (2 * M), (b m)^2 ≤ C^2 / ((1 + m : ℝ) ^ 2 * (1 + ε * m) ^ (2 * R)) := by
    intro m hm; convert pow_le_pow_left₀ ( abs_nonneg _ ) ( hb m ) 2 using 1 <;> norm_num [ div_pow, mul_pow ] ; ring;
  refine le_trans ( Finset.sum_le_sum h_term_bound ) ?_;
  refine' le_trans ( Finset.sum_le_sum fun i hi => _ ) _;
  use fun i => C ^ 2 / ( M ^ 2 * ( 1 + ε * M ) ^ ( 2 * R ) );
  · gcongr <;> norm_cast <;> linarith [ Finset.mem_Ico.mp hi ];
  · norm_num [ two_mul ];
    rw [ mul_div, div_le_div_iff₀ ] <;> first | positivity | ring_nf ; norm_num;

/-
**`eq:Tj`.**  If the per-scale packet weights satisfy
`V i ≤ D · (1 + ε·2^i)^{-R}` (with `0 ≤ V i`), then their sum over dyadic scales
`i = 0,…,m` is `≤ D·(3 + log₂(1/ε))`.
-/
theorem Tj_sum_le (V : ℕ → ℝ) (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (R : ℕ) (hR : 1 ≤ R) (m : ℕ)
    (hV : ∀ i, V i ≤ D * ((1 + ε * (2 : ℝ) ^ i) ^ R)⁻¹) :
    ∑ i ∈ Finset.range (m + 1), V i ≤ D * (3 + Real.logb 2 (1 / ε)) := by
  convert le_trans _ ( mul_le_mul_of_nonneg_left ( Erdos731.IncidenceCore.dyadic_geom_pow_tail_le ε hε hε1 R hR m ) hD ) using 1;
  simpa only [ Finset.mul_sum _ _ _ ] using Finset.sum_le_sum fun i _ => hV i

end Erdos731.PacketEnergy
end
