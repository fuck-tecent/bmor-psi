import Mathlib
import Conjectures.Erdos.P731.Part00

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.FirstMomentDepthCount ===
section
/-!
# Digit-depth prime count bound (bridge for `lem:prime-mean`)

The saddle-point summation of `lem:prime-mean` (arXiv:2606.29062) partitions the
primes `p ≤ e^u` by their *digit depth* `j = ⌊L / log p⌋`.  The number of primes
of a given depth `j` is bounded, via the prime number theorem upper bound, by
`≍ (j/L) e^{L/j}`, since a prime of depth `j` satisfies `p ≤ e^{L/j}`.

This file proves that count bound, using the uniform Chebyshev estimate
`primeCounting_le_uniform`.  It is the bridge from the uniform π-bound to the
digit-depth weights `a_j = 2^{-j} (j/L) e^{L/j}` handled by `saddle_ratio` /
`saddle_tail_geom` in `FirstMomentSaddle.lean`.
-/

namespace Erdos731

open Nat Finset Real

/-
**Digit-depth prime count bound.**  For any constant `C` witnessing the uniform
Chebyshev bound `π(⌊x⌋) ≤ C · x / log x` (`x ≥ 2`), for every depth `j ≥ 1` with
`e^{L/j} ≥ 2` (i.e. `log 2 ≤ L/j`) and every cutoff `M`, the number of primes
`p < M` whose digit depth `⌊L / log p⌋` is exactly `j` is at most
`C · (j/L) · e^{L/j}`.

Every such prime satisfies `p ≤ e^{L/j}`, so the count is at most
`π(⌊e^{L/j}⌋) ≤ C · e^{L/j} / (L/j) = C · (j/L) · e^{L/j}`.  The constant `C`
is passed in (rather than existentially produced) so that the same `C` can be
shared with the depth-`D` term of the saddle assembly.
-/
theorem prime_depth_count_le (L : ℝ) (hL : 0 < L) (C : ℝ)
    (hC : ∀ x : ℝ, 2 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * (x / Real.log x)) :
    ∀ (j M : ℕ), 1 ≤ j → Real.log 2 ≤ L / (j : ℝ) →
      ((Finset.filter (fun p => Nat.Prime p ∧ ⌊L / Real.log (p : ℝ)⌋₊ = j)
          (Finset.range M)).card : ℝ)
        ≤ C * ((j : ℝ) / L) * Real.exp (L / (j : ℝ)) := by
  refine' fun j M hj₁ hj₂ => _ ; by_cases hj₃ : L / j > 0 <;> simp_all +decide ;
  refine' le_trans ( Nat.cast_le.mpr <| Finset.card_le_card _ ) _;
  exact Finset.filter Nat.Prime ( Finset.range ( Nat.floor ( Real.exp ( L / j ) ) + 1 ) );
  · intro p hp; simp_all +decide ;
    rw [ Nat.floor_eq_iff ] at hp;
    · refine' Nat.le_floor _;
      rw [ ← Real.log_le_iff_le_exp ( Nat.cast_pos.mpr hp.2.1.pos ) ] ; nlinarith [ Real.log_pos one_lt_two, show ( j : ℝ ) ≥ 1 by norm_cast, mul_div_cancel₀ ( L : ℝ ) ( show ( j : ℝ ) ≠ 0 by positivity ), mul_div_cancel₀ ( L : ℝ ) ( show ( Real.log p : ℝ ) ≠ 0 by exact ne_of_gt <| Real.log_pos <| Nat.one_lt_cast.mpr hp.2.1.one_lt ) ] ;
    · exact div_nonneg hL.le ( Real.log_nonneg ( Nat.one_le_cast.mpr hp.2.1.pos ) );
  · convert hC ( Real.exp ( L / j ) ) ( by linarith [ Real.log_le_iff_le_exp ( by positivity ) |>.1 hj₂ ] ) using 1 ; norm_num [ Nat.primeCounting ];
    · rw [ Nat.primeCounting', Nat.count_eq_card_filter_range ];
    · norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, hL.ne' ]

end Erdos731
end

-- === Erdos731.DensityEquiv ===
section
/-!
# The diverging-window characterization of density-tightness

Lemma `lem:density-tight-equivalence`: `R n = O_dens(1)` iff for every
`ω(n) → ∞` one has `|R n| ≤ ω n` for almost all `n`
(i.e. the exceptional set `{n : ω n < |R n|}` has upper density `0`).
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-
Upper density is nonnegative.
-/
lemma upperDensity_nonneg (E : Set ℕ) : 0 ≤ upperDensity E := by
  apply_rules [ Real.sInf_nonneg ];
  exact fun x hx => le_trans ( by positivity ) ( hx.exists.choose_spec )

/-
Upper density is monotone in the set.
-/
lemma upperDensity_mono {E E' : Set ℕ} (h : E ⊆ E') :
    upperDensity E ≤ upperDensity E' := by
  apply_rules [ Filter.limsup_le_limsup ];
  · filter_upwards [ Filter.eventually_gt_atTop 0 ] with N hN using div_le_div_of_nonneg_right ( mod_cast Set.ncard_le_ncard ( Set.inter_subset_inter_left _ h ) ) ( Nat.cast_nonneg _ );
  · refine' ⟨ 0, fun x hx => _ ⟩;
    contrapose! hx;
    exact Filter.frequently_atTop.2 fun N => ⟨ N + 1, by norm_num, hx.trans_le <| by positivity ⟩;
  · refine' ⟨ 1, _ ⟩;
    simp;
    exact ⟨ 1, fun N hN => div_le_one_of_le₀ ( mod_cast le_trans ( Set.ncard_le_ncard ( Set.inter_subset_right ) ) ( by norm_num [ Set.ncard_eq_toFinset_card' ] ) ) ( Nat.cast_nonneg _ ) ⟩

/-
Upper density is subadditive.
-/
lemma upperDensity_union_le (E E' : Set ℕ) :
    upperDensity (E ∪ E') ≤ upperDensity E + upperDensity E' := by
  refine' le_of_forall_pos_le_add fun ε hε => _;
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ N ≥ N₁, (((E ∩ Set.Icc 1 N).ncard : ℝ) / N) ≤ upperDensity E + ε / 3 := by
    have := @Filter.limsup_eq;
    specialize @this ℝ ℕ _ Filter.atTop ( fun N => ( E ∩ Set.Icc 1 N |> Set.ncard : ℝ ) / N ) ; norm_num [ upperDensity ] at this ⊢;
    exact by rcases exists_lt_of_csInf_lt ( show { a : ℝ | ∃ N, ∀ n ≥ N, ( E ∩ Set.Icc 1 n |> Set.ncard : ℝ ) / n ≤ a }.Nonempty from ⟨ 1, ⟨ 1, fun n hn => by rw [ div_le_iff₀ ] <;> norm_cast ; linarith [ show ( E ∩ Set.Icc 1 n |> Set.ncard : ℕ ) ≤ n from le_trans ( Set.ncard_le_ncard <| Set.inter_subset_right ) <| by simp +decide [ Set.ncard_eq_toFinset_card' ] ] ⟩ ⟩ ) ( show sInf { a : ℝ | ∃ N, ∀ n ≥ N, ( E ∩ Set.Icc 1 n |> Set.ncard : ℝ ) / n ≤ a } < sInf { a : ℝ | ∃ N, ∀ n ≥ N, ( E ∩ Set.Icc 1 n |> Set.ncard : ℝ ) / n ≤ a } + ε / 3 from lt_add_of_pos_right _ <| by positivity ) with ⟨ a, ⟨ N, hN ⟩, ha ⟩ ; exact ⟨ N, fun n hn => by linarith [ hN n hn ] ⟩ ;
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, ∀ N ≥ N₂, (((E' ∩ Set.Icc 1 N).ncard : ℝ) / N) ≤ upperDensity E' + ε / 3 := by
    have := @Filter.limsup_eq;
    specialize this ( f := Filter.atTop ) ( u := fun N : ℕ => ( ( E' ∩ Set.Icc 1 N ).ncard : ℝ ) / N ) ; norm_num [ upperDensity ] at *;
    exact by rcases exists_lt_of_csInf_lt ( show { a : ℝ | ∃ a_1 : ℕ, ∀ b : ℕ, a_1 ≤ b → ( E' ∩ Set.Icc 1 b |> Set.ncard : ℝ ) / b ≤ a }.Nonempty from ⟨ 1, ⟨ 1, fun n hn => by rw [ div_le_iff₀ ] <;> norm_cast ; linarith [ show ( E' ∩ Set.Icc 1 n |> Set.ncard ) ≤ n by exact le_trans ( Set.ncard_le_ncard <| Set.inter_subset_right ) <| by norm_num [ Set.ncard_eq_toFinset_card' ] ] ⟩ ⟩ ) ( show InfSet.sInf { a : ℝ | ∃ a_1 : ℕ, ∀ b : ℕ, a_1 ≤ b → ( E' ∩ Set.Icc 1 b |> Set.ncard : ℝ ) / b ≤ a } < InfSet.sInf { a : ℝ | ∃ a_1 : ℕ, ∀ b : ℕ, a_1 ≤ b → ( E' ∩ Set.Icc 1 b |> Set.ncard : ℝ ) / b ≤ a } + ε / 3 by linarith ) with ⟨ N₂, ⟨ N₃, hN₃ ⟩, hN₂ ⟩ ; exact ⟨ N₃, fun n hn => by linarith [ hN₃ n hn ] ⟩ ;
  refine' csInf_le _ _ <;> norm_num;
  · exact ⟨ 0, by rintro x ⟨ N, hN ⟩ ; exact le_trans ( by positivity ) ( hN _ le_rfl ) ⟩;
  · refine' ⟨ Max.max N₁ N₂ + 1, fun N hN => _ ⟩ ; have := hN₁ N ( by linarith [ le_max_left N₁ N₂ ] ) ; have := hN₂ N ( by linarith [ le_max_right N₁ N₂ ] ) ; simp_all +decide [ add_assoc, Set.union_inter_distrib_right ];
    refine' le_trans ( div_le_div_of_nonneg_right ( show ( Set.ncard ( E ∩ Set.Icc 1 N ∪ E' ∩ Set.Icc 1 N ) : ℝ ) ≤ ( Set.ncard ( E ∩ Set.Icc 1 N ) : ℝ ) + ( Set.ncard ( E' ∩ Set.Icc 1 N ) : ℝ ) from mod_cast Set.ncard_union_le _ _ ) ( Nat.cast_nonneg _ ) ) _;
    grind

/-
A finite set has upper density zero.
-/
lemma upperDensity_finite_zero {E : Set ℕ} (hE : E.Finite) : upperDensity E = 0 := by
  unfold upperDensity
  apply Filter.Tendsto.limsup_eq
  -- Since $E$ is finite, the cardinality of $E \cap \{1, 2, \ldots, N\}$ is bounded above by the cardinality of $E$.
  have h_card_bound : ∀ N : ℕ, (E ∩ Set.Icc 1 N).ncard ≤ hE.toFinset.card := by
    exact fun N => by rw [ ← Set.ncard_coe_finset ] ; exact Set.ncard_le_ncard fun x hx => by aesop;
  exact squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun N => div_le_div_of_nonneg_right (Nat.cast_le.mpr (h_card_bound N)) (Nat.cast_nonneg _))
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-
**Diverging-window characterization** (`lem:density-tight-equivalence`).
-/
theorem density_tight_equivalence (R : ℕ → ℝ) :
    Odens R ↔ ∀ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop →
      upperDensity {n | ω n < |R n|} = 0 := by
  constructor <;> intro h <;> contrapose! h;
  · unfold Odens; simp_all +decide [ Filter.tendsto_atTop_atTop ] ;
    obtain ⟨ ω, hω₁, hω₂ ⟩ := h;
    -- For any $C$, we have $\{n | \omega n < |R n|\} \subseteq \{n | C < |R n|\} \cup \{n | \omega n \leq C\}$.
    have h_subset : ∀ C : ℝ, {n | ω n < |R n|} ⊆ {n | C < |R n|} ∪ {n | ω n ≤ C} := by
      exact fun C n hn => if h : C < |R n| then Or.inl h else Or.inr ( le_of_not_gt h |> le_trans ( le_of_lt hn ) );
    -- Since $\{n | \omega n \leq C\}$ is finite for any $C$, its upper density is zero.
    have h_finite : ∀ C : ℝ, upperDensity {n | ω n ≤ C} = 0 := by
      intro C; exact upperDensity_finite_zero ( Set.finite_iff_bddAbove.mpr <| by obtain ⟨ i, hi ⟩ := hω₁ ( C + 1 ) ; exact ⟨ i, fun n hn => not_lt.1 fun contra => by linarith [ hi n contra.le, hn.out ] ⟩ ) ;
    -- By the properties of upper density, we have $\overline{d}(\{n | \omega n < |R n|\}) \leq \overline{d}(\{n | C < |R n|\}) + \overline{d}(\{n | \omega n \leq C\})$.
    have h_upper_density : ∀ C : ℝ, upperDensity {n | ω n < |R n|} ≤ upperDensity {n | C < |R n|} + upperDensity {n | ω n ≤ C} := by
      intros C
      apply le_trans (upperDensity_mono (h_subset C)) (upperDensity_union_le _ _);
    exact fun h => hω₂ <| le_antisymm ( le_of_tendsto_of_tendsto' tendsto_const_nhds h fun C => by simpa [ h_finite ] using h_upper_density C ) ( upperDensity_nonneg _ );
  · obtain ⟨L, hL⟩ : ∃ L > 0, ∀ C : ℝ, upperDensity {n | C < |R n|} ≥ L := by
      contrapose! h;
      refine' Metric.tendsto_nhds.mpr _;
      intro ε hε; rcases h ε hε with ⟨ C, hC ⟩ ; refine' Filter.eventually_atTop.mpr ⟨ C, fun x hx => _ ⟩ ; simp_all +decide [ abs_of_nonneg, upperDensity_nonneg ] ;
      exact lt_of_le_of_lt ( upperDensity_mono <| fun n hn => by exact Set.mem_ofPred_eq.mpr <| lt_of_le_of_lt hx hn ) hC;
    -- For each j ≥ 1, D j ≥ L means limsup_N (a_N) ≥ L where a_N := ((({n | (j:ℝ) < |R n|}) ∩ Set.Icc 1 N).ncard : ℝ)/N. Hence `Filter.frequently` a_N > L/2, so for any threshold m there is N > m with a_N > L/2.
    have h_frequently : ∀ j : ℕ, ∃ N : ℕ, N > j ∧ ((({n | (j : ℝ) < |R n|} ∩ Set.Icc 1 N).ncard : ℝ) / N) > L / 2 := by
      intro j
      have h_limsup : Filter.limsup (fun N : ℕ => ((( {n | (j : ℝ) < |R n|} ) ∩ Set.Icc 1 N).ncard : ℝ) / N) Filter.atTop ≥ L := by
        exact hL.2 j;
      contrapose! h_limsup;
      refine' lt_of_le_of_lt ( csInf_le _ _ ) _;
      exact L / 2;
      · exact ⟨ 0, fun x hx => by rcases Filter.eventually_atTop.mp hx with ⟨ N, hN ⟩ ; exact le_trans ( by positivity ) ( hN _ le_rfl ) ⟩;
      · filter_upwards [ Filter.eventually_gt_atTop ( j : ℕ ) ] with N hN using h_limsup N hN;
      · linarith;
    -- Recursively build a strictly increasing sequence Nseq : ℕ → ℕ with, for each j ≥ 1, Nseq j > Nseq (j-1) and ((({n|(j:ℝ)<|R n|}) ∩ Set.Icc 1 (Nseq j)).ncard : ℝ)/(Nseq j) > L/2.
    obtain ⟨Nseq, hNseq⟩ : ∃ Nseq : ℕ → ℕ, StrictMono Nseq ∧ ∀ j : ℕ, ((({n | (j : ℝ) < |R n|} ∩ Set.Icc 1 (Nseq j)).ncard : ℝ) / (Nseq j)) > L / 2 := by
      choose f hf using h_frequently;
      have h_ge : ∀ m : ℕ, m < Nat.rec (f 0) (fun j ih => f (ih + 1)) m := by
        intro m
        induction m with
        | zero => exact (hf 0).1
        | succ m hm => exact lt_trans (Nat.succ_lt_succ hm) (hf _).1
      refine ⟨fun j => Nat.recOn j (f 0) fun j ih => f (ih + 1), strictMono_nat_of_lt_succ fun j => ?_, fun j => ?_⟩
      · exact Nat.lt_of_succ_lt (hf _).1
      · induction j with
        | zero => exact (hf 0).2
        | succ k _ =>
          refine lt_of_lt_of_le (hf (Nat.rec (f 0) (fun j ih => f (ih + 1)) k + 1)).2 ?_
          gcongr
          · exact Set.finite_iff_bddAbove.mpr ⟨_, fun x hx => hx.2.2⟩
          · norm_cast
            exact (h_ge k).le
    -- Define ω : ℕ → ℝ by ω n := (Nat.card {k : ℕ | 1 ≤ k ∧ Nseq k ≤ n} : ℝ) or equivalently a nondecreasing step function with ω (Nseq j) = j and ω n ≤ j for n ≤ Nseq j, and ω → atTop.
    obtain ⟨ω, hω⟩ : ∃ ω : ℕ → ℝ, (∀ n, ω n ≤ ω (n + 1)) ∧ (∀ j : ℕ, ω (Nseq j) = j) ∧ Filter.Tendsto ω Filter.atTop Filter.atTop := by
      use fun n => Nat.findGreatest (fun j => Nseq j ≤ n) n;
      refine' ⟨ _, _, _ ⟩;
      · intro n; norm_num [ Nat.findGreatest_eq_iff ] ;
        refine' Nat.findGreatest_mono _ _;
        · exact fun _ _ => Nat.le_succ_of_le ‹_›;
        · linarith;
      · intro j; simp +decide [ Nat.findGreatest_eq_iff, hNseq.1.le_iff_le ] ;
        exact ⟨ hNseq.1.id_le _, fun n hn₁ hn₂ => hn₁ ⟩;
      · refine' tendsto_natCast_atTop_atTop.comp ( Filter.tendsto_atTop_atTop.mpr _ );
        intro b; use Nseq b; intro a ha; refine' Nat.le_findGreatest _ _ ;
        · exact le_trans ( hNseq.1.id_le _ ) ha;
        · linarith;
    -- Then for each j, {n | (j:ℝ) < |R n|} ∩ Set.Icc 1 (Nseq j) ⊆ {n | ω n < |R n|} ∩ Set.Icc 1 (Nseq j), because for n ≤ Nseq j we have ω n ≤ j so (j:ℝ) < |R n| ⟹ ω n ≤ j < |R n|.
    have h_subset : ∀ j : ℕ, ({n | (j : ℝ) < |R n|} ∩ Set.Icc 1 (Nseq j)) ⊆ ({n | ω n < |R n|} ∩ Set.Icc 1 (Nseq j)) := by
      intros j n hn
      have hωn : ω n ≤ j := by
        exact hω.2.1 j ▸ monotone_nat_of_le_succ hω.1 hn.2.2;
      exact ⟨ lt_of_le_of_lt hωn hn.1, hn.2 ⟩;
    -- Therefore, limsup ≥ L/2 > 0, i.e. upperDensity {n | ω n < |R n|} ≥ L/2 ≠ 0.
    have h_limsup : Filter.limsup (fun N : ℕ => ((({n | ω n < |R n|} ∩ Set.Icc 1 N).ncard : ℝ) / N)) Filter.atTop ≥ L / 2 := by
      refine' le_csInf _ _ <;> norm_num;
      · exact ⟨ 1, ⟨ 1, fun n hn => div_le_one_of_le₀ ( mod_cast le_trans ( Set.ncard_le_ncard <| show { n | ω n < |R n| } ∩ Set.Icc 1 n ⊆ Set.Icc 1 n from fun x hx => hx.2 ) <| by norm_num [ Set.ncard_eq_toFinset_card' ] ) <| by positivity ⟩ ⟩;
      · intro b x hx; specialize hx ( Nseq x ) ( hNseq.1.id_le _ ) ; exact le_trans ( le_of_lt ( hNseq.2 x ) ) ( by simpa using hx.trans' ( div_le_div_of_nonneg_right ( Nat.cast_le.mpr <| Set.ncard_le_ncard <| h_subset x ) <| Nat.cast_nonneg _ ) ) ;
    exact ⟨ ω, hω.2.2, ne_of_gt <| lt_of_lt_of_le ( half_pos hL.1 ) h_limsup ⟩

end Erdos731
end

-- === Erdos731.DensityGlobal ===
section
/-!
# The quantitative dyadic-to-global density passage

This file formalizes Lemma `lem:dyadic-global`: an upper density is controlled
by the dyadic-block densities `η_j = 2^{-j} #(E ∩ [2^j, 2^{j+1}))`.

We state the usable quantitative form: if the dyadic-block densities are
eventually bounded by `M`, then the upper density is at most `2M`.  This is
exactly the form used in the proof of the global density-tight scale
(`cor:global`).
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-
**Quantitative dyadic-to-global passage** (`lem:dyadic-global`).
If, for all large `j`, the dyadic block `[2^j, 2^{j+1})` meets `E` in at most
`M · 2^j` points, then the upper density of `E` is at most `2M`.
-/
theorem dyadic_global (E : Set ℕ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ᶠ j in Filter.atTop,
        ((E ∩ Set.Ico (2 ^ j) (2 ^ (j + 1))).ncard : ℝ) ≤ M * 2 ^ j) :
    upperDensity E ≤ 2 * M := by
  -- Step B (general N): For all N ≥ 2^j0, ((E ∩ Set.Icc 1 N).ncard : ℝ) ≤ C + 2*M*N.
  have h_general : ∃ j0 : ℕ, ∀ N ≥ 2 ^ j0, ((E ∩ Set.Icc 1 N).ncard : ℝ) ≤ ((E ∩ Set.Ico 1 (2 ^ j0)).ncard : ℝ) + 2 * M * N := by
    obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, ∀ j ≥ j0, ((E ∩ Set.Ico (2 ^ j) (2 ^ (j + 1))).ncard : ℝ) ≤ M * 2 ^ j := by
      aesop;
    -- By induction on $J$, we can show that for all $J \geq j0$, $ ((E ∩ (Set.Ico 1 (2 ^ (J + 1)))).ncard : ℝ) ≤ C + M * (2 ^ (J + 1) - 2 ^ j0)$.
    have h_induction : ∀ J ≥ j0, ((E ∩ (Set.Ico 1 (2 ^ (J + 1)))).ncard : ℝ) ≤ ((E ∩ (Set.Ico 1 (2 ^ j0))).ncard : ℝ) + M * (2 ^ (J + 1) - 2 ^ j0) := by
      intro J hJ;
      induction hJ <;> simp_all +decide [ pow_succ' ];
      · have h_union : (E ∩ Set.Ico 1 (2 * 2 ^ j0)).ncard ≤ (E ∩ Set.Ico 1 (2 ^ j0)).ncard + (E ∩ Set.Ico (2 ^ j0) (2 * 2 ^ j0)).ncard := by
          convert Set.ncard_union_le _ _ using 2;
          grind;
        exact le_trans ( Nat.cast_le.mpr h_union ) ( by push_cast; linarith [ hj0 j0 le_rfl ] );
      · have h_union : (E ∩ Set.Ico 1 (2 * (2 * 2 ^ ‹_›))).ncard ≤ (E ∩ Set.Ico 1 (2 * 2 ^ ‹_›)).ncard + (E ∩ Set.Ico (2 * 2 ^ ‹_›) (2 * (2 * 2 ^ ‹_›))).ncard := by
          convert Set.ncard_union_le _ _ using 2;
          grind;
        have := hj0 ( ‹_› + 1 ) ( by linarith ) ; simp_all +decide [ pow_succ' ];
        linarith [ ( by norm_cast : ( E ∩ Set.Ico 1 ( 2 * ( 2 * 2 ^ _ ) ) |> Set.ncard : ℝ ) ≤ ( E ∩ Set.Ico 1 ( 2 * 2 ^ _ ) |> Set.ncard : ℝ ) + ( E ∩ Set.Ico ( 2 * 2 ^ _ ) ( 2 * ( 2 * 2 ^ _ ) ) |> Set.ncard : ℝ ) ) ];
    refine' ⟨ j0, fun N hN => le_trans _ ( le_trans ( h_induction ( Nat.log 2 N ) ( Nat.le_log_of_pow_le ( by norm_num ) hN ) ) _ ) ⟩;
    · gcongr;
      · exact Set.Finite.subset ( Set.finite_Ico 1 ( 2 ^ ( Nat.log 2 N + 1 ) ) ) fun x hx => hx.2;
      · exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    · norm_num [ mul_assoc ];
      rw [ mul_left_comm ];
      gcongr;
      exact le_trans ( sub_le_self _ <| by positivity ) <| mod_cast by rw [ pow_succ' ] ; linarith [ Nat.pow_log_le_self 2 <| show N ≠ 0 by linarith [ Nat.one_le_pow j0 2 zero_lt_two ] ] ;
  obtain ⟨ j0, hj0 ⟩ := h_general; refine' le_of_forall_pos_le_add fun ε εpos => _; refine' Filter.limsup_le_of_le _ _ ;
  · refine' ⟨ 0, _ ⟩ ; norm_num;
    exact fun a x hx => le_trans ( by positivity ) ( hx _ le_rfl );
  · filter_upwards [ Filter.eventually_ge_atTop ( 2 ^ j0 ), Filter.eventually_gt_atTop ⌈ ( ( E ∩ Set.Ico 1 ( 2 ^ j0 ) ).ncard : ℝ ) / ε⌉₊ ] with N hN₁ hN₂ using by rw [ div_le_iff₀ ( Nat.cast_pos.mpr <| by linarith [ Nat.one_le_pow j0 2 zero_lt_two ] ) ] ; nlinarith [ Nat.le_ceil ( ( ( E ∩ Set.Ico 1 ( 2 ^ j0 ) ).ncard : ℝ ) / ε ), mul_div_cancel₀ ( ( E ∩ Set.Ico 1 ( 2 ^ j0 ) ).ncard : ℝ ) εpos.ne', hj0 N hN₁, show ( N : ℝ ) ≥ ⌈ ( ( E ∩ Set.Ico 1 ( 2 ^ j0 ) ).ncard : ℝ ) / ε⌉₊ + 1 by exact_mod_cast hN₂ ] ;

end Erdos731
end

-- === Erdos731.FirstMoment ===
section
/-!
# The Kummer carry gateway for the first-moment layer

This file develops the *arithmetic core* of the first-moment estimates
(`lem:carry-word`, `lem:prime-mean`) of the paper
*'A Resolution of Erdős Problem 731 under Dyadic Regularity'* (arXiv:2606.29062):
the exact description, via Kummer's theorem, of when a prime `p` fails to divide
the central binomial coefficient `B n = (2n choose n)`.

By Kummer's theorem the `p`-adic valuation of `B n = (n+n).choose n` counts the
carries when adding `n` to itself in base `p`; equivalently

  `(p-1) · v_p(B n) = 2·S_p(n) − S_p(2n)`,

where `S_p(m) = (Nat.digits p m).sum` is the base-`p` digit sum.  Hence:

* `prime_not_dvd_centralBinom_iff_digitsum` — `p ∤ B n ↔ 2·S_p(n) = S_p(2n)`
  (no carries when doubling `n` in base `p`);
* `prime_not_dvd_centralBinom_iff_digits` — `p ∤ B n ↔` every base-`p` digit of
  `n` is `< p/2` (`2·dᵢ < p`), the 'restricted digit' description that drives
  the density count.

These are unconditional and require only Mathlib's Kummer theorem.
-/

namespace Erdos731

open scoped BigOperators
open Nat

/-- `B n = (n + n).choose n`. -/
lemma B_eq_choose (n : ℕ) : B n = (n + n).choose n := by
  rw [B, Nat.centralBinom, two_mul]

/-
Subadditivity of the base-`p` digit sum under doubling:
`S_p(2n) ≤ 2·S_p(n)`.  (Doubling can only create carries, which decrease the
digit sum by a multiple of `p-1`.)
-/
lemma digitsum_two_mul_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum := by
  by_contra h;
  -- Let $V m := \text{padicValNat } p (m !)$. By Legendre's theorem, $ (p-1) * V m = m - (p.digits m).sum$ for every $m$.
  set V := fun m => multiplicity p (Nat.factorial m)
  have hV : ∀ m : ℕ, (p - 1) * V m = m - (Nat.digits p m).sum := fun m =>
    Nat.Prime.sub_one_mul_multiplicity_factorial hp
  -- Key inequality: 2 * V n ≤ V (2 * n).
  have h_key : 2 * V n ≤ V (2 * n) := by
    have h_dvd : Nat.factorial n * Nat.factorial n ∣ Nat.factorial (2 * n) := by
      rw [ two_mul ] ; exact Nat.factorial_mul_factorial_dvd_factorial_add _ _;
    have h_le : multiplicity p (Nat.factorial n * Nat.factorial n) ≤ multiplicity p (Nat.factorial (2 * n)) := by
      rw [ ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp ] ;
      exact ( Nat.factorization_le_iff_dvd ( by positivity ) ( by positivity ) ) |>.2 h_dvd p;
    have h_mul : multiplicity p (Nat.factorial n * Nat.factorial n) = 2 * V n := by
      rw [ ← Nat.factorization_def _ hp, Nat.factorization_mul ( by positivity ) ( by positivity ) ]
      dsimp [ V ]
      rw [ ← Nat.factorization_def _ hp ]
      ring
    exact h_mul ▸ h_le
  have := hV n; have := hV ( 2 * n ) ; rw [ eq_tsub_iff_add_eq_of_le ] at *;
  · nlinarith [ Nat.sub_pos_of_lt hp.one_lt ];
  · exact Nat.digit_sum_le _ _;
  · exact Nat.digit_sum_le _ _

/-
**Digit-sum form of the missing-prime condition.**  A prime `p` fails to
divide the central binomial coefficient `B n` exactly when there are no carries
in doubling `n` in base `p`, i.e. `2·S_p(n) = S_p(2n)`.
-/
lemma prime_not_dvd_centralBinom_iff_digitsum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ (p ∣ B n) ↔ 2 * (Nat.digits p n).sum = (Nat.digits p (2 * n)).sum := by
  constructor;
  · intro h_not_div
    have h_eq : (p - 1) * multiplicity p (B n) = 2 * (Nat.digits p n).sum - (Nat.digits p (2 * n)).sum := by
      haveI := Fact.mk hp; rw [ B_eq_choose ] ; simp +decide [ two_mul ] ;
      rw [ sub_one_mul_multiplicity_choose_eq_sub_sum_digits' ];
    rw [ multiplicity_eq_zero_of_not_dvd h_not_div ] at h_eq;
    exact le_antisymm ( le_of_not_gt fun h => by omega ) ( digitsum_two_mul_le hp n );
  · intro h_eq
    have h_kummer : (p - 1) * multiplicity p (B n) = (Nat.digits p n).sum + (Nat.digits p n).sum - (Nat.digits p (2 * n)).sum := by
      have h_kummer : (p - 1) * multiplicity p ((n + n).choose n) = (Nat.digits p n).sum + (Nat.digits p n).sum - (Nat.digits p (n + n)).sum := by
        haveI := Fact.mk hp; rw [ sub_one_mul_multiplicity_choose_eq_sub_sum_digits' ] ;
      simpa only [ two_mul, B_eq_choose ] using h_kummer;
    intro h_dvd
    have h_pos : 1 ≤ multiplicity p (B n) := by
      haveI := Fact.mk hp
      exact one_le_multiplicity_of_dvd (Nat.ne_of_gt (Nat.centralBinom_pos n)) h_dvd
    have h_rhs : (Nat.digits p n).sum + (Nat.digits p n).sum - (Nat.digits p (2 * n)).sum = 0 := by omega
    rw [h_rhs] at h_kummer
    have : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
    nlinarith

/-
**Restricted-digit form of the missing-prime condition.**  A prime `p` fails
to divide `B n` exactly when every base-`p` digit of `n` is less than `p/2`
(equivalently `2·dᵢ < p` for every digit `dᵢ`).
-/
lemma prime_not_dvd_centralBinom_iff_digits {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ (p ∣ B n) ↔ ∀ d ∈ Nat.digits p n, 2 * d < p := by
  constructor;
  · intro h;
    contrapose! h;
    have h_val : multiplicity p (B n) > 0 := by
      have h_val : multiplicity p (B n) = ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (Nat.floor ((2 * n) / p ^ i) - 2 * Nat.floor (n / p ^ i)) := by
        haveI := Fact.mk hp; rw [ show B n = ( 2 * n ).choose n from ?_ ] ; rw [ multiplicity_choose ] ;
        any_goals exact Nat.lt_succ_self _;
        · norm_num [ two_mul, Nat.add_div ( pow_pos hp.pos _ ) ];
        · grind;
        · rw [ B_eq_choose, two_mul ];
      -- Since there exists a digit $d$ in the base-$p$ representation of $n$ such that $p \leq 2d$, there must be a carry when doubling $n$ in base $p$.
      obtain ⟨k, hk⟩ : ∃ k, ⌊2 * n / p ^ k⌋₊ - 2 * ⌊n / p ^ k⌋₊ > 0 := by
        obtain ⟨d, hd₁, hd₂⟩ : ∃ d ∈ Nat.digits p n, p ≤ 2 * d := h
        obtain ⟨k, hk⟩ : ∃ k, d = (n / p ^ k) % p ∧ p ≤ 2 * ((n / p ^ k) % p) := by
          obtain ⟨k, hk⟩ : ∃ k, d = (n / p ^ k) % p := by
            have h_digit : ∀ {n : ℕ} {d : ℕ} {p : ℕ}, Nat.Prime p → d ∈ Nat.digits p n → ∃ k, d = (n / p ^ k) % p := by
              intros n d p hp hd; induction' n using Nat.strong_induction_on with n ih generalizing d; rcases p with ( _ | _ | p ) <;> simp_all +decide ;
              rcases n with ( _ | _ | n ) <;> simp_all +decide [ Nat.div_eq_of_lt ];
              · exact ⟨ 0, by norm_num ⟩;
              · rcases hd with ( rfl | hd );
                · exact ⟨ 0, by norm_num ⟩;
                · obtain ⟨ k, hk ⟩ := ih _ ( Nat.div_le_of_le_mul <| by nlinarith ) hd; use k + 1; simp_all +decide [ Nat.pow_succ', ← Nat.div_div_eq_div_mul ] ;
            exact h_digit hp hd₁;
          grind;
        use k + 1;
        refine' Nat.sub_pos_of_lt _;
        rw [ Nat.lt_iff_add_one_le, Nat.le_floor_iff ( by positivity ), Nat.le_div_iff_mul_le ( by exact pow_pos hp.pos _ ) ];
        norm_num [ pow_succ, Nat.div_div_eq_div_mul ];
        rw [ ← Nat.div_div_eq_div_mul ];
        nlinarith [ Nat.div_add_mod ( n / p ^ k ) p, Nat.mod_lt ( n / p ^ k ) hp.pos, Nat.div_mul_le_self n ( p ^ k ), pow_pos hp.pos k ];
      refine' h_val.symm ▸ lt_of_lt_of_le _ ( Finset.single_le_sum ( fun i _ => Nat.zero_le ( ⌊2 * n / p ^ i⌋₊ - 2 * ⌊n / p ^ i⌋₊ ) ) ( Finset.mem_Ico.mpr ⟨ Nat.pos_of_ne_zero _, _ ⟩ ) );
      exact hk;
      · rintro rfl ; norm_num at hk;
      · refine' Nat.lt_succ_of_le ( Nat.le_log_of_pow_le hp.one_lt _ );
        exact le_of_not_gt fun h => hk.ne' <| Nat.sub_eq_zero_of_le <| Nat.le_of_lt_succ <| by rw [ Nat.div_eq_of_lt h ] ; norm_num;
    contrapose! h_val
    exact (multiplicity_eq_zero_of_not_dvd h_val).le
  · intro h_not_dvd
    apply (prime_not_dvd_centralBinom_iff_digitsum hp n).mpr;
    induction' n using Nat.strong_induction_on with n ih;
    rcases p with ( _ | _ | p ) <;> rcases n with ( _ | _ | n ) <;> norm_num at *;
    · rcases p with ( _ | _ | p ) <;> simp_all +arith +decide [ Nat.div_eq_of_lt ];
      rw [ Nat.mod_eq_of_lt ( by linarith ) ];
    · rw [ show 2 * ( n + 1 + 1 ) = ( n + 1 + 1 ) % ( p + 1 + 1 ) * 2 + ( n + 1 + 1 ) / ( p + 1 + 1 ) * ( p + 1 + 1 ) * 2 by linarith [ Nat.mod_add_div ( n + 1 + 1 ) ( p + 1 + 1 ) ] ];
      norm_num [ show ( n + 1 + 1 ) % ( p + 1 + 1 ) * 2 + ( n + 1 + 1 ) / ( p + 1 + 1 ) * ( p + 1 + 1 ) * 2 = ( n + 1 + 1 ) / ( p + 1 + 1 ) * ( p + 1 + 1 ) * 2 + ( n + 1 + 1 ) % ( p + 1 + 1 ) * 2 by ring, Nat.add_mul_div_left ];
      norm_num [ show ( n + 1 + 1 ) / ( p + 1 + 1 ) * ( p + 1 + 1 ) * 2 + ( n + 1 + 1 ) % ( p + 1 + 1 ) * 2 = ( p + 1 + 1 ) * ( ( n + 1 + 1 ) / ( p + 1 + 1 ) * 2 ) + ( n + 1 + 1 ) % ( p + 1 + 1 ) * 2 by ring, Nat.add_mul_div_left ];
      rw [ show ( ( p + 1 + 1 ) * ( ( n + 1 + 1 ) / ( p + 1 + 1 ) * 2 ) + ( n + 1 + 1 ) % ( p + 1 + 1 ) * 2 ) / ( p + 1 + 1 ) = ( n + 1 + 1 ) / ( p + 1 + 1 ) * 2 + ( ( n + 1 + 1 ) % ( p + 1 + 1 ) * 2 ) / ( p + 1 + 1 ) from ?_ ];
      · rw [ show ( n + 1 + 1 ) * 2 % ( p + 1 + 1 ) = ( n + 1 + 1 ) % ( p + 1 + 1 ) * 2 % ( p + 1 + 1 ) by simp +decide [ Nat.mul_mod ] ];
        rw [ Nat.mod_eq_of_lt ( by linarith : ( n + 1 + 1 ) % ( p + 1 + 1 ) * 2 < p + 1 + 1 ) ];
        rw [ show ( n + 1 + 1 ) % ( p + 1 + 1 ) * 2 / ( p + 1 + 1 ) = 0 from Nat.div_eq_of_lt <| by linarith ] ; simp +arith +decide;
        exact ih _ ( Nat.div_le_of_le_mul <| by nlinarith ) h_not_dvd.2;
      · norm_num [ Nat.add_div ];
        exact Nat.le_of_lt_succ ( Nat.mod_lt _ ( Nat.succ_pos _ ) )

end Erdos731
end
