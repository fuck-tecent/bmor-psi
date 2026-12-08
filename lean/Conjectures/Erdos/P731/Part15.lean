import Mathlib
import Conjectures.Erdos.P731.Part06
import Conjectures.Erdos.P731.Part07
import Conjectures.Erdos.P731.Part12
import Conjectures.Erdos.P731.Part13

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.Mesoscopic ===
section
/-!
# The probabilistic assembly of the mesoscopic tail bounds (`thm:main`)

The paper obtains the mesoscopic tail bounds (`thm:main`) from two analytic
inputs — the *first moment* for the missing-prime layers (Lemma
`lem:prime-mean` together with Proposition `prop:higher-powers`) and the
*moving-base strip variance theorem* (`thm:strip-variance`) — by three
elementary probabilistic steps applied on each dyadic block:

* **Markov** for the lower-tail upper bound,
* **Paley–Zygmund** for the lower-tail lower bound,
* **Chebyshev** for the upper-tail bound.

Those two analytic inputs are exactly the pieces that require the *uniform
prime number theorem* and the *Montgomery–Vaughan additive large sieve*, neither
of which is available in the Mathlib version used here.  This file isolates that
dependency precisely: it packages the two moment inputs, *in the blockwise form
in which the proof of `thm:main` actually uses them*, as the hypothesis
`MesoscopicMoments`, and proves — fully and with no proof placeholders — the implication

  `MesoscopicMoments → MesoscopicTailBounds`.

The three probabilistic inequalities (`markov_PP`, `chebyshev_PP`,
`paleyZygmund_PP`) are proved here as standalone, reusable facts about the
dyadic block average.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- The dyadic block average `𝔼_X f = (1/X) ∑_{X ≤ n < 2X} f n`. -/
noncomputable def avg (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico X (2 * X), f n) / X

/-
`PP X E` is the block average of the `0/1` indicator of `E`.
-/
lemma PP_eq_avg_indicator (X : ℕ) (E : Set ℕ) :
    PP X E = avg X (fun n => if n ∈ E then 1 else 0) := by
  -- The sum of the indicator function over the interval [X, 2X) is equal to the cardinality of the set E ∩ [X, 2X).
  have h_sum_indicator : ∑ n ∈ Finset.Ico X (2 * X), (if n ∈ E then 1 else 0 : ℝ) = (Set.ncard (E ∩ Set.Ico X (2 * X))) := by
    simp +decide [ Set.ncard_eq_toFinset_card' ];
  unfold avg PP; aesop;

/-
**Markov's inequality on a dyadic block.**  For `f ≥ 0` and `t > 0`,
`ℙ_X(t ≤ f) ≤ 𝔼_X f / t`.
-/
lemma markov_PP (X : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {t : ℝ} (ht : 0 < t) :
    PP X {n | t ≤ f n} ≤ avg X f / t := by
  by_cases hX : X = 0 <;> simp_all +decide [ PP, avg ];
  rw [ div_right_comm, div_le_div_iff₀ ] <;> try positivity;
  rw [ div_mul_eq_mul_div, le_div_iff₀ ht ];
  rw [ Set.ncard_eq_toFinset_card' ];
  have h_card : ∑ n ∈ Finset.Ico X (2 * X), (if t ≤ f n then 1 else 0) * t ≤ ∑ n ∈ Finset.Ico X (2 * X), f n := by
    exact Finset.sum_le_sum fun n hn => by split_ifs <;> linarith [ hf n ] ;
  convert mul_le_mul_of_nonneg_right h_card ( Nat.cast_nonneg X ) using 1 ; norm_num [ Finset.sum_ite ] ; ring

/-
**Chebyshev's inequality on a dyadic block, at the value `0`.**  For any
`f` and any `M ≠ 0`, the event `{f = 0}` is contained in `{|f - M| ≥ |M|}`, so
`ℙ_X(f = 0) ≤ 𝔼_X((f - M)²) / M²`.
-/
lemma chebyshev_PP (X : ℕ) (f : ℕ → ℝ) {M : ℝ} (hM : M ≠ 0) :
    PP X {n | f n = 0} ≤ avg X (fun n => (f n - M) ^ 2) / M ^ 2 := by
  convert markov_PP X ( fun n => ( f n - M ) ^ 2 ) ( fun n => sq_nonneg _ ) ( show 0 < M ^ 2 by positivity ) |> le_trans ( PP_mono X <| show { n | f n = 0 } ⊆ { n | M ^ 2 ≤ ( f n - M ) ^ 2 } from fun n hn => ?_ ) using 1;
  aesop

/-
**Paley–Zygmund on a dyadic block (positivity form).**  For `f ≥ 0` with
positive second moment, `ℙ_X(0 < f) ≥ (𝔼_X f)² / 𝔼_X(f²)`.
-/
lemma paleyZygmund_PP (X : ℕ) (hX : 1 ≤ X) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (h2 : 0 < avg X (fun n => (f n) ^ 2)) :
    (avg X f) ^ 2 / avg X (fun n => (f n) ^ 2) ≤ PP X {n | 0 < f n} := by
  convert div_le_of_le_mul₀ ?_ ?_ ?_ using 1;
  · infer_instance;
  · positivity;
  · exact PP_nonneg X _;
  · rw [ PP_eq_avg_indicator, avg, avg ];
    -- Applying the Cauchy-Schwarz inequality to the sums.
    have h_cauchy_schwarz : (∑ n ∈ Finset.Ico X (2 * X), f n) ^ 2 ≤ (∑ n ∈ Finset.Ico X (2 * X), if n ∈ {n | 0 < f n} then 1 else 0) * (∑ n ∈ Finset.Ico X (2 * X), f n ^ 2) := by
      have h_cauchy_schwarz : ∀ (S : Finset ℕ) (g h : ℕ → ℝ), (∀ n ∈ S, 0 ≤ g n ∧ 0 ≤ h n) → (∑ n ∈ S, g n * h n)^2 ≤ (∑ n ∈ S, g n^2) * (∑ n ∈ S, h n^2) :=
        fun S g h _ => Finset.sum_mul_sq_le_sq_mul_sq S g h
      convert h_cauchy_schwarz ( Finset.Ico X ( 2 * X ) ) ( fun n => if 0 < f n then 1 else 0 ) ( fun n => f n ) _ using 1 <;> norm_num;
      · exact congr_arg ( · ^ 2 ) ( Finset.sum_congr rfl fun n hn => by split_ifs <;> linarith [ hf n ] );
      · exact fun n _ _ => ⟨ by split_ifs <;> norm_num, hf n ⟩;
    unfold avg; rw [ div_mul_div_comm ] ; rw [ div_pow ] ; rw [ div_le_div_iff₀ ] <;> first | positivity | nlinarith;

/-- **The two blockwise moment inputs of `thm:main`.**

This is the faithful packaging of the analytic content that the proof of
`thm:main` feeds into the probabilistic assembly.  There are absolute constants
`c₁,c₂,c₃ > 0` such that, for every fixed real `z ≥ 1` and all sufficiently
large `X`:

* **(first moment / Markov input)** there is a nonnegative 'support counter'
  `g` on the block dominating the lower event `{A ≤ 𝓕_X e^{-z}}` (i.e. `g ≥ 1`
  there) with small mean `𝔼_X g ≤ c₂ e^{-2z}` — this is `𝔼_X Σ_y ≪ e^{-2z}`,
  Lemma `lem:prime-mean` + Proposition `prop:higher-powers`;
* **(strip variance / Paley–Zygmund input)** there is a nonnegative strip
  minorant `S` supported inside the lower event `{A ≤ 𝓕_X e^{-z}}` with second
  moment controlled so that `(𝔼_X S)² / 𝔼_X(S²) ≥ c₁ e^{-2z}`;
* **(strip variance / Chebyshev input)** there is a nonnegative strip
  minorant `T` with mean `M ≠ 0` whose vanishing set contains the upper event
  `{A > 𝓕_X e^{z}}`, with `𝔼_X((T - M)²) / M² ≤ c₃ e^{-2z}`.

All three existentials are exactly the conclusions of `thm:strip-variance`
(`eq:strip-mean`, `eq:strip-var`) and the first-moment lemmas, transcribed into
the blockwise probabilistic language of the `thm:main` proof. -/
def MesoscopicMoments : Prop :=
  ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
    ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      (∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧
          eventAle (calF X * Real.exp (-z)) ⊆ {n | 1 ≤ g n} ∧
          avg X g ≤ c₂ * Real.exp (-2 * z)) ∧
      (∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧
          {n | 0 < S n} ⊆ eventAle (calF X * Real.exp (-z)) ∧
          0 < avg X (fun n => (S n) ^ 2) ∧
          c₁ * Real.exp (-2 * z) ≤ (avg X S) ^ 2 / avg X (fun n => (S n) ^ 2)) ∧
      (∃ (T : ℕ → ℝ) (M : ℝ), M ≠ 0 ∧
          eventAgt (calF X * Real.exp z) ⊆ {n | T n = 0} ∧
          avg X (fun n => (T n - M) ^ 2) / M ^ 2 ≤ c₃ * Real.exp (-2 * z))

/-
**The mesoscopic tail bounds follow from the two blockwise moment inputs.**

This is the full probabilistic assembly of `thm:main` (proof of Theorem
`thm:main`): Markov gives the lower-tail upper bound, Paley–Zygmund gives the
matching lower bound, and Chebyshev gives the upper-tail bound.  It is proved
here completely, with no proof placeholders; the remaining content of `thm:main` is exactly
`MesoscopicMoments`, i.e. the first moment and the strip variance, which require
the uniform PNT and the additive large sieve.
-/
theorem mesoscopic_of_moments (h : MesoscopicMoments) : MesoscopicTailBounds := by
  obtain ⟨ c₁, c₂, c₃, hc₁, hc₂, hc₃, h ⟩ := h;
  refine' ⟨ c₁, c₂, c₃, hc₁, hc₂, hc₃, _ ⟩;
  intro z hz
  obtain ⟨X₀, hX₀⟩ := h z hz
  use X₀ + 1
  intro X hX
  simp at *;
  refine' ⟨ _, _, _ ⟩;
  · obtain ⟨ S, hS₁, hS₂, hS₃, hS₄ ⟩ := hX₀ X hX.le ( by linarith ) |>.2.1;
    refine' le_trans hS₄ _;
    convert paleyZygmund_PP X ( by linarith ) S hS₁ hS₃ |> le_trans <| PP_mono X hS₂ using 1;
  · obtain ⟨ g, hg₁, hg₂, hg₃ ⟩ := hX₀ X hX.le ( by linarith ) |>.1;
    refine' le_trans ( PP_mono X hg₂ ) _;
    refine' le_trans _ hg₃;
    convert markov_PP X g hg₁ zero_lt_one using 1 ; norm_num [ PP_eq_avg_indicator ];
  · obtain ⟨ T, M, hM, hTsub, hTcheb ⟩ := hX₀ X hX.le ( by linarith ) |>.2.2;
    exact le_trans ( chebyshev_PP X T hM |> le_trans ( PP_mono X hTsub ) ) hTcheb

end Erdos731
end

-- === Erdos731.StripLargeSieveArc ===
section
/-!
# Arc-multiplicity form of the local large sieve (`lem:multiplicity-ls`, applied)

The packet-incidence lemmas of `sec:strip` produce their multiplicity bound in
the geometric form 'every arc of length `X⁻¹` contains at most `R` indexed
frequencies'.  This file converts that hypothesis into the coloring hypothesis of
`largeSieve_mult` and states the resulting arc-multiplicity large sieve.

* `exists_coloring_of_window_bound` — an interval-graph coloring: if every
  half-open window `[a, a+δ)` contains at most `R` of the points, they can be
  `R`-colored with each color class `δ`-separated.
* `largeSieve_mult_arc` — the large sieve for frequencies lying in a common
  window of width `< 1/2` (so nearest-integer distance equals ordinary distance,
  the 'canonical lifts' regime of `lem:canonical-lifts`) with an arc-multiplicity
  bound `R`.
-/

namespace Erdos731.LargeSieve

open scoped BigOperators
open Real Complex

/-
**Interval-graph coloring.**  If every half-open window `[a, a+δ)` contains at
most `R` of the points `x i` (`R ≥ 1`, `δ > 0`), then there is an `R`-coloring
`col` such that any two distinct points of the same color are at distance
`≥ δ`.
-/
lemma exists_coloring_of_window_bound {ι : Type*} [Fintype ι] (x : ι → ℝ) (δ : ℝ)
    (_hδ : 0 < δ) (R : ℕ) (hR : 1 ≤ R)
    (hwin : ∀ a : ℝ, (Finset.univ.filter (fun i => a ≤ x i ∧ x i < a + δ)).card ≤ R) :
    ∃ col : ι → Fin R, ∀ i j, col i = col j → i ≠ j → δ ≤ |x i - x j| := by
  set e0 : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  set rank : ι → ℕ := fun i => (Finset.univ.filter (fun j => x j < x i ∨ (x j = x i ∧ e0 j < e0 i))).card
  have h_rank_inj : Function.Injective rank := by
    intro i j hij
    by_contra h_neq
    have h_lt : x i < x j ∨ (x i = x j ∧ e0 i < e0 j) ∨ (x j < x i ∨ (x j = x i ∧ e0 j < e0 i)) := by
      cases lt_trichotomy ( x i ) ( x j ) <;> cases lt_trichotomy ( e0 i ) ( e0 j ) <;> aesop;
    have h_lt_rank : ∀ i j, x i < x j ∨ (x i = x j ∧ e0 i < e0 j) → rank i < rank j := by
      intro i j hij
      have h_subset : Finset.filter (fun k => x k < x i ∨ (x k = x i ∧ e0 k < e0 i)) Finset.univ ⊂ Finset.filter (fun k => x k < x j ∨ (x k = x j ∧ e0 k < e0 j)) Finset.univ := by
        simp_all +decide [ Finset.ssubset_def, Finset.subset_iff ];
        grind;
      exact Finset.card_lt_card h_subset;
    grind +ring
  have h_rank_lt : ∀ i, rank i < Fintype.card ι := by
    exact fun i => lt_of_lt_of_le ( Finset.card_lt_card ( Finset.filter_ssubset.mpr ⟨ i, by aesop ⟩ ) ) ( by simp +decide )
  have h_monotone : ∀ i j, rank i ≤ rank j → x i ≤ x j := by
    intro i j hij
    by_contra h_contra
    push_neg at h_contra
    have h_rank_gt : rank j < rank i := by
      refine' Finset.card_lt_card _;
      simp +decide [ Finset.ssubset_def, Finset.subset_iff ];
      exact ⟨ fun k hk => Or.inl <| hk.elim ( fun hk => hk.trans h_contra ) fun hk => hk.1.symm ▸ h_contra, j, Or.inl h_contra, le_rfl, fun _ => le_rfl ⟩
    linarith [hij]
  set col : ι → Fin R := fun i => ⟨rank i % R, Nat.mod_lt _ hR⟩
  use col
  intro i j hcol hij
  have h_diff : |(rank i : ℤ) - rank j| ≥ R := by
    simp_all +decide [ Fin.ext_iff];
    exact Int.le_of_dvd ( abs_pos.mpr ( sub_ne_zero.mpr ( mod_cast h_rank_inj.ne hij ) ) ) ( by simpa using Int.ModEq.dvd ( Int.ModEq.symm ( Int.natCast_modEq_iff.mpr hcol ) ) )
  have h_dist : δ ≤ |x i - x j| := by
    -- Consider two cases: $rank i < rank j$ and $rank j < rank i$.
    by_cases h_case : rank i < rank j;
    · -- Consider the set $T := \{k \in \text{univ} \mid \text{rank } i \leq \text{rank } k \leq \text{rank } j\}$.
      set T := Finset.univ.filter (fun k => rank i ≤ rank k ∧ rank k ≤ rank j) with hT_def
      have hT_card : T.card ≥ R + 1 := by
        have hT_card : T.card = Finset.card (Finset.Icc (rank i) (rank j)) := by
          refine' Finset.card_bij ( fun k hk => rank k ) _ _ _ <;> simp +decide [ h_rank_inj.eq_iff ];
          · exact fun k hk => Finset.mem_filter.mp hk |>.2;
          · intro b hb₁ hb₂
            obtain ⟨a, ha⟩ : ∃ a, rank a = b := by
              have h_rank_surj : Finset.image rank Finset.univ = Finset.range (Fintype.card ι) := by
                exact Finset.eq_of_subset_of_card_le ( Finset.image_subset_iff.mpr fun i _ => Finset.mem_range.mpr ( h_rank_lt i ) ) ( by rw [ Finset.card_image_of_injective _ h_rank_inj, Finset.card_range, Finset.card_univ ] );
              exact Finset.mem_image.mp ( h_rank_surj.symm ▸ Finset.mem_range.mpr ( by linarith [ h_rank_lt j ] ) ) |> Exists.imp fun x hx => hx.2
            use a
            aesop;
        simp_all +decide [ abs_of_neg ];
        exact lt_tsub_iff_left.mpr ( by linarith );
      -- By fact 2, every $k \in T$ has $x i \leq x k \leq x j$.
      have hT_subset : T ⊆ Finset.univ.filter (fun k => x i ≤ x k ∧ x k < x i + δ) → False := by
        exact fun h => by have := Finset.card_le_card h; linarith [ hwin ( x i ) ] ;
      contrapose! hT_subset;
      simp_all +decide [ Finset.subset_iff ];
      exact fun k hk₁ hk₂ => by linarith [ abs_lt.mp hT_subset, h_monotone i k hk₁, h_monotone k j hk₂ ] ;
    · have h_dist : δ ≤ |x j - x i| := by
        have h_card : (Finset.univ.filter (fun k => rank j ≤ rank k ∧ rank k ≤ rank i)).card ≥ R + 1 := by
          have h_card : (Finset.image rank (Finset.univ.filter (fun k => rank j ≤ rank k ∧ rank k ≤ rank i))).card ≥ R + 1 := by
            rw [ show ( Finset.image rank { k | rank j ≤ rank k ∧ rank k ≤ rank i } ) = Finset.Icc ( rank j ) ( rank i ) from ?_ ];
            · simp +zetaDelta at *;
              exact Nat.lt_sub_of_add_lt ( by cases abs_cases ( ( Finset.card ( Finset.filter ( fun k => x k < x i ∨ x k = x i ∧ e0 k < e0 i ) Finset.univ ) : ℤ ) - Finset.card ( Finset.filter ( fun k => x k < x j ∨ x k = x j ∧ e0 k < e0 j ) Finset.univ ) ) <;> linarith );
            · ext k
              simp [Finset.mem_image, Finset.mem_Icc];
              constructor <;> intro hk;
              · grind;
              · have h_card : Finset.image rank Finset.univ = Finset.range (Fintype.card ι) := by
                  exact Finset.eq_of_subset_of_card_le ( Finset.image_subset_iff.mpr fun i _ => Finset.mem_range.mpr ( h_rank_lt i ) ) ( by rw [ Finset.card_image_of_injective _ h_rank_inj, Finset.card_range, Finset.card_univ ] );
                exact Exists.elim ( Finset.mem_image.mp ( h_card.symm ▸ Finset.mem_range.mpr ( by linarith [ h_rank_lt i, h_rank_lt j ] ) ) ) fun x hx => ⟨ x, ⟨ by linarith, by linarith ⟩, hx.2 ⟩;
          rwa [ Finset.card_image_of_injective _ h_rank_inj ] at h_card
        contrapose! h_card;
        refine' lt_of_le_of_lt ( Finset.card_le_card _ ) ( Nat.lt_succ_of_le ( hwin ( x j ) ) );
        intro k hk; simp_all +decide [ abs_lt ] ;
        linarith [ h_monotone _ _ hk.1, h_monotone _ _ hk.2 ]
      exact h_dist.trans (by
      rw [ abs_sub_comm ])
  exact h_dist

/-
`nid` equals the ordinary absolute value on differences of size `< 1/2`.
-/
lemma nid_eq_abs_of_lt {y : ℝ} (h : |y| < 1 / 2) : nid y = |y| := by
  unfold nid;
  norm_num [ show round y = 0 by rw [ round_eq ] ; norm_num [ show ⌊y + 1 / 2⌋ = 0 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith [ abs_lt.mp h ], by norm_num; linarith [ abs_lt.mp h ] ⟩ ] ]

/-
**Arc-multiplicity large sieve** (`lem:multiplicity-ls`, canonical-lifts form).
If all frequencies lie in a common window `[c, c + w)` of width `w < 1/2` and
every window of length `δ` contains at most `R` of them, then
`∑_{M ≤ n < M+N} |∑_i c_i e(n θ_i)|² ≤ R (δ⁻¹ + 2π N) ∑_i |c_i|²`.
-/
theorem largeSieve_mult_arc (M N : ℕ) {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (cc : ι → ℂ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (R : ℕ) (hR : 1 ≤ R)
    (c w : ℝ) (hw : w < 1 / 2) (hmem : ∀ i, c ≤ θ i ∧ θ i < c + w)
    (harc : ∀ a : ℝ, (Finset.univ.filter (fun i => a ≤ θ i ∧ θ i < a + δ)).card ≤ R) :
    (∑ n ∈ Finset.Ico M (M + N), ‖∑ i, cc i * e (n * θ i)‖ ^ 2)
      ≤ (R : ℝ) * (δ⁻¹ + 2 * Real.pi * N) * ∑ i, ‖cc i‖ ^ 2 := by
  obtain ⟨col, hcol⟩ := exists_coloring_of_window_bound θ δ hδ R hR harc;
  apply largeSieve_mult M N θ cc δ hδ hδ1 R col;
  intro i j hij hne;
  rw [ nid_eq_abs_of_lt ];
  · exact hcol i j hij hne;
  · grind +splitImp

end Erdos731.LargeSieve
end

section
namespace RequestProject.PNT
open Filter Topology

theorem tendsto_theta_div_id :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) :=
  Chebyshev.tendsto_theta_div_atTop

theorem tendsto_primeCounting_mul_log_div_id :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x)
      atTop (nhds 1) := by
  have hn : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hn).mp Nat.isEquivalent_primeCounting
  change Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
    atTop (nhds 1) at h
  simpa only [div_div_eq_mul_div] using h

end RequestProject.PNT
end

-- === Erdos731.FirstMomentBound ===
section
/-!
# First-moment union bound for the lower-tail event

This file assembles the *combinatorial* half of the first-moment layer of the
paper (`lem:prime-mean`).  Using the exact prime-power description of the
lower-tail event (`eventAle_iff_primePow`) it bounds the block probability of
`{A ≤ t}` by the sum, over prime powers `q ≤ t`, of the 'missing' probabilities
`ℙ_X(q ∤ B)`:

  `ℙ_X(A ≤ t) ≤ ∑_{q ≤ t, q a prime power} ℙ_X(q ∤ B)`.

This is the union bound that the analytic first-moment estimate then sums term
by term (the actual saddle-point summation over primes still requires the
uniform prime number theorem and is not carried out here).
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- **Finite union bound for `PP`.**  The block probability of a finite union is
at most the sum of the block probabilities. -/
lemma PP_biUnion_le {ι : Type*} (X : ℕ) (s : Finset ι) (E : ι → Set ℕ) :
    PP X (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, PP X (E i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; rw [PP]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsub : (⋃ i ∈ insert a s, E i) ⊆ E a ∪ (⋃ i ∈ s, E i) := by
      intro n hn
      simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop] at hn
      obtain ⟨i, (rfl | hi), hni⟩ := hn
      · exact Or.inl hni
      · exact Or.inr (by simp only [Set.mem_iUnion, exists_prop]; exact ⟨i, hi, hni⟩)
    refine le_trans (PP_mono X hsub) (le_trans (PP_union_le X (E a) (⋃ i ∈ s, E i)) ?_)
    gcongr

/-- The set of prime powers in `[2, M]`, as a `Finset`. -/
noncomputable def primePowersUpTo (M : ℕ) : Finset ℕ :=
  (Finset.Icc 2 M).filter (fun q => IsPrimePow q)

/-- **First-moment union bound.**  The block probability of the lower-tail event
`{A ≤ t}` is bounded by the sum, over prime powers `q ≤ ⌊t⌋`, of the missing
probabilities `ℙ_X(q ∤ B)`. -/
theorem PP_eventAle_le_sum (X : ℕ) (t : ℝ) :
    PP X (eventAle t) ≤
      ∑ q ∈ primePowersUpTo ⌊t⌋₊, PP X {n | ¬ (q ∣ B n)} := by
  refine le_trans (PP_mono X ?_) (PP_biUnion_le X (primePowersUpTo ⌊t⌋₊) (fun q => {n | ¬ (q ∣ B n)}))
  intro n hn
  rw [eventAle_iff_primePow] at hn
  obtain ⟨p, k, hp, hk, hpk, hdvd⟩ := hn
  simp only [Set.mem_iUnion]
  refine ⟨p ^ k, ?_, hdvd⟩
  rw [primePowersUpTo, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · calc 2 ≤ p := hp.two_le
      _ ≤ p ^ k := Nat.le_self_pow (by omega) p
  · exact Nat.le_floor hpk
  · exact ⟨p, k, hp.prime, by omega, rfl⟩

/-
**Restricted-digit count.**  For a base `p ≥ 2`, the number of `n < p ^ D`
all of whose base-`p` digits `d` satisfy `2 d < p` (i.e. `d < p / 2`) is exactly
`((p+1)/2) ^ D`.  There are `(p+1)/2 = ⌈p/2⌉` allowed digits at each of the `D`
positions.  This is the exact count underlying the per-prime density term of
`lem:prime-mean`.
-/
lemma restricted_digit_card (p : ℕ) (hp : 2 ≤ p) (D : ℕ) :
    ((Finset.range (p ^ D)).filter (fun n => ∀ d ∈ Nat.digits p n, 2 * d < p)).card
      = ((p + 1) / 2) ^ D := by
  induction' D with D ih generalizing p;
  · simp +zetaDelta at *;
    rw [ Finset.filter_singleton ] ; aesop;
  · -- We can split the range into $p$ blocks of size $p^D$ each.
    have h_split : Finset.filter (fun n => ∀ d ∈ Nat.digits p n, 2 * d < p) (Finset.range (p ^ (D + 1))) = Finset.biUnion (Finset.filter (fun r => 2 * r < p) (Finset.range p)) (fun r => Finset.image (fun m => r + p * m) (Finset.filter (fun n => ∀ d ∈ Nat.digits p n, 2 * d < p) (Finset.range (p ^ D)))) := by
      ext n; simp [Finset.mem_biUnion, Finset.mem_image];
      constructor;
      · intro hn
        use n % p, by
          rcases p with ( _ | _ | p ) <;> simp_all +decide;
          rcases n <;> simp_all +decide [ Nat.mod_eq_of_lt ];
          exact Nat.le_of_lt_succ ( Nat.mod_lt _ ( Nat.succ_pos _ ) ), n / p, by
          rcases p with ( _ | _ | p ) <;> simp_all +decide [ Nat.pow_succ' ];
          exact ⟨ Nat.div_lt_of_lt_mul <| by linarith, fun d hd => hn.2 d <| by cases n <;> aesop ⟩;
        rw [ Nat.mod_add_div ];
      · rintro ⟨ a, ⟨ ha₁, ha₂ ⟩, b, ⟨ hb₁, hb₂ ⟩, rfl ⟩;
        rcases p with ( _ | _ | p ) <;> simp_all +decide [ Nat.pow_succ' ];
        rcases a with ( _ | a ) <;> simp_all +decide [ Nat.add_mul_div_left ];
        · cases b <;> aesop_cat;
        · exact ⟨ by nlinarith, by rw [ Nat.mod_eq_of_lt ] <;> linarith, by simpa [ Nat.div_eq_of_lt ( by linarith : a + 1 < p + 1 + 1 ) ] using hb₂ ⟩;
    rw [ h_split, Finset.card_biUnion ];
    · rw [ Finset.sum_congr rfl fun x hx => Finset.card_image_of_injective _ fun a b h => by nlinarith [ Finset.mem_range.mp ( Finset.mem_filter.mp hx |>.1 ) ] ] ; simp +decide [ *, pow_succ' ];
      rw [ show { r ∈ Finset.range p | 2 * r < p } = Finset.range ( ( p + 1 ) / 2 ) from ?_ ];
      · norm_num;
      · grind;
    · intros r hr s hs hrs; simp_all +decide [ Finset.disjoint_left ] ;
      rintro a x hx₁ hx₂ rfl y hy₁ hy₂; contrapose! hrs; nlinarith [ show x = y by nlinarith ] ;

/-
**Per-prime density bound** (the `k = 1` term of `lem:prime-mean`).  For a
prime `p` and a block `[X, 2X)` with `X ≥ 1`, if `D` is large enough that
`2 X ≤ p ^ D`, then the block probability that `p ∤ B n` is at most
`((p+1)/2) ^ D / X`.  (Every such `n` lies in `[0, p^D)` and, by the Kummer
restricted-digit description, has all base-`p` digits `< p/2`.)
-/
lemma PP_missing_prime_le (X : ℕ) {p : ℕ} (hp : p.Prime) (D : ℕ)
    (hD : 2 * X ≤ p ^ D) :
    PP X {n | ¬ (p ∣ B n)} ≤ (((p + 1) / 2) ^ D : ℕ) / X := by
  refine' div_le_div_of_nonneg_right _ ( Nat.cast_nonneg _ );
  rw_mod_cast [ ← restricted_digit_card p hp.two_le D ];
  rw [ ← Set.ncard_coe_finset ];
  fapply Set.ncard_le_ncard;
  · intro n hn; have := Erdos731.prime_not_dvd_centralBinom_iff_digits hp n; simp_all +decide ;
    linarith;
  · exact Finset.finite_toSet _

end Erdos731
end
