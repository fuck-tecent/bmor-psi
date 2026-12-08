import Mathlib
import Conjectures.Erdos.P731.Part02
import Conjectures.Erdos.P731.Part16
import Conjectures.Erdos.P731.Part25
import Conjectures.Erdos.P731.Part26

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripDataReduction ===
section
/-!
# Reduction of `StripVarianceAnalytic` to concrete strip data

This file packages the *remaining* deep analytic inputs of the moving-base strip
variance theorem (arXiv:2606.29062, `sec:strip`) as a single `Prop`, `StripData`,
phrased entirely in terms of the concrete strip minorant `w_p` and counter `S_d`
defined in `StripCounter.lean`, and proves

  `stripVarianceAnalytic_of_stripData : StripData → StripVarianceAnalytic`.

Composed with the already-proved chain
`StripVarianceAnalytic → StripVarianceMoments → MesoscopicTailBounds → thm:main`,
this shows the *entire* remaining obligation of the paper reduces to `StripData`.

`StripData` asserts, uniformly in the shift `z ≥ 1` and for all large dyadic
scales `X`, the existence of a finite set of strip primes `P` (with `d`, `η`, and
a Fourier-truncation error budget `B`) satisfying:

* the **parameter-ledger** facts (`p` prime, `p^{d+1} > 4X`, `p^d/X ≤ 1/8`);
* the **edge prime bound** (`p ≤ 𝓕_X e^{∓z}`);
* the **scale facts** for `M = ∑_p \overline{w_p}` (`0 < M ≤ 1`, `¼e^{-2z} ≤ M`
  at the lower edge; `1 ≤ M`, `¼e^{2z} ≤ M` at the upper edge) — these encode
  `M_d ≍ e^{∓2z}` (`lem:strip-prime-count`, `lem:saddle-comparison`) and the
  per-prime mean `\overline{w_p} = A_d(1+o(1))` (`eq:strip-mean-explicit`);
* the **packet `L²` bound** `∑_p ‖w_p - \overline{w_p}‖_{2,X} ≤ B` with
  `B² ≤ c·M` (the additive-large-sieve / packet-energy input, `eq:strip-var`).

These are exactly the two genuinely deep estimates (per-prime mean and packet
`L²` mass) plus the PNT/saddle scale — everything else is now discharged.
-/

namespace Erdos731

open scoped BigOperators

/-- The concrete remaining inputs of the strip variance theorem, packaged as a
`Prop`. -/
def StripData : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      (∃ (eta B : ℝ) (P : Finset ℕ) (d : ℕ),
          (∀ p ∈ P, p.Prime) ∧
          (∀ p ∈ P, 4 * X ≤ p ^ (d + 1)) ∧
          (∀ p ∈ P, ((p ^ d : ℕ) : ℝ) / X ≤ 1 / 8) ∧
          (∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp (-z)) ∧
          0 < (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤ 1 ∧
          (1 / 4) * Real.exp (-2 * z)
            ≤ (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (∑ p ∈ P, l2X X (fun n => wp eta p d n
              - periodMean (p ^ d) (fun m => wp eta p d m))) ≤ B ∧
          B ^ 2 ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ∧
      (∃ (eta B : ℝ) (P : Finset ℕ) (d : ℕ),
          (∀ p ∈ P, p.Prime) ∧
          (∀ p ∈ P, 4 * X ≤ p ^ (d + 1)) ∧
          (∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp z) ∧
          1 ≤ (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (1 / 4) * Real.exp (2 * z)
            ≤ (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (∑ p ∈ P, l2X X (fun n => wp eta p d n
              - periodMean (p ^ d) (fun m => wp eta p d m))) ≤ B ∧
          B ^ 2 ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)))

/-
**The concrete strip data implies the analytic strip estimates.**
Combining the two edge reductions `stripVarianceAnalytic_lower_of_data` and
`stripVarianceAnalytic_upper_of_data`.
-/
theorem stripVarianceAnalytic_of_stripData (h : StripData) : StripVarianceAnalytic := by
  obtain ⟨ c, hc₁, hc₂ ⟩ := h;
  refine' ⟨ c + 3, by linarith, fun z hz => _ ⟩;
  obtain ⟨ X₀, hX₀ ⟩ := hc₂ z hz;
  refine' ⟨ X₀, fun X hX₁ hX₂ => _ ⟩;
  obtain ⟨ ⟨ eta, B, P, d, hP, hd, hqX, hy, hMpos, hMle1, hMsaddle, hL2, hBc ⟩, ⟨ eta', B', P', d', hP', hd', hy', hMge1, hMsaddle', hL2', hBc' ⟩ ⟩ := hX₀ X hX₁ hX₂;
  refine' ⟨ _, _ ⟩;
  · apply stripVarianceAnalytic_lower_of_data eta P d X (by linarith) z c B hP hd hqX hy hMpos hMle1 hMsaddle hL2 hBc;
  · obtain ⟨ T, Md', hT₁, hT₂, hT₃, hT₄, hT₅ ⟩ := stripVarianceAnalytic_upper_of_data eta' P' d' X z c B' hP' hd' hy' hMge1 hMsaddle' hL2' hBc';
    exact ⟨ T, Md', hT₁, hT₂, hT₃, by nlinarith, hT₅ ⟩

/-- **The concrete strip data implies the mesoscopic tail bounds** (`thm:main`).
Composing `stripVarianceAnalytic_of_stripData` with the already-proved chain
`StripVarianceAnalytic → StripVarianceMoments → MesoscopicTailBounds`.  Together
with the downstream resolution-under-dyadic-regularity theorems (which all consume
`MesoscopicTailBounds`), this shows the entire remaining obligation of the paper
is exactly `StripData`. -/
theorem mesoscopicTailBounds_of_stripData (h : StripData) : MesoscopicTailBounds :=
  mesoscopic_of_stripVariance
    (stripVarianceMoments_of_analytic (stripVarianceAnalytic_of_stripData h))


/-- Cancellation-sensitive form of the remaining strip input.  The Fourier
packet argument controls the norm of the complete centered sum, not the sum of
the separate primewise norms. -/
def StripAggregateData : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      (∃ (eta B : ℝ) (P : Finset ℕ) (d : ℕ),
          (∀ p ∈ P, p.Prime) ∧
          (∀ p ∈ P, 4 * X ≤ p ^ (d + 1)) ∧
          (∀ p ∈ P, ((p ^ d : ℕ) : ℝ) / X ≤ 1 / 8) ∧
          (∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp (-z)) ∧
          0 < (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤ 1 ∧
          (1 / 4) * Real.exp (-2 * z)
            ≤ (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          l2X X (fun n => Sd eta P d n -
            ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤ B ∧
          B ^ 2 ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ∧
      (∃ (eta B : ℝ) (P : Finset ℕ) (d : ℕ),
          (∀ p ∈ P, p.Prime) ∧
          (∀ p ∈ P, 4 * X ≤ p ^ (d + 1)) ∧
          (∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp z) ∧
          1 ≤ (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (1 / 4) * Real.exp (2 * z)
            ≤ (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          l2X X (fun n => Sd eta P d n -
            ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤ B ∧
          B ^ 2 ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)))

/-
The earlier primewise formulation implies the aggregate one by
Minkowski.  Thus `StripAggregateData` is a genuine weakening that matches the
cancellation-sensitive conclusion of the packet large sieve.
-/
theorem stripAggregateData_of_stripData (h : StripData) : StripAggregateData := by
  obtain ⟨ c, hc₀, hc ⟩ := h;
  use c, hc₀;
  intro z hz
  obtain ⟨ X₀, hX₀ ⟩ := hc z hz
  use X₀
  intro X hX₁ hX₂
  obtain ⟨ ⟨ eta, B, P, d, hP, hd, hqX, hy, hMpos, hMle1, hMsaddle, hL2, hBc ⟩, ⟨ eta', B', P', d', hP', hd', hy', hMge1, hMsaddle', hL2', hBc' ⟩ ⟩ := hX₀ X hX₁ hX₂;
  refine' ⟨ ⟨ eta, B, P, d, hP, hd, hqX, hy, hMpos, hMle1, hMsaddle, _, hBc ⟩, ⟨ eta', B', P', d', hP', hd', hy', hMge1, hMsaddle', _, hBc' ⟩ ⟩;
  · convert l2X_sum_le X P ( fun p n => wp eta p d n - periodMean ( p ^ d ) ( fun m => wp eta p d m ) ) |> le_trans <| ?_ using 1;
    · unfold Sd; simp +decide [ Finset.sum_sub_distrib ] ;
    · convert hL2 using 1;
  · refine' le_trans _ hL2';
    convert l2X_sum_le X P' ( fun p n => wp eta' p d' n - periodMean ( p ^ d' ) fun m => wp eta' p d' m ) using 1;
    unfold Sd; simp +decide [ Finset.sum_sub_distrib ] ;

/-- Direct variance-scale formulation of the remaining concrete input.
This removes the auxiliary square-root budget `B`: each edge directly assumes
that the squared aggregate `L²` norm is `O(M)`. -/
def StripVarianceData : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      (∃ (eta : ℝ) (P : Finset ℕ) (d : ℕ),
          (∀ p ∈ P, p.Prime) ∧
          (∀ p ∈ P, 4 * X ≤ p ^ (d + 1)) ∧
          (∀ p ∈ P, ((p ^ d : ℕ) : ℝ) / X ≤ 1 / 8) ∧
          (∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp (-z)) ∧
          0 < (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤ 1 ∧
          (1 / 4) * Real.exp (-2 * z)
            ≤ (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (l2X X (fun n => Sd eta P d n -
            ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ^ 2
              ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ∧
      (∃ (eta : ℝ) (P : Finset ℕ) (d : ℕ),
          (∀ p ∈ P, p.Prime) ∧
          (∀ p ∈ P, 4 * X ≤ p ^ (d + 1)) ∧
          (∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp z) ∧
          1 ≤ (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (1 / 4) * Real.exp (2 * z)
            ≤ (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (l2X X (fun n => Sd eta P d n -
            ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ^ 2
              ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)))

/-
The direct squared-norm formulation supplies the auxiliary aggregate
budget by choosing `B` to be the aggregate norm itself.
-/
theorem stripAggregateData_of_stripVarianceData
    (h : StripVarianceData) : StripAggregateData := by
  obtain ⟨ c, hc₀, hc ⟩ := h;
  use c, hc₀;
  intro z hz
  obtain ⟨X₀, hX₀⟩ := hc z hz;
  refine' ⟨ X₀, fun X hX₁ hX₂ => ⟨ _, _ ⟩ ⟩;
  · obtain ⟨ eta, P, d, hP₁, hP₂, hP₃, hP₄, hP₅, hP₆, hP₇, hP₈ ⟩ := hX₀ X hX₁ hX₂ |>.1;
    use eta, l2X X (fun n => Sd eta P d n - ∑ p ∈ P, periodMean (p ^ d) fun m => wp eta p d m), P, d;
  · obtain ⟨ eta, P, d, hP₁, hP₂, hP₃, hP₄, hP₅, hP₆ ⟩ := hX₀ X hX₁ hX₂ |>.2;
    exact ⟨ eta, _, P, d, hP₁, hP₂, hP₃, hP₄, hP₅, le_rfl, hP₆ ⟩

/-
The aggregate strip data suffices for all downstream analytic estimates.
-/
theorem stripVarianceAnalytic_of_stripAggregateData
    (h : StripAggregateData) : StripVarianceAnalytic := by
  choose c hc h using h;
  refine' ⟨ 3 + c, by positivity, fun z hz => _ ⟩;
  obtain ⟨ X₀, hX₀ ⟩ := h z hz;
  refine' ⟨ X₀, fun X hX₁ hX₂ => ⟨ _, _ ⟩ ⟩;
  · obtain ⟨ eta, B, P, d, hP, hd, hqX, hy, hMpos, hMle1, hMsaddle, hL2, hBc ⟩ := hX₀ X hX₁ hX₂ |>.1;
    have := stripVarianceAnalytic_lower_of_aggregate_data eta P d X hX₂ z c B hP hd hqX hy hMpos hMle1 hMsaddle hL2 hBc;
    simpa only [ add_comm ] using this;
  · obtain ⟨ eta, B, P, d, hP, hd, hy, hMge1, hMsaddle, hL2, hBc ⟩ := hX₀ X hX₁ hX₂ |>.2;
    have := stripVarianceAnalytic_upper_of_aggregate_data eta P d X z ( 3 + c ) B hP hd hy hMge1 hMsaddle hL2 ( by nlinarith );
    exact this

/-- The direct variance-scale input implies the complete analytic strip
statement. -/
theorem stripVarianceAnalytic_of_stripVarianceData
    (h : StripVarianceData) : StripVarianceAnalytic :=
  stripVarianceAnalytic_of_stripAggregateData
    (stripAggregateData_of_stripVarianceData h)

/-- Consequently, the direct aggregate variance estimate implies the paper's
mesoscopic tail theorem. -/
theorem mesoscopicTailBounds_of_stripVarianceData
    (h : StripVarianceData) : MesoscopicTailBounds :=
  mesoscopic_of_stripVariance
    (stripVarianceMoments_of_analytic
      (stripVarianceAnalytic_of_stripVarianceData h))

/-- The cancellation-sensitive packet estimate implies the paper's mesoscopic
tail theorem through the completed probabilistic reductions. -/
theorem mesoscopicTailBounds_of_stripAggregateData
    (h : StripAggregateData) : MesoscopicTailBounds :=
  mesoscopic_of_stripVariance
    (stripVarianceMoments_of_analytic (stripVarianceAnalytic_of_stripAggregateData h))

end Erdos731
end

-- === Erdos731.StripPerPrimeMean ===
section
/-!
# The per-prime complete-period mean (`eq:strip-mean-explicit`)

This file works towards the per-prime mean estimate of the moving-base strip
variance theorem (arXiv:2606.29062, `sec:strip`, `eq:strip-mean-explicit`):
the complete-period mean over a full residue system modulo `q = p^d` of the
strip minorant `w_p(n) = ∏_{j=1}^d φ_{ε_j}({n/p^j})` is `A_d(1+o(1))`.

Rather than the paper's Fourier-truncation route, we use the exact peeling
recursion: separating the top factor `j=d+1` and conditioning on `n mod p^d`
turns the complete-period mean into a `w_p`-weighted average of the discrete
per-coset averages of the top smooth factor `φ_{ε_{d+1}}`.  Since the nested
lower factors depend only on `n mod p^d`, this is an *exact* identity — no
independence of the nested digits is used.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-
**Peeling recursion for the complete-period mean of the strip minorant.**
Separating the top factor `j = d+1` and writing `n = k·p^d + m` with `k < p`,
`m < p^d`, the mean over a complete residue system modulo `p^{d+1}` becomes a
`w_p`-weighted average of the discrete per-coset averages of the top smooth
factor.  This is exact: the lower factors depend only on `m = n mod p^d`.
-/
theorem periodMean_wp_succ (eta : ℝ) (p : ℕ) (hp : 0 < p) (d : ℕ) :
    periodMean (p ^ (d + 1)) (wp eta p (d + 1))
      = (1 / (p : ℝ) ^ d) * ∑ m ∈ Finset.range (p ^ d),
          wp eta p d m *
            ((1 / (p : ℝ)) * ∑ k ∈ Finset.range p,
              phiPer (StripMinorant.epsj eta (d + 1))
                ((k : ℝ) / (p : ℝ) + (m : ℝ) / (p : ℝ) ^ (d + 1))) := by
  unfold periodMean wp;
  -- Reindex the sum over the range of `p^(d+1)` to a sum over `k` and `m`.
  have h_reindex : ∑ r ∈ Finset.range (p ^ (d + 1)), (∏ j ∈ Finset.Icc 1 (d + 1), phiPer (StripMinorant.epsj eta j) (r / p ^ j : ℝ)) =
                 ∑ k ∈ Finset.range p, ∑ m ∈ Finset.range (p ^ d), (∏ j ∈ Finset.Icc 1 (d + 1), phiPer (StripMinorant.epsj eta j) ((k * p ^ d + m) / p ^ j : ℝ)) := by
                   have h_reindex : Finset.range (p ^ (d + 1)) = Finset.image (fun (km : ℕ × ℕ) => km.1 * p ^ d + km.2) (Finset.product (Finset.range p) (Finset.range (p ^ d))) := by
                     ext n; simp [Finset.mem_range, Finset.mem_image];
                     exact ⟨ fun hn => ⟨ n / p ^ d, n % p ^ d, ⟨ Nat.div_lt_of_lt_mul <| by rw [ pow_succ' ] at hn; linarith, Nat.mod_lt _ <| by positivity ⟩, by rw [ Nat.div_add_mod' ] ⟩, by rintro ⟨ a, b, ⟨ ha, hb ⟩, rfl ⟩ ; rw [ pow_succ' ] ; nlinarith ⟩;
                   erw [ h_reindex, Finset.sum_image, Finset.sum_product ];
                   · norm_cast;
                   · intros x hx y hy hxy; have := congr_arg ( · % p ^ d ) hxy; norm_num [ Nat.add_mod, Nat.mod_eq_of_lt, Finset.mem_range.mp ( Finset.mem_product.mp hx |>.2 ), Finset.mem_range.mp ( Finset.mem_product.mp hy |>.2 ) ] at this;
                     aesop;
  -- Split the product into two parts: one for $j \leq d$ and one for $j = d+1$.
  have h_split : ∀ k m : ℕ, (∏ j ∈ Finset.Icc 1 (d + 1), phiPer (StripMinorant.epsj eta j) ((k * p ^ d + m) / p ^ j : ℝ)) =
    (∏ j ∈ Finset.Icc 1 d, phiPer (StripMinorant.epsj eta j) (m / p ^ j : ℝ)) * phiPer (StripMinorant.epsj eta (d + 1)) (k / p + m / p ^ (d + 1) : ℝ) := by
      intro k m; erw [ Finset.prod_Ioc_succ_top ( by norm_num ), mul_comm ] ; norm_num [ add_div, pow_succ, mul_assoc, hp.ne' ] ;
      rw [ mul_comm ];
      refine' congrArg₂ _ ( Finset.prod_congr rfl fun x hx => _ ) _;
      · convert phiPer_add_int _ _ ( k * p ^ ( d - x ) ) using 1 ; ring_nf;
        rw [ show ( p : ℝ ) ^ d = p ^ ( d - x ) * p ^ x by rw [ ← pow_add, Nat.sub_add_cancel ( Finset.mem_Icc.mp hx |>.2 ) ] ] ; ring_nf ; norm_num [ hp.ne' ] ; ring_nf;
      · rw [ mul_comm, mul_div_mul_left _ _ ( by positivity ) ];
  simp_all +decide [ Finset.mul_sum _ _ _, mul_assoc, mul_comm, mul_left_comm, pow_succ' ];
  exact Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring )

/-- The discrete per-coset average of the top smooth factor `φ_{ε_j}` at spacing
`1/p`, with offset `m/p^j`.  This is the 'bracket' produced by the peeling
recursion `periodMean_wp_succ`. -/
noncomputable def phiBracket (eta : ℝ) (p j m : ℕ) : ℝ :=
  (1 / (p : ℝ)) * ∑ k ∈ Finset.range p,
    phiPer (StripMinorant.epsj eta j) ((k : ℝ) / (p : ℝ) + (m : ℝ) / (p : ℝ) ^ j)

lemma phiBracket_nonneg (eta : ℝ) (p j m : ℕ) : 0 ≤ phiBracket eta p j m := by
  unfold phiBracket
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => phiPer_nonneg _ _)

/-
**Upper bound for the per-prime complete-period mean via bracket bounds.**
If each level-`j` bracket is `≤ hi j`, then the complete-period mean is at most
`∏_{j=1}^d hi j`.  Pure induction on `d` from `periodMean_wp_succ` and
nonnegativity of `w_p`; no analysis is used.
-/
theorem periodMean_wp_le (eta : ℝ) (p : ℕ) (hp : 0 < p) (d : ℕ)
    (hi : ℕ → ℝ) (hhi : ∀ j, 0 ≤ hi j)
    (hbnd : ∀ j ∈ Finset.Icc 1 d, ∀ m, m < p ^ (j - 1) → phiBracket eta p j m ≤ hi j) :
    periodMean (p ^ d) (wp eta p d) ≤ ∏ j ∈ Finset.Icc 1 d, hi j := by
  induction' d with d ih generalizing eta p;
  · unfold periodMean wp; aesop;
  · convert le_trans _ ( mul_le_mul_of_nonneg_left ( ih eta p hp fun j hj m hm => hbnd j ( Finset.mem_Icc.mpr ⟨ Finset.mem_Icc.mp hj |>.1, by linarith [ Finset.mem_Icc.mp hj |>.2 ] ⟩ ) m hm ) ( hhi ( d + 1 ) ) ) using 1;
    · erw [ Finset.prod_Ioc_succ_top ( by norm_num ), mul_comm ];
      rfl;
    · convert mul_le_mul_of_nonneg_left ( Finset.sum_le_sum fun m ( hm : m ∈ Finset.range ( p ^ d ) ) => mul_le_mul_of_nonneg_left ( hbnd ( d + 1 ) ( by norm_num ) m ( by simpa using Finset.mem_range.mp hm ) ) ( wp_nonneg eta p d m ) ) ( show 0 ≤ ( 1 / ( p : ℝ ) ^ d ) by positivity ) using 1;
      · convert periodMean_wp_succ eta p hp d using 1 <;> rfl;
      · unfold periodMean; norm_num [ ← Finset.sum_mul _ _ _ ] ; ring;

/-
**Lower bound for the per-prime complete-period mean via bracket bounds.**
If each level-`j` bracket is `≥ lo j ≥ 0`, then the complete-period mean is at
least `∏_{j=1}^d lo j`.  Pure induction on `d`; no analysis is used.
-/
theorem periodMean_wp_ge (eta : ℝ) (p : ℕ) (hp : 0 < p) (d : ℕ)
    (lo : ℕ → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hbnd : ∀ j ∈ Finset.Icc 1 d, ∀ m, m < p ^ (j - 1) → lo j ≤ phiBracket eta p j m) :
    (∏ j ∈ Finset.Icc 1 d, lo j) ≤ periodMean (p ^ d) (wp eta p d) := by
  induction' d with d ih;
  · unfold periodMean wp; norm_num;
  · have h_periodMean_succ : periodMean (p ^ (d + 1)) (wp eta p (d + 1)) = (1 / (p : ℝ) ^ d) * ∑ m ∈ Finset.range (p ^ d), wp eta p d m * phiBracket eta p (d + 1) m := by
      convert periodMean_wp_succ eta p hp d using 1 <;> rfl;
    have h_periodMean_succ : lo (d + 1) * periodMean (p ^ d) (wp eta p d) ≤ periodMean (p ^ (d + 1)) (wp eta p (d + 1)) := by
      have h_periodMean_succ : lo (d + 1) * ((1 / (p : ℝ) ^ d) * ∑ m ∈ Finset.range (p ^ d), wp eta p d m) ≤ (1 / (p : ℝ) ^ d) * ∑ m ∈ Finset.range (p ^ d), wp eta p d m * phiBracket eta p (d + 1) m := by
        rw [ mul_left_comm, Finset.mul_sum _ _ _ ];
        exact mul_le_mul_of_nonneg_left ( Finset.sum_le_sum fun i hi => by nlinarith [ hbnd ( d + 1 ) ( Finset.mem_Icc.mpr ⟨ by linarith, by linarith ⟩ ) i ( by simpa using Finset.mem_range.mp hi ), wp_nonneg eta p d i ] ) ( by positivity );
      unfold periodMean at * ; aesop;
    erw [ Finset.prod_Ioc_succ_top, mul_comm ] <;> norm_num;
    exact le_trans ( mul_le_mul_of_nonneg_left ( ih fun j hj m hm => hbnd j ( Finset.mem_Icc.mpr ⟨ Finset.mem_Icc.mp hj |>.1, Nat.le_succ_of_le ( Finset.mem_Icc.mp hj |>.2 ) ⟩ ) m hm ) ( hlo _ ) ) h_periodMean_succ

end Erdos731
end

-- === Erdos731.StripConcretePackets ===
section
/-!
# Concrete packet coordinates for the truncated Fourier box

The packet decomposition begins by locating the first and second nonzero
Fourier digits.  This file defines those coordinates on the finite index type
used by `StripConcreteFourier` and proves the basic ordering/exhaustion facts.
-/

namespace Erdos731

open Classical

/-- Coordinates on which a Fourier vector has nonzero integer digit. -/
def nonzeroCoords {d K : ℕ} (m : FourierIndex d K) : Finset (Fin d) :=
  Finset.univ.filter fun i => fourierDigit m i ≠ 0

/-
A Fourier index has empty support exactly when it is the zero mode.
-/
theorem nonzeroCoords_eq_empty_iff {d K : ℕ} (m : FourierIndex d K) :
    nonzeroCoords m = ∅ ↔ m = zeroFourierIndex d K := by
  constructor
  · intro h
    funext i
    apply Fin.ext
    change (m i).val = K
    have hz : fourierDigit m i = 0 := by
      by_contra hn
      have hi : i ∈ nonzeroCoords m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
      simpa [h] using hi
    exact_mod_cast sub_eq_zero.mp hz
  · rintro rfl
    simp [nonzeroCoords, fourierDigit_zero]

/-
A nonzero Fourier mode has a nonempty coordinate support.
-/
theorem nonzeroCoords_nonempty {d K : ℕ} {m : FourierIndex d K}
    (hm : m ≠ zeroFourierIndex d K) : (nonzeroCoords m).Nonempty := by
  exact Finset.nonempty_of_ne_empty ( by contrapose! hm; exact ( nonzeroCoords_eq_empty_iff m ) |>.1 hm )

/-- The first nonzero coordinate of a nonzero Fourier mode. -/
def firstNonzero {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) : Fin d :=
  (nonzeroCoords m).min' (nonzeroCoords_nonempty hm)

/-
The first packet coordinate really is nonzero.
-/
theorem fourierDigit_firstNonzero_ne {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) :
    fourierDigit m (firstNonzero m hm) ≠ 0 := by
  exact Finset.mem_filter.mp ( Finset.min'_mem ( nonzeroCoords m ) ( nonzeroCoords_nonempty hm ) ) |>.2

/-
Every coordinate before the first packet coordinate vanishes.
-/
theorem fourierDigit_eq_zero_before_first {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) (i : Fin d)
    (hi : i < firstNonzero m hm) : fourierDigit m i = 0 := by
  contrapose! hi;
  exact Finset.min'_le _ _ ( by simpa [ nonzeroCoords ] using hi )

/-- Coordinates after the first nonzero digit which are themselves nonzero. -/
def laterNonzeroCoords {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) : Finset (Fin d) :=
  (nonzeroCoords m).filter fun i => firstNonzero m hm < i

/-- A mode is terminal when it has no nonzero digit after its leading digit. -/
def IsTerminalMode {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) : Prop :=
  laterNonzeroCoords m hm = ∅

/-- A nonterminal mode has a well-defined second nonzero coordinate. -/
def secondNonzero {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) (hnt : ¬ IsTerminalMode m hm) : Fin d :=
  (laterNonzeroCoords m hm).min' (by
    rw [Finset.nonempty_iff_ne_empty]
    exact hnt)

/-
The second packet coordinate is strictly after the first.
-/
theorem firstNonzero_lt_second {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) (hnt : ¬ IsTerminalMode m hm) :
    firstNonzero m hm < secondNonzero m hm hnt := by
  exact Finset.mem_filter.mp ( Finset.min'_mem _ _ ) |>.2

/-
The second packet coordinate really is nonzero.
-/
theorem fourierDigit_secondNonzero_ne {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) (hnt : ¬ IsTerminalMode m hm) :
    fourierDigit m (secondNonzero m hm hnt) ≠ 0 := by
  exact Finset.mem_filter.mp ( Finset.min'_mem ( laterNonzeroCoords m hm ) ( by rw [ Finset.nonempty_iff_ne_empty ] ; exact hnt ) ) |>.1 |> Finset.mem_filter.mp |>.2

/-
A terminal mode is supported only at its first nonzero coordinate.
-/
theorem terminal_support_singleton {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) (ht : IsTerminalMode m hm) :
    nonzeroCoords m = {firstNonzero m hm} := by
  ext i;
  constructor;
  · intro hi;
    exact Classical.not_not.1 fun h => Finset.notMem_empty i <| ht ▸ Finset.mem_filter.2 ⟨ hi, lt_of_le_of_ne ( Finset.min'_le _ _ hi ) ( Ne.symm <| by aesop ) ⟩;
  · simp +contextual [ nonzeroCoords ];
    exact fun hi => fourierDigit_firstNonzero_ne m hm

end Erdos731
end
