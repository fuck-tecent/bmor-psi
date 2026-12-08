import Mathlib
import Conjectures.Erdos.P731.Part02
import Conjectures.Erdos.P731.Part09
import Conjectures.Erdos.P731.Part16
import Conjectures.Erdos.P731.Part18
import Conjectures.Erdos.P731.Part20
import Conjectures.Erdos.P731.Part24

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripCounter ===
section
/-!
# The concrete strip minorant `w_p` (`eq:wp`)

This file gives a concrete definition of the strip minorant of `sec:strip`
(arXiv:2606.29062),
`w_p(n) = ∏_{j=1}^d φ_j({n/p^j})`,
where each `φ_j` is the smooth positive minorant on one period supplied by
`exists_phi` at the smoothing scale `ε_j = η/(100(j+1)²)`, periodized through the
fractional part.  We prove the three structural facts that the strip-mean and
strip-variance assemblies consume:

* `wp_nonneg`  — `0 ≤ w_p(n)`;
* `wp_le_one`  — `w_p(n) ≤ 1` (so `w_p ≤ 𝟙_{\{p∤B_n\}}` in size);
* `wp_periodic` — `w_p` is `p^d`-periodic in `n`.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- The chosen smooth minorant on one period at smoothing scale `ε`
(`0 < ε ≤ 1/20`), extended by `0` outside that scale range. -/
noncomputable def phiMin (ε : ℝ) : ℝ → ℝ :=
  if h : 0 < ε ∧ ε ≤ 1 / 20 then Classical.choose (StripMinorant.exists_phi ε h.1 h.2) else fun _ => 0

lemma phiMin_nonneg (ε : ℝ) (t : ℝ) : 0 ≤ phiMin ε t := by
  unfold phiMin; split_ifs <;> norm_num;
  grind

lemma phiMin_le_one (ε : ℝ) (t : ℝ) : phiMin ε t ≤ 1 := by
  unfold phiMin; split_ifs <;> norm_num;
  grind +revert

/-- The `1`-periodic smooth minorant `t ↦ φ({t})`. -/
noncomputable def phiPer (ε : ℝ) (t : ℝ) : ℝ := phiMin ε (Int.fract t)

lemma phiPer_nonneg (ε : ℝ) (t : ℝ) : 0 ≤ phiPer ε t := phiMin_nonneg ε _

lemma phiPer_le_one (ε : ℝ) (t : ℝ) : phiPer ε t ≤ 1 := phiMin_le_one ε _

/-
`phiPer` is `1`-periodic (invariant under integer shifts).
-/
lemma phiPer_add_int (ε : ℝ) (t : ℝ) (k : ℤ) : phiPer ε (t + k) = phiPer ε t := by
  unfold phiPer; simp +decide ;

/-- The concrete strip minorant `w_p(n) = ∏_{j=1}^d φ_{ε_j}({n/p^j})`. -/
noncomputable def wp (eta : ℝ) (p d : ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 d, phiPer (StripMinorant.epsj eta j) ((n : ℝ) / (p : ℝ) ^ j)

lemma wp_nonneg (eta : ℝ) (p d n : ℕ) : 0 ≤ wp eta p d n := by
  exact Finset.prod_nonneg fun _ _ => phiPer_nonneg _ _

lemma wp_le_one (eta : ℝ) (p d n : ℕ) : wp eta p d n ≤ 1 := by
  exact Finset.prod_le_one₀ ( fun _ _ => by exact phiPer_nonneg _ _ ) fun _ _ => by exact phiPer_le_one _ _;

/-
**`w_p` is `p^d`-periodic.**  (`eq:wp`: `w_p` is periodic modulo `q = p^d`.)
-/
lemma wp_periodic (eta : ℝ) (p d n : ℕ) (hp : 0 < p) :
    wp eta p d (n + p ^ d) = wp eta p d n := by
  refine Finset.prod_congr rfl fun j hj => ?_;
  convert phiPer_add_int _ _ ( p ^ ( d - j ) ) using 1 ; norm_num [ hp.ne', pow_add ] ; ring_nf;
  simp +decide [ hp.ne', show ( p : ℝ ) ^ d = p ^ ( d - j ) * p ^ j by rw [ ← pow_add, Nat.sub_add_cancel ( Finset.mem_Icc.mp hj |>.2 ) ] ]

/-
**Support of the strip minorant** (`eq:wp`, `0 ≤ w_p ≤ 𝟙_{\{p∤B_n\}}`).
On the dyadic block `X ≤ n < 2X` with `p^{d+1} > 4X` (the strip regime), if
`w_p(n) > 0` then `p ∤ B_n`.  Each positive factor `φ_{ε_j}({n/p^j}) > 0` forces
`{n/p^j} ≤ 1/2 - ε_j < 1/2`, i.e. `2·(n mod p^j) < p^j` for every `1 ≤ j ≤ d`,
which is exactly the carry-free strip identity `strip_carryfree_iff`.
-/
lemma wp_support_subset (eta : ℝ) (p d X n : ℕ) (hp : p.Prime)
    (hn₁ : X ≤ n) (hn₂ : n < 2 * X) (hd : 4 * X ≤ p ^ (d + 1))
    (hpos : 0 < wp eta p d n) : ¬ p ∣ B n := by
  apply (strip_carryfree_iff hp hn₁ hn₂ hd).mpr;
  intro j hj₁ hj₂; contrapose! hpos; simp_all +decide [ wp ] ;
  -- Since $p^j \leq 2 * (n \mod p^j)$, we have $\{n/p^j\} \geq 1/2$.
  have h_frac_part : Int.fract ((n : ℝ) / (p : ℝ) ^ j) ≥ 1 / 2 := by
    rw [ Int.fract ];
    rw [ show ⌊ ( n : ℝ ) / p ^ j⌋ = n / p ^ j from Int.floor_eq_iff.mpr ⟨ by rw [ le_div_iff₀ ( pow_pos ( Nat.cast_pos.mpr hp.pos ) _ ) ] ; norm_cast; linarith [ Nat.div_mul_le_self n ( p ^ j ) ], by rw [ div_lt_iff₀ ( pow_pos ( Nat.cast_pos.mpr hp.pos ) _ ) ] ; norm_cast; linarith [ Nat.div_add_mod n ( p ^ j ), Nat.mod_lt n ( pow_pos ( Nat.cast_pos.mpr hp.pos ) j ) ] ⟩ ] ; norm_num [ Nat.mod_eq_of_lt ( show n % p ^ j < p ^ j from Nat.mod_lt _ ( pow_pos ( Nat.cast_pos.mpr hp.pos ) _ ) ) ];
    rw [ le_sub_iff_add_le, le_div_iff₀ ] <;> norm_cast <;> norm_num [ hp.pos ];
    rw [ div_add', div_mul_eq_mul_div, div_le_iff₀ ] <;> norm_cast ; linarith [ Nat.div_add_mod n ( p ^ j ), Nat.mod_lt n ( pow_pos hp.pos j ) ];
  -- Since $\{n/p^j\} \geq 1/2$, we have $\phi_{\epsilon_j}(\{n/p^j\}) = 0$.
  have h_phi_zero : phiMin (StripMinorant.epsj eta j) (Int.fract ((n : ℝ) / (p : ℝ) ^ j)) = 0 := by
    unfold phiMin; split_ifs <;> norm_num at *;
    have := Classical.choose_spec ( StripMinorant.exists_phi ( StripMinorant.epsj eta j ) ( by linarith ) ( by linarith ) );
    exact Classical.not_not.1 fun h => absurd ( this.2.2.2.1 <| subset_tsupport _ h ) ( by intro H; linarith [ H.1, H.2 ] );
  rw [ Finset.prod_eq_zero ( Finset.mem_Icc.mpr ⟨ hj₁, hj₂ ⟩ ) ] ; aesop

/-- The strip counter `S_d(n) = ∑_{p∈P} w_p(n)`. -/
noncomputable def Sd (eta : ℝ) (P : Finset ℕ) (d : ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, wp eta p d n

lemma Sd_nonneg (eta : ℝ) (P : Finset ℕ) (d n : ℕ) : 0 ≤ Sd eta P d n :=
  Finset.sum_nonneg fun p _ => wp_nonneg eta p d n

/-
**Support of the strip counter in the lower event** (`eq:wp` consequence).
On the block `X ≤ n < 2X`, if every `p ∈ P` is prime with `p^{d+1} > 4X` and
`p ≤ y`, then `S_d(n) > 0` implies the least nondivisor `A(n) ≤ y`.  That is,
`{n | 0 < S_d n} ⊆ {n | A n ≤ y}` — the support containment feeding the
lower-edge minorant of `StripVarianceAnalytic`.
-/
lemma Sd_support_le (eta : ℝ) (P : Finset ℕ) (d X n : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hn₁ : X ≤ n) (hn₂ : n < 2 * X)
    (hd : ∀ p ∈ P, 4 * X ≤ p ^ (d + 1))
    (y : ℝ) (hy : ∀ p ∈ P, (p : ℝ) ≤ y)
    (hpos : 0 < Sd eta P d n) : (A n : ℝ) ≤ y := by
  obtain ⟨p, hpP, hp_pos⟩ : ∃ p ∈ P, 0 < wp eta p d n := by
    contrapose! hpos;
    exact Finset.sum_nonpos hpos;
  exact le_trans ( Nat.cast_le.mpr ( A_le_of_not_dvd ( hP p hpP ) ( wp_support_subset eta p d X n ( hP p hpP ) hn₁ hn₂ ( hd p hpP ) hp_pos ) ) ) ( hy p hpP )

/-
**The strip counter vanishes on the upper event** (`eq:wp` consequence).
On the block `X ≤ n < 2X`, if every `p ∈ P` is prime with `p^{d+1} > 4X` and
`p ≤ y < A(n)`, then every strip prime divides `B_n`, so `w_p(n) = 0` and hence
`S_d(n) = 0`.  That is, `{n | y < A n} ⊆ {n | S_d n = 0}` — the vanishing
containment feeding the upper-edge Chebyshev minorant of
`StripVarianceAnalytic`.
-/
lemma Sd_eq_zero_of_A_gt (eta : ℝ) (P : Finset ℕ) (d X n : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hn₁ : X ≤ n) (hn₂ : n < 2 * X)
    (hd : ∀ p ∈ P, 4 * X ≤ p ^ (d + 1))
    (y : ℝ) (hy : ∀ p ∈ P, (p : ℝ) ≤ y) (hA : y < (A n : ℝ)) :
    Sd eta P d n = 0 := by
  refine' Finset.sum_eq_zero fun p hp => _;
  contrapose! hA;
  exact le_trans ( mod_cast A_le_of_not_dvd ( hP p hp ) <| wp_support_subset eta p d X n ( hP p hp ) hn₁ hn₂ ( hd p hp ) <| lt_of_le_of_ne ( wp_nonneg eta p d n ) ( Ne.symm hA ) ) ( hy p hp )

/-- The strip counter restricted to the dyadic block `[X, 2X)` (zero outside),
so that its support is globally contained in the block. -/
noncomputable def SdBlock (eta : ℝ) (P : Finset ℕ) (d X : ℕ) (n : ℕ) : ℝ :=
  if X ≤ n ∧ n < 2 * X then Sd eta P d n else 0

lemma SdBlock_nonneg (eta : ℝ) (P : Finset ℕ) (d X n : ℕ) : 0 ≤ SdBlock eta P d X n := by
  unfold SdBlock; split_ifs with h
  · exact Sd_nonneg eta P d n
  · exact le_refl 0

/-
**Lower-edge support inclusion** (global form).  `{n | 0 < S_d^{block}(n)} ⊆
eventAle y`, whenever every strip prime is `≤ y`, prime, and `p^{d+1} > 4X`.
-/
lemma SdBlock_support_subset_eventAle (eta : ℝ) (P : Finset ℕ) (d X : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hd : ∀ p ∈ P, 4 * X ≤ p ^ (d + 1))
    (y : ℝ) (hy : ∀ p ∈ P, (p : ℝ) ≤ y) :
    {n | 0 < SdBlock eta P d X n} ⊆ eventAle y := by
  intro n hn; by_cases hX : X ≤ n ∧ n < 2 * X <;> simp_all +decide [ SdBlock ] ;
  exact Sd_support_le eta P d X n hP hX.1 hX.2 hd y hy hn

/-
**Upper-edge vanishing inclusion** (global form).  `eventAgt y ⊆
{n | S_d^{block}(n) = 0}`, whenever every strip prime is `≤ y`, prime, and
`p^{d+1} > 4X`.
-/
lemma SdBlock_eventAgt_subset_zero (eta : ℝ) (P : Finset ℕ) (d X : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hd : ∀ p ∈ P, 4 * X ≤ p ^ (d + 1))
    (y : ℝ) (hy : ∀ p ∈ P, (p : ℝ) ≤ y) :
    eventAgt y ⊆ {n | SdBlock eta P d X n = 0} := by
  intro n hn; unfold SdBlock; by_cases h : X ≤ n ∧ n < 2 * X <;> simp_all +decide ;
  exact Sd_eq_zero_of_A_gt eta P d X n hP h.1 h.2 hd y hy hn

/-- **Two-sided block mean for the concrete strip counter.**  Specializing
`strip_mean_two_sided` to `w_p` (nonnegative and `p^d`-periodic), for strip primes
with `p^d/X ≤ ρ ≤ 1/8` the block mean of `S_d` is pinned to a constant factor of
`∑_{p∈P} \overline{w_p}`. -/
theorem Sd_mean_two_sided (eta : ℝ) (P : Finset ℕ) (d X : ℕ) (hX : 0 < X) (ρ : ℝ)
    (hρ : ρ ≤ 1 / 8) (hP : ∀ p ∈ P, p.Prime)
    (hqX : ∀ p ∈ P, ((p ^ d : ℕ) : ℝ) / X ≤ ρ) :
    (1 / 2) * (∑ p ∈ P, periodMean (p ^ d) (fun n => wp eta p d n))
        ≤ avg X (Sd eta P d)
      ∧ avg X (Sd eta P d)
        ≤ (3 / 2) * (∑ p ∈ P, periodMean (p ^ d) (fun n => wp eta p d n)) := by
  have h := strip_mean_two_sided X hX P (fun p => p ^ d) (fun p n => wp eta p d n) ρ hρ
    (fun p hp => pow_pos (hP p hp).pos d)
    (fun p _ n => wp_nonneg eta p d n)
    (fun p hp n => wp_periodic eta p d n (hP p hp).pos)
    hqX
  unfold Sd
  exact h

/-- **Concrete strip variance bound.**  Specializing `strip_variance_assembly` to
the strip counter `S_d`, centered at the per-prime complete-period means: the
block variance of `S_d` around `M = ∑_p \overline{w_p}` is bounded by the square
of the summed packet `L²`-masses. -/
theorem Sd_variance_le (eta : ℝ) (P : Finset ℕ) (d X : ℕ) :
    avg X (fun n => (Sd eta P d n
          - ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ^ 2)
      ≤ (∑ p ∈ P, l2X X (fun n => wp eta p d n
          - periodMean (p ^ d) (fun m => wp eta p d m))) ^ 2 := by
  simpa [Sd] using
    strip_variance_assembly X P (fun p n => wp eta p d n)
      (fun p => periodMean (p ^ d) (fun m => wp eta p d m))

/-
**The lower-edge conjunct of `StripVarianceAnalytic`, reduced to concrete
inputs.**  With the concrete block-restricted strip counter `S = S_d^{block}` and
scale `M = \sum_p \overline{w_p}`, the exact lower-edge existential data of
`StripVarianceAnalytic` is produced from: the parameter-ledger facts (`hP`, `hd`,
`hqX`), the lower-edge prime bound `p \le 𝓕_X e^{-z}` (`hy`), the scale facts
`0 < M \le 1` and `\tfrac14 e^{-2z} \le M` (`hMpos`,`hMle1`,`hMsaddle`), and the
packet `L²` bound (`hL2`,`hBc`).  This isolates precisely the remaining deep
analytic inputs (the scale `M = M_d \asymp e^{-2z}` and the packet `L²` mass).
-/
theorem stripVarianceAnalytic_lower_of_data
    (eta : ℝ) (P : Finset ℕ) (d X : ℕ) (hX : 0 < X) (z : ℝ) (c B : ℝ)
    (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, 4 * X ≤ p ^ (d + 1))
    (hqX : ∀ p ∈ P, ((p ^ d : ℕ) : ℝ) / X ≤ 1 / 8)
    (hy : ∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp (-z))
    (hMpos : 0 < ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hMle1 : (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤ 1)
    (hMsaddle : (1 / 4) * Real.exp (-2 * z)
        ≤ ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hL2 : (∑ p ∈ P, l2X X (fun n => wp eta p d n
          - periodMean (p ^ d) (fun m => wp eta p d m))) ≤ B)
    (hBc : B ^ 2 ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) :
    ∃ (S : ℕ → ℝ) (Md : ℝ), (∀ n, 0 ≤ S n) ∧
      {n | 0 < S n} ⊆ eventAle (calF X * Real.exp (-z)) ∧
      0 < Md ∧ Md ≤ 1 ∧
      (1 / 2) * Md ≤ avg X S ∧
      avg X (fun n => (S n) ^ 2) ≤ (c + 3) * Md ∧
      (1 / 4) * Real.exp (-2 * z) ≤ Md := by
  refine' ⟨ fun n => if X ≤ n ∧ n < 2 * X then Sd eta P d n else 0, ∑ p ∈ P, periodMean ( p ^ d ) fun m => wp eta p d m, _, _, hMpos, hMle1, _, _, hMsaddle ⟩;
  · exact SdBlock_nonneg eta P d X
  · exact SdBlock_support_subset_eventAle eta P d X hP hd (calF X * Real.exp (-z)) hy
  · convert Sd_mean_two_sided eta P d X hX ( 1 / 8 ) ( by norm_num ) hP hqX |> And.left using 1;
    unfold avg; simp +decide [ Finset.sum_ite ] ;
    rw [ Finset.filter_true_of_mem fun x hx => Finset.mem_Ico.mp hx ];
  · refine' le_trans _ ( _ : _ ≤ _ );
    exact avg X ( fun n => ( ∑ p ∈ P, wp eta p d n ) ^ 2 );
    · refine' div_le_div_of_nonneg_right _ ( Nat.cast_nonneg _ );
      exact Finset.sum_le_sum fun n hn => by aesop;
    · apply (strip_lower_edge_moments X hX P (fun p => p ^ d) (fun p n => wp eta p d n) (1 / 8) B c (by norm_num) (fun p hp => pow_pos (hP p hp).pos d) (fun p hp n => wp_nonneg eta p d n) (fun p hp n => wp_periodic eta p d n (hP p hp).pos) hqX hMle1 hL2 hBc).right

/-
**The upper-edge conjunct of `StripVarianceAnalytic`, reduced to concrete
inputs.**  With the concrete block-restricted strip counter `T = S_d^{block}` and
scale `Md' = \sum_p \overline{w_p}`, the exact upper-edge (Chebyshev) existential
data of `StripVarianceAnalytic` is produced from the parameter-ledger facts, the
upper-edge prime bound `p \le 𝓕_X e^{z}`, the scale facts `1 \le Md'` and
`\tfrac14 e^{2z} \le Md'`, and the packet `L²` bound.
-/
theorem stripVarianceAnalytic_upper_of_data
    (eta : ℝ) (P : Finset ℕ) (d X : ℕ) (z : ℝ) (c B : ℝ)
    (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, 4 * X ≤ p ^ (d + 1))
    (hy : ∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp z)
    (hMge1 : 1 ≤ ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hMsaddle : (1 / 4) * Real.exp (2 * z)
        ≤ ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hL2 : (∑ p ∈ P, l2X X (fun n => wp eta p d n
          - periodMean (p ^ d) (fun m => wp eta p d m))) ≤ B)
    (hBc : B ^ 2 ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) :
    ∃ (T : ℕ → ℝ) (Md' : ℝ), (∀ n, 0 ≤ T n) ∧
      eventAgt (calF X * Real.exp z) ⊆ {n | T n = 0} ∧
      1 ≤ Md' ∧
      avg X (fun n => (T n - Md') ^ 2) ≤ c * Md' ∧
      (1 / 4) * Real.exp (2 * z) ≤ Md' := by
  refine' ⟨ SdBlock eta P d X, ∑ p ∈ P, periodMean ( p ^ d ) fun m => wp eta p d m, _, _, _, _, _ ⟩;
  · exact fun _ => SdBlock_nonneg _ _ _ _ _;
  · exact SdBlock_eventAgt_subset_zero eta P d X hP hd _ hy;
  · linarith;
  · refine' le_trans _ ( hBc.trans _ );
    · convert Sd_variance_le eta P d X |> le_trans <| pow_le_pow_left₀ ?_ hL2 2 using 1;
      · unfold SdBlock; simp +decide [ avg ] ;
        exact congrArg₂ _ ( Finset.sum_congr rfl fun x hx => by rw [ if_pos ⟨ Finset.mem_Ico.mp hx |>.1, Finset.mem_Ico.mp hx |>.2 ⟩ ] ) rfl;
      · exact Finset.sum_nonneg fun _ _ => l2X_nonneg _ _;
    · norm_num;
  · exact hMsaddle

/-
Aggregate form of the lower-edge reduction.  Unlike a sum of the
individual primewise norms, this is the cancellation-sensitive `L²` estimate
actually furnished by the packet decomposition.
-/
theorem stripVarianceAnalytic_lower_of_aggregate_data
    (eta : ℝ) (P : Finset ℕ) (d X : ℕ) (hX : 0 < X) (z : ℝ) (c B : ℝ)
    (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, 4 * X ≤ p ^ (d + 1))
    (hqX : ∀ p ∈ P, ((p ^ d : ℕ) : ℝ) / X ≤ 1 / 8)
    (hy : ∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp (-z))
    (hMpos : 0 < ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hMle1 : (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤ 1)
    (hMsaddle : (1 / 4) * Real.exp (-2 * z)
        ≤ ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hL2 : l2X X (fun n => Sd eta P d n -
          ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤ B)
    (hBc : B ^ 2 ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) :
    ∃ (S : ℕ → ℝ) (Md : ℝ), (∀ n, 0 ≤ S n) ∧
      {n | 0 < S n} ⊆ eventAle (calF X * Real.exp (-z)) ∧
      0 < Md ∧ Md ≤ 1 ∧
      (1 / 2) * Md ≤ avg X S ∧
      avg X (fun n => (S n) ^ 2) ≤ (c + 3) * Md ∧
      (1 / 4) * Real.exp (-2 * z) ≤ Md := by
  refine' ⟨ fun n => if X ≤ n ∧ n < 2 * X then Sd eta P d n else 0, ∑ p ∈ P, periodMean ( p ^ d ) fun m => wp eta p d m, _, _, _, _, _, _ ⟩ <;> norm_num;
  any_goals tauto;
  · exact fun n => by split_ifs <;> [ exact Sd_nonneg _ _ _ _ ; exact le_rfl ] ;
  · exact SdBlock_support_subset_eventAle eta P d X hP hd
      (calF X * Real.exp (-z)) hy
  · convert Sd_mean_two_sided eta P d X hX ( 1 / 8 ) ( by norm_num ) hP hqX |> And.left using 1;
    unfold avg; simp +decide [ Finset.sum_ite ] ;
    rw [ Finset.filter_true_of_mem fun x hx => Finset.mem_Ico.mp hx ];
  · refine' ⟨ _, _ ⟩;
    · -- Apply the second moment bound to the aggregate variance.
      have h_second_moment : avg X (fun n => (Sd eta P d n) ^ 2) ≤ (c + 3) * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) := by
        have h_second_moment : avg X (fun n => (Sd eta P d n - ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ^ 2) ≤ B ^ 2 := by
          rw [ ← l2X_sq ];
          exact pow_le_pow_left₀ ( l2X_nonneg _ _ ) hL2 2;
        have hmean := (Sd_mean_two_sided eta P d X hX (1 / 8) (by norm_num) hP hqX).2
        have hm := second_moment_bound X hX (Sd eta P d)
          (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) c (3 / 2)
          hMpos.le hMle1 (by norm_num) (h_second_moment.trans hBc) hmean
        simpa only [show (2 : ℝ) * (3 / 2) = 3 by norm_num] using hm
      refine' le_trans _ h_second_moment;
      refine' div_le_div_of_nonneg_right _ _ <;> norm_num [ Finset.sum_ite ];
      exact Finset.sum_le_sum_of_subset_of_nonneg ( fun x hx => by aesop ) fun _ _ _ => sq_nonneg _;
    · simpa only [ neg_mul ] using hMsaddle

/-
Aggregate form of the upper-edge reduction, consuming the `L²` norm of the
whole centered strip sum rather than the much stronger sum of primewise norms.
-/
theorem stripVarianceAnalytic_upper_of_aggregate_data
    (eta : ℝ) (P : Finset ℕ) (d X : ℕ) (z : ℝ) (c B : ℝ)
    (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, 4 * X ≤ p ^ (d + 1))
    (hy : ∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp z)
    (hMge1 : 1 ≤ ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hMsaddle : (1 / 4) * Real.exp (2 * z)
        ≤ ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hL2 : l2X X (fun n => Sd eta P d n -
          ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤ B)
    (hBc : B ^ 2 ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) :
    ∃ (T : ℕ → ℝ) (Md' : ℝ), (∀ n, 0 ≤ T n) ∧
      eventAgt (calF X * Real.exp z) ⊆ {n | T n = 0} ∧
      1 ≤ Md' ∧
      avg X (fun n => (T n - Md') ^ 2) ≤ c * Md' ∧
      (1 / 4) * Real.exp (2 * z) ≤ Md' := by
  refine' ⟨ fun n => if n < X ∨ n ≥ 2 * X then 0 else SdBlock eta P d X n, ∑ p ∈ P, periodMean ( p ^ d ) fun m => wp eta p d m, _, _, _, _, _ ⟩ <;> norm_num;
  · exact fun n => by split_ifs <;> [ exact le_rfl; exact SdBlock_nonneg _ _ _ _ _ ] ;
  · intro n hn; by_cases hX : X ≤ n <;> by_cases h2X : n < 2 * X <;> simp_all +decide [ SdBlock ] ;
    exact Sd_eq_zero_of_A_gt eta P d X n hP hX h2X hd _ hy hn;
  · linarith;
  · refine' le_trans _ ( hBc.trans _ );
    · refine' le_trans _ ( pow_le_pow_left₀ _ hL2 2 );
      · rw [ l2X_sq ];
        refine' div_le_div_of_nonneg_right ( Finset.sum_le_sum fun n hn => _ ) ( Nat.cast_nonneg _ );
        rw [ if_neg ( by aesop ) ] ; rw [ SdBlock ] ; aesop;
      · exact Real.sqrt_nonneg _;
    · norm_num;
  · linarith

end Erdos731
end
