import Mathlib
import Conjectures.Erdos.P731.Part26
import Conjectures.Erdos.P731.Part38

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcretePacketSummation ===
section
/-!
# Uniform finite-coordinate summation of concrete packet weights

The quadratic Fourier decay proved for the concrete smooth minorant gives a
cubic bound for every dyadic coordinate energy.  This file makes the constants
uniform simultaneously over all coordinates in a fixed digit depth.  In
particular, the resulting dyadic packet-weight sums are uniform in the Fourier
cutoff `K`, which is the form needed before passing from finite Fourier boxes to
the strip packet decomposition.
-/

namespace Erdos731

open Classical
open scoped BigOperators Real

/-
At a fixed digit depth, one cubic-decay constant works for every coordinate
and every Fourier cutoff.
-/
theorem exists_uniform_coordinate_cubic_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin d) (K M : ℕ), 0 < M →
      normalizedDyadicEnergy eta i.1 K M ≤ C / (M : ℝ) ^ 3 := by
  have h_exists_Ci : ∀ i : Fin d, ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ K M : ℕ, 0 < M → coordinateDyadicEnergy eta i K M ≤ Ci ^ 2 / (M : ℝ) ^ 3 := by
    intro i
    obtain ⟨L, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ m : ℤ, m ≠ 0 → ‖phiCoeff (StripMinorant.epsj eta (i + 1)) m‖ ≤ L / (2 * Real.pi * |(m : ℝ)|) ^ 2 := by
      apply exists_phiCoeff_quadratic_decay;
      · exact div_pos heta0 ( by positivity );
      · unfold StripMinorant.epsj;
        rw [ div_le_iff₀ ] <;> norm_num <;> nlinarith [ show ( i : ℝ ) + 1 ≥ 1 by linarith ];
    refine' ⟨ L * 2, mul_nonneg hL.1 zero_le_two, fun K M hM => _ ⟩;
    refine' le_trans ( Finset.sum_le_sum fun m hm => pow_le_pow_left₀ ( by positivity ) ( show ‖phiCoeff ( StripMinorant.epsj eta ( i.val + 1 ) ) m‖ ≤ L / ( M : ℝ ) ^ 2 from _ ) 2 ) _;
    · by_cases hm0 : m = 0;
      · simp_all +decide [ digitMagnitudeBlock ];
      · refine le_trans ( hL.2 m hm0 ) ?_;
        gcongr;
        · linarith;
        · have := Finset.mem_filter.mp hm;
          exact le_trans ( mod_cast this.2.1 ) ( le_mul_of_one_le_left ( by positivity ) ( by linarith [ Real.pi_gt_three ] ) );
    · norm_num [ div_pow, mul_pow ];
      rw [ mul_div, div_le_div_iff₀ ] <;> try positivity;
      have := card_digitMagnitudeBlock_le K M;
      nlinarith [ show ( digitMagnitudeBlock K M |> Finset.card : ℝ ) ≤ 2 * M by exact_mod_cast this, show ( 0 : ℝ ) ≤ L ^ 2 * M ^ 3 by exact mul_nonneg ( sq_nonneg _ ) ( pow_nonneg ( Nat.cast_nonneg _ ) _ ) ];
  choose Ci hCi using h_exists_Ci;
  refine' ⟨ ∑ i : Fin d, Ci i ^ 2 / StripMinorant.aj eta ( i + 1 ), Finset.sum_nonneg fun i _ => div_nonneg ( sq_nonneg _ ) ( _ ), fun i K M hM => _ ⟩;
  · exact le_of_lt ( Erdos731.concrete_aj_pos eta heta0 heta1 _ );
  · refine' le_trans _ ( div_le_div_of_nonneg_right ( Finset.single_le_sum ( fun a _ => div_nonneg ( sq_nonneg ( Ci a ) ) ( le_of_lt ( concrete_aj_pos eta heta0 heta1 a ) ) ) ( Finset.mem_univ i ) ) ( by positivity ) );
    convert div_le_div_of_nonneg_right ( hCi i |>.2 K M hM ) ( concrete_aj_pos eta heta0 heta1 i |>.le ) using 1 <;> (try unfold normalizedDyadicEnergy) <;> (try push_cast) <;> ring

/-
The square-root dyadic packet weights for every coordinate have a common
geometric majorant, uniformly in the Fourier cutoff.
-/
theorem exists_uniform_coordinate_packetWeight_majorant
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin d) (K k : ℕ),
      Real.sqrt (((2 : ℕ) ^ k : ℝ) *
        normalizedDyadicEnergy eta i.1 K (2 ^ k)) ≤ C / (2 : ℝ) ^ k := by
  obtain ⟨ C, hC₀, hC ⟩ := exists_uniform_coordinate_cubic_bound eta heta0 heta1 d;
  refine' ⟨ Real.sqrt C, Real.sqrt_nonneg _, fun i K k => _ ⟩;
  convert Real.sqrt_le_sqrt ( mul_le_mul_of_nonneg_left ( hC i K ( 2 ^ k ) ( by positivity ) ) ( by positivity : ( 0 : ℝ ) ≤ 2 ^ k ) ) using 1 ; norm_num [ mul_div_assoc ];
  norm_num [ pow_three, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv ]
  rw [mul_inv_cancel₀ (by positivity : √((2 : ℝ) ^ k) ≠ 0), mul_one]

/-
All finite dyadic packet-weight sums, summed over every coordinate at a
fixed depth, are bounded independently of both the Fourier cutoff and the
number of dyadic scales retained.
-/
theorem exists_uniform_all_coordinates_packetWeight_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q : ℕ),
      ∑ i : Fin d, ∑ k ∈ Finset.range (q + 1),
        Real.sqrt (((2 : ℕ) ^ k : ℝ) *
          normalizedDyadicEnergy eta i.1 K (2 ^ k)) ≤ C := by
  obtain ⟨C0, hC0⟩ := exists_uniform_coordinate_packetWeight_majorant eta heta0 heta1 d;
  use d * C0 * 2;
  refine' ⟨ by nlinarith, fun K q => le_trans ( Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hC0.2 i K k ) _ ⟩ ; norm_num [ Finset.sum_div _ _ _ ] ; ring_nf;
  rw [ ← Finset.mul_sum _ _ _ ] ; rw [ geom_sum_eq ] <;> ring_nf <;> norm_num ; nlinarith [ pow_pos ( by norm_num : ( 0 : ℝ ) < 2 ) q ] ;

/-
Products of two coordinate packet weights also have a truncation-uniform
finite total bound.  This is the summability input for packets constrained in
two leading coordinates.
-/
theorem exists_uniform_two_coordinates_packetWeight_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q : ℕ),
      ∑ i : Fin d, ∑ j : Fin d,
        ∑ k ∈ Finset.range (q + 1), ∑ l ∈ Finset.range (q + 1),
          (Real.sqrt (((2 : ℕ) ^ k : ℝ) *
            normalizedDyadicEnergy eta i.1 K (2 ^ k)) *
           Real.sqrt (((2 : ℕ) ^ l : ℝ) *
            normalizedDyadicEnergy eta j.1 K (2 ^ l))) ≤ C := by
  -- Let $D$ be the uniform pointwise bound from `exists_uniform_coordinate_packetWeight_majorant`.
  obtain ⟨D, hD⟩ := exists_uniform_coordinate_packetWeight_majorant eta heta0 heta1 d;
  refine' ⟨ D ^ 2 * d ^ 2 * 4, _, _ ⟩;
  · positivity;
  · intro K q; refine' le_trans ( Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => mul_le_mul ( hD.2 i K k ) ( hD.2 j K l ) ( by positivity ) ( by exact div_nonneg hD.1 ( by positivity ) ) ) _ ; norm_num [ Finset.sum_mul _ _ _, Finset.mul_sum ] ; ring_nf ; norm_num;
    norm_num [ ← Finset.mul_sum _ _ _, ← Finset.sum_mul ];
    rw [ geom_sum_eq ] <;> ring_nf <;> norm_num;
    norm_num [ pow_mul ];
    nlinarith [ show 0 ≤ ( d : ℝ ) ^ 2 * D ^ 2 * ( 1 / 2 ) ^ q by exact mul_nonneg ( mul_nonneg ( sq_nonneg _ ) ( sq_nonneg _ ) ) ( pow_nonneg ( by norm_num ) _ ), show ( 1 / 2 : ℝ ) ^ q ≤ 1 by exact pow_le_one₀ ( by norm_num ) ( by norm_num ) ]

/-
The tails of every coordinate packet-weight sum decay geometrically,
uniformly in the coordinate, Fourier cutoff, and finite upper endpoint.
-/
theorem exists_uniform_coordinate_packetWeight_tail_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin d) (K q n : ℕ),
      ∑ k ∈ Finset.Ico q (q + n),
        Real.sqrt (((2 : ℕ) ^ k : ℝ) *
          normalizedDyadicEnergy eta i.1 K (2 ^ k)) ≤
        C / (2 : ℝ) ^ q := by
  obtain ⟨D, hD_ver, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : Fin d) (K k : ℕ), Real.sqrt ((2 : ℕ) ^ k * normalizedDyadicEnergy eta i.1 K (2 ^ k)) ≤ D / (2 : ℝ) ^ k := by
    exact exists_uniform_coordinate_packetWeight_majorant eta heta0 heta1 d
  refine' ⟨ D * 2, mul_nonneg hD_ver zero_le_two, fun i K q n => le_trans ( Finset.sum_le_sum fun k hk => hD i K k ) _ ⟩ ; ring_nf;
  rw [ Finset.sum_Ico_eq_sum_range ] ; norm_num [ pow_add, ← mul_assoc, ← Finset.mul_sum _ _ _, ← Finset.sum_mul ] ; ring_nf ; norm_num [ hD_ver ] ;
  rw [ geom_sum_eq ] <;> ring_nf <;> norm_num [ hD_ver ]

/-
Summing over all coordinates preserves the geometric tail estimate.
-/
theorem exists_uniform_all_coordinates_packetWeight_tail_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q n : ℕ),
      ∑ i : Fin d, ∑ k ∈ Finset.Ico q (q + n),
        Real.sqrt (((2 : ℕ) ^ k : ℝ) *
          normalizedDyadicEnergy eta i.1 K (2 ^ k)) ≤
        C / (2 : ℝ) ^ q := by
  obtain ⟨ C, hC₁, hC₂ ⟩ := exists_uniform_coordinate_packetWeight_tail_bound eta heta0 heta1 d;
  exact ⟨ d * C, by positivity, fun K q n => le_trans ( Finset.sum_le_sum fun _ _ => hC₂ _ _ _ _ ) ( by simp +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm ] ) ⟩

/-
If at least one of two constrained coordinate scales lies in a high-frequency
tail, the total product packet weight has a uniform geometric bound.
-/
theorem exists_uniform_two_coordinates_one_tail_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K q n m : ℕ),
      ∑ i : Fin d, ∑ j : Fin d,
        ∑ k ∈ Finset.Ico q (q + n), ∑ l ∈ Finset.range (m + 1),
          (Real.sqrt (((2 : ℕ) ^ k : ℝ) *
            normalizedDyadicEnergy eta i.1 K (2 ^ k)) *
           Real.sqrt (((2 : ℕ) ^ l : ℝ) *
            normalizedDyadicEnergy eta j.1 K (2 ^ l))) ≤
        C / (2 : ℝ) ^ q := by
  obtain ⟨C, hC_pos, hC_bound⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin d) (K k : ℕ), Real.sqrt ((2 : ℕ) ^ k * normalizedDyadicEnergy eta i.1 K (2 ^ k)) ≤ C / (2 : ℝ) ^ k := by
    exact exists_uniform_coordinate_packetWeight_majorant eta heta0 heta1 d
  refine' ⟨ C ^ 2 * ( 4 : ℝ ) * d ^ 2, by positivity, fun K q n m => _ ⟩;
  refine' le_trans ( Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => mul_le_mul ( hC_bound i K k ) ( hC_bound j K l ) ( by positivity ) ( by positivity ) ) _;
  norm_num [ ← Finset.mul_sum _ _ _, ← Finset.sum_mul, div_eq_mul_inv ] ; ring_nf ; norm_num;
  rw [ geom_sum_Ico, geom_sum_eq ] <;> norm_num ; ring_nf ; norm_num;
  nlinarith [ show 0 ≤ C ^ 2 * d ^ 2 * ( 1 / 2 ) ^ q by positivity, show 0 ≤ C ^ 2 * d ^ 2 * ( 1 / 2 ) ^ q * ( 1 / 2 ) ^ n by positivity, show 0 ≤ C ^ 2 * d ^ 2 * ( 1 / 2 ) ^ q * ( 1 / 2 ) ^ m by positivity, show ( 1 / 2 : ℝ ) ^ n ≤ 1 by exact pow_le_one₀ ( by norm_num ) ( by norm_num ), show ( 1 / 2 : ℝ ) ^ m ≤ 1 by exact pow_le_one₀ ( by norm_num ) ( by norm_num ) ]

/-
For each Fourier cutoff, all coordinate packet weights form a summable
family over the coordinate and dyadic-scale indices.
-/
theorem summable_all_coordinate_packetWeights
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K : ℕ) :
    Summable (fun x : Fin d × ℕ =>
      Real.sqrt (((2 : ℕ) ^ x.2 : ℝ) *
        normalizedDyadicEnergy eta x.1.1 K (2 ^ x.2))) := by
  obtain ⟨ C, hC₀, hC ⟩ := exists_uniform_coordinate_packetWeight_majorant eta heta0 heta1 d; norm_num at *;
  refine' .of_nonneg_of_le ( fun x => mul_nonneg ( Real.sqrt_nonneg _ ) ( Real.sqrt_nonneg _ ) ) ( fun x => hC x.1 K x.2 ) _;
  have h_summable : Summable (fun k : ℕ => C / 2 ^ k) := by
    simpa only [mul_div_cancel_right₀ C (by norm_num : (2 : ℝ) ≠ 0)] using
      summable_geometric_two' (C * 2);
  rw [ summable_prod_of_nonneg ];
  · exact ⟨ fun _ => h_summable, Summable.of_finite ⟩;
  · exact fun _ => div_nonneg hC₀ ( pow_nonneg zero_le_two _ )

/-
The outer product of a nonnegative summable real family with itself is
summable on the product index type.
-/
lemma summable_nonneg_outer_product
    {α : Type*} (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) :
    Summable (fun x : α × α => f x.1 * f x.2) := by
  refine' summable_of_sum_le _ _;
  exact ( ∑' x, f x ) * ( ∑' x, f x );
  · exact fun _ => mul_nonneg ( hf0 _ ) ( hf0 _ );
  · intro u
    have h_sum_le : ∑ x ∈ u, f x.1 * f x.2 ≤ (∑ x ∈ u.image Prod.fst, f x) * (∑ x ∈ u.image Prod.snd, f x) := by
      rw [ Finset.sum_mul _ _ _ ];
      have h_sum_le : ∑ x ∈ u, f x.1 * f x.2 ≤ ∑ x ∈ u.image Prod.fst, ∑ y ∈ u.image Prod.snd, f x * f y := by
        rw [ ← Finset.sum_product' ];
        exact Finset.sum_le_sum_of_subset_of_nonneg ( fun x hx => Finset.mem_product.mpr ⟨ Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx ⟩ ) fun _ _ _ => mul_nonneg ( hf0 _ ) ( hf0 _ );
      simpa only [ Finset.mul_sum _ _ _ ] using h_sum_le
    generalize_proofs at *; (
    exact h_sum_le.trans ( mul_le_mul ( Summable.sum_le_tsum _ ( fun _ _ => hf0 _ ) hf ) ( Summable.sum_le_tsum _ ( fun _ _ => hf0 _ ) hf ) ( Finset.sum_nonneg fun _ _ => hf0 _ ) ( tsum_nonneg hf0 ) ))

/-
The products of two coordinate packet weights are summable over both
coordinate-scale pairs.
-/
theorem summable_two_coordinate_packetWeights
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K : ℕ) :
    Summable (fun x : (Fin d × ℕ) × (Fin d × ℕ) =>
      Real.sqrt (((2 : ℕ) ^ x.1.2 : ℝ) *
        normalizedDyadicEnergy eta x.1.1.1 K (2 ^ x.1.2)) *
      Real.sqrt (((2 : ℕ) ^ x.2.2 : ℝ) *
        normalizedDyadicEnergy eta x.2.1.1 K (2 ^ x.2.2))) := by
  convert summable_nonneg_outer_product _ _ _;
  rotate_left;
  rotate_left;
  use fun x => Real.sqrt ( 2 ^ x.2 * normalizedDyadicEnergy eta x.1.1 K ( 2 ^ x.2 ) );
  · exact fun x => Real.sqrt_nonneg _;
  · convert summable_all_coordinate_packetWeights eta heta0 heta1 d K using 1;
  · norm_cast;
  · norm_cast

end Erdos731
end

-- === Erdos731.StripConcreteProductTruncation ===
section
/-!
# Product-level Fourier truncation error (`eq:product-truncation`)

The strip minorant `w_p = ∏_{j=1}^d φ_{ε_j}(·/p^j)` is compared with its
Fourier-truncated version `W_p = ∏_{j=1}^d φ_{ε_j,K}(·/p^j)` (arXiv:2606.29062,
`sec:strip`).  Using the one-coordinate pointwise truncation error
`phiPer_sub_phiTrunc_norm_le` and the elementary product-difference telescoping,
this file proves the **uniform** product-level bound

  `‖w_p(n) − W_p(n)‖ ≤ δ · e^δ`,   `δ = ∑_{j<d} e_j`,   `e_j = 2·D_{ε_j}·K^{-R}`,

which is uniform in the prime `p` and the point `n` (each factor has modulus
`≤ 1` and each coordinate error is bounded independently of the argument).  This
is exactly the `hclose` hypothesis consumed by `concrete_centered_l2_of_packet`.
-/

namespace Erdos731

open scoped BigOperators Real
open Classical

/-- **Normed product-difference telescoping.**  Complex analogue of
`Erdos731.StripProduct.prod_range_sub_abs_le`. -/
theorem norm_prod_range_sub_le (d : ℕ) (x y : ℕ → ℂ) :
    ‖∏ j ∈ Finset.range d, x j - ∏ j ∈ Finset.range d, y j‖
      ≤ ∑ r ∈ Finset.range d, ‖x r - y r‖
          * (∏ j ∈ Finset.range r, ‖x j‖)
          * (∏ j ∈ Finset.Ico (r + 1) d, ‖y j‖) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have htri : ‖(∏ j ∈ Finset.range d, x j) * x d - (∏ j ∈ Finset.range d, y j) * y d‖
        ≤ ‖(∏ j ∈ Finset.range d, x j)‖ * ‖x d - y d‖
          + ‖(∏ j ∈ Finset.range d, x j) - ∏ j ∈ Finset.range d, y j‖ * ‖y d‖ := by
      have hid : (∏ j ∈ Finset.range d, x j) * x d - (∏ j ∈ Finset.range d, y j) * y d
          = (∏ j ∈ Finset.range d, x j) * (x d - y d)
            + ((∏ j ∈ Finset.range d, x j) - ∏ j ∈ Finset.range d, y j) * y d := by ring
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
    refine htri.trans ?_
    have h2 : ‖(∏ j ∈ Finset.range d, x j) - ∏ j ∈ Finset.range d, y j‖ * ‖y d‖
        ≤ (∑ r ∈ Finset.range d, ‖x r - y r‖ * (∏ j ∈ Finset.range r, ‖x j‖)
            * (∏ j ∈ Finset.Ico (r + 1) (d + 1), ‖y j‖)) := by
      refine (mul_le_mul_of_nonneg_right ih (norm_nonneg _)).trans (le_of_eq ?_)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.prod_Ico_succ_top (by omega : r + 1 ≤ d)]
      ring
    have h1 : ‖(∏ j ∈ Finset.range d, x j)‖ * ‖x d - y d‖
        ≤ ‖x d - y d‖ * (∏ j ∈ Finset.range d, ‖x j‖)
            * (∏ j ∈ Finset.Ico (d + 1) (d + 1), ‖y j‖) := by
      rw [Finset.Ico_self, Finset.prod_empty, mul_one, Complex.norm_prod]
      exact le_of_eq (by ring)
    linarith

/-- **Product truncation bound `eq:product-truncation`** (complex form).  If every
factor `x j` has modulus `≤ 1` and `y j` approximates `x j` with error `e j ≥ 0`,
then `‖∏ x − ∏ y‖ ≤ (∑ e)·e^{∑ e}`. -/
theorem norm_prod_range_sub_le_delta_exp (d : ℕ) (x y : ℕ → ℂ) (e : ℕ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hx : ∀ j, ‖x j‖ ≤ 1) (hxy : ∀ j, ‖x j - y j‖ ≤ e j) :
    ‖∏ j ∈ Finset.range d, x j - ∏ j ∈ Finset.range d, y j‖
      ≤ (∑ j ∈ Finset.range d, e j) * Real.exp (∑ j ∈ Finset.range d, e j) := by
  refine le_trans (norm_prod_range_sub_le d x y)
    (le_trans (Finset.sum_le_sum
      (g := fun i => e i * Real.exp (∑ j ∈ Finset.Ico (i + 1) d, e j)) ?_) ?_)
  · intro i hi
    refine mul_le_mul ?_ ?_ ?_ ?_
    · exact le_trans (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hx _)) (hxy _)
    · rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
      have hyj : ‖y j‖ ≤ 1 + e j := by
        have h1 : ‖y j‖ ≤ ‖x j‖ + ‖x j - y j‖ := by
          have := norm_sub_le (x j) (x j - y j); simpa using this
        linarith [hx j, hxy j]
      linarith [Real.add_one_le_exp (e j), hyj]
    · positivity
    · exact he i
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (he _)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_iff.mpr fun j hj => Finset.mem_range.mpr (by
        have := Finset.mem_Ico.mp hj; omega)) (fun _ _ _ => he _)

/-- The per-coordinate truncation error `e_j = 2·D_{ε_j}·K^{-R}`, uniform in the
prime and point. -/
noncomputable def edelta (eta : ℝ) (R K : ℕ) (j : ℕ) : ℝ :=
  2 * ((1 / 2 * (StripMinorant.epsj eta (j + 1))⁻¹ ^ (R + 2) *
        StripMinorant.bump0DerivSup (R + 1)) /
      (2 * Real.pi) ^ (R + 1) * (1 / (K : ℝ) ^ R))

theorem edelta_nonneg (eta : ℝ) (h0 : 0 < eta) (R K j : ℕ) : 0 ≤ edelta eta R K j := by
  unfold edelta
  have hb := StripMinorant.bump0DerivSup_nonneg (R + 1)
  have hpos : 0 < StripMinorant.epsj eta (j + 1) := by
    unfold StripMinorant.epsj; positivity
  positivity

/-- **The product-level Fourier truncation error** for the concrete strip
minorant.  The bound is uniform in the prime `p` and the point `n`. -/
theorem wp_sub_WpProduct_norm_le (eta : ℝ) (h0 : 0 < eta) (h1 : eta ≤ 1 / 100)
    (R : ℕ) (hR : 1 ≤ R) (K : ℕ) (hK : 1 ≤ K) (p d n : ℕ) :
    ‖((wp eta p d n : ℝ) : ℂ) - WpProduct eta p d K n‖ ≤
      (∑ j ∈ Finset.range d, edelta eta R K j) *
        Real.exp (∑ j ∈ Finset.range d, edelta eta R K j) := by
  have hepos : ∀ j : ℕ, 0 < StripMinorant.epsj eta (j + 1) := by
    intro j; unfold StripMinorant.epsj; positivity
  have hele : ∀ j : ℕ, StripMinorant.epsj eta (j + 1) ≤ 1 / 20 := by
    intro j; unfold StripMinorant.epsj
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [h1, Nat.cast_nonneg (α := ℝ) j, sq_nonneg ((j : ℝ) + 2)]
  set x : ℕ → ℂ :=
    fun j => ((phiPer (StripMinorant.epsj eta (j + 1)) ((n : ℝ) / (p : ℝ) ^ (j + 1)) : ℝ) : ℂ)
    with hxdef
  set y : ℕ → ℂ :=
    fun j => phiTrunc (StripMinorant.epsj eta (j + 1)) K ((n : ℝ) / (p : ℝ) ^ (j + 1))
    with hydef
  have hwp : ((wp eta p d n : ℝ) : ℂ) = ∏ j ∈ Finset.range d, x j := by
    rw [wp, Complex.ofReal_prod, ← Finset.Ico_add_one_right_eq_Icc 1 d,
      Finset.prod_Ico_eq_prod_range]
    apply Finset.prod_congr rfl; intro i hi; norm_num [hxdef, Nat.add_comm]
  have hWp : WpProduct eta p d K n = ∏ j ∈ Finset.range d, y j := by
    rw [WpProduct, Fin.prod_univ_eq_prod_range
      (fun i => phiTrunc (StripMinorant.epsj eta (i + 1)) K ((n : ℝ) / (p : ℝ) ^ (i + 1))) d]
  rw [hwp, hWp]
  refine norm_prod_range_sub_le_delta_exp d x y (edelta eta R K) ?_ ?_ ?_
  · intro j; exact edelta_nonneg eta h0 R K j
  · intro j
    rw [hxdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (phiPer_nonneg _ _)]
    exact phiPer_le_one _ _
  · intro j
    rw [hxdef, hydef]
    exact phiPer_sub_phiTrunc_norm_le _ (hepos j) (hele j) R hR K hK _

/-- **Real-part form** of the product-level truncation error, giving the uniform
`hclose` estimate `|w_p(n) − Re W_p(n)| ≤ δ·e^δ`. -/
theorem wp_sub_re_WpProduct_le (eta : ℝ) (h0 : 0 < eta) (h1 : eta ≤ 1 / 100)
    (R : ℕ) (hR : 1 ≤ R) (K : ℕ) (hK : 1 ≤ K) (p d n : ℕ) :
    |wp eta p d n - (WpProduct eta p d K n).re| ≤
      (∑ j ∈ Finset.range d, edelta eta R K j) *
        Real.exp (∑ j ∈ Finset.range d, edelta eta R K j) := by
  have hmain := wp_sub_WpProduct_norm_le eta h0 h1 R hR K hK p d n
  have hre : |wp eta p d n - (WpProduct eta p d K n).re|
      = |(((wp eta p d n : ℝ) : ℂ) - WpProduct eta p d K n).re| := by
    simp
  rw [hre]
  exact le_trans (Complex.abs_re_le_norm _) hmain

end Erdos731
end
