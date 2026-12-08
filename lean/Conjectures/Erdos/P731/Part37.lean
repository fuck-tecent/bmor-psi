import Mathlib
import Conjectures.Erdos.P731.Part01
import Conjectures.Erdos.P731.Part28
import Conjectures.Erdos.P731.Part36

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteFourierBounds ===
section
/-!
# Pointwise bounds for the concrete Fourier coefficients

These elementary estimates specialize the abstract Fourier bounds to the
chosen smooth minorant. They complement the Parseval energy estimates by giving
explicit decay away from the zero mode.
-/

namespace Erdos731

open Classical MeasureTheory intervalIntegral
open scoped BigOperators Real

/-
Every concrete Fourier coefficient is bounded by the minorant mass.
-/
theorem phiCoeff_norm_le_mass
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) (m : ℤ) :
    ‖phiCoeff ε m‖ ≤ 1 / 2 - 4 * ε := by
  obtain ⟨_, hn, _, hs, _, hm, _⟩ := phiMin_spec ε hε hε'
  have hout : ∀ x ∉ Set.Icc (0 : ℝ) 1, phiMin ε x = 0 := by
    intro x hx
    by_contra hx'
    have hmem := hs (subset_closure (show x ∈ Function.support (phiMin ε) from hx'))
    exact hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hbound := fourierCoeffOn_norm_le (fun t : ℝ => (phiMin ε t : ℂ)) m
  simp_rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn _)] at hbound
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hout, hm] at hbound
  exact hbound

/-
Squared pointwise version of the mass bound.
-/
theorem coordinateCoeffEnergy_le_aj_sq
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i : ℕ) (m : ℤ) :
    coordinateCoeffEnergy eta i m ≤ (StripMinorant.aj eta (i + 1)) ^ 2 := by
  refine' pow_le_pow_left₀ _ _ _;
  · positivity;
  · unfold StripMinorant.epsj StripMinorant.aj;
    refine' phiCoeff_norm_le_mass _ _ _ _ <;> norm_num;
    · positivity;
    · rw [ div_le_iff₀ ] <;> nlinarith [ sq ( i : ℝ ) ]

/-
A finite digit block has energy at most its cardinality times `a_j²`.
-/
theorem coordinateEnergy_finset_le_card_mul_aj_sq
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i : ℕ) (S : Finset ℤ) :
    ∑ m ∈ S, coordinateCoeffEnergy eta i m ≤
      (S.card : ℝ) * (StripMinorant.aj eta (i + 1)) ^ 2 := by
  convert Finset.sum_le_sum fun m hm => coordinateCoeffEnergy_le_aj_sq eta heta0 heta1 i m using 1 ; norm_num [ Finset.sum_const, nsmul_eq_mul ]

/-
Cardinality bound for a signed dyadic magnitude block.
-/
theorem card_digitMagnitudeBlock_le (K M : ℕ) :
    (digitMagnitudeBlock K M).card ≤ 2 * M := by
  by_cases hM : M = 0;
  · unfold digitMagnitudeBlock; aesop;
  · refine' le_trans ( Finset.card_le_card _ ) _;
    exact Finset.image ( fun a : Fin M => ( a : ℤ ) + M ) Finset.univ ∪ Finset.image ( fun a : Fin M => - ( a + M : ℤ ) ) Finset.univ;
    · intro a ha; simp_all +decide [ digitMagnitudeBlock ] ;
      cases abs_cases a <;> [ left; right ] <;> use ⟨ Int.toNat ( |a| - M ), by omega ⟩ <;> norm_num <;> omega;
    · exact le_trans ( Finset.card_union_le _ _ ) ( by rw [ two_mul ] ; exact add_le_add ( Finset.card_image_le.trans ( by norm_num ) ) ( Finset.card_image_le.trans ( by norm_num ) ) )

/-
A concrete dyadic coordinate block has the elementary `2M a_j²` bound.
-/
theorem coordinateDyadicEnergy_le_two_mul_aj_sq
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) :
    coordinateDyadicEnergy eta i K M ≤
      (2 * M : ℕ) * (StripMinorant.aj eta (i + 1)) ^ 2 := by
  convert coordinateEnergy_finset_le_card_mul_aj_sq eta heta0 heta1 i ( digitMagnitudeBlock K M ) |> le_trans <| mul_le_mul_of_nonneg_right ( Nat.cast_le.mpr <| card_digitMagnitudeBlock_le K M ) <| sq_nonneg _ using 1 <;> rfl

/-- Elementary low-frequency bound for the normalized dyadic energy. -/
theorem normalizedDyadicEnergy_le_two_mul_aj
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) :
    normalizedDyadicEnergy eta i K M ≤
      (2 * M : ℕ) * StripMinorant.aj eta (i + 1) := by
  unfold normalizedDyadicEnergy
  rw [div_le_iff₀ (concrete_aj_pos eta heta0 heta1 i)]
  convert coordinateDyadicEnergy_le_two_mul_aj_sq
    eta heta0 heta1 i K M using 1
  ring

/-- In particular the normalized block energy is bounded by its dyadic scale. -/
theorem normalizedDyadicEnergy_le_nat
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) :
    normalizedDyadicEnergy eta i K M ≤ M := by
  refine (normalizedDyadicEnergy_le_two_mul_aj eta heta0 heta1 i K M).trans ?_
  have haj := StripMinorant.aj_le_half heta0.le (i + 1)
  have hM : (0 : ℝ) ≤ M := by positivity
  push_cast
  nlinarith

/-- Combined Parseval and pointwise estimate for normalized dyadic energy. -/
theorem normalizedDyadicEnergy_le_min
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) :
    normalizedDyadicEnergy eta i K M ≤ min (1 : ℝ) (M : ℝ) := by
  exact le_min (normalizedDyadicEnergy_le_one eta heta0 heta1 i K M)
    (normalizedDyadicEnergy_le_nat eta heta0 heta1 i K M)

end Erdos731
end

-- === Erdos731.StripConcreteFourierDecay ===
section
/-!
# Quantitative high-frequency decay for the concrete minorant

This module supplies the first quantitative high-frequency estimate for the
actual Fourier coefficients used by the concrete packet decomposition.  It is
the one-integration-by-parts case of the rapid decay estimate in the paper.
-/

namespace Erdos731

open Classical MeasureTheory intervalIntegral
open scoped BigOperators Real

/-
A periodic differentiable function whose derivative is bounded by `L` has
Fourier coefficients bounded by `L` divided by frequency.
-/
theorem fourierCoeffOn_norm_le_deriv_bound
    (f f' : ℝ → ℝ) (L : ℝ)
    (hper : f 0 = f 1)
    (hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume 0 1)
    (hbound : ∀ x ∈ Set.uIcc (0 : ℝ) 1, |f' x| ≤ L)
    (m : ℤ) (hm : m ≠ 0) :
    ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
      (fun t : ℝ => (f t : ℂ)) m‖ ≤ L / (2 * Real.pi * |(m : ℝ)|) := by
  -- Apply the lemma `fourierCoeffOn_periodic_step` to the complexification of `f`.
  have h_fourier_coeff : fourierCoeffOn (by norm_num : 0 < (1 : ℝ)) (fun t => (f t : ℂ)) m = (1 / (2 * Real.pi * Complex.I * m)) * fourierCoeffOn (by norm_num : 0 < (1 : ℝ)) (fun t => (f' t : ℂ)) m := by
    apply fourierCoeffOn_periodic_step hm _ _ _;
    · aesop;
    · exact fun x hx => by simpa using HasDerivAt.ofReal_comp ( hderiv x hx ) ;
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact Complex.ofRealCLM.integrable_comp hint.1
  -- Apply the lemma `fourierCoeffOn_norm_le` to the complexification of `f'`.
  have h_fourier_coeff_norm : ‖fourierCoeffOn (by norm_num : 0 < (1 : ℝ)) (fun t => (f' t : ℂ)) m‖ ≤ ∫ x in (0 : ℝ)..1, ‖(f' x : ℂ)‖ := by
    convert fourierCoeffOn_norm_le _ _ using 1;
  -- Apply the lemma `intervalIntegral.integral_mono_on` to bound the integral.
  have h_integral_bound : ∫ x in (0 : ℝ)..1, ‖(f' x : ℂ)‖ ≤ ∫ x in (0 : ℝ)..1, L := by
    apply_rules [ intervalIntegral.integral_mono_on ];
    · norm_num;
    · simpa using ‹IntervalIntegrable f' volume 0 1›.norm;
    · norm_num;
    · aesop;
  simp_all +decide [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm];
  nlinarith [ show 0 ≤ ( |↑m| : ℝ ) ⁻¹ * ( 2⁻¹ : ℝ ) * Real.pi⁻¹ by positivity ]

/-
The derivative of the concrete minorant is bounded by its explicit global
Lipschitz constant.
-/
theorem norm_deriv_phiMin_le
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) (x : ℝ) :
    |deriv (phiMin ε) x| ≤ StripMinorant.bump0Lip / (2 * ε ^ 2) := by
  have h_lip : ∀ x y, |phiMin ε x - phiMin ε y| ≤ StripMinorant.bump0Lip / (2 * ε ^ 2) * |x - y| := by
    exact fun x y => phiMin_lip_quant ε hε hε' x y;
  have h_diff : HasDerivAt (phiMin ε) (deriv (phiMin ε) x) x := by
    exact DifferentiableAt.hasDerivAt ( by exact ( phiMin_spec ε hε hε' ) |>.1.differentiable ( by norm_num ) x );
  rw [ hasDerivAt_iff_tendsto_slope_zero ] at h_diff;
  refine' le_of_tendsto ( h_diff.norm ) _;
  simp_all +decide;
  filter_upwards [ self_mem_nhdsWithin ] with t ht using by rw [ inv_mul_le_iff₀ ( abs_pos.mpr ht ) ] ; simpa [ mul_comm ] using h_lip ( x + t ) x;

/-- The concrete coefficient of `phiMin ε` has the expected `ε⁻²/|m|`
decay, with the explicit Lipschitz constant furnished by the construction. -/
theorem phiCoeff_norm_le_lip_div
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20)
    (m : ℤ) (hm : m ≠ 0) :
    ‖phiCoeff ε m‖ ≤
      (StripMinorant.bump0Lip / (2 * ε ^ 2)) /
        (2 * Real.pi * |(m : ℝ)|) := by
  apply fourierCoeffOn_norm_le_deriv_bound
      (f := phiMin ε) (f' := deriv (phiMin ε))
      (L := StripMinorant.bump0Lip / (2 * ε ^ 2))
  · have hs := (phiMin_spec ε hε hε').2.2.2.1
    have hzero : phiMin ε 0 = 0 := by
      by_contra h
      have hx := hs (subset_closure h)
      linarith [hx.1]
    have hone : phiMin ε 1 = 0 := by
      by_contra h
      have hx := hs (subset_closure h)
      linarith [hx.2]
    rw [hzero, hone]
  · exact fun x hx => DifferentiableAt.hasDerivAt
      ((phiMin_spec ε hε hε').1.differentiable (by norm_num) x)
  · exact ((phiMin_spec ε hε hε').1.continuous_deriv (by norm_num)).intervalIntegrable
      (μ := volume) 0 1
  · exact fun x hx => norm_deriv_phiMin_le ε hε hε' x
  · exact hm

/-
A convenient coarser form, dropping the harmless factor `2π > 1`.
-/
theorem phiCoeff_norm_le_lip_over_abs
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20)
    (m : ℤ) (hm : m ≠ 0) :
    ‖phiCoeff ε m‖ ≤
      (StripMinorant.bump0Lip / (2 * ε ^ 2)) / |(m : ℝ)| := by
  refine' le_trans ( phiCoeff_norm_le_lip_div ε hε hε' m hm ) _;
  gcongr;
  · exact div_nonneg ( by exact le_trans ( by norm_num ) ( StripMinorant.bump0Lip_nonneg ) ) ( by positivity );
  · exact le_mul_of_one_le_left ( abs_nonneg _ ) ( by linarith [ Real.pi_gt_three ] )

/-- Every coefficient in a nonzero dyadic magnitude block is bounded by the
Lipschitz constant divided by the lower edge of that block. -/
theorem phiCoeff_norm_le_on_digitMagnitudeBlock
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20)
    (K M : ℕ) (hM : 0 < M) (m : ℤ)
    (hm : m ∈ digitMagnitudeBlock K M) :
    ‖phiCoeff ε m‖ ≤
      (StripMinorant.bump0Lip / (2 * ε ^ 2)) / (M : ℝ) := by
  have hmabs : (M : ℤ) ≤ |m| := (Finset.mem_filter.mp hm).2.1
  have hm0 : m ≠ 0 := by
    intro hz
    subst m
    norm_num at hmabs
    omega
  refine (phiCoeff_norm_le_lip_over_abs ε hε hε' m hm0).trans ?_
  have hcast : (M : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hmabs
  exact div_le_div_of_nonneg_left
    (div_nonneg StripMinorant.bump0Lip_nonneg (by positivity))
    (by positivity) hcast

/-
High-frequency coordinate-energy decay on a dyadic block.
-/
theorem coordinateDyadicEnergy_le_lip_sq_div
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) (hM : 0 < M) :
    coordinateDyadicEnergy eta i K M ≤
      2 * (StripMinorant.bump0Lip /
        (2 * (StripMinorant.epsj eta (i + 1)) ^ 2)) ^ 2 / (M : ℝ) := by
  -- Apply the hypothesis `h_bound` to each term in the sum.
  have h_sum_bound : ∑ m ∈ digitMagnitudeBlock K M, ‖phiCoeff (StripMinorant.epsj eta (i + 1)) m‖ ^ 2 ≤ ∑ m ∈ digitMagnitudeBlock K M, ((StripMinorant.bump0Lip / (2 * (StripMinorant.epsj eta (i + 1)) ^ 2)) / (M : ℝ)) ^ 2 := by
    refine Finset.sum_le_sum fun m hm => ?_;
    gcongr;
    apply phiCoeff_norm_le_on_digitMagnitudeBlock;
    all_goals norm_num [ StripMinorant.epsj ];
    exacts [ by positivity, by rw [ div_le_iff₀ <| by positivity ] ; nlinarith [ sq ( i : ℝ ) ], hM, hm ];
  refine le_trans h_sum_bound ?_;
  norm_num;
  convert mul_le_mul_of_nonneg_right ( show ( digitMagnitudeBlock K M |> Finset.card : ℝ ) ≤ 2 * M by exact_mod_cast card_digitMagnitudeBlock_le K M ) ( sq_nonneg _ ) using 1 ; ring_nf;
  simp +decide [ sq, mul_assoc, hM.ne' ]

/-
The normalized dyadic energy has reciprocal high-frequency decay, with the
explicit smoothing loss.
-/
theorem normalizedDyadicEnergy_le_lip_sq_div
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) (hM : 0 < M) :
    normalizedDyadicEnergy eta i K M ≤
      (2 * (StripMinorant.bump0Lip /
        (2 * (StripMinorant.epsj eta (i + 1)) ^ 2)) ^ 2) /
        (StripMinorant.aj eta (i + 1) * (M : ℝ)) := by
  unfold normalizedDyadicEnergy
  simpa only [div_div, mul_comm (M : ℝ)] using
    div_le_div_of_nonneg_right (coordinateDyadicEnergy_le_lip_sq_div eta heta0 heta1 i K M hM)
      (concrete_aj_pos eta heta0 heta1 i).le

/-- Combined low- and high-frequency estimate for normalized dyadic energy. -/
theorem normalizedDyadicEnergy_le_min_decay
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) (hM : 0 < M) :
    normalizedDyadicEnergy eta i K M ≤ min 1
      ((2 * (StripMinorant.bump0Lip /
        (2 * (StripMinorant.epsj eta (i + 1)) ^ 2)) ^ 2) /
        (StripMinorant.aj eta (i + 1) * (M : ℝ))) := by
  exact le_min (normalizedDyadicEnergy_le_one eta heta0 heta1 i K M)
    (normalizedDyadicEnergy_le_lip_sq_div eta heta0 heta1 i K M hM)

end Erdos731
end

-- === Erdos731.StripConcreteHighOrderDecay ===
section
/-!
# Arbitrary-order Fourier decay for the concrete minorant (`eq:fourier-decay`, order `R`)

The one- and two-integration-by-parts bounds in `StripConcreteFourierDecay` and
`StripConcreteRapidDecay` give quadratic/cubic dyadic-energy decay — enough for
the `T_j` sums but *not* for the Fourier truncation error `eq:delta`.  This file
provides the missing arbitrary-order estimate.

The concrete minorant `φ_ε = 𝟙_I ∗ ψ_ε` is `C^∞`, supported strictly inside one
period `(0, 1/2)`, and — through the explicit derivative bound now carried by
`exists_phi` — every iterated derivative is controlled by
`|φ_ε⁽ᵏ⁾| ≤ (1/2)·ε^{-(k+1)}·‖ψ⁽ᵏ⁾‖_∞`.  Because all derivatives vanish at the
endpoints of a period, `k`-fold periodic integration by parts
(`fourierCoeffOn_iterate_bound`) yields

  `‖b_{ε,m}‖ ≤ (1/2)·ε^{-(k+1)}·‖ψ⁽ᵏ⁾‖_∞ / (2π|m|)^k`.

This is `eq:fourier-decay` at arbitrary order `k` for the actual coefficients
`phiCoeff`.
-/

namespace Erdos731

open scoped BigOperators Real
open MeasureTheory intervalIntegral

/-- The support of every iterated derivative sits inside the support of the
function. -/
theorem support_iteratedDeriv_subset (f : ℝ → ℝ) (n : ℕ) :
    Function.support (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simpa using subset_tsupport f
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (support_deriv_subset (f := iteratedDeriv m f)).trans
      (closure_minimal ih (isClosed_tsupport f))

/-- Every iterated derivative vanishes outside the support of the function. -/
theorem iteratedDeriv_eq_zero_of_notMem_tsupport (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hx : x ∉ tsupport f) : iteratedDeriv n f x = 0 :=
  Function.notMem_support.mp (fun h => hx (support_iteratedDeriv_subset f n h))

/-- The explicit iterated-derivative sup bound for the concrete minorant,
lifted to `phiMin` from the strengthened `exists_phi`. -/
theorem phiMin_iteratedDeriv_bound (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20)
    (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (phiMin ε) x|
      ≤ 1 / 2 * (ε⁻¹) ^ (k + 1) * StripMinorant.bump0DerivSup k := by
  have hEq : phiMin ε = Classical.choose (StripMinorant.exists_phi ε h0 h1) := by
    unfold phiMin; rw [dif_pos ⟨h0, h1⟩]
  rw [hEq]
  exact (Classical.choose_spec (StripMinorant.exists_phi ε h0 h1)).2.2.2.2.2.2.2 k x

/-- Every iterated derivative of the concrete minorant vanishes at the endpoints
of a period (its support lies strictly inside `(0, 1/2)`). -/
theorem phiMin_iteratedDeriv_endpoint (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) (k : ℕ) :
    iteratedDeriv k (phiMin ε) 0 = 0 ∧ iteratedDeriv k (phiMin ε) 1 = 0 := by
  have hsupp : tsupport (phiMin ε) ⊆ Set.Icc ε (1 / 2 - ε) :=
    (phiMin_spec ε h0 h1).2.2.2.1
  refine ⟨iteratedDeriv_eq_zero_of_notMem_tsupport _ k 0 ?_,
    iteratedDeriv_eq_zero_of_notMem_tsupport _ k 1 ?_⟩
  · intro h; have := hsupp h; exact absurd this.1 (by norm_num; linarith)
  · intro h; have := hsupp h; exact absurd this.2 (by norm_num; linarith)

/-- The complex `i`-th derivative chain of the concrete minorant differentiates
to the `(i+1)`-th. -/
theorem phiMin_hasDerivAt_iteratedDeriv (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20)
    (i : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv i (phiMin ε)) (iteratedDeriv (i + 1) (phiMin ε) x) x := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (phiMin ε) := (phiMin_spec ε h0 h1).1
  have hdiff : DifferentiableAt ℝ (iteratedDeriv i (phiMin ε)) x := by
    have hc : ContDiff ℝ ((i + 1 : ℕ) : WithTop ℕ∞) (phiMin ε) :=
      hf.of_le (by exact_mod_cast le_top)
    have hlt : (i : WithTop ℕ∞) < ((i + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self i
    exact (hc.differentiable_iteratedDeriv i hlt).differentiableAt
  have := hdiff.hasDerivAt
  rwa [iteratedDeriv_succ]

/-- **Arbitrary-order Fourier decay `eq:fourier-decay` for the concrete
minorant.**  For any order `k` and nonzero frequency `m`,
`‖b_{ε,m}‖ ≤ (1/2)·ε^{-(k+1)}·‖ψ⁽ᵏ⁾‖_∞ / (2π|m|)^k`. -/
theorem phiCoeff_norm_le_orderK (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20)
    (k : ℕ) (m : ℤ) (hm : m ≠ 0) :
    ‖phiCoeff ε m‖ ≤
      (1 / 2 * (ε⁻¹) ^ (k + 1) * StripMinorant.bump0DerivSup k) /
        (2 * Real.pi * |(m : ℝ)|) ^ k := by
  set g : ℕ → ℝ → ℂ := fun i t => ((iteratedDeriv i (phiMin ε) t : ℝ) : ℂ) with hg
  have hcontR : ∀ i : ℕ, Continuous (iteratedDeriv i (phiMin ε)) := by
    intro i
    have hc : ContDiff ℝ ((i : ℕ) : WithTop ℕ∞) (phiMin ε) :=
      (phiMin_spec ε h0 h1).1.of_le (by exact_mod_cast le_top)
    exact hc.continuous_iteratedDeriv i (by exact_mod_cast le_rfl)
  have hcont : ∀ i : ℕ, Continuous (g i) := by
    intro i; exact Complex.continuous_ofReal.comp (hcontR i)
  -- Apply the iterated periodic integration-by-parts bound.
  have hbound := fourierCoeffOn_iterate_bound k g hm
    (hper := ?_) (hderiv := ?_) (hint := ?_)
  · -- turn the bound on `g 0` into a bound on `phiCoeff`, then bound the integral
    have hg0 : (fun t : ℝ => ((phiMin ε t : ℝ) : ℂ)) = g 0 := by
      funext t; simp [hg, iteratedDeriv_zero]
    have hcoeff : phiCoeff ε m
        = fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (g 0) m := by
      rw [phiCoeff, hg0]
    rw [hcoeff]
    refine hbound.trans ?_
    -- bound the numerator integral by the constant `C`
    set C : ℝ := 1 / 2 * (ε⁻¹) ^ (k + 1) * StripMinorant.bump0DerivSup k with hC
    have hCnn : 0 ≤ C := by
      rw [hC]
      exact mul_nonneg (mul_nonneg (by norm_num) (by positivity))
        (StripMinorant.bump0DerivSup_nonneg k)
    have hintbd : (∫ x in (0 : ℝ)..1, ‖g k x‖) ≤ C := by
      have hmono : (∫ x in (0 : ℝ)..1, ‖g k x‖) ≤ ∫ _ in (0 : ℝ)..1, C := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact (hcont k).norm.intervalIntegrable 0 1
        · exact intervalIntegrable_const
        · intro x _
          rw [hg]
          simp only [Complex.norm_real, Real.norm_eq_abs]
          exact phiMin_iteratedDeriv_bound ε h0 h1 k x
      simpa using hmono
    gcongr
  · -- hper
    intro i _
    have h := phiMin_iteratedDeriv_endpoint ε h0 h1 i
    simp [hg, h.1, h.2]
  · -- hderiv
    intro i _ x _
    have hr := phiMin_hasDerivAt_iteratedDeriv ε h0 h1 i x
    simpa [hg] using hr.ofReal_comp
  · -- hint
    intro i _
    exact (hcont i).intervalIntegrable 0 1

/-- **The per-level Fourier truncation tail `eq:single-tail` for the concrete
minorant.**  Summing the order-`(R+1)` decay over positive frequencies `> K`
against the telescoping tail bound `∑_{K<m<N} m^{-(R+1)} ≤ K^{-R}` gives, for any
truncation length `N`,
`∑_{K<m<N} ‖b_{ε,m}‖ ≤ (1/2)·ε^{-(R+2)}·‖ψ⁽ᴿ⁺¹⁾‖_∞ / (2π)^{R+1} · K^{-R}`. -/
theorem phiCoeff_tail_le (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20)
    (R : ℕ) (hR : 1 ≤ R) (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    ∑ m ∈ Finset.Ico (K + 1) N, ‖phiCoeff ε (m : ℤ)‖
      ≤ (1 / 2 * (ε⁻¹) ^ (R + 2) * StripMinorant.bump0DerivSup (R + 1)) /
          (2 * Real.pi) ^ (R + 1) * (1 / (K : ℝ) ^ R) := by
  set C : ℝ := 1 / 2 * (ε⁻¹) ^ (R + 2) * StripMinorant.bump0DerivSup (R + 1) with hCdef
  have hCnn : 0 ≤ C := by
    rw [hCdef]
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (StripMinorant.bump0DerivSup_nonneg (R + 1))
  have hDnn : 0 ≤ C / (2 * Real.pi) ^ (R + 1) := by positivity
  -- per-term bound: ‖b_m‖ ≤ (C / (2π)^{R+1}) · m^{-(R+1)}
  have hterm : ∀ m ∈ Finset.Ico (K + 1) N,
      ‖phiCoeff ε (m : ℤ)‖ ≤ (C / (2 * Real.pi) ^ (R + 1)) * (1 / (m : ℝ) ^ (R + 1)) := by
    intro m hm
    have hmK : K + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hne : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hbound := phiCoeff_norm_le_orderK ε h0 h1 (R + 1) (m : ℤ) hne
    have hcast : |((m : ℤ) : ℝ)| = (m : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg hmpos.le]
    rw [hcast] at hbound
    refine hbound.trans (le_of_eq ?_)
    rw [mul_pow]
    field_simp
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have htail := Erdos731.FourierTail.sum_inv_pow_tail_le R hR K hK N
  calc (C / (2 * Real.pi) ^ (R + 1)) * ∑ m ∈ Finset.Ico (K + 1) N, (1 / (m : ℝ) ^ (R + 1))
        ≤ (C / (2 * Real.pi) ^ (R + 1)) * (1 / (K : ℝ) ^ R) :=
        mul_le_mul_of_nonneg_left htail hDnn
    _ = C / (2 * Real.pi) ^ (R + 1) * (1 / (K : ℝ) ^ R) := rfl

end Erdos731
end
