import Mathlib
import Conjectures.Erdos.P731.Part26
import Conjectures.Erdos.P731.Part37

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteRapidDecay ===
section
/-!
# Second-order decay for the concrete strip minorant

The concrete minorant is smooth and supported strictly inside one period.  This
module upgrades the one-integration-by-parts estimate to quadratic frequency
decay.  It also records a finite second-derivative bound for each concrete
minorant; this is the qualitative rapid-decay input needed to make every fixed
coordinate's dyadic packet-energy series summable uniformly in the Fourier
truncation.
-/

namespace Erdos731

open Classical MeasureTheory intervalIntegral
open scoped BigOperators Real

/-
Two integrations by parts give quadratic Fourier decay.
-/
theorem fourierCoeffOn_norm_le_second_deriv_bound
    (f f' f'' : ℝ → ℝ) (L : ℝ)
    (hper : f 0 = f 1) (hper' : f' 0 = f' 1)
    (hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hderiv' : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hint : IntervalIntegrable f'' volume 0 1)
    (hbound : ∀ x ∈ Set.uIcc (0 : ℝ) 1, |f'' x| ≤ L)
    (m : ℤ) (hm : m ≠ 0) :
    ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
      (fun t : ℝ => (f t : ℂ)) m‖ ≤
      L / (2 * Real.pi * |(m : ℝ)|) ^ 2 := by
  have h_int_parts : fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (fun t => (f t : ℂ)) m = (1 / (2 * Real.pi * m * Complex.I)) * fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (fun t => (f' t : ℂ)) m := by
    rw [ fourierCoeffOn_periodic_step ];
    congr! 1;
    · ring;
    · assumption;
    · aesop;
    · exact fun x hx => HasDerivAt.ofReal_comp ( hderiv x hx );
    · apply_rules [ ContinuousOn.intervalIntegrable ];
      exact Complex.continuous_ofReal.comp_continuousOn ( continuousOn_of_forall_continuousAt fun x hx => HasDerivAt.continuousAt ( hderiv' x hx ) );
  -- Apply the one-step derivative bound to $f'$.
  have h_one_step : ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (fun t => (f' t : ℂ)) m‖ ≤ L / (2 * Real.pi * |(m : ℝ)|) := by
    convert fourierCoeffOn_norm_le_deriv_bound f' f'' L hper' hderiv' ‹_› ‹_› m hm using 1;
  simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, sq ];
  calc
    _ = (π⁻¹ * (|↑m|⁻¹ * 2⁻¹)) * ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
        (fun t => (f' t : ℂ)) m‖ := by ring
    _ ≤ (π⁻¹ * (|↑m|⁻¹ * 2⁻¹)) * (L * (π⁻¹ * (|↑m|⁻¹ * 2⁻¹))) :=
      mul_le_mul_of_nonneg_left h_one_step (by positivity)
    _ = _ := by ring

/-
Every concrete smooth minorant has a finite second-derivative bound on one
period.  The bound may depend on the smoothing scale.
-/
theorem exists_second_deriv_bound_phiMin
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      |deriv (deriv (phiMin ε)) x| ≤ L := by
  obtain ⟨ L, hL ⟩ := phiMin_spec ε hε hε';
  have h_cont_diff : Continuous (deriv (deriv (phiMin ε))) := by
    have h_cont_diff : ContDiff ℝ (↑2) (phiMin ε) := by
      exact L.of_le ( by norm_cast );
    fun_prop;
  obtain ⟨ L, hL ⟩ := IsCompact.exists_bound_of_continuousOn ( CompactIccSpace.isCompact_Icc ) h_cont_diff.continuousOn; use Max.max L 0; aesop;

/-
The concrete minorant and its first derivative match at the endpoints of a
period; in fact both vanish there because the support stays in the interior.
-/
theorem phiMin_endpoint_data
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) :
    phiMin ε 0 = phiMin ε 1 ∧
      deriv (phiMin ε) 0 = deriv (phiMin ε) 1 := by
  have h_support : tsupport (phiMin ε) ⊆ Set.Icc ε (1 / 2 - ε) := by
    exact phiMin_spec ε hε hε' |>.2.2.2.1;
  have h_zero : ∀ x, x ∉ Set.Icc ε (1 / 2 - ε) → phiMin ε x = 0 := by
    exact fun x hx => Classical.not_not.1 fun hx' => hx <| h_support <| subset_closure hx';
  exact ⟨ by rw [ h_zero 0 ( by intro H; linarith [ H.1 ] ), h_zero 1 ( by intro H; linarith [ H.2 ] ) ], by rw [ show deriv ( phiMin ε ) 0 = 0 from HasDerivAt.deriv ( by exact HasDerivAt.congr_of_eventuallyEq ( hasDerivAt_const _ _ ) ( Filter.eventuallyEq_of_mem ( Iio_mem_nhds <| show 0 < ε by linarith ) fun x hx => h_zero x <| by intro H; linarith [ hx.out, H.1 ] ) ) ] ; rw [ show deriv ( phiMin ε ) 1 = 0 from HasDerivAt.deriv ( by exact HasDerivAt.congr_of_eventuallyEq ( hasDerivAt_const _ _ ) ( Filter.eventuallyEq_of_mem ( Ioi_mem_nhds <| show 1 > 1 / 2 - ε by linarith ) fun x hx => h_zero x <| by intro H; linarith [ hx.out, H.2 ] ) ) ] ⟩

/-
Qualitative quadratic decay of the actual concrete coefficients.
-/
theorem exists_phiCoeff_quadratic_decay
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ m : ℤ, m ≠ 0 →
      ‖phiCoeff ε m‖ ≤ L / (2 * Real.pi * |(m : ℝ)|) ^ 2 := by
  obtain ⟨ L, hL₀, hL ⟩ := exists_second_deriv_bound_phiMin ε hε hε';
  refine' ⟨ L, hL₀, _ ⟩;
  intro m hm
  have hs := (phiMin_spec ε hε hε').1
  have htwo : ContDiff ℝ 2 (phiMin ε) := hs.of_le (by norm_cast)
  have hdiff : Differentiable ℝ (phiMin ε) := htwo.differentiable (by norm_num)
  have hderiv : ContDiff ℝ 1 (deriv (phiMin ε)) := ContDiff.deriv' (n := 1) (hs.of_le (by norm_cast))
  have hdiff' : Differentiable ℝ (deriv (phiMin ε)) := hderiv.differentiable (by norm_num)
  have hcont : Continuous (deriv (deriv (phiMin ε))) := by fun_prop
  obtain ⟨hper, hper'⟩ := phiMin_endpoint_data ε hε hε'
  unfold phiCoeff
  exact fourierCoeffOn_norm_le_second_deriv_bound _ _ _ L hper hper'
    (fun x _ => (hdiff x).hasDerivAt) (fun x _ => (hdiff' x).hasDerivAt)
    (hcont.intervalIntegrable 0 1) hL m hm

/-
A dyadic coordinate block has cubic reciprocal energy decay once a
quadratic pointwise coefficient bound is available.
-/
theorem coordinateDyadicEnergy_le_quadratic_decay
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ M : ℕ, 0 < M →
      coordinateDyadicEnergy eta i K M ≤ L ^ 2 / (M : ℝ) ^ 3 := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ, m ≠ 0 → ‖phiCoeff (StripMinorant.epsj eta (i + 1)) m‖ ≤ C / (2 * Real.pi * |(m : ℝ)|) ^ 2 := by
    apply exists_phiCoeff_quadratic_decay;
    · exact div_pos heta0 ( by positivity );
    · unfold StripMinorant.epsj;
      rw [ div_le_iff₀ ] <;> ring_nf <;> nlinarith;
  refine' ⟨ 2 * C, mul_nonneg zero_le_two hC.1, fun M hM => _ ⟩;
  -- For every m in digitMagnitudeBlock K M, |m|≥M and m≠0. Thus coefficient norm ≤ C/(2π M)^2 ≤ C/M^2 (since 2π≥1).
  have h_coeff_bound : ∀ m ∈ digitMagnitudeBlock K M, ‖phiCoeff (StripMinorant.epsj eta (i + 1)) m‖ ≤ C / (M : ℝ) ^ 2 := by
    intros m hm
    have h_abs : |(m : ℝ)| ≥ M := by
      norm_cast;
      unfold digitMagnitudeBlock at hm; aesop;
    refine le_trans ( hC.2 m ?_ ) ?_;
    · rintro rfl; norm_num at h_abs; linarith [ ( by norm_cast : ( 1 : ℝ ) ≤ M ) ] ;
    · gcongr;
      · linarith;
      · nlinarith [ Real.pi_gt_three, show ( M : ℝ ) ≥ 1 by norm_cast ];
  refine' le_trans ( Finset.sum_le_sum fun m hm => pow_le_pow_left₀ ( norm_nonneg _ ) ( h_coeff_bound m hm ) 2 ) _ ; norm_num [ coordinateDyadicEnergy ] ; ring_nf;
  field_simp;
  rw [ mul_assoc, mul_comm ] ; gcongr ; norm_cast ; linarith [ card_digitMagnitudeBlock_le K M ] ;

/-
The normalized concrete dyadic energy has cubic reciprocal decay for
each fixed coordinate.
-/
theorem exists_normalizedDyadicEnergy_le_cubic
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M →
      normalizedDyadicEnergy eta i K M ≤ C / (M : ℝ) ^ 3 := by
  obtain ⟨ L, hL₀, hL ⟩ := coordinateDyadicEnergy_le_quadratic_decay eta heta0 heta1 i K;
  refine' ⟨ L ^ 2 / StripMinorant.aj eta ( i + 1 ), div_nonneg ( sq_nonneg L ) ( _ ), fun M hM => _ ⟩;
  · exact le_of_lt ( Erdos731.concrete_aj_pos eta heta0 heta1 i );
  · rw [ div_right_comm ];
    exact div_le_div_of_nonneg_right (hL M hM)
      (concrete_aj_pos eta heta0 heta1 i).le

/-
Consequently the actual one-coordinate packet weights on dyadic scales
form a summable series.  This is the concrete, truncation-uniform version of
the convergence underlying `T_j`.
-/
theorem summable_sqrt_dyadic_normalizedEnergy
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K : ℕ) :
    Summable (fun k : ℕ =>
      Real.sqrt (((2 : ℕ) ^ k : ℝ) *
        normalizedDyadicEnergy eta i K (2 ^ k))) := by
  obtain ⟨ C, hC₀, hC ⟩ := exists_normalizedDyadicEnergy_le_cubic eta heta0 heta1 i K;
  -- Apply the inequality to bound the terms of the series.
  have h_bound : ∀ k : ℕ, Real.sqrt (2 ^ k * normalizedDyadicEnergy eta i K (2 ^ k)) ≤ Real.sqrt C / 2 ^ k := by
    intro k; specialize hC ( 2 ^ k ) ( by positivity ) ; rw [ Real.sqrt_le_iff ] ; constructor <;> norm_num at *;
    · positivity;
    · rw [ div_pow, Real.sq_sqrt hC₀ ];
      convert mul_le_mul_of_nonneg_left hC ( pow_nonneg zero_le_two k ) using 1 ; ring_nf;
      norm_num [ pow_mul', mul_assoc, ← mul_pow ];
  have hs : Summable (fun k : ℕ => Real.sqrt C / (2 : ℝ) ^ k) := by
    simpa only [mul_div_cancel_right₀ (Real.sqrt C) (by norm_num : (2 : ℝ) ≠ 0)] using
      summable_geometric_two' (Real.sqrt C * 2)
  exact Summable.of_nonneg_of_le (fun k => Real.sqrt_nonneg _) (fun k => h_bound k) hs

/-
Finite dyadic truncated sums of the concrete packet weights are bounded by a
constant independent of the Fourier cutoff.
-/
theorem exists_uniform_dyadic_packetWeight_bound
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1),
        Real.sqrt (((2 : ℕ) ^ k : ℝ) *
          normalizedDyadicEnergy eta i K (2 ^ k)) ≤ C := by
  -- Let f be the nonnegative summable sequence from `summable_sqrt_dyadic_normalizedEnergy`.
  obtain ⟨f, hf⟩ := summable_sqrt_dyadic_normalizedEnergy eta heta0 heta1 i K;
  exact ⟨ f, hf.nonneg fun _ => Real.sqrt_nonneg _, fun m => sum_le_hasSum ( Finset.range ( m + 1 ) ) ( fun _ _ => Real.sqrt_nonneg _ ) hf ⟩

end Erdos731
end

-- === Erdos731.StripConcreteTruncationError ===
section
/-!
# The pointwise Fourier truncation error for the concrete minorant (`eq:delta`)

The Fourier truncation step of the moving-base strip variance theorem
(arXiv:2606.29062, `sec:strip`) compares the concrete strip minorant
`w_p = ∏_{j} φ_{ε_j}(·/p^j)` with its Fourier-truncated version
`W_p = ∏_{j} φ_{ε_j,K}(·/p^j)`, controlling the per-coordinate truncation error
`e_j = ‖φ_{ε_j} − φ_{ε_j,K}‖_∞`.

Because the concrete minorant `φ_ε` is `C^∞` with rapidly decaying Fourier
coefficients (`phiCoeff_norm_le_orderK`), its Fourier series converges
**pointwise** to `φ_ε` (Mathlib's `has_pointwise_sum_fourier_series_of_summable`),
and the truncation error is dominated by the coefficient tail

  `‖φ_ε(t) − φ_{ε,K}(t)‖ ≤ ∑_{|m|>K} ‖b_{ε,m}‖ ≤ 2·D_ε·K^{-R}`,

where `D_ε = (1/2)·ε^{-(R+2)}·‖ψ⁽ᴿ⁺¹⁾‖_∞ / (2π)^{R+1}` is the constant from
`phiCoeff_tail_le`.  This is the uniform per-coordinate estimate `e_j` feeding the
product-truncation bound `prod_range_sub_le_delta_exp`.
-/

namespace Erdos731

open scoped BigOperators Real
open Classical MeasureTheory

/-- The continuous lift of the periodized concrete minorant to the additive
circle of period `1`. -/
noncomputable def phiLift (ε : ℝ) : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIoc (1 : ℝ) 0 (fun t => (phiMin ε t : ℂ))

/-- The `m`-th Fourier coefficient of the circle lift is the concrete Fourier
coefficient `phiCoeff`. -/
theorem fourierCoeff_phiLift (ε : ℝ) (m : ℤ) :
    fourierCoeff (phiLift ε) m = phiCoeff ε m := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  unfold phiLift phiCoeff
  rw [fourierCoeff_liftIoc_eq]
  norm_num

/-- The circle lift is continuous (the minorant vanishes at the period
endpoints). -/
theorem phiLift_continuous (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) :
    Continuous (phiLift ε) := by
  unfold phiLift
  refine AddCircle.liftIoc_zero_continuous ?_ ?_
  · have h_support : tsupport (phiMin ε) ⊆ Set.Icc ε (1 / 2 - ε) :=
      phiMin_spec ε h0 h1 |>.2.2.2.1
    have h_zero : ∀ x, x ∉ Set.Icc ε (1 / 2 - ε) → phiMin ε x = 0 := by
      intro x hx
      exact Classical.not_not.1 fun hx' => hx (h_support (subset_closure hx'))
    congr 1
    rw [h_zero 0 (by intro H; linarith [H.1]), h_zero 1 (by intro H; linarith [H.2])]
  · have hcont := (phiMin_spec ε h0 h1).1.continuous
    exact Complex.continuous_ofReal.comp_continuousOn hcont.continuousOn

/-- The circle lift, bundled as a continuous map. -/
noncomputable def phiCM (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) :
    C(AddCircle (1 : ℝ), ℂ) :=
  ⟨phiLift ε, phiLift_continuous ε h0 h1⟩

/-- **Absolute summability of the concrete Fourier coefficients.**  From the
order-`2` decay `‖b_{ε,m}‖ ≤ C/(2π|m|)²` and the summability of `∑ 1/m²`. -/
theorem phiCoeff_norm_summable (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) :
    Summable (fun m : ℤ => ‖phiCoeff ε m‖) := by
  have hK := phiCoeff_norm_le_orderK ε h0 h1 2
  set C := (1 / 2 * (ε⁻¹) ^ (2 + 1) * StripMinorant.bump0DerivSup 2) with hCdef
  set f : ℤ → ℝ := fun m => if m = 0 then ‖phiCoeff ε 0‖ else C / (2 * Real.pi * |m|) ^ 2 with hfdef
  have hle : ∀ m : ℤ, ‖phiCoeff ε m‖ ≤ f m := by
    intro m
    by_cases hm : m = 0
    · simp [hfdef, hm]
    · simp [hfdef, hm]
      exact hK m hm
  have hf_sum : Summable f := by
    have hpseries : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2) := by
      have h1 := Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2)
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
      simp [one_div]
    set g : ℤ → ℝ := fun m => C / (2 * Real.pi * |m|) ^ 2 with hgdef
    have hg0 : g 0 = 0 := by simp [hgdef]
    have hf_eq : f = fun m => g m + if m = 0 then ‖phiCoeff ε 0‖ else 0 := by
      ext m
      simp [hfdef, hgdef]
      split_ifs with hm <;> simp [hm]
    rw [hf_eq]
    apply Summable.add
    · rw [hgdef]
      have : (fun m : ℤ => C / (2 * Real.pi * |m|) ^ 2) =
             (fun m : ℤ => (C / (2 * Real.pi) ^ 2) * (1 / |m| ^ 2)) := by
        ext m
        ring
      rw [this]
      apply Summable.mul_left
      have heq : (fun i : ℤ => 1 / ((|i| : ℤ) : ℝ) ^ 2) = (fun i : ℤ => 1 / ((i : ℤ) ^ 2 : ℝ)) := by
        ext i
        congr 1
        simp [sq_abs]
      rw [heq]
      let zigzag : ℕ ≃ ℤ := Equiv.intEquivNat.symm
      rw [← zigzag.summable_iff]
      have hbound : ∀ n : ℕ, (1 : ℝ) / (zigzag n) ^ 2 ≤ 4 / ((n : ℕ) : ℝ) ^ 2 := by
        intro n
        by_cases hn : n = 0
        · subst hn
          have h : zigzag 0 = 0 := rfl
          simp [h]
        · have hzigzag_ne : zigzag n ≠ 0 := by
            simp [zigzag] at *
            intro h
            exact hn (Equiv.intEquivNat.symm.injective h)
          have hzigzag_cardinal : ∀ m : ℕ, m ≥ 1 → |((zigzag m : ℤ) : ℝ)| ≥ (m : ℝ) / 2 := by
            intro m hm
            simp only [zigzag]
            rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
            · subst hk
              cases k with
              | zero => simp at hm
              | succ k' =>
                simp only [Nat.mul_succ]
                have h1 : Equiv.intEquivNat.symm (2 * k' + 2) = (k' + 1 : ℤ) := by
                  simp only [Equiv.intEquivNat]
                  simp [Equiv.intEquivNatSumNat, Equiv.natSumNatEquivNat]
                rw [h1]
                norm_num [Nat.cast_add, Nat.cast_mul]
                rw [abs_of_nonneg] <;> linarith
            · subst hk
              have h2 : Equiv.intEquivNat.symm (2 * k + 1) = -1 - k := by
                simp only [Equiv.intEquivNat]
                simp [Equiv.intEquivNatSumNat, Equiv.natSumNatEquivNat]
                omega
              rw [h2]
              norm_num [Nat.cast_add, Nat.cast_mul]
              rw [abs_of_nonpos] <;> linarith
          have hcard := hzigzag_cardinal n (Nat.pos_of_ne_zero hn)
          have hsq : ((zigzag n : ℤ) : ℝ) ^ 2 = |((zigzag n : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
          rw [hsq]
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < |((zigzag n : ℤ) : ℝ)| ^ 2) (by positivity : (0 : ℝ) < ((n : ℝ)) ^ 2)]
          have h4 : (4 : ℝ) * |((zigzag n : ℤ) : ℝ)| ^ 2 ≥ ((n : ℝ)) ^ 2 := by
            have h2card : 2 * |((zigzag n : ℤ) : ℝ)| ≥ ((n : ℝ)) := by linarith
            have hcard'' : |((zigzag n : ℤ) : ℝ)| ≥ 0 := abs_nonneg _
            nlinarith [sq_nonneg (2 * |((zigzag n : ℤ) : ℝ)| - ((n : ℝ))), h2card]
          linarith
      have hconv : ∀ n : ℕ, (fun i : ℤ => 1 / (i : ℝ) ^ 2) (zigzag n) = 1 / ((zigzag n) : ℝ) ^ 2 := by
        intro n; rfl
      refine Summable.of_nonneg_of_le (fun n => by
        simp
        positivity) (fun n => hbound n) ?_
      have hconv' : (fun n : ℕ => 4 / ((n : ℕ) : ℝ) ^ 2) = (fun n : ℕ => 4 * (1 / ((n : ℕ) : ℝ) ^ 2)) := by
        ext n; ring
      rw [hconv']
      exact hpseries.mul_left 4
    · refine summable_of_ne_finset_zero (s := {0}) ?_
      intro b hb
      simp at hb ⊢
      tauto
  exact Summable.of_nonneg_of_le (fun m => norm_nonneg _) hle hf_sum

/-- The concrete Fourier coefficients are summable. -/
theorem phiCoeff_summable (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) :
    Summable (fun m : ℤ => phiCoeff ε m) :=
  (phiCoeff_norm_summable ε h0 h1).of_norm

/-- The value of the circle lift at `↑t` is the periodized minorant. -/
theorem phiLift_coe (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) (t : ℝ) :
    phiLift ε (↑t) = (phiPer ε t : ℂ) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hsupp : tsupport (phiMin ε) ⊆ Set.Icc ε (1 / 2 - ε) := (phiMin_spec ε h0 h1).2.2.2.1
  have hzero : ∀ x, x ∉ Set.Icc ε (1 / 2 - ε) → phiMin ε x = 0 := fun x hx =>
    Classical.not_not.1 fun hx' => hx (hsupp (subset_closure hx'))
  have hf01 : (fun t => (phiMin ε t : ℂ)) 0 = (fun t => (phiMin ε t : ℂ)) (0 + 1) := by
    simp only [zero_add]
    rw [hzero 0 (by intro H; linarith [H.1]), hzero 1 (by intro H; linarith [H.2])]
  unfold phiLift phiPer
  rw [AddCircle.liftIoc_eq_liftIco hf01]
  rw [← AddCircle.coe_fract t]
  rw [AddCircle.liftIco_coe_apply (by
    constructor
    · exact Int.fract_nonneg t
    · rw [zero_add]; exact Int.fract_lt_one t)]

set_option maxHeartbeats 900000 in
/-- **Pointwise Fourier series of the periodized concrete minorant.**  The
Fourier series `∑_m b_{ε,m} e(mt)` converges to `φ_ε({t})`. -/
theorem phiPer_hasSum (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) (t : ℝ) :
    HasSum (fun m : ℤ => phiCoeff ε m * expChar ((m : ℝ) * t))
      ((phiPer ε t : ℂ)) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let f : C(AddCircle (1 : ℝ), ℂ) := ⟨phiLift ε, phiLift_continuous ε h0 h1⟩
  have hcoe : (⇑f) = phiLift ε := rfl
  have hsum : Summable (fourierCoeff ⇑f) := by
    rw [hcoe]
    have : (fourierCoeff (phiLift ε)) = fun m => phiCoeff ε m := by
      funext m; exact fourierCoeff_phiLift ε m
    rw [this]; exact phiCoeff_summable ε h0 h1
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (↑t)
  have hfval : f (↑t) = (phiPer ε t : ℂ) := phiLift_coe ε h0 h1 t
  rw [hfval] at hpt
  convert hpt using 2 with m
  rw [hcoe, fourierCoeff_phiLift ε m]
  rw [fourier_coe_apply, smul_eq_mul]
  congr 1
  unfold expChar
  push_cast
  ring_nf

/-- Conjugate symmetry of the concrete Fourier coefficients (the minorant is
real-valued): `b_{ε,-m} = conj b_{ε,m}`. -/
theorem phiCoeff_conj_neg (ε : ℝ) (m : ℤ) :
    phiCoeff ε (-m) = (starRingEnd ℂ) (phiCoeff ε m) := by
  rw [phiCoeff, phiCoeff]
  simp only [fourierCoeffOn]
  simp only [fourierCoeff]
  simp only [neg_neg]
  rw [integral_conj.symm]
  congr 1
  ext t
  rw [smul_eq_mul, smul_eq_mul]
  rw [RingHom.map_mul]
  simp [fourier]
  rw [AddCircle.liftIoc]
  simp

/-- The concrete Fourier coefficient norms are symmetric in `m`. -/
theorem phiCoeff_norm_neg (ε : ℝ) (m : ℤ) :
    ‖phiCoeff ε (-m)‖ = ‖phiCoeff ε m‖ := by
  rw [phiCoeff_conj_neg]; simp

/-- The additive character `e(t)` has unit modulus. -/
theorem expChar_norm (t : ℝ) : ‖expChar t‖ = 1 := by
  unfold expChar; rw [Complex.norm_exp]
  simp [mul_comm, mul_left_comm, Complex.I_re, Complex.I_im]

/-- **Two-sided coefficient tail bound.**  Summing the order-`(R+1)` decay over
all frequencies `|m| > K` (both signs, using conjugate symmetry) against the
telescoping tail `phiCoeff_tail_le` gives twice the single-tail constant. -/
theorem phiCoeff_int_tail_le (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20)
    (R : ℕ) (hR : 1 ≤ R) (K : ℕ) (hK : 1 ≤ K) :
    ∑' m : ℤ, (if K < |m| then ‖phiCoeff ε m‖ else 0) ≤
      2 * ((1 / 2 * (ε⁻¹) ^ (R + 2) * StripMinorant.bump0DerivSup (R + 1)) /
        (2 * Real.pi) ^ (R + 1) * (1 / (K : ℝ) ^ R)) := by
  set D : ℝ := (1 / 2 * (ε⁻¹) ^ (R + 2) * StripMinorant.bump0DerivSup (R + 1)) /
        (2 * Real.pi) ^ (R + 1) * (1 / (K : ℝ) ^ R) with hD
  set F : ℤ → ℝ := fun m => if K < |m| then ‖phiCoeff ε m‖ else 0 with hF
  have hFnn : ∀ m, 0 ≤ F m := by
    intro m; show 0 ≤ (if K < |m| then ‖phiCoeff ε m‖ else 0)
    split_ifs <;> positivity
  have hFle : ∀ m, F m ≤ ‖phiCoeff ε m‖ := by
    intro m; show (if K < |m| then ‖phiCoeff ε m‖ else 0) ≤ ‖phiCoeff ε m‖
    split_ifs <;> first | exact le_refl _ | positivity
  have hFsum : Summable F :=
    Summable.of_nonneg_of_le hFnn hFle (phiCoeff_norm_summable ε h0 h1)
  have hnat : Summable (fun n : ℕ => F ↑n) :=
    hFsum.comp_injective (fun a b => by exact_mod_cast id)
  have hneg : Summable (fun n : ℕ => F (-(↑n + 1))) :=
    hFsum.comp_injective
      (fun a b h => by simp only [neg_inj] at h; exact_mod_cast (by omega : a = b))
  rw [tsum_of_nat_of_neg_add_one hnat hneg]
  have hpos : ∑' n : ℕ, F ↑n ≤ D := by
    apply Real.tsum_le_of_sum_range_le (fun n => hFnn _)
    intro N
    have hstep : ∀ n : ℕ, F ↑n = if K < n then ‖phiCoeff ε (↑n : ℤ)‖ else 0 := by
      intro n; show (if K < |(↑n : ℤ)| then ‖phiCoeff ε ↑n‖ else 0) = _
      rw [Nat.abs_cast]; congr 1; simp only [Nat.cast_lt]
    simp_rw [hstep]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hset : (Finset.filter (fun n => K < n) (Finset.range N)) = Finset.Ico (K + 1) N := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hset]
    exact phiCoeff_tail_le ε h0 h1 R hR K hK N
  have hnegle : ∑' n : ℕ, F (-(↑n + 1)) ≤ D := by
    apply Real.tsum_le_of_sum_range_le (fun n => hFnn _)
    intro N
    have hstep : ∀ n : ℕ,
        F (-(↑n + 1)) = if K < n + 1 then ‖phiCoeff ε ((n + 1 : ℕ) : ℤ)‖ else 0 := by
      intro n
      show (if K < |(-(↑n + 1) : ℤ)| then ‖phiCoeff ε (-(↑n + 1) : ℤ)‖ else 0) = _
      have habs : |(-(↑n + 1) : ℤ)| = ((n + 1 : ℕ) : ℤ) := by
        rw [abs_neg, abs_of_nonneg (by positivity)]; exact (Nat.cast_add_one n).symm
      rw [habs]
      have hcast : (-(↑n + 1) : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      have hsym : ‖phiCoeff ε (-(↑n + 1) : ℤ)‖ = ‖phiCoeff ε ((n + 1 : ℕ) : ℤ)‖ := by
        rw [hcast]; exact phiCoeff_norm_neg ε _
      rw [hsym]; congr 1; simp only [Nat.cast_lt]
    simp_rw [hstep]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hbij :
        ∑ n ∈ Finset.filter (fun n => K < n + 1) (Finset.range N), ‖phiCoeff ε ((n + 1 : ℕ) : ℤ)‖
          = ∑ m ∈ Finset.Ico (K + 1) (N + 1), ‖phiCoeff ε (m : ℤ)‖ := by
      refine Finset.sum_nbij' (fun n => n + 1) (fun m => m - 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx
        simp only [Finset.mem_Ico]; omega
      · intro x hx; simp only [Finset.mem_Ico] at hx
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx; omega
      · intro x hx; simp only [Finset.mem_Ico] at hx; omega
      · intro x hx; rfl
    rw [hbij]
    exact phiCoeff_tail_le ε h0 h1 R hR K hK (N + 1)
  linarith

/-- **The pointwise Fourier truncation error `eq:delta` for the concrete
minorant.**  The symmetric truncated sum `phiTrunc ε K` differs from the
periodized minorant `φ_ε({t})` by at most twice the coefficient tail. -/
theorem phiPer_sub_phiTrunc_norm_le (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20)
    (R : ℕ) (hR : 1 ≤ R) (K : ℕ) (hK : 1 ≤ K) (t : ℝ) :
    ‖(phiPer ε t : ℂ) - phiTrunc ε K t‖ ≤
      2 * ((1 / 2 * (ε⁻¹) ^ (R + 2) * StripMinorant.bump0DerivSup (R + 1)) /
        (2 * Real.pi) ^ (R + 1) * (1 / (K : ℝ) ^ R)) := by
  set g : ℤ → ℂ := fun m => phiCoeff ε m * expChar ((m : ℝ) * t) with hg
  have hgsum : Summable g := (phiPer_hasSum ε h0 h1 t).summable
  have hgnorm : (fun m => ‖g m‖) = (fun m => ‖phiCoeff ε m‖) := by
    funext m; rw [hg]; simp only [norm_mul, expChar_norm, mul_one]
  have hs : phiTrunc ε K t = ∑ m ∈ Finset.Icc (-(K : ℤ)) K, g m := rfl
  have hcompl := hgsum.sum_add_tsum_compl (s := Finset.Icc (-(K : ℤ)) K)
  rw [(phiPer_hasSum ε h0 h1 t).tsum_eq] at hcompl
  have hdiff : (phiPer ε t : ℂ) - phiTrunc ε K t
      = ∑' (x : ↑(↑(Finset.Icc (-(K : ℤ)) K) : Set ℤ)ᶜ), g ↑x := by
    rw [hs]; linear_combination (norm := ring_nf) hcompl.symm
  rw [hdiff]
  have hnormsum : Summable (fun x : ↑(↑(Finset.Icc (-(K : ℤ)) K) : Set ℤ)ᶜ => ‖g ↑x‖) := by
    have hsm := phiCoeff_norm_summable ε h0 h1
    rw [← hgnorm] at hsm
    exact hsm.subtype _
  refine le_trans (norm_tsum_le_tsum_norm hnormsum) ?_
  have hconv : ∑' (x : ↑(↑(Finset.Icc (-(K : ℤ)) K) : Set ℤ)ᶜ), ‖g ↑x‖
      = ∑' m : ℤ, (if K < |m| then ‖phiCoeff ε m‖ else 0) := by
    rw [tsum_subtype (↑(Finset.Icc (-(K : ℤ)) K) : Set ℤ)ᶜ (fun m => ‖g m‖)]
    congr 1
    funext m
    rw [Set.indicator_apply]
    by_cases hm : m ∈ (↑(Finset.Icc (-(K : ℤ)) K) : Set ℤ)ᶜ
    · simp only [hm, if_true]
      have hnot : ¬ (m ∈ Finset.Icc (-(K : ℤ)) K) := by simpa using hm
      rw [Finset.mem_Icc] at hnot
      have hKm : K < |m| := by rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      rw [if_pos hKm, hg]; simp only [norm_mul, expChar_norm, mul_one]
    · simp only [hm, if_false]
      have hin : m ∈ Finset.Icc (-(K : ℤ)) K := by simpa using hm
      rw [Finset.mem_Icc] at hin
      have hKm : ¬ K < |m| := by rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      rw [if_neg hKm]
  rw [hconv]
  exact phiCoeff_int_tail_le ε h0 h1 R hR K hK

/-- **Real-part form of the truncation error.**  Since `φ_ε` is real, the error
of the real part of the truncation is bounded by the same tail. -/
theorem phiPer_sub_re_phiTrunc_le (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20)
    (R : ℕ) (hR : 1 ≤ R) (K : ℕ) (hK : 1 ≤ K) (t : ℝ) :
    |phiPer ε t - (phiTrunc ε K t).re| ≤
      2 * ((1 / 2 * (ε⁻¹) ^ (R + 2) * StripMinorant.bump0DerivSup (R + 1)) /
        (2 * Real.pi) ^ (R + 1) * (1 / (K : ℝ) ^ R)) := by
  have hmain := phiPer_sub_phiTrunc_norm_le ε h0 h1 R hR K hK t
  have hre : |phiPer ε t - (phiTrunc ε K t).re|
      = |((phiPer ε t : ℂ) - phiTrunc ε K t).re| := by
    simp
  rw [hre]
  exact le_trans (Complex.abs_re_le_norm _) hmain

end Erdos731
end
