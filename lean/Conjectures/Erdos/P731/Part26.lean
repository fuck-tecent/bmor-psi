import Mathlib
import Conjectures.Erdos.P731.Part03
import Conjectures.Erdos.P731.Part08
import Conjectures.Erdos.P731.Part25

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteFourier ===
section
/-!
# Concrete finite Fourier truncation of the strip weight

This file introduces the actual finite Fourier polynomial used in the packet
argument of `sec:strip`.  Unlike the abstract truncation estimates elsewhere,
the definitions here use the chosen concrete minorant `phiMin` from
`StripCounter.lean`.
-/

namespace Erdos731

open scoped BigOperators Real
open Classical MeasureTheory

/-- The additive character `exp(2πit)`. -/
noncomputable def expChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-
All analytic properties of the chosen concrete minorant, in the valid
smoothing range.
-/
theorem phiMin_spec (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) :
    ContDiff ℝ (⊤ : ℕ∞) (phiMin ε) ∧
    (∀ t, 0 ≤ phiMin ε t) ∧
    (∀ t, phiMin ε t ≤ 1) ∧
    tsupport (phiMin ε) ⊆ Set.Icc ε (1 / 2 - ε) ∧
    Integrable (phiMin ε) ∧
    (∫ t, phiMin ε t) = 1 / 2 - 4 * ε ∧
    (∀ x y, |phiMin ε x - phiMin ε y| ≤
      StripMinorant.bump0Lip / (2 * ε ^ 2) * |x - y|) := by
  unfold phiMin; split_ifs ;
  · grind;
  · grind

/-- The concrete Fourier coefficient of the chosen one-period minorant. -/
noncomputable def phiCoeff (ε : ℝ) (m : ℤ) : ℂ :=
  fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
    (fun t : ℝ => (phiMin ε t : ℂ)) m

/-
The zero Fourier coefficient is the prescribed mass of the minorant.
-/
theorem phiCoeff_zero (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) :
    phiCoeff ε 0 = (1 / 2 - 4 * ε : ℝ) := by
  obtain ⟨_, _, _, hs, _, hm, _⟩ := phiMin_spec ε hε hε'
  have hout : ∀ x ∉ Set.Icc (0 : ℝ) 1, phiMin ε x = 0 := by
    intro x hx
    by_contra hx'
    have hmem := hs (subset_closure (show x ∈ Function.support (phiMin ε) from hx'))
    exact hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [phiCoeff, fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, div_one]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hout, hm]


/-- The symmetric Fourier truncation at frequencies `|m| ≤ K`. -/
noncomputable def phiTrunc (ε : ℝ) (K : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), phiCoeff ε m * expChar ((m : ℝ) * t)

/-- A finite encoding of integer digit vectors in `[-K,K]^d`. -/
abbrev FourierIndex (d K : ℕ) := Fin d → Fin (2 * K + 1)

/-- Decode a finite Fourier index to its integer digit. -/
def fourierDigit {d K : ℕ} (m : FourierIndex d K) (i : Fin d) : ℤ :=
  (m i : ℤ) - K

/-
Every decoded Fourier digit lies in the symmetric box.
-/
theorem abs_fourierDigit_le {d K : ℕ} (m : FourierIndex d K) (i : Fin d) :
    |fourierDigit m i| ≤ (K : ℤ) := by
  unfold fourierDigit;
  exact abs_le.mpr ⟨ by linarith [ Fin.is_lt ( m i ) ], by linarith [ Fin.is_lt ( m i ) ] ⟩

/-- Product coefficient attached to a Fourier digit vector. -/
noncomputable def boxCoeff (eta : ℝ) (d K : ℕ) (m : FourierIndex d K) : ℂ :=
  ∏ i : Fin d, phiCoeff (StripMinorant.epsj eta (i.1 + 1)) (fourierDigit m i)

/-- Moving-base frequency attached to a Fourier digit vector. -/
noncomputable def boxFreq (p d K : ℕ) (m : FourierIndex d K) : ℝ :=
  ∑ i : Fin d, (fourierDigit m i : ℝ) / (p : ℝ) ^ (i.1 + 1)

/-- The index encoding the all-zero integer digit vector. -/
def zeroFourierIndex (d K : ℕ) : FourierIndex d K :=
  fun _ => ⟨K, by omega⟩

/-
The distinguished index indeed decodes to zero.
-/
theorem fourierDigit_zero (d K : ℕ) (i : Fin d) :
    fourierDigit (zeroFourierIndex d K) i = 0 := by
  unfold fourierDigit zeroFourierIndex; aesop;

/-- The product form of the truncated strip polynomial. -/
noncomputable def WpProduct (eta : ℝ) (p d K n : ℕ) : ℂ :=
  ∏ i : Fin d, phiTrunc (StripMinorant.epsj eta (i.1 + 1)) K
    ((n : ℝ) / (p : ℝ) ^ (i.1 + 1))

/-- The expanded finite exponential-sum form of the truncated strip polynomial. -/
noncomputable def WpFourier (eta : ℝ) (p d K n : ℕ) : ℂ :=
  ∑ m : FourierIndex d K,
    boxCoeff eta d K m * expChar ((n : ℝ) * boxFreq p d K m)

/-
Exact product-to-sum expansion (`eq:Wp-expansion`).
-/
theorem WpProduct_eq_WpFourier (eta : ℝ) (p d K n : ℕ) :
    WpProduct eta p d K n = WpFourier eta p d K n := by
  -- By the distributive property of multiplication over addition, the product of sums can be expressed as a sum of products.
  have h_dist : ∀ (f : Fin d → Fin (2 * K + 1) → ℂ), (∏ i, ∑ j, f i j) = ∑ m : Fin d → Fin (2 * K + 1), ∏ i, f i (m i) := by
    exact fun f => Fintype.prod_sum f;
  convert h_dist _ using 2;
  convert rfl;
  rotate_right;
  exact fun i j => phiCoeff ( StripMinorant.epsj eta ( i.val + 1 ) ) ( j - K ) * Complex.exp ( 2 * Real.pi * Complex.I * ( n : ℝ ) * ( j - K ) / ( p : ℝ ) ^ ( i.val + 1 ) );
  · refine' Finset.prod_congr rfl fun i hi => _;
    refine' Finset.sum_bij ( fun j _ => j - K ) _ _ _ _ <;> norm_num;
    · exact fun a => by norm_cast; linarith [ Fin.is_lt a ] ;
    · exact fun a₁ a₂ h => Fin.ext h;
    · exact fun b hb₁ hb₂ => ⟨ ⟨ Int.toNat ( b + K ), by linarith [ Int.toNat_of_nonneg ( by linarith : 0 ≤ b + K ) ] ⟩, by simp +decide [ Int.toNat_of_nonneg ( by linarith : 0 ≤ b + K ) ] ⟩;
    · unfold expChar; ring_nf; norm_num;
      exact fun a => Or.inl <| congr_arg Complex.exp <| by ring;
  · simp +decide [ WpFourier, boxCoeff, boxFreq, fourierDigit, expChar ];
    simp +decide only [mul_assoc, Finset.mul_sum, mul_div_assoc, Finset.prod_mul_distrib, ← Complex.exp_sum]

/-
The zero-mode product coefficient is exactly the model mass `A_d`.
-/
theorem boxCoeff_zero_eq_Ad (eta : ℝ) (heta0 : 0 < eta)
    (heta1 : eta ≤ 1 / 100) (d K : ℕ) :
    boxCoeff eta d K (zeroFourierIndex d K) = (StripMinorant.Ad eta d : ℂ) := by
  have hAd : StripMinorant.Ad eta d =
      ∏ i : Fin d, StripMinorant.aj eta (i.1 + 1) := by
    unfold StripMinorant.Ad
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    change (∏ k ∈ Finset.range (d + 1 - 1), StripMinorant.aj eta (1 + k)) = _
    simpa [Nat.add_comm] using
      (Fin.prod_univ_eq_prod_range (fun k : ℕ => StripMinorant.aj eta (k + 1)) d).symm
  rw [boxCoeff, hAd, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourierDigit_zero]
  apply phiCoeff_zero
  · unfold StripMinorant.epsj
    positivity
  · unfold StripMinorant.epsj
    have hi : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [sq_nonneg (i.1 : ℝ)]


/-
Same-prime frequencies in the finite box are injective when `2K < p`.
-/
theorem boxFreq_injective (p d K : ℕ) (hp : 0 < p) (hK : 2 * K < p) :
    Function.Injective (boxFreq p d K) := by
  intros m m' h_eq;
  have := @theta_freq_injective p ( by linarith ) K ( by linarith ) d ( fun j => if h : j - 1 < d then fourierDigit m ⟨ j - 1, h ⟩ else 0 ) ( fun j => if h : j - 1 < d then fourierDigit m' ⟨ j - 1, h ⟩ else 0 ) ?_ ?_ ?_;
  · ext i;
    specialize this ( i + 1 ) ; simp_all +decide [ fourierDigit ];
  · intro j; by_cases hj : j - 1 < d <;> simp +decide [ hj, abs_fourierDigit_le ] ;
  · intro j; by_cases hj : j - 1 < d <;> simp +decide [ hj, abs_fourierDigit_le ] ;
  · use 0; simp_all +decide [ boxFreq ] ;
    erw [ Finset.sum_Ico_eq_sum_range ] ; simp_all +decide [ sub_div ];
    simp_all +decide [ add_comm, Finset.sum_range]

/-
The zero vector has frequency zero.
-/
theorem boxFreq_zero (p d K : ℕ) :
    boxFreq p d K (zeroFourierIndex d K) = 0 := by
  unfold boxFreq; simp +decide [ fourierDigit_zero ] ;

/-
Removing the zero mode gives the centered finite Fourier sum exactly.
-/
theorem WpFourier_sub_zeroMode (eta : ℝ) (p d K n : ℕ) :
    WpFourier eta p d K n - boxCoeff eta d K (zeroFourierIndex d K) =
      ∑ m ∈ (Finset.univ.erase (zeroFourierIndex d K)),
        boxCoeff eta d K m * expChar ((n : ℝ) * boxFreq p d K m) := by
  unfold WpFourier;
  unfold expChar; norm_num [ mul_assoc, mul_comm, mul_left_comm, boxFreq_zero ] ;

/-- The concrete centered truncation is exactly the nonzero Fourier-mode sum. -/
theorem WpProduct_sub_Ad (eta : ℝ) (heta0 : 0 < eta)
    (heta1 : eta ≤ 1 / 100) (p d K n : ℕ) :
    WpProduct eta p d K n - (StripMinorant.Ad eta d : ℂ) =
      ∑ m ∈ (Finset.univ.erase (zeroFourierIndex d K)),
        boxCoeff eta d K m * expChar ((n : ℝ) * boxFreq p d K m) := by
  rw [WpProduct_eq_WpFourier, ← boxCoeff_zero_eq_Ad eta heta0 heta1 d K]
  exact WpFourier_sub_zeroMode eta p d K n

end Erdos731
end
