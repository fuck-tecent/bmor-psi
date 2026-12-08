import Mathlib
import Conjectures.Erdos.P731.Part32
import Conjectures.Erdos.P731.Part35

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteEnergyBounds ===
section
/-!
# Quantitative bounds for concrete Fourier-coordinate energies

This module connects the concrete coefficients `phiCoeff` to the Parseval mass
bound used in the packet-energy argument. In particular, every finite symmetric
truncation has energy at most the mean `a_j` of the corresponding smooth
minorant, and the full Fourier box has energy at most `A_d`.
-/

namespace Erdos731

open Classical MeasureTheory
open scoped BigOperators Real

/-- Finite Parseval bound for the concrete coefficient sequence of `phiMin`. -/
theorem phiCoeff_finite_energy_le_mass
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) (S : Finset ℤ) :
    ∑ m ∈ S, ‖phiCoeff ε m‖ ^ 2 ≤ 1 / 2 - 4 * ε := by
  have hLp : MemLp (fun t : ℝ => (phiMin ε t : ℂ)) 2
      (volume.restrict (Set.Ioc 0 1)) := by
    refine (memLp_const (1 : ℝ)).mono'
      ((Complex.continuous_ofReal.comp (phiMin_spec ε hε hε').1.continuous).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun t => by
      simpa [abs_of_nonneg (phiMin_nonneg ε t)] using phiMin_le_one ε t
  have hParseval := hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hLp
  have h_summable : Summable (fun m : ℤ => ‖phiCoeff ε m‖ ^ 2) := hParseval.summable
  have h_sum : ∑' m : ℤ, ‖phiCoeff ε m‖ ^ 2 = ∫ t in Set.Ioc 0 1, (phiMin ε t) ^ 2 := by
    simpa [phiCoeff, intervalIntegral.integral_of_le zero_le_one] using hParseval.tsum_eq
  have h_integral_bound : ∫ t in Set.Ioc 0 1, (phiMin ε t) ^ 2 ≤ ∫ t in Set.Ioc 0 1, phiMin ε t := by
    refine' MeasureTheory.setIntegral_mono_on _ _ measurableSet_Ioc fun t ht => pow_le_of_le_one ( phiMin_spec ε hε hε' |>.2.1 t ) ( phiMin_spec ε hε hε' |>.2.2.1 t ) ( by norm_num );
    · refine' Continuous.integrableOn_Ioc _;
      refine' Continuous.pow _ _;
      exact phiMin_spec ε hε ( by linarith ) |>.1.continuous;
    · have := phiMin_spec ε hε ( by linarith );
      exact this.2.2.2.2.1.integrableOn;
  refine' le_trans ( Summable.sum_le_tsum _ ( fun _ _ => sq_nonneg _ ) h_summable ) ( h_sum.le.trans <| h_integral_bound.trans _ );
  have := phiMin_spec ε hε;
  rw [ ← this hε' |>.2.2.2.2.2.1, MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ] ; norm_num;
  intro x hx; specialize this hε'; exact this.2.2.2.1 |> fun h => by_contra fun hx' => by have := h ( subset_closure hx' ) ; norm_num at this ; linarith [ hx ( by linarith ) ] ;

/-- Every concrete symmetric coordinate truncation has energy at most `a_j`. -/
theorem coordinateTruncatedEnergy_le_aj
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K : ℕ) :
    coordinateTruncatedEnergy eta i K ≤ StripMinorant.aj eta (i + 1) := by
  unfold coordinateTruncatedEnergy coordinateCoeffEnergy
  rw [StripMinorant.aj]
  exact phiCoeff_finite_energy_le_mass
    (StripMinorant.epsj eta (i + 1))
    (by unfold StripMinorant.epsj; positivity)
    (by
      unfold StripMinorant.epsj
      norm_num only [Nat.cast_add, Nat.cast_one]
      have hi : (0 : ℝ) ≤ i := by positivity
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (i : ℝ)])
    (Finset.Icc (-(K : ℤ)) (K : ℤ))

/-- A concrete dyadic digit block also has energy at most `a_j`. -/
theorem coordinateDyadicEnergy_le_aj
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) :
    coordinateDyadicEnergy eta i K M ≤ StripMinorant.aj eta (i + 1) := by
  refine le_trans ?_ (coordinateTruncatedEnergy_le_aj eta heta0 heta1 i K)
  unfold coordinateDyadicEnergy coordinateTruncatedEnergy
  exact Finset.sum_le_sum_of_subset_of_nonneg (digitMagnitudeBlock_subset_box K M)
    (fun _ _ _ => coordinateCoeffEnergy_nonneg _ _ _)

/-
The product of the coordinate means in zero-based indexing is `A_d`.
-/
theorem prod_aj_fin_eq_Ad (eta : ℝ) (d : ℕ) :
    ∏ i : Fin d, StripMinorant.aj eta (i.1 + 1) = StripMinorant.Ad eta d := by
  unfold StripMinorant.Ad;
  erw [ Finset.prod_Ico_eq_prod_range ] ; norm_num [ add_comm, Finset.prod_range ]

/-- The total energy of the concrete truncated Fourier box is at most `A_d`. -/
theorem concreteModeEnergy_univ_le_Ad
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K : ℕ) :
    concreteModeEnergy eta d K Finset.univ ≤ StripMinorant.Ad eta d := by
  rw [concreteModeEnergy_univ_eq_prod, ← prod_aj_fin_eq_Ad]
  exact Finset.prod_le_prod₀
    (fun i _ => coordinateTruncatedEnergy_nonneg eta i.1 K)
    (fun i _ => coordinateTruncatedEnergy_le_aj eta heta0 heta1 i.1 K)

/-- Every concrete Fourier packet has coefficient energy at most `A_d`. -/
theorem concreteModeEnergy_le_Ad
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K : ℕ) (S : Finset (FourierIndex d K)) :
    concreteModeEnergy eta d K S ≤ StripMinorant.Ad eta d := by
  exact (concreteModeEnergy_mono eta d K (Finset.subset_univ S)).trans
    (concreteModeEnergy_univ_le_Ad eta heta0 heta1 d K)

/-- Every coordinate truncation has the simpler uniform bound `1/2`. -/
theorem coordinateTruncatedEnergy_le_half
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K : ℕ) :
    coordinateTruncatedEnergy eta i K ≤ 1 / 2 := by
  exact (coordinateTruncatedEnergy_le_aj eta heta0 heta1 i K).trans
    (StripMinorant.aj_le_half heta0.le (i + 1))

/-- Every dyadic coordinate block has the simpler uniform bound `1/2`. -/
theorem coordinateDyadicEnergy_le_half
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) :
    coordinateDyadicEnergy eta i K M ≤ 1 / 2 := by
  exact (coordinateDyadicEnergy_le_aj eta heta0 heta1 i K M).trans
    (StripMinorant.aj_le_half heta0.le (i + 1))

/-- Every concrete packet has the geometric energy bound `2⁻ᵈ`. -/
theorem concreteModeEnergy_le_half_pow
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K : ℕ) (S : Finset (FourierIndex d K)) :
    concreteModeEnergy eta d K S ≤ (1 / 2) ^ d := by
  obtain ⟨C, hC, hAd⟩ := StripMinorant.Ad_bounds heta0 heta1
  exact (concreteModeEnergy_le_Ad eta heta0 heta1 d K S).trans (hAd d).2


/-- Every concrete coordinate mean is strictly positive in the smoothing range. -/
lemma concrete_aj_pos
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100) (i : ℕ) :
    0 < StripMinorant.aj eta (i + 1) := by
  unfold StripMinorant.aj StripMinorant.epsj
  norm_num only [Nat.cast_add, Nat.cast_one]
  have hi : (0 : ℝ) ≤ i := by positivity
  rw [sub_pos]
  have hden : 0 < 100 * ((i : ℝ) + 1 + 1) ^ 2 := by positivity
  rw [show 4 * (eta / (100 * ((i : ℝ) + 1 + 1) ^ 2)) =
    (4 * eta) / (100 * ((i : ℝ) + 1 + 1) ^ 2) by ring,
    div_lt_iff₀ hden]
  nlinarith [sq_nonneg (i : ℝ)]

/-- Dyadic coordinate energy normalized by its positive Parseval mass. -/
noncomputable def normalizedDyadicEnergy (eta : ℝ) (i K M : ℕ) : ℝ :=
  coordinateDyadicEnergy eta i K M / StripMinorant.aj eta (i + 1)

lemma normalizedDyadicEnergy_nonneg
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) : 0 ≤ normalizedDyadicEnergy eta i K M := by
  unfold normalizedDyadicEnergy
  exact div_nonneg (coordinateDyadicEnergy_nonneg eta i K M)
    (concrete_aj_pos eta heta0 heta1 i).le

lemma normalizedDyadicEnergy_le_one
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (i K M : ℕ) : normalizedDyadicEnergy eta i K M ≤ 1 := by
  unfold normalizedDyadicEnergy
  rw [div_le_one (concrete_aj_pos eta heta0 heta1 i)]
  exact coordinateDyadicEnergy_le_aj eta heta0 heta1 i K M

/-
One-coordinate dyadic fiber energy in the paper's normalized form.
-/
theorem concreteModeEnergy_oneDigitDyadic_le_normalized
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K M : ℕ) (r : Fin d) :
    concreteModeEnergy eta d K
      (Finset.univ.filter fun m => fourierDigit m r ∈ digitMagnitudeBlock K M) ≤
      StripMinorant.Ad eta d * normalizedDyadicEnergy eta r.1 K M := by
  rw [ ← prod_aj_fin_eq_Ad ];
  -- Rewrite the LHS using `concreteModeEnergy_oneDigitDyadic`.
  have h_lhs : concreteModeEnergy eta d K {m | fourierDigit m r ∈ digitMagnitudeBlock K M} =
      coordinateDyadicEnergy eta r.1 K M * ∏ i ∈ Finset.univ.erase r, coordinateTruncatedEnergy eta i.1 K := by
        convert concreteModeEnergy_oneDigitDyadic eta d K M r using 1;
  rw [ h_lhs, mul_comm, normalizedDyadicEnergy ];
  rw [ ← Finset.prod_erase_mul _ _ ( Finset.mem_univ r ), mul_div ];
  rw [ mul_right_comm, mul_div_cancel_right₀ _ ( ne_of_gt ( concrete_aj_pos eta heta0 heta1 _ ) ) ];
  exact mul_le_mul_of_nonneg_right ( Finset.prod_le_prod₀ ( fun _ _ => coordinateTruncatedEnergy_nonneg _ _ _ ) fun _ _ => coordinateTruncatedEnergy_le_aj eta heta0 heta1 _ _ ) ( coordinateDyadicEnergy_nonneg _ _ _ _ )

/-
Two-coordinate dyadic fiber energy in the paper's normalized form.
-/
theorem concreteModeEnergy_twoDigitDyadic_le_normalized
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K M N : ℕ) (r s : Fin d) (hrs : r ≠ s) :
    concreteModeEnergy eta d K
      (Finset.univ.filter fun m =>
        fourierDigit m r ∈ digitMagnitudeBlock K M ∧
        fourierDigit m s ∈ digitMagnitudeBlock K N) ≤
      StripMinorant.Ad eta d * normalizedDyadicEnergy eta r.1 K M *
        normalizedDyadicEnergy eta s.1 K N := by
  rw [ concreteModeEnergy_twoDigitDyadic, normalizedDyadicEnergy, normalizedDyadicEnergy ];
  · rw [ ← prod_aj_fin_eq_Ad ];
    rw [ ← Finset.mul_prod_erase _ _ ( Finset.mem_univ r ), ← Finset.mul_prod_erase _ _ ( Finset.mem_erase_of_ne_of_mem ( Ne.symm hrs ) ( Finset.mem_univ s ) ) ];
    simp +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, ne_of_gt ( concrete_aj_pos eta heta0 heta1 _ ) ];
    gcongr;
    · exact coordinateDyadicEnergy_nonneg eta r K M;
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _;
    · exact fun _ _ => coordinateTruncatedEnergy_nonneg _ _ _;
    · exact coordinateTruncatedEnergy_le_aj eta heta0 heta1 _ _;
  · assumption

/-- Any subpacket of a one-coordinate dyadic fiber obeys the same bound. -/
theorem concreteModeEnergy_subset_oneDigitDyadic_le
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K M : ℕ) (r : Fin d) (S : Finset (FourierIndex d K))
    (hS : S ⊆ Finset.univ.filter fun m =>
      fourierDigit m r ∈ digitMagnitudeBlock K M) :
    concreteModeEnergy eta d K S ≤
      StripMinorant.Ad eta d * normalizedDyadicEnergy eta r.1 K M := by
  exact (concreteModeEnergy_mono eta d K hS).trans
    (concreteModeEnergy_oneDigitDyadic_le_normalized eta heta0 heta1 d K M r)

/-- Any subpacket of a two-coordinate dyadic fiber obeys the same bound. -/
theorem concreteModeEnergy_subset_twoDigitDyadic_le
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K M N : ℕ) (r s : Fin d) (hrs : r ≠ s)
    (S : Finset (FourierIndex d K))
    (hS : S ⊆ Finset.univ.filter fun m =>
      fourierDigit m r ∈ digitMagnitudeBlock K M ∧
      fourierDigit m s ∈ digitMagnitudeBlock K N) :
    concreteModeEnergy eta d K S ≤
      StripMinorant.Ad eta d * normalizedDyadicEnergy eta r.1 K M *
        normalizedDyadicEnergy eta s.1 K N := by
  exact (concreteModeEnergy_mono eta d K hS).trans
    (concreteModeEnergy_twoDigitDyadic_le_normalized
      eta heta0 heta1 d K M N r s hrs)

/-- The normalized one-coordinate packet bound is always at most `A_d`. -/
theorem Ad_mul_normalizedDyadicEnergy_le_Ad
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d i K M : ℕ) :
    StripMinorant.Ad eta d * normalizedDyadicEnergy eta i K M ≤
      StripMinorant.Ad eta d := by
  nlinarith [StripMinorant.Ad_pos heta0 heta1 d,
    normalizedDyadicEnergy_nonneg eta heta0 heta1 i K M,
    normalizedDyadicEnergy_le_one eta heta0 heta1 i K M]

/-- The normalized two-coordinate packet bound is always at most `A_d`. -/
theorem Ad_mul_two_normalizedDyadicEnergy_le_Ad
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d i j K M N : ℕ) :
    StripMinorant.Ad eta d * normalizedDyadicEnergy eta i K M *
      normalizedDyadicEnergy eta j K N ≤ StripMinorant.Ad eta d := by
  have hA := StripMinorant.Ad_pos heta0 heta1 d
  have hi0 := normalizedDyadicEnergy_nonneg eta heta0 heta1 i K M
  have hi1 := normalizedDyadicEnergy_le_one eta heta0 heta1 i K M
  have hj0 := normalizedDyadicEnergy_nonneg eta heta0 heta1 j K N
  have hj1 := normalizedDyadicEnergy_le_one eta heta0 heta1 j K N
  nlinarith [mul_le_mul_of_nonneg_left hj1
    (mul_nonneg hA.le hi0)]

end Erdos731
end

-- === Erdos731.StripConcreteDyadicPartition ===
section
/-!
# Exhaustive dyadic blocks for concrete Fourier digits

This module supplies the finite dyadic-cover facts needed to turn the paper's
terminal and nonterminal mode families into actual dyadic packets.  Every
nonzero digit in the Fourier box belongs to the block whose lower endpoint is
the largest power of two not exceeding its magnitude.
-/

namespace Erdos731

open Classical

/-- Dyadic lower endpoint associated with a nonzero integer digit. -/
def digitDyadicLower (a : ℤ) : ℕ := 2 ^ Nat.log 2 a.natAbs

/-- Every nonzero integer digit in `[-K,K]` belongs to its canonical signed
magnitude block. -/
theorem mem_digitMagnitudeBlock_digitDyadicLower
    {K : ℕ} {a : ℤ} (haK : |a| ≤ (K : ℤ)) (ha : a ≠ 0) :
    a ∈ digitMagnitudeBlock K (digitDyadicLower a) := by
  unfold digitMagnitudeBlock digitDyadicLower
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_Icc.mpr (abs_le.mp haK), ?_⟩
  have haNat : a.natAbs ≠ 0 := by simpa using ha
  have hlower := Nat.pow_log_le_self 2 haNat
  have hupper := Nat.lt_pow_succ_log_self (by omega : 1 < 2) a.natAbs
  constructor <;> norm_num at *
  · rw [← Int.natCast_natAbs]
    exact_mod_cast hlower
  · rw [← Int.natCast_natAbs]
    rw [pow_succ] at hupper
    have hupperInt : (a.natAbs : ℤ) <
        ((2 ^ Nat.log 2 a.natAbs * 2 : ℕ) : ℤ) := by
      exact_mod_cast hupper
    norm_num at hupperInt ⊢
    simpa [mul_comm] using hupperInt

/-- A canonical dyadic exponent of a nonzero digit in the Fourier box is no
larger than `log₂ K`. -/
theorem digit_log_le_cutoff_log
    {K : ℕ} {a : ℤ} (haK : |a| ≤ (K : ℤ)) :
    Nat.log 2 a.natAbs ≤ Nat.log 2 K := by
  apply Nat.log_mono_right
  have hcast : (a.natAbs : ℤ) ≤ (K : ℤ) := by
    simpa [Int.natCast_natAbs] using haK
  exact_mod_cast hcast

/-- The canonical dyadic lower endpoint of a nonzero Fourier digit is positive. -/
theorem digitDyadicLower_pos {a : ℤ} (_ha : a ≠ 0) :
    0 < digitDyadicLower a := by
  unfold digitDyadicLower
  positivity

/-- Every nonzero concrete Fourier coordinate lies in a canonical dyadic block
whose lower endpoint is a power of two. -/
theorem fourierDigit_mem_canonical_dyadic_block
    {d K : ℕ} (m : FourierIndex d K) (i : Fin d)
    (hi : fourierDigit m i ≠ 0) :
    fourierDigit m i ∈
      digitMagnitudeBlock K (digitDyadicLower (fourierDigit m i)) := by
  exact mem_digitMagnitudeBlock_digitDyadicLower (abs_fourierDigit_le m i) hi

/-- Every paper-terminal mode has a canonical dyadic block for its nonzero
final digit. -/
theorem paperTerminal_has_dyadic_packet
    {d K : ℕ} {m : FourierIndex d K}
    (hmodes : m ∈ paperTerminalModes d K) :
    ∃ (hm : m ≠ zeroFourierIndex d K),
      fourierDigit m (firstNonzero m hm) ∈
        digitMagnitudeBlock K
          (digitDyadicLower (fourierDigit m (firstNonzero m hm))) := by
  obtain ⟨hm, _⟩ := mem_paperTerminalModes_iff.mp hmodes
  exact ⟨hm, fourierDigit_mem_canonical_dyadic_block m
    (firstNonzero m hm) (fourierDigit_firstNonzero_ne m hm)⟩

/-- For a paper-nonterminal mode, both packet coordinates have canonical
signed dyadic blocks; the immediate successor is allowed to be zero and is
therefore separated as in the paper's `b = 0` packets. -/
theorem paperNonterminal_has_dyadic_packet
    {d K : ℕ} {m : FourierIndex d K}
    (hmodes : m ∈ paperNonterminalModes d K) :
    ∃ (hm : m ≠ zeroFourierIndex d K)
      (hr : (firstNonzero m hm).1 + 1 < d),
      fourierDigit m (firstNonzero m hm) ∈
          digitMagnitudeBlock K
            (digitDyadicLower (fourierDigit m (firstNonzero m hm))) ∧
        (fourierDigit m ⟨(firstNonzero m hm).1 + 1, hr⟩ = 0 ∨
          ∃ N : ℕ, 0 < N ∧
            fourierDigit m ⟨(firstNonzero m hm).1 + 1, hr⟩ ∈
              digitMagnitudeBlock K N) := by
  obtain ⟨hm, hr⟩ := mem_paperNonterminalModes_iff.mp hmodes
  refine ⟨hm, hr, fourierDigit_mem_canonical_dyadic_block m
    (firstNonzero m hm) (fourierDigit_firstNonzero_ne m hm), ?_⟩
  let i : Fin d := ⟨(firstNonzero m hm).1 + 1, hr⟩
  by_cases hi : fourierDigit m i = 0
  · exact Or.inl hi
  · exact Or.inr ⟨digitDyadicLower (fourierDigit m i),
      digitDyadicLower_pos hi,
      fourierDigit_mem_canonical_dyadic_block m i hi⟩

/-- Integer Fourier digit addressed by the paper's one-based coordinate. -/
def fourierDigitNat {d K : ℕ} (m : FourierIndex d K) (j : ℕ) : ℤ :=
  if hj : 1 ≤ j ∧ j ≤ d then fourierDigit m ⟨j - 1, by omega⟩ else 0

/-- The integer and real one-based digit accessors agree by coercion. -/
theorem concreteDigitFn_eq_fourierDigitNat
    {d K : ℕ} (m : FourierIndex d K) (j : ℕ) :
    concreteDigitFn m j = (fourierDigitNat m j : ℝ) := by
  unfold concreteDigitFn fourierDigitNat
  split_ifs <;> norm_num

/-- Terminal dyadic packet with final-digit magnitude in `[M,2M)`. -/
noncomputable def paperTerminalDyadicPacket (d K M : ℕ) :
    Finset (FourierIndex d K) :=
  (paperTerminalModes d K).filter fun m =>
    fourierDigitNat m d ∈ digitMagnitudeBlock K M

/-- Nonterminal two-coordinate packet with leading coordinate `r` and digit
magnitudes in `[M,2M)` and `[N,2N)`. -/
noncomputable def paperNonterminalDyadicPacket (d K r M N : ℕ) :
    Finset (FourierIndex d K) :=
  (paperNonterminalModes d K).filter fun m =>
    fourierDigitNat m r ∈ digitMagnitudeBlock K M ∧
      fourierDigitNat m (r + 1) ∈ digitMagnitudeBlock K N

/-- Nonterminal packet whose immediate successor digit is zero. -/
noncomputable def paperNonterminalZeroNextPacket (d K r M : ℕ) :
    Finset (FourierIndex d K) :=
  (paperNonterminalModes d K).filter fun m =>
    fourierDigitNat m r ∈ digitMagnitudeBlock K M ∧
      fourierDigitNat m (r + 1) = 0

/-- Power-of-two indexed terminal packets, matching the summation parameter in
`StripConcretePacketAssembly`. -/
noncomputable def paperTerminalPowerPacket (d K k : ℕ) :
    Finset (FourierIndex d K) := paperTerminalDyadicPacket d K (2 ^ k)

/-- Power-of-two indexed nonterminal packets. -/
noncomputable def paperNonterminalPowerPacket (d K r k l : ℕ) :
    Finset (FourierIndex d K) :=
  paperNonterminalDyadicPacket d K r (2 ^ k) (2 ^ l)

/-- Power-of-two indexed zero-successor packets. -/
noncomputable def paperNonterminalZeroNextPowerPacket (d K r k : ℕ) :
    Finset (FourierIndex d K) :=
  paperNonterminalZeroNextPacket d K r (2 ^ k)

/-- Membership ledger for a terminal dyadic packet. -/
theorem mem_paperTerminalDyadicPacket_iff
    {d K M : ℕ} {m : FourierIndex d K} :
    m ∈ paperTerminalDyadicPacket d K M ↔
      m ∈ paperTerminalModes d K ∧
        fourierDigitNat m d ∈ digitMagnitudeBlock K M := by
  simp [paperTerminalDyadicPacket]

/-- Membership ledger for a nonterminal two-coordinate packet. -/
theorem mem_paperNonterminalDyadicPacket_iff
    {d K r M N : ℕ} {m : FourierIndex d K} :
    m ∈ paperNonterminalDyadicPacket d K r M N ↔
      m ∈ paperNonterminalModes d K ∧
        fourierDigitNat m r ∈ digitMagnitudeBlock K M ∧
        fourierDigitNat m (r + 1) ∈ digitMagnitudeBlock K N := by
  simp [paperNonterminalDyadicPacket]

/-- Membership ledger for a nonterminal zero-successor packet. -/
theorem mem_paperNonterminalZeroNextPacket_iff
    {d K r M : ℕ} {m : FourierIndex d K} :
    m ∈ paperNonterminalZeroNextPacket d K r M ↔
      m ∈ paperNonterminalModes d K ∧
        fourierDigitNat m r ∈ digitMagnitudeBlock K M ∧
        fourierDigitNat m (r + 1) = 0 := by
  simp [paperNonterminalZeroNextPacket]

/-- Every paper-terminal mode belongs to a power-of-two indexed terminal
packet. -/
theorem paperTerminal_mem_power_packet
    {d K : ℕ} {m : FourierIndex d K}
    (hmodes : m ∈ paperTerminalModes d K) :
    ∃ k : ℕ, m ∈ paperTerminalPowerPacket d K k := by
  obtain ⟨hm, hlast⟩ := mem_paperTerminalModes_iff.mp hmodes
  refine ⟨Nat.log 2 (fourierDigit m (firstNonzero m hm)).natAbs, ?_⟩
  unfold paperTerminalPowerPacket
  rw [mem_paperTerminalDyadicPacket_iff]
  refine ⟨hmodes, ?_⟩
  have hmem := fourierDigit_mem_canonical_dyadic_block m
    (firstNonzero m hm) (fourierDigit_firstNonzero_ne m hm)
  have hfin : firstNonzero m hm = ⟨d - 1, by omega⟩ := by
    apply Fin.ext
    simp
    omega
  have hd : 1 ≤ d := by omega
  simpa [digitDyadicLower, fourierDigitNat, hlast, hfin, hd] using hmem

/-- Every paper-nonterminal mode belongs either to a zero-successor packet or
to a genuine two-coordinate power packet at its leading coordinate. -/
theorem paperNonterminal_mem_power_packet
    {d K : ℕ} {m : FourierIndex d K}
    (hmodes : m ∈ paperNonterminalModes d K) :
    ∃ (hm : m ≠ zeroFourierIndex d K)
      (_hr : (firstNonzero m hm).1 + 1 < d),
      let r := (firstNonzero m hm).1 + 1
      (∃ k : ℕ, m ∈ paperNonterminalZeroNextPowerPacket d K r k) ∨
        (∃ k l : ℕ, m ∈ paperNonterminalPowerPacket d K r k l) := by
  obtain ⟨hm, hr, hlead, hnext⟩ := paperNonterminal_has_dyadic_packet hmodes
  let r := (firstNonzero m hm).1 + 1
  let k := Nat.log 2 (fourierDigit m (firstNonzero m hm)).natAbs
  refine ⟨hm, hr, ?_⟩
  have hleadNat : fourierDigitNat m r = fourierDigit m (firstNonzero m hm) := by
    unfold fourierDigitNat r
    rw [dif_pos]
    · congr 1
    · omega
  have hnextNat : fourierDigitNat m (r + 1) =
      fourierDigit m ⟨(firstNonzero m hm).1 + 1, hr⟩ := by
    unfold fourierDigitNat r
    rw [dif_pos]
    · congr 1
    · omega
  rcases hnext with hzero | ⟨N, hN, hNmem⟩
  · left
    refine ⟨k, ?_⟩
    unfold paperNonterminalZeroNextPowerPacket paperNonterminalZeroNextPacket
    rw [Finset.mem_filter]
    refine ⟨hmodes, ?_, ?_⟩
    · rw [hleadNat]
      simpa [k, digitDyadicLower] using hlead
    · rw [hnextNat]
      exact hzero
  · right
    let l := Nat.log 2
      (fourierDigit m ⟨(firstNonzero m hm).1 + 1, hr⟩).natAbs
    refine ⟨k, l, ?_⟩
    unfold paperNonterminalPowerPacket paperNonterminalDyadicPacket
    rw [Finset.mem_filter]
    refine ⟨hmodes, ?_, ?_⟩
    · rw [hleadNat]
      simpa [k, digitDyadicLower] using hlead
    · have hcanonical := mem_digitMagnitudeBlock_digitDyadicLower
        (abs_fourierDigit_le m ⟨(firstNonzero m hm).1 + 1, hr⟩)
        (by
          intro hz
          have : N = 0 ∧ 0 < N := by
            simpa [hz, digitMagnitudeBlock] using hNmem
          omega)
      rw [hnextNat]
      simpa [l, digitDyadicLower] using hcanonical

/-- A concrete terminal packet has the normalized one-coordinate energy bound. -/
theorem paperTerminalDyadicPacket_energy_le
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K M : ℕ) (hd : 1 ≤ d) :
    concreteModeEnergy eta d K (paperTerminalDyadicPacket d K M) ≤
      StripMinorant.Ad eta d *
        normalizedDyadicEnergy eta (d - 1) K M := by
  let r : Fin d := ⟨d - 1, by omega⟩
  apply concreteModeEnergy_subset_oneDigitDyadic_le
    eta heta0 heta1 d K M r
  intro m hm
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hpacket := (mem_paperTerminalDyadicPacket_iff.mp hm).2
  simpa [fourierDigitNat, r, hd] using hpacket

/-- A concrete nonterminal two-coordinate packet has the corresponding
normalized energy-product bound. -/
theorem paperNonterminalDyadicPacket_energy_le
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K r M N : ℕ) (hr : 1 ≤ r) (hrd : r + 1 ≤ d) :
    concreteModeEnergy eta d K (paperNonterminalDyadicPacket d K r M N) ≤
      StripMinorant.Ad eta d * normalizedDyadicEnergy eta (r - 1) K M *
        normalizedDyadicEnergy eta r K N := by
  let i : Fin d := ⟨r - 1, by omega⟩
  let j : Fin d := ⟨r, by omega⟩
  apply concreteModeEnergy_subset_twoDigitDyadic_le
    eta heta0 heta1 d K M N i j (by simp [i, j]; omega)
  intro m hm
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hpacket := (mem_paperNonterminalDyadicPacket_iff.mp hm).2
  have hrle : r ≤ d := by omega
  simpa [fourierDigitNat, i, j, hr, hrd, hrle] using hpacket

/-- A concrete zero-successor packet has the normalized one-coordinate
energy bound. -/
theorem paperNonterminalZeroNextPacket_energy_le
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K r M : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) :
    concreteModeEnergy eta d K (paperNonterminalZeroNextPacket d K r M) ≤
      StripMinorant.Ad eta d * normalizedDyadicEnergy eta (r - 1) K M := by
  let i : Fin d := ⟨r - 1, by omega⟩
  apply concreteModeEnergy_subset_oneDigitDyadic_le
    eta heta0 heta1 d K M i
  intro m hm
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hpacket := (mem_paperNonterminalZeroNextPacket_iff.mp hm).2.1
  simpa [fourierDigitNat, i, hr, hrd] using hpacket

/-- A zero-successor packet and a genuine two-coordinate packet with the same
leading data are disjoint. -/
theorem disjoint_paperNonterminalZeroNext_dyadic
    (d K r M N : ℕ) :
    Disjoint (paperNonterminalZeroNextPacket d K r M)
      (paperNonterminalDyadicPacket d K r M N) := by
  refine Finset.disjoint_left.mpr ?_
  intro m hm0 hmN
  have hzero := (mem_paperNonterminalZeroNextPacket_iff.mp hm0).2.2
  have hblock := (mem_paperNonterminalDyadicPacket_iff.mp hmN).2.2
  rw [hzero] at hblock
  simp [digitMagnitudeBlock] at hblock
  omega

end Erdos731
end
