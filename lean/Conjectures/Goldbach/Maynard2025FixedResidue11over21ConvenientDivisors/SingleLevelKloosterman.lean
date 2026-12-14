import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PolarDoubleH
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PointwiseRationalMass
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.VendorSwitchSkewSource
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound01

























namespace Conjectures.Goldbach.Maynard11over21.SingleLevelKloosterman

open Finset MeasureTheory Set Filter
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.DoubleHeight
open Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open Conjectures.Goldbach.Maynard11over21.PolarDoubleH
open Conjectures.Goldbach.Maynard11over21.RationalPhaseMass
open Conjectures.Goldbach.Maynard11over21.RationalPhaseMass.PhaseFamily
open Conjectures.Goldbach.Maynard11over21.PointwiseRationalMass
open scoped Topology ComplexConjugate SchwartzMap FourierTransform ContDiff

noncomputable section



set_option maxHeartbeats 1200000 in


theorem singleLevel_sameSign_logTest_bound
    {u v : ℕ} (hu : 1 < u) (hv : 0 < v) (hcop : u.Coprime v)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    {P Q Y Z₁ Z₂ G : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hG : 1 ≤ G)
    (hscale : Y ^ 2 ≤ G ^ 4 * (Z₁ * Z₂))
    (g : LogTest Y)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q) :
    ‖sameSignMixedGeometry (by omega : 0 < u) hv I J (fun m => conj (a m)) b hm hn g
        (zero_lt_one.trans_le hY)‖ ≤
      400 * derivativeBudget g *
        Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ m ∈ I, ‖a m‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) +
      2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * G *
        Real.sqrt (Real.exp 301000 * (1 + P / (u * v : ℕ)) * (∑ m ∈ I, ‖a m‖ ^ 2) +
          IntervalMean.surfaceMass (Nat.mul_pos (by omega : 0 < u) hv) Z₁
            (natCarrier I) (natCoefficient a) (natCarrier_nonzero I hm)) *
        Real.sqrt (Real.exp 301000 * (1 + Q / (u * v : ℕ)) * (∑ n ∈ J, ‖b n‖ ^ 2) +
          IntervalMean.surfaceMass (Nat.mul_pos (by omega : 0 < u) hv) Z₂
            (natCarrier J) (fun n => conj (natCoefficient b n)) (natCarrier_nonzero J hn)) := by
  have hu0 : 0 < u := by omega
  have hN : 0 < u * v := Nat.mul_pos hu0 hv
  have : NeZero (u * v) := ⟨hN.ne'⟩
  let w : CuspNormalizer.Data u v := CuspNormalizer.cuspData u v hcop
  have htrace := CorrectedBound.band_sameSign_mixed_columns_trace w hu hv I J
    (fun m => conj (a m)) b hm hn g hY
  have hholo := mixedHolomorphicPairing_bound w hu0 g I J (fun m => conj (a m)) b
    hP hQ hm hn hmP hnQ
  simp only [Complex.norm_conj] at hholo
  apply le_of_tendsto htrace.norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 / 4 : ℝ) ≤ (j : ℝ) := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  let L_aux : ℝ := Real.sqrt (P * Z₁)
  have hL_pos : 0 < L_aux := Real.sqrt_pos.mpr (mul_pos hP hZ₁)
  have hL_eq : L_aux ^ 2 / P = Z₁ := by
    dsimp only [L_aux]
    rw [Real.sq_sqrt (mul_pos hP hZ₁).le]
    field_simp
  have hscale' : Y ^ 2 ≤ G ^ 4 * (L_aux ^ 2 / P * Z₂) := by
    rwa [hL_eq]
  have hpair := mixed_weighted_pairing w hu0 hv (j : ℝ) hjR
    (natCarrier I) (natCarrier J) (natCoefficient a) (natCoefficient b)
    hP hQ hL_pos hZ₂ hG hscale' g hY
    (natCarrier_nonzero I hm) (natCarrier_nonzero J hn)
    (natCarrier_length I hmP) (natCarrier_length J hnQ)
    (Selberg.bandCoefficientVector_selberg_support hN (j : ℝ) (natCarrier I)
      (fun n => conj (natCoefficient a n)) (natCarrier_nonzero I hm))
    (Selberg.bandCoefficientVector_selberg_support hN (j : ℝ) (natCarrier J)
      (natCoefficient b) (natCarrier_nonzero J hn))
    true
  rw [hL_eq] at hpair
  have hEqPair :
      inner ℂ (CuspTransport.unitary w hu0 (natBandColumn hN (j : ℝ) I (fun m => conj (a m))))
        (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
          (bandLaplacian_isSelfAdjoint hN (j : ℝ))
          (CorrectedBound.completeSameSignProfile hN (j : ℝ) g hY)
          (natBandColumn hN (j : ℝ) J b)) =
      CorrectedBound.mixedBandPairing w hu0 hv (j : ℝ) g hY
        (natCarrier I) (natCarrier J) (natCoefficient a) (natCoefficient b)
        (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) true := by
    rw [natBandColumn_eq hN (j : ℝ) I (fun m => conj (a m)) hm,
      natBandColumn_eq hN (j : ℝ) J b hn, natCoefficient_conj]
    rfl
  have hE1 : ∑ n ∈ natCarrier I, ‖natCoefficient a n‖ ^ 2 = ∑ m ∈ I, ‖a m‖ ^ 2 :=
    natCoefficient_energy I a
  have hE2 : ∑ n ∈ natCarrier J, ‖natCoefficient b n‖ ^ 2 = ∑ n ∈ J, ‖b n‖ ^ 2 :=
    natCoefficient_energy J b
  rw [hE1, hE2] at hpair
  rw [hEqPair]
  refine (norm_sub_le _ _).trans (add_le_add hholo ?_)
  exact hpair.trans_eq (by ring)

set_option maxHeartbeats 1200000 in



theorem singleLevel_opposite_logTest_bound
    {u v : ℕ} (hu : 1 < u) (hv : 0 < v) (hcop : u.Coprime v)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    {P Q Y Z₁ Z₂ G : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hG : 1 ≤ G)
    (hscale : Y ^ 2 ≤ G ^ 4 * (Z₁ * Z₂))
    (g : LogTest Y)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q) :
    ‖mixedOppositeRawGeometry (by omega : 0 < u) hv
        ((natCarrier I).image (fun k => -k)) (natCarrier J)
        (fun k => conj (natCoefficient a (-k))) (natCoefficient b)
        (fun k hk => by
          obtain ⟨m, hmI, rfl⟩ := Finset.mem_image.mp hk
          exact neg_lt_zero.mpr (natCarrier_positive I hm m hmI))
        (natCarrier_positive J hn) g (zero_lt_one.trans_le hY)‖ ≤
      (Real.pi / 2) *
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * G *
          Real.sqrt (Real.exp 301000 * (1 + P / (u * v : ℕ)) * (∑ m ∈ I, ‖a m‖ ^ 2) +
            IntervalMean.surfaceMass (Nat.mul_pos (by omega : 0 < u) hv) Z₁
              (natCarrier I) (fun n => star (natCoefficient a n)) (natCarrier_nonzero I hm)) *
          Real.sqrt (Real.exp 301000 * (1 + Q / (u * v : ℕ)) * (∑ n ∈ J, ‖b n‖ ^ 2) +
            IntervalMean.surfaceMass (Nat.mul_pos (by omega : 0 < u) hv) Z₂
              (natCarrier J) (fun n => conj (natCoefficient b n)) (natCarrier_nonzero J hn))) := by
  have hu0 : 0 < u := by omega
  have hN : 0 < u * v := Nat.mul_pos hu0 hv
  let w : CuspNormalizer.Data u v := CuspNormalizer.cuspData u v hcop
  let I_neg : Finset ℤ := (natCarrier I).image (fun k => -k)
  have hm_neg : ∀ k ∈ I_neg, k < 0 := fun k hk => by
    obtain ⟨m, hmI, rfl⟩ := Finset.mem_image.mp hk
    exact neg_lt_zero.mpr (natCarrier_positive I hm m hmI)
  have hm0_neg : ∀ k ∈ I_neg, k ≠ 0 := fun k hk => ne_of_lt (hm_neg k hk)
  have hn_pos : ∀ k ∈ natCarrier J, 0 < k := natCarrier_positive J hn
  have hn0_pos : ∀ k ∈ natCarrier J, k ≠ 0 := natCarrier_nonzero J hn
  rw [mixedOppositeRawGeometry_eq hu0 hv I_neg (natCarrier J)
    (fun k => conj (natCoefficient a (-k))) (natCoefficient b) hm_neg hn_pos g
    (zero_lt_one.trans_le hY), norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htrace := DoubleHeight.band_opposite_mixed_bilinear_trace w hu hv I_neg (natCarrier J)
    (fun k => conj (natCoefficient a (-k))) (natCoefficient b) hm_neg hn_pos g
    (zero_lt_one.trans_le hY)
  apply le_of_tendsto htrace.norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 / 4 : ℝ) ≤ (j : ℝ) := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  let L_aux : ℝ := Real.sqrt (P * Z₁)
  have hL_pos : 0 < L_aux := Real.sqrt_pos.mpr (mul_pos hP hZ₁)
  have hL_eq : L_aux ^ 2 / P = Z₁ := by
    dsimp only [L_aux]
    rw [Real.sq_sqrt (mul_pos hP hZ₁).le]
    field_simp
  have hscale' : Y ^ 2 ≤ G ^ 4 * (L_aux ^ 2 / P * Z₂) := by rwa [hL_eq]
  have hmP_neg : ∀ k ∈ I_neg, (k.natAbs : ℝ) ≤ 2 * P := by
    intro k hk
    obtain ⟨m, hmI, rfl⟩ := Finset.mem_image.mp hk
    rw [Int.natAbs_neg]
    exact natCarrier_length I hmP m hmI
  have hpair := mixed_weighted_pairing w hu0 hv (j : ℝ) hjR
    I_neg (natCarrier J) (fun k => natCoefficient a (-k)) (natCoefficient b)
    hP hQ hL_pos hZ₂ hG hscale' g hY hm0_neg hn0_pos hmP_neg
    (natCarrier_length J hnQ)
    (Selberg.bandCoefficientVector_selberg_support hN (j : ℝ) I_neg
      (fun k => conj (natCoefficient a (-k))) hm0_neg)
    (Selberg.bandCoefficientVector_selberg_support hN (j : ℝ) (natCarrier J)
      (natCoefficient b) hn0_pos)
    false
  rw [hL_eq] at hpair
  have hEqPair :
      inner ℂ (CuspTransport.unitary w hu0
          (bandCoefficientVector hN (j : ℝ) I_neg (fun k => conj (natCoefficient a (-k))) hm0_neg))
        (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
          (bandLaplacian_isSelfAdjoint hN (j : ℝ))
          (oppositeRegularProfile hN (j : ℝ) g)
          (bandCoefficientVector hN (j : ℝ) (natCarrier J) (natCoefficient b) hn0_pos)) =
      CorrectedBound.mixedBandPairing w hu0 hv (j : ℝ) g hY
        I_neg (natCarrier J) (fun k => natCoefficient a (-k)) (natCoefficient b)
        hm0_neg hn0_pos false := rfl
  have hE1 : ∑ k ∈ I_neg, ‖natCoefficient a (-k)‖ ^ 2 = ∑ m ∈ I, ‖a m‖ ^ 2 := by
    dsimp only [I_neg]
    rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
    simp only [neg_neg]
    exact natCoefficient_energy I a
  have hE2 : ∑ n ∈ natCarrier J, ‖natCoefficient b n‖ ^ 2 = ∑ n ∈ J, ‖b n‖ ^ 2 :=
    natCoefficient_energy J b
  have hMass1 :
      IntervalMean.surfaceMass hN Z₁ I_neg (fun k => natCoefficient a (-k)) hm0_neg =
      IntervalMean.surfaceMass hN Z₁ (natCarrier I) (fun n => star (natCoefficient a n))
        (natCarrier_nonzero I hm) := by
    have hs := MellinBudget.surfaceMass_negate hN Z₁ (natCarrier I) (fun n => star (natCoefficient a n))
      (natCarrier_nonzero I hm)
    simp only [star_star] at hs
    exact hs.symm
  rw [hE1, hE2, hMass1] at hpair
  rw [hEqPair]
  exact hpair.trans_eq (by ring)




theorem natCarrier_frequencyWindow_eq_positiveBox {L : ℝ} (hL : 1 ≤ L) :
    natCarrier (DIMellin.frequencyWindow L) = positiveBox L := by
  have hL0 : 0 ≤ L := by linarith
  ext n
  constructor
  · intro hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hb := frequencyWindow_bounds hL0 hm
    exact mem_positiveBox.mpr ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  · intro hn
    have hb := mem_positiveBox.mp hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := hL.trans hb.1
    have hn_pos : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    refine Finset.mem_image.mpr ⟨n.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    change n.toNat ∈ (Finset.Icc 1 ⌊2 * L⌋₊).filter (fun m : ℕ => L ≤ (m : ℝ))
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by rw [hcast]; exact hb.1⟩
    exact Nat.le_floor (by rw [hcast]; exact hb.2)



private theorem geometricMellinPhase_mul_logPhase {n : ℤ} (hn : 0 < n) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (τ r : ℝ) :
    geometricMellinPhase τ ((n : ℝ) / L₀) * IntervalMean.logPhase r n =
      geometricMellinPhase (-τ) L₀ * IntervalMean.logPhase (r + 2 * Real.pi * τ) n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold geometricMellinPhase IntervalMean.logPhase unitPhase
  rw [← Complex.exp_add, ← Complex.exp_add, Real.log_div hnR.ne' hL₀.ne']
  congr 1
  push_cast
  ring

set_option maxHeartbeats 1200000 in


theorem surfaceMass_phase_logTwist_le_unitSum
    {L Y W L₀ : ℝ} (hL : 1 ≤ L) (hY : 1 ≤ Y) (hW : 0 ≤ W) (hL₀ : 0 < L₀)
    (q : ℕ+) (θ w τ : ℝ) (hw : |w| ≤ W / L) :
    IntervalMean.surfaceMass q.pos Y (natCarrier (DIMellin.frequencyWindow L))
      (fun n => Additive.phase ((n : ℝ) * (θ - w)) * geometricMellinPhase τ ((n : ℝ) / L₀))
      (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) ≤
    16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
      (1 + L / (q : ℕ)) * (3 * L) +
      144 * density6Cost * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
        phaseUnitSum q L Y θ) := by
  have hLpos : 0 < L := by linarith
  have hbox_eq : natCarrier (DIMellin.frequencyWindow L) = positiveBox L :=
    natCarrier_frequencyWindow_eq_positiveBox hL
  let a : ℤ → ℂ := fun n => Additive.phase ((n : ℝ) * (θ - w)) * geometricMellinPhase τ ((n : ℝ) / L₀)
  have hn_pos : ∀ n ∈ positiveBox L, 0 < n := fun n hn => by
    have h1 := (mem_positiveBox.mp hn).1
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hLpos h1
    exact_mod_cast this
  have hn_len : ∀ n ∈ positiveBox L, (n.natAbs : ℝ) ≤ 2 * L := fun n hn => by
    have h1 := mem_positiveBox.mp hn
    have hpos : 0 ≤ n := (hn_pos n hn).le
    have habs : (n.natAbs : ℝ) = (n : ℝ) := by
      have : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hpos
      simpa using congrArg (Int.cast (R := ℝ)) this
    rw [habs]; exact h1.2

  have hsm_eq :
      IntervalMean.surfaceMass q.pos Y (natCarrier (DIMellin.frequencyWindow L)) a
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) =
      IntervalMean.surfaceMass q.pos Y (positiveBox L) a (fun n hn => (hn_pos n hn).ne') := by
    have haux : ∀ (S₁ S₂ : Finset ℤ) (_ : S₁ = S₂)
        (h1 : ∀ n ∈ S₁, n ≠ 0) (h2 : ∀ n ∈ S₂, n ≠ 0),
        IntervalMean.surfaceMass q.pos Y S₁ a h1 = IntervalMean.surfaceMass q.pos Y S₂ a h2 := by
      rintro _ _ rfl _ _; rfl
    exact haux _ _ hbox_eq _ _
  rw [show (fun n : ℤ => Additive.phase ((n : ℝ) * (θ - w)) * geometricMellinPhase τ ((n : ℝ) / L₀)) = a from rfl,
    hsm_eq]
  have hfixed := fixed_mass_le_physical hLpos hY q (positiveBox L) a hn_pos hn_len
  have hcoeff : coefficientMass (positiveBox L) a ≤ 3 * L := by
    unfold coefficientMass
    have hnorm : ∀ n ∈ positiveBox L, ‖a n‖ ^ 2 = 1 := fun n _ => by
      dsimp only [a]
      rw [norm_mul, norm_phase, geometricMellinPhase_norm, mul_one, one_pow]
    rw [Finset.sum_congr rfl hnorm, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold positiveBox
    by_cases hAB : ⌈L⌉ ≤ ⌊2 * L⌋
    · rw [Int.card_Icc]
      have hnonneg : (0 : ℤ) ≤ ⌊2 * L⌋ + 1 - ⌈L⌉ := by omega
      have hcast : (((⌊2 * L⌋ + 1 - ⌈L⌉).toNat : ℕ) : ℝ) = (⌊2 * L⌋ : ℝ) - (⌈L⌉ : ℝ) + 1 := by
        have h1 : (((⌊2 * L⌋ + 1 - ⌈L⌉).toNat : ℤ) : ℝ) = ((⌊2 * L⌋ + 1 - ⌈L⌉ : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnonneg
        push_cast at h1 ⊢; linarith
      rw [hcast]
      linarith [Int.le_ceil L, Int.floor_le (2 * L)]
    · rw [Finset.Icc_eq_empty hAB, Finset.card_empty, Nat.cast_zero]; positivity
  refine hfixed.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith)]
    gcongr
  · let B : ℤ → ℂ := fun n => conj (a n)
    have hB_eq : ∀ n ∈ positiveBox L, B n =
        Additive.phase ((n : ℝ) * -(θ - w)) * geometricMellinPhase (-τ) ((n : ℝ) / L₀) := by
      intro n _
      dsimp only [B, a]
      rw [map_mul, conj_phase]
      have hgm : conj (geometricMellinPhase τ ((n : ℝ) / L₀)) =
          geometricMellinPhase (-τ) ((n : ℝ) / L₀) := by
        unfold geometricMellinPhase
        rw [← Complex.exp_conj]
        congr 1
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast; ring
      rw [hgm]
      congr 1; ring
    have hline_B : ∀ (r b : ℝ),
        ‖lineSum (positiveBox L) B r b‖ ≤
          12 * (1 + |r|) * (1 + 4 * Real.pi * |τ|) * (1 + W) * (L / (1 + L * δ (θ - b))) := by
      intro r b
      have hsum_eq : lineSum (positiveBox L) B r b =
          geometricMellinPhase τ L₀ *
            lineSum (positiveBox L) (fun n => Additive.phase ((n : ℝ) * -(θ - w)))
              (r + 2 * Real.pi * (-τ)) b := by
        unfold lineSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hB_eq n hn]
        have htw := geometricMellinPhase_mul_logPhase (hn_pos n hn) hL₀ (-τ) r
        rw [neg_neg] at htw
        calc
          Additive.phase ((n : ℝ) * -(θ - w)) * geometricMellinPhase (-τ) ((n : ℝ) / L₀) *
              IntervalMean.logPhase r n * Additive.phase ((n : ℝ) * b)
            = Additive.phase ((n : ℝ) * -(θ - w)) *
                (geometricMellinPhase (-τ) ((n : ℝ) / L₀) * IntervalMean.logPhase r n) *
                Additive.phase ((n : ℝ) * b) := by ring
          _ = Additive.phase ((n : ℝ) * -(θ - w)) *
                (geometricMellinPhase τ L₀ * IntervalMean.logPhase (r + 2 * Real.pi * (-τ)) n) *
                Additive.phase ((n : ℝ) * b) := by rw [htw]
          _ = _ := by ring
      rw [hsum_eq, norm_mul, geometricMellinPhase_norm, one_mul]
      have h1 := norm_lineSum_phase_le hL (-(θ - w)) (r + 2 * Real.pi * (-τ)) b
      have hδ : δ (-(θ - w) + b) = δ ((θ - b) - w) := by
        rw [show -(θ - w) + b = -((θ - b) - w) by ring, δ_neg]
      rw [hδ] at h1
      have hp := peak_shift_le hLpos hW (θ - b) w hw
      have hr : 1 + |r + 2 * Real.pi * (-τ)| ≤ (1 + |r|) * (1 + 4 * Real.pi * |τ|) := by
        have htri : |r + 2 * Real.pi * (-τ)| ≤ |r| + 2 * Real.pi * |τ| := by
          calc
            |r + 2 * Real.pi * (-τ)| ≤ |r| + |2 * Real.pi * (-τ)| := abs_add_le _ _
            _ = |r| + 2 * Real.pi * |τ| := by
                rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have hprod_nn : 0 ≤ |r| * (4 * Real.pi * |τ|) := by positivity
        have h24 : 2 * Real.pi * |τ| ≤ 4 * Real.pi * |τ| := by
          have : 0 ≤ Real.pi * |τ| := by positivity
          linarith
        linarith
      refine h1.trans ?_
      have hδnn := δ_nonneg ((θ - b) - w)
      calc
        12 * (1 + |r + 2 * Real.pi * (-τ)|) * (L / (1 + L * δ ((θ - b) - w)))
          ≤ 12 * ((1 + |r|) * (1 + 4 * Real.pi * |τ|)) *
              ((1 + W) * (L / (1 + L * δ (θ - b)))) :=
            mul_le_mul (by gcongr) hp (by positivity) (by positivity)
        _ = _ := by ring
    rw [physical_eq_tests hLpos hY q B (fun n hn => (hn_pos n hn).ne')]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ d ∈ active q L Y,
        ‖weightedTest (q * d) Y (positiveBox L) B‖ ≤
          144 * density6Cost * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
            ((1 / (((q : ℕ) * (d : ℕ) : ℕ) : ℝ)) *
              ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                (L / (1 + L * δ (θ + coordinate z))) *
                  (L / (1 + L * δ (θ - coordinate z⁻¹)))) := by
      intro d _
      rw [weightedTest_fourier (q * d) (zero_lt_one.trans_le hY) (positiveBox L) B hn_pos]
      set C_d : ℝ := (1 / (((q : ℕ) * (d : ℕ) : ℕ) : ℝ)) *
        ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
          (L / (1 + L * δ (θ + coordinate z))) * (L / (1 + L * δ (θ - coordinate z⁻¹)))
      have hCd_nn : 0 ≤ C_d := by
        dsimp only [C_d]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg ?_ ?_)
        · have := δ_nonneg (θ + coordinate z); positivity
        · have := δ_nonneg (θ - coordinate z⁻¹); positivity
      have hpt : ∀ r : ℝ,
          ‖Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y (q * d)) *
            mixedRectangle (q * d) (positiveBox L) B (r / 2)‖ ≤
          (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) * density6 r := by
        intro r
        rw [norm_mul, norm_mul, unitPhase_norm, mul_one, mixedRectangle_expansion,
          norm_mul, norm_inv, Complex.norm_natCast]
        have hr1 : 1 + |r / 2| ≤ 1 + |r| := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg r]
        have hr2 : 1 + |-(r / 2)| ≤ 1 + |r| := by rw [abs_neg]; exact hr1
        have hsum_z :
            ‖∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
              lineSum (positiveBox L) B (r / 2) (-coordinate z) *
                star (lineSum (positiveBox L) B (-(r / 2)) (coordinate z⁻¹))‖ ≤
            144 * (1 + |r|) ^ 2 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
              ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                (L / (1 + L * δ (θ + coordinate z))) *
                  (L / (1 + L * δ (θ - coordinate z⁻¹))) := by
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_mul, norm_star]
          have h1 := hline_B (r / 2) (-coordinate z)
          rw [sub_neg_eq_add] at h1
          have h2 := hline_B (-(r / 2)) (coordinate z⁻¹)
          have h1' : ‖lineSum (positiveBox L) B (r / 2) (-coordinate z)‖ ≤
              12 * (1 + |r|) * (1 + 4 * Real.pi * |τ|) * (1 + W) * (L / (1 + L * δ (θ + coordinate z))) := by
            have := δ_nonneg (θ + coordinate z)
            exact h1.trans (by gcongr)
          have h2' : ‖lineSum (positiveBox L) B (-(r / 2)) (coordinate z⁻¹)‖ ≤
              12 * (1 + |r|) * (1 + 4 * Real.pi * |τ|) * (1 + W) * (L / (1 + L * δ (θ - coordinate z⁻¹))) := by
            have := δ_nonneg (θ - coordinate z⁻¹)
            exact h2.trans (by gcongr)
          have := δ_nonneg (θ + coordinate z)
          exact (mul_le_mul h1' h2' (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hpow6 : (1 + |r|) ^ 2 ≤ (1 + |r|) ^ 6 :=
          pow_le_pow_right₀ (by linarith [abs_nonneg r]) (by decide)
        have hqd_cast : (((q * d : ℕ+) : ℕ) : ℝ) = (((q : ℕ) * (d : ℕ) : ℕ) : ℝ) := by simp
        rw [hqd_cast]
        calc
          ‖Tests.densityFourierDensity r‖ *
              ((((q : ℕ) * (d : ℕ) : ℕ) : ℝ)⁻¹ *
                ‖∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                  lineSum (positiveBox L) B (r / 2) (-coordinate z) *
                    star (lineSum (positiveBox L) B (-(r / 2)) (coordinate z⁻¹))‖)
            ≤ ‖Tests.densityFourierDensity r‖ *
                ((((q : ℕ) * (d : ℕ) : ℕ) : ℝ)⁻¹ *
                  (144 * (1 + |r|) ^ 2 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
                    ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
                      (L / (1 + L * δ (θ + coordinate z))) *
                        (L / (1 + L * δ (θ - coordinate z⁻¹))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_z (by positivity))
                (norm_nonneg _)
          _ = (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) *
                ((1 + |r|) ^ 2 * ‖Tests.densityFourierDensity r‖) := by
              dsimp only [C_d]; ring
          _ ≤ (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) * density6 r := by
              unfold density6; gcongr
      have hint_rhs : Integrable (fun r : ℝ =>
          (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) * density6 r) :=
        density6_integrable.const_mul _
      calc
        ‖∫ r : ℝ, Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y (q * d)) *
            mixedRectangle (q * d) (positiveBox L) B (r / 2)‖
          ≤ ∫ r : ℝ, ‖Tests.densityFourierDensity r * unitPhase (r * testMellinCenter Y (q * d)) *
              mixedRectangle (q * d) (positiveBox L) B (r / 2)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r : ℝ, (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) * density6 r :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              hint_rhs (Eventually.of_forall hpt)
        _ = (144 * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d) * density6Cost := by
            rw [integral_const_mul, density6Cost]
        _ = 144 * density6Cost * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 * C_d := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hmap :
        (∑ d ∈ active q L Y,
          (1 / (((q : ℕ) * (d : ℕ) : ℕ) : ℝ)) *
            ∑ z ∈ unitRange ((q * d : ℕ+) : ℕ),
              (L / (1 + L * δ (θ + coordinate z))) *
                (L / (1 + L * δ (θ - coordinate z⁻¹)))) =
        phaseUnitSum q L Y θ := by
      unfold phaseUnitSum
      rw [← active_eq q L Y, Finset.sum_image]
      · refine Finset.sum_congr rfl fun d _ => rfl
      · intro d₁ _ d₂ _ h; exact Subtype.ext h
    rw [hmap]



theorem pointwise_rational_phase_l_mass_twist
    {f q₁ N' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hN' : 0 < N')
    (hμ_lt : μ < f * q₁) (hcop_N : Nat.Coprime N' q₁) (hcop_μ : Nat.Coprime μ q₁)
    {L Y W T L₀ : ℝ} (hL : 1 ≤ L) (hY : 1 ≤ Y) (hW : 0 ≤ W) (hT : 1 ≤ T) (hL₀ : 0 < L₀)
    (w τ : ℝ) (hw : |w| ≤ W / L)
    (h_tau : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 10 ^ 24 * ((q₁ : ℝ) * L * Y) ^ 2 →
      (m.divisors.card : ℝ) ≤ T) :
    IntervalMean.surfaceMass (Nat.mul_pos hf hN') Y (natCarrier (DIMellin.frequencyWindow L))
      (fun n => Additive.phase ((n : ℝ) * (((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) - w)) *
        geometricMellinPhase τ ((n : ℝ) / L₀))
      (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) ≤
    (1 + 4 * Real.pi * |τ|) ^ 2 *
      (16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + L / ((f * N' : ℕ) : ℝ)) * (3 * L) +
        144 * density6Cost * (1 + W) ^ 2 *
          ((10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
            (L ^ 2 / ((f * N' : ℕ) : ℝ) +
              ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y +
              ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * L ^ 2)))) := by
  let q : ℕ+ := ⟨f * N', Nat.mul_pos hf hN'⟩
  have h1 := surfaceMass_phase_logTwist_le_unitSum hL hY hW hL₀ q
    ((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) w τ hw
  have h2 := pointwise_phaseUnitSum_le hf hq₁ hN' hμ_lt hcop_N hcop_μ hL hY hT h_tau
  have hτ1 : (1 : ℝ) ≤ (1 + 4 * Real.pi * |τ|) ^ 2 := by
    have : 0 ≤ 4 * Real.pi * |τ| := by positivity
    nlinarith
  have hd6 := density6Cost_nonneg
  have hlogY : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith)]
  refine h1.trans ?_
  calc
    16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + L / ((f * N' : ℕ) : ℝ)) * (3 * L) +
        144 * density6Cost * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
          phaseUnitSum (f * N') L Y ((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)))
      ≤ 16 * ((1 + 4 * Real.pi * |τ|) ^ 2 *
          (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
            (1 + L / ((f * N' : ℕ) : ℝ)) * (3 * L)) +
        144 * density6Cost * (1 + W) ^ 2 * (1 + 4 * Real.pi * |τ|) ^ 2 *
          ((10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * L * Y)) ^ 2 *
            (L ^ 2 / ((f * N' : ℕ) : ℝ) +
              ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * L * Y +
              ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * L ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
        · exact le_mul_of_one_le_left (by positivity) hτ1
        · exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring



theorem polar_double_H_surfaceMass_twist {G L H P D T Y α β A B : ℝ} {a : ℕ} {V : Finset Triple}
    {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (hy : (a : ℝ) * Y ≤ G * L * H) (hDH : 10 ^ 8 * P * H / L ≤ D)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h / H)‖ ≤ B) (hbψ : ∀ k ∈ t, ‖ψ (k / H)‖ ≤ B)
    (hzero : ψ 0 = 0) (ξ : ℂ) :
    (∑ p ∈ V.attach,
      IntervalMean.surfaceMass (b.modulus_pos p.property) Y
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
        (fun n => conj (twistedColumn a s t p.val.2.1 p.val.2.2 H P α β φ ψ ξ 1 n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
      MellinBudget.distributionTwistCost ξ ^ 2 * columnBudget G L H P D A B T Y := by
  have hQ : 0 < (a : ℝ) * P := mul_pos (Nat.cast_pos.mpr b.a_pos) b.p_pos
  have hn := natCarrier_positive (DIMellin.frequencyWindow ((a : ℝ) * P))
    (fun _ hn => frequencyWindow_pos hn)
  have hl := natCarrier_length (DIMellin.frequencyWindow ((a : ℝ) * P))
    (fun _ hn => (frequencyWindow_bounds hQ.le hn).2)
  have hfixed (p : V) :
      IntervalMean.surfaceMass (b.modulus_pos p.property) Y
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
        (fun n => conj (twistedColumn a s t p.val.2.1 p.val.2.2 H P α β φ ψ ξ 1 n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) ≤
      16 * (ordinaryCost Y * polarSquare a s t p.val H P α β φ ψ +
        sourceIntegral a s t H P Y α β φ ψ ξ p.val) := by
    let l : ℕ+ := ⟨level p.val, b.modulus_pos p.property⟩
    let tw := twistedColumn a s t p.val.2.1 p.val.2.2 H P α β φ ψ ξ 1
    have hc : coefficientMass (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
        (fun n => conj (tw n)) = polarSquare a s t p.val H P α β φ ψ := by
      unfold coefficientMass polarSquare natCarrier
      rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [tw]
      unfold twistedColumn natCoefficient
      simp only [RCLike.norm_conj, norm_mul, geometricMellinPhase_norm, mul_one]
      rfl
    have hle := fixed_mass_le_physical hQ hY l
      (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P)))
      (fun n => conj (tw n)) hn hl
    rw [hc] at hle
    apply hle.trans
    simp only [Complex.conj_conj]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · have hm : 1 + (a : ℝ) * P / (l : ℕ) ≤ 257 := by
        have hh : (a : ℝ) * P / (l : ℕ) ≤ 256 := b.height_cap p.property
        linarith
      have hlog := Real.log_nonneg (show 1 ≤ 2 * Y by linarith)
      unfold ordinaryCost
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
        (sum_nonneg fun _ _ => sq_nonneg _)
    · exact physical_bound b.a_pos s t p.val.2.1 p.val.2.2 H b.p_pos hY α β φ ψ ξ
        (show ‖(1 : ℂ)‖ = 1 by simp) l (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
  have ho : (∑ p ∈ V, polarSquare a s t p H P α β φ ψ) ≤ ordinaryBudget G L H P B T :=
    ordinary_bound α β b hφ.cap hφ.radius hψ.radius hbφ hbψ hzero
  have hgeom := source_double_H b hy hDH hHL hPL hA hφ hψ ξ
  apply le_trans (sum_le_sum fun p _ => hfixed p)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_attach,
    sum_attach V (fun p => polarSquare a s t p H P α β φ ψ)]
  have hpay := column_payment (B := B) b hA hY ξ 1 le_rfl
  rw [mul_one, mul_one] at hpay
  refine le_trans ?_ hpay
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ho (ordinaryCost_nonneg hY)) hgeom) (by norm_num)



private theorem typeISecondLogPhiDensity_continuous :
    Continuous (typeISecondLogPhiDensity DICutoff.order) :=
  (𝓕 (typeISecondLogPhiSchwartz DICutoff.order)).continuous

set_option maxRecDepth 8192 in
private theorem logPhi_deriv_le13 {j : ℕ} (hj : j ≤ 13) (u : ℝ) :
    ‖iteratedDeriv j (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖ ≤
      fixedSourceConstant ^ 2 := by
  by_cases hu : u ∈ Icc (-1 : ℝ) 4
  · let F := Real.exp
    let G := (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ)
    have hF : ContDiff ℝ ∞ F := Real.contDiff_exp
    have hG : ContDiff ℝ ∞ G := (DICutoff.schwartzPhi DICutoff.order).smooth ⊤
    have he : Real.exp u ≤ 81 := by
      apply (Real.exp_le_exp.mpr hu.2).trans
      have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 4
      norm_num [Real.exp_one_pow] at hh ⊢
      exact hh
    have hc (i : ℕ) (hi : i ≤ j) :
        ‖iteratedFDeriv ℝ i G (F u)‖ ≤ (16 * (DICutoff.order + 1 : ℝ)) ^ j := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (DICutoff.schwartzPhi_derivative_bound DICutoff.order i
        (hi.trans (hj.trans (by norm_num [DICutoff.order]))) _).trans
          (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hi)
    have hd (i : ℕ) (hi : 1 ≤ i) (_hij : i ≤ j) :
        ‖iteratedFDeriv ℝ i F u‖ ≤ (82 : ℝ) ^ i := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      change ‖iteratedDeriv i Real.exp u‖ ≤ _
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos u)]
      exact he.trans ((by norm_num : (81 : ℝ) ≤ 82).trans
        (le_self_pow₀ (by norm_num) (by omega)))
    have hh := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hG hF
      (by simp : (j : ℕ∞ω) ≤ ∞) u hc hd
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
    apply hh.trans
    calc
      _ ≤ ((13).factorial : ℝ) *
          (16 * (DICutoff.order + 1 : ℝ)) ^ (13 : ℕ) * 82 ^ (13 : ℕ) := by
        apply mul_le_mul
        · exact mul_le_mul (by exact_mod_cast Nat.factorial_le hj)
            (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj)
            (by positivity) (by positivity)
        · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 82) hj
        · positivity
        · positivity
      _ ≤ fixedSourceConstant ^ 2 := by norm_num [DICutoff.order, fixedSourceConstant]
  · rw [typeISecondLogPhi_derivative_zero DICutoff.order j hu, norm_zero]
    exact pow_nonneg (zero_le_one.trans fixedSourceConstant_one_le) _

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in

theorem logPhiDensity_weighted11_le (t : ℝ) :
    (1 + |t|) ^ 11 * ‖typeISecondLogPhiDensity DICutoff.order t‖ ≤
      (2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 / (1 + t ^ 2) := by
  have hl1 : ∀ {j : ℕ}, j ≤ 13 →
      (∫ u : ℝ, ‖iteratedDeriv j (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖) ≤
        fixedSourceConstant ^ 3 := by
    intro j hj
    have hz (u : ℝ) (hu : u ∉ Icc (-1 : ℝ) 4) :
        ‖iteratedDeriv j (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖ = 0 := by
      rw [typeISecondLogPhi_derivative_zero DICutoff.order j hu, norm_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    calc
      _ ≤ ∫ _u in Icc (-1 : ℝ) 4, fixedSourceConstant ^ 2 :=
        setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ j).norm.integrableOn
          (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
          (fun u _ ↦ logPhi_deriv_le13 hj u)
      _ = 5 * fixedSourceConstant ^ 2 := by norm_num
      _ ≤ fixedSourceConstant ^ 3 := by
        have hC : (5 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
        calc
          _ ≤ fixedSourceConstant * fixedSourceConstant ^ 2 :=
            mul_le_mul_of_nonneg_right hC (sq_nonneg fixedSourceConstant)
          _ = _ := by ring
  have h0 : ‖typeISecondLogPhiDensity DICutoff.order t‖ ≤ fixedSourceConstant ^ 3 := by
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using hl1 (j := 0) (by norm_num)
  have ht13 : |t| ^ 13 * ‖typeISecondLogPhiDensity DICutoff.order t‖ ≤ fixedSourceConstant ^ 3 :=
    (schwartz_fourier_weighted_bound (typeISecondLogPhiSchwartz DICutoff.order) 13 t).trans
      (hl1 (j := 13) (by norm_num))
  have hA : 0 ≤ fixedSourceConstant ^ 3 := pow_nonneg (zero_le_one.trans fixedSourceConstant_one_le) 3
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  by_cases ht : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, abs_nonneg t, sq_abs t]
    calc
      (1 + |t|) ^ 11 * ‖typeISecondLogPhiDensity DICutoff.order t‖ * (1 + t ^ 2)
        ≤ (2 : ℝ) ^ 11 * fixedSourceConstant ^ 3 * 2 := by
          gcongr <;> linarith only [ht, ht2, h0, hA]
      _ ≤ (2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 := by nlinarith only [hA]
  · have ht1 : 1 ≤ |t| := (lt_of_not_ge ht).le
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1, sq_abs t]
    calc
      (1 + |t|) ^ 11 * ‖typeISecondLogPhiDensity DICutoff.order t‖ * (1 + t ^ 2)
        ≤ (2 * |t|) ^ 11 * ‖typeISecondLogPhiDensity DICutoff.order t‖ * (2 * t ^ 2) := by
          gcongr <;> linarith only [ht1, ht2]
      _ = (2 : ℝ) ^ 12 * (|t| ^ 13 * ‖typeISecondLogPhiDensity DICutoff.order t‖) := by
          rw [mul_pow, ← sq_abs t]; ring
      _ ≤ (2 : ℝ) ^ 12 * fixedSourceConstant ^ 3 := by gcongr
      _ ≤ (2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 := by nlinarith only [hA]


def spectralHeight (u v : ℕ) (C_c P Q : ℝ) : ℝ :=
  Real.sqrt (u : ℝ) * (v : ℝ) * C_c / (4 * Real.pi * Real.sqrt (P * Q))


def mellinBumpTest (Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (τ : ℝ) : LogTest Y :=
  (typeISecondWideBump DICutoff.order Y hY).mellinTwist (2 * Real.pi * τ)




def smoothKloostermanSum (same : Bool) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {P Q C_c : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hCc : 0 < C_c) (z_shift : ℝ)
    (a b : ℕ → ℂ) : ℂ :=
  ∑ m : DIMellin.frequencyWindow P, ∑ n : DIMellin.frequencyWindow Q,
    a m.val * b n.val *
      ∑ q ∈ mixedPhysicalModuli hu hv (n := (n.val : ℤ))
          (m := if same then (m.val : ℤ) else -(m.val : ℤ))
          (by exact_mod_cast (frequencyWindow_pos n.property).ne')
          (by
            have hm0 : 0 < m.val := frequencyWindow_pos m.property
            cases same <;> simp [hm0.ne'])
          (div_pos (Real.exp_pos (-10))
            (by unfold spectralHeight; positivity : 0 < spectralHeight u v C_c P Q)),
        star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
          ((C_c / (q.val : ℝ) : ℝ) : ℂ) *
          DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) *
          DICutoff.schwartzPhi DICutoff.order (z_shift * ((q.val : ℝ) / C_c))



def mixedGeomAt (same : Bool) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {P Q C_c : ℝ} (hY : 100 * Real.exp 6 ≤ spectralHeight u v C_c P Q)
    (a b : ℕ → ℂ) (τ : ℝ) : ℂ :=
  let aτ : ℕ → ℂ := fun m => a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)
  let bτ : ℕ → ℂ := fun n => b n * geometricMellinPhase (τ / 2) ((n : ℝ) / Q)
  let Y := spectralHeight u v C_c P Q
  let hYpos : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  if same then
    sameSignMixedGeometry hu hv (DIMellin.frequencyWindow P) (DIMellin.frequencyWindow Q)
      (fun m => conj (aτ m)) bτ
      (fun _ hm => frequencyWindow_pos hm) (fun _ hn => frequencyWindow_pos hn)
      (mellinBumpTest Y hY τ) hYpos
  else
    mixedOppositeRawGeometry hu hv
      ((natCarrier (DIMellin.frequencyWindow P)).image (fun k => -k))
      (natCarrier (DIMellin.frequencyWindow Q))
      (fun k => conj (natCoefficient aτ (-k))) (natCoefficient bτ)
      (fun k hk => by
        obtain ⟨m, hmI, rfl⟩ := Finset.mem_image.mp hk
        exact neg_lt_zero.mpr (natCarrier_positive _ (fun _ hm => frequencyWindow_pos hm) m hmI))
      (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn))
      (mellinBumpTest Y hY τ) hYpos

private theorem log_five_le_two : Real.log (5 : ℝ) ≤ 2 := by
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    have he3 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (2.5 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he3 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq ⊢
    linarith
  calc
    Real.log (5 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h5
    _ = 2 := Real.log_exp 2

private theorem log_four_le_four : Real.log (4 : ℝ) ≤ 4 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  linarith

private theorem mixedGeomAt_continuous (same : Bool) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {P Q C_c : ℝ} (hY : 100 * Real.exp 6 ≤ spectralHeight u v C_c P Q) (a b : ℕ → ℂ) :
    Continuous (mixedGeomAt same hu hv hY a b) := by
  have hYpos : 0 < spectralHeight u v C_c P Q :=
    (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  change Continuous (fun τ : ℝ => mixedGeomAt same hu hv hY a b τ)
  cases same
  · simp only [mixedGeomAt, Bool.false_eq_true, ↓reduceIte, mixedOppositeRawGeometry,
      mixedPhysicalGeometricSum, Complex.real_smul, natCoefficient, starRingEnd_apply, star_star]
    refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ => ?_
    refine Continuous.mul (Continuous.mul ?_ ?_) (continuous_finsetSum _ fun q _ => ?_)
    · exact continuous_const.mul (by unfold geometricMellinPhase; fun_prop)
    · exact continuous_const.mul (by unfold geometricMellinPhase; fun_prop)
    · have hx_pos : 0 < mixedPhysicalArgument n.val m.val q :=
        mixedPhysicalArgument_pos hu
          (ne_of_gt (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn) n.val n.property))
          (ne_of_lt (by
            obtain ⟨z, hz, hzm⟩ := Finset.mem_image.mp m.property
            rw [← hzm]
            exact neg_lt_zero.mpr (natCarrier_positive _ (fun _ hm => frequencyWindow_pos hm) z hz))) q
      simp_rw [mellinBumpTest, LogTest.mellinTwist_physical _ _ hYpos hx_pos]
      fun_prop
  · simp only [mixedGeomAt, ↓reduceIte, sameSignMixedGeometry,
      mixedPhysicalGeometricSum, Complex.real_smul, starRingEnd_apply, star_star]
    refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ => ?_
    refine Continuous.mul (Continuous.mul ?_ ?_) (continuous_finsetSum _ fun q _ => ?_)
    · exact continuous_const.mul (by unfold geometricMellinPhase; fun_prop)
    · exact continuous_const.mul (by unfold geometricMellinPhase; fun_prop)
    · have hx_pos : 0 < mixedPhysicalArgument (n.val : ℤ) (m.val : ℤ) q :=
        mixedPhysicalArgument_pos hu
          (by exact_mod_cast (frequencyWindow_pos n.property).ne')
          (by exact_mod_cast (frequencyWindow_pos m.property).ne') q
      simp_rw [mellinBumpTest, LogTest.mellinTwist_physical _ _ hYpos hx_pos]
      fun_prop


private theorem mellin_phase_factor_id {Y x mP nQ S z_shift : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (hx : 0 < x) (hmP : 0 < mP) (hnQ : 0 < nQ)
    (hS : 0 < S) (hz : 0 < z_shift)
    (hYx : Y * x = Real.sqrt (mP * nQ) / S) (s t : ℝ) :
    geometricMellinPhase t z_shift *
      geometricMellinPhase ((s + t) / 2) mP *
      geometricMellinPhase ((s + t) / 2) nQ *
      (mellinBumpTest Y hY (s + t)).physical x =
    (typeISecondWideBump DICutoff.order Y hY).physical x *
      geometricMellinPhase s S *
      geometricMellinPhase t (z_shift * S) := by
  have hYpos : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  rw [mellinBumpTest, LogTest.mellinTwist_physical _ _ hYpos hx]
  have hlog_eq : Real.log (Y * x) = (Real.log mP + Real.log nQ) / 2 - Real.log S := by
    rw [hYx, Real.log_div (by positivity) hS.ne', Real.log_sqrt (by positivity),
      Real.log_mul hmP.ne' hnQ.ne']
  have hlog_z : Real.log (z_shift * S) = Real.log z_shift + Real.log S :=
    Real.log_mul hz.ne' hS.ne'
  let w : ℂ := (typeISecondWideBump DICutoff.order Y hY).physical x
  have hexp :
      geometricMellinPhase t z_shift *
      geometricMellinPhase ((s + t) / 2) mP *
      geometricMellinPhase ((s + t) / 2) nQ *
      Complex.exp (-Complex.I * ((2 * Real.pi * (s + t) : ℝ) : ℂ) * (Real.log (Y * x) : ℂ)) =
      geometricMellinPhase s S * geometricMellinPhase t (z_shift * S) := by
    unfold geometricMellinPhase
    simp only [← Complex.exp_add]
    congr 1
    rw [hlog_eq, hlog_z]
    push_cast
    ring
  calc
    geometricMellinPhase t z_shift *
        geometricMellinPhase ((s + t) / 2) mP *
        geometricMellinPhase ((s + t) / 2) nQ *
        (Complex.exp (-Complex.I * ((2 * Real.pi * (s + t) : ℝ) : ℂ) * (Real.log (Y * x) : ℂ)) * w)
      = (geometricMellinPhase t z_shift *
          geometricMellinPhase ((s + t) / 2) mP *
          geometricMellinPhase ((s + t) / 2) nQ *
          Complex.exp (-Complex.I * ((2 * Real.pi * (s + t) : ℝ) : ℂ) * (Real.log (Y * x) : ℂ))) * w := by ring
    _ = (geometricMellinPhase s S * geometricMellinPhase t (z_shift * S)) * w := by rw [hexp]
    _ = w * geometricMellinPhase s S * geometricMellinPhase t (z_shift * S) := by ring


private theorem smoothKloosterman_pointwise_mellin (same : Bool) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {P Q C_c z_shift : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hCc : 0 < C_c) (hz : 0 < z_shift)
    (hY : 100 * Real.exp 6 ≤ spectralHeight u v C_c P Q)
    (m : DIMellin.frequencyWindow P) (n : DIMellin.frequencyWindow Q) (q : MixedModulus u v) :
    let mZ : ℤ := if same then (m.val : ℤ) else -(m.val : ℤ)
    let x : ℝ := mixedPhysicalArgument (n.val : ℤ) mZ q
    ((C_c / (q.val : ℝ) : ℝ) : ℂ) *
      DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) *
      DICutoff.schwartzPhi DICutoff.order (z_shift * ((q.val : ℝ) / C_c)) =
    ((Real.sqrt (u : ℝ) * (v : ℝ) * C_c : ℝ) : ℂ) *
      ((1 / mixedRealModulus q : ℝ) : ℂ) *
      ∫ s : ℝ, ∫ t : ℝ,
        typeISecondLogPhiDensity DICutoff.order s *
        typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase t z_shift *
        geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
        geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
        (mellinBumpTest (spectralHeight u v C_c P Q) hY (s + t)).physical x := by
  intro mZ x
  set Y : ℝ := spectralHeight u v C_c P Q
  have hYpos : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  have hm_pos : (0 : ℝ) < (m.val : ℝ) := by exact_mod_cast frequencyWindow_pos m.property
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast frequencyWindow_pos n.property
  have hq_nat : 0 < q.val := Nat.pos_of_mul_pos_left q.property.1
  have hq_pos : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast hq_nat
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hS_pos : 0 < (q.val : ℝ) / C_c := div_pos hq_pos hCc
  have hx_eq : x = 4 * Real.pi * Real.sqrt ((m.val : ℝ) * (n.val : ℝ)) /
      (Real.sqrt (u : ℝ) * (v : ℝ) * (q.val : ℝ)) := by
    dsimp only [x, mZ]
    unfold mixedPhysicalArgument mixedRealModulus
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, Nat.cast_mul]
      rw [mul_comm ((n.val : ℝ)) ((m.val : ℝ))]
      ring
    · simp only [↓reduceIte, Int.natAbs_natCast, Nat.cast_mul]
      rw [mul_comm ((n.val : ℝ)) ((m.val : ℝ))]
      ring
  have hx_pos : 0 < x := by rw [hx_eq]; positivity
  have hYx_eq : Y * x = Real.sqrt (((m.val : ℝ) / P) * ((n.val : ℝ) / Q)) / ((q.val : ℝ) / C_c) := by
    rw [hx_eq]
    dsimp only [Y, spectralHeight]
    have hsq : Real.sqrt (((m.val : ℝ) / P) * ((n.val : ℝ) / Q)) =
        Real.sqrt ((m.val : ℝ) * (n.val : ℝ)) / Real.sqrt (P * Q) := by
      rw [show ((m.val : ℝ) / P) * ((n.val : ℝ) / Q) = ((m.val : ℝ) * (n.val : ℝ)) / (P * Q) by ring,
        Real.sqrt_div (by positivity)]
    rw [hsq]
    field_simp
  have hfactor : ∀ s t : ℝ,
      typeISecondLogPhiDensity DICutoff.order s *
      typeISecondLogPhiDensity DICutoff.order t *
      geometricMellinPhase t z_shift *
      geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
      geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
      (mellinBumpTest Y hY (s + t)).physical x =
      (typeISecondWideBump DICutoff.order Y hY).physical x *
      (geometricMellinPhase s ((q.val : ℝ) / C_c) * typeISecondLogPhiDensity DICutoff.order s) *
      (geometricMellinPhase t (z_shift * ((q.val : ℝ) / C_c)) * typeISecondLogPhiDensity DICutoff.order t) := by
    intro s t
    have hp := mellin_phase_factor_id hY hx_pos (div_pos hm_pos hP) (div_pos hn_pos hQ)
      hS_pos hz hYx_eq s t
    linear_combination (typeISecondLogPhiDensity DICutoff.order s *
      typeISecondLogPhiDensity DICutoff.order t) * hp
  have hint_t : ∀ s : ℝ,
      (∫ t : ℝ,
        typeISecondLogPhiDensity DICutoff.order s *
        typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase t z_shift *
        geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
        geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
        (mellinBumpTest (spectralHeight u v C_c P Q) hY (s + t)).physical x) =
      ((typeISecondWideBump DICutoff.order Y hY).physical x *
        (geometricMellinPhase s ((q.val : ℝ) / C_c) * typeISecondLogPhiDensity DICutoff.order s)) *
      (∫ t : ℝ, geometricMellinPhase t (z_shift * ((q.val : ℝ) / C_c)) *
        typeISecondLogPhiDensity DICutoff.order t) := by
    intro s
    have hf : ∀ t : ℝ,
        typeISecondLogPhiDensity DICutoff.order s *
        typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase t z_shift *
        geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
        geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
        (mellinBumpTest (spectralHeight u v C_c P Q) hY (s + t)).physical x =
        ((typeISecondWideBump DICutoff.order Y hY).physical x *
          (geometricMellinPhase s ((q.val : ℝ) / C_c) * typeISecondLogPhiDensity DICutoff.order s)) *
        (geometricMellinPhase t (z_shift * ((q.val : ℝ) / C_c)) *
          typeISecondLogPhiDensity DICutoff.order t) := hfactor s
    simp_rw [hf, integral_const_mul]
  simp_rw [hint_t]
  rw [← typeISecondLogPhi_mellin_inverse DICutoff.order (mul_pos hz hS_pos),
    integral_mul_const, integral_const_mul,
    ← typeISecondLogPhi_mellin_inverse DICutoff.order hS_pos]
  have hmod_eq :
      ((Real.sqrt (u : ℝ) * (v : ℝ) * C_c : ℝ) : ℂ) * ((1 / mixedRealModulus q : ℝ) : ℂ) =
      ((C_c / (q.val : ℝ) : ℝ) : ℂ) := by
    unfold mixedRealModulus
    rw [← Complex.ofReal_mul]
    congr 1
    push_cast
    field_simp
  rw [hmod_eq]
  by_cases hφ : DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) = 0
  · rw [hφ]; ring
  · have hsupp : (1 / 2 : ℝ) ≤ (q.val : ℝ) / C_c ∧ (q.val : ℝ) / C_c ≤ 5 := by
      have hnz : DICutoff.phi DICutoff.order ((q.val : ℝ) / C_c) ≠ 0 := by
        intro h0; exact hφ (by simp [DICutoff.schwartzPhi_apply, h0])
      exact DICutoff.support_phi_subset DICutoff.order hnz
    have hm_bd := frequencyWindow_bounds hP.le m.property
    have hn_bd := frequencyWindow_bounds hQ.le n.property
    have hYx_lo : (1 / 5 : ℝ) ≤ Y * x := by
      rw [hYx_eq]
      have h1 : (1 : ℝ) ≤ Real.sqrt (((m.val : ℝ) / P) * ((n.val : ℝ) / Q)) := by
        rw [Real.one_le_sqrt]
        exact one_le_mul_of_one_le_of_one_le ((one_le_div hP).mpr hm_bd.1)
          ((one_le_div hQ).mpr hn_bd.1)
      calc
        (1 / 5 : ℝ) ≤ 1 / ((q.val : ℝ) / C_c) := div_le_div_of_nonneg_left (by norm_num) hS_pos hsupp.2
        _ ≤ _ := div_le_div_of_nonneg_right h1 hS_pos.le
    have hYx_hi : Y * x ≤ 4 := by
      rw [hYx_eq]
      have h1 : Real.sqrt (((m.val : ℝ) / P) * ((n.val : ℝ) / Q)) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have hm2 : (m.val : ℝ) / P ≤ 2 := (div_le_iff₀ hP).mpr (by linarith [hm_bd.2])
        have hn2 : (n.val : ℝ) / Q ≤ 2 := (div_le_iff₀ hQ).mpr (by linarith [hn_bd.2])
        nlinarith [div_nonneg hm_pos.le hP.le, div_nonneg hn_pos.le hQ.le]
      calc
        Real.sqrt (((m.val : ℝ) / P) * ((n.val : ℝ) / Q)) / ((q.val : ℝ) / C_c)
          ≤ 2 / (1 / 2 : ℝ) := div_le_div₀ (by norm_num) h1 (by norm_num) hsupp.1
        _ = 4 := by norm_num
    have hwin : -2 ≤ Real.log (Y * x) ∧ Real.log (Y * x) ≤ 4 := by
      constructor
      · have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 5) hYx_lo
        rw [one_div, Real.log_inv] at h1
        linarith [log_five_le_two]
      · exact (Real.log_le_log (mul_pos hYpos hx_pos) hYx_hi).trans log_four_le_four
    rw [typeISecondWideBump_physical_one DICutoff.order hY hx_pos hwin]
    ring

set_option maxHeartbeats 1600000 in


theorem smoothKloostermanSum_eq_integral (same : Bool) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {P Q C_c : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hCc : 0 < C_c)
    {z_shift : ℝ} (hz : 0 < z_shift)
    (hY : 100 * Real.exp 6 ≤ spectralHeight u v C_c P Q) (a b : ℕ → ℂ) :
    smoothKloostermanSum same hu hv hP hQ hCc z_shift a b =
      ((Real.sqrt (u : ℝ) * (v : ℝ) * C_c : ℝ) : ℂ) *
        ∫ s : ℝ, ∫ t : ℝ,
          typeISecondLogPhiDensity DICutoff.order s *
          typeISecondLogPhiDensity DICutoff.order t *
          geometricMellinPhase t z_shift *
          mixedGeomAt same hu hv hY a b (s + t) := by
  set Y : ℝ := spectralHeight u v C_c P Q
  have hYpos : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  have hphi_int : Integrable (fun t : ℝ => ‖typeISecondLogPhiDensity DICutoff.order t‖) :=
    (𝓕 (typeISecondLogPhiSchwartz DICutoff.order)).integrable.norm
  have hgeom_expand : ∀ τ : ℝ,
      mixedGeomAt same hu hv hY a b τ =
      ∑ m : DIMellin.frequencyWindow P, ∑ n : DIMellin.frequencyWindow Q,
        a m.val * b n.val *
          ∑ q ∈ mixedPhysicalModuli hu hv (n := (n.val : ℤ))
              (m := if same then (m.val : ℤ) else -(m.val : ℤ))
              (by exact_mod_cast (frequencyWindow_pos n.property).ne')
              (by
                have hm0 : 0 < m.val := frequencyWindow_pos m.property
                cases same <;> simp [hm0.ne'])
              (div_pos (Real.exp_pos (-10)) hYpos),
            star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
              ((1 / mixedRealModulus q : ℝ) : ℂ) *
              geometricMellinPhase (τ / 2) ((m.val : ℝ) / P) *
              geometricMellinPhase (τ / 2) ((n.val : ℝ) / Q) *
              (mellinBumpTest Y hY τ).physical
                (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q) := by
    intro τ
    cases same
    · simp only [mixedGeomAt, Bool.false_eq_true, ↓reduceIte, mixedOppositeRawGeometry,
        mixedPhysicalGeometricSum, Complex.real_smul, Finset.mul_sum]
      let eM : DIMellin.frequencyWindow P ≃
          ((natCarrier (DIMellin.frequencyWindow P)).image (fun k => -k)) :=
        { toFun := fun m => ⟨-(m.val : ℤ), Finset.mem_image.mpr ⟨(m.val : ℤ),
            Finset.mem_image.mpr ⟨m.val, m.property, rfl⟩, rfl⟩⟩
          invFun := fun k => ⟨(-k.val).toNat, by
            obtain ⟨z, hz, hzk⟩ := Finset.mem_image.mp k.property
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
            rw [← hzk]; simpa using hm⟩
          left_inv := fun m => Subtype.ext (by simp)
          right_inv := fun k => Subtype.ext (by
            obtain ⟨z, hz, hzk⟩ := Finset.mem_image.mp k.property
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
            dsimp only
            rw [← hzk, neg_neg]; rfl) }
      let eN : DIMellin.frequencyWindow Q ≃ natCarrier (DIMellin.frequencyWindow Q) :=
        { toFun := fun n => ⟨(n.val : ℤ), Finset.mem_image.mpr ⟨n.val, n.property, rfl⟩⟩
          invFun := fun k => ⟨k.val.toNat, by
            obtain ⟨n, hn, hnk⟩ := Finset.mem_image.mp k.property
            rw [← hnk]; simpa using hn⟩
          left_inv := fun n => Subtype.ext (by simp)
          right_inv := fun k => Subtype.ext (by
            obtain ⟨n, hn, hnk⟩ := Finset.mem_image.mp k.property
            dsimp only
            rw [← hnk]; rfl) }
      refine Fintype.sum_equiv eM.symm _ _ fun m => ?_
      refine Fintype.sum_equiv eN.symm _ _ fun n => ?_
      have hm_eq : -(eM.symm m).val = m.val := by
        have := congrArg Subtype.val (eM.apply_symm_apply m)
        simpa [eM] using this
      have hn_eq : ((eN.symm n).val : ℤ) = n.val := by
        have := congrArg Subtype.val (eN.apply_symm_apply n)
        simpa [eN] using this
      have hneg_m : -m.val = ((eM.symm m).val : ℤ) := by linarith
      have hsub_eq :
          mixedPhysicalModuli hu hv (n := n.val) (m := m.val)
            (ne_of_gt (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn) n.val n.property))
            (ne_of_lt (by
              obtain ⟨z, hz, hzm⟩ := Finset.mem_image.mp m.property
              rw [← hzm]
              exact neg_lt_zero.mpr (natCarrier_positive _ (fun _ hm => frequencyWindow_pos hm) z hz)))
            (div_pos (Real.exp_pos (-10)) hYpos) =
          mixedPhysicalModuli hu hv (n := ((eN.symm n).val : ℤ)) (m := -((eM.symm m).val : ℤ))
            (by exact_mod_cast (frequencyWindow_pos (eN.symm n).property).ne')
            (by have hm0 : 0 < (eM.symm m).val := frequencyWindow_pos (eM.symm m).property; simp [hm0.ne'])
            (div_pos (Real.exp_pos (-10)) hYpos) := by
        simp_rw [hm_eq, hn_eq]
      rw [hsub_eq]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hneg_m, ← hn_eq, ← hm_eq]
      simp only [natCoefficient, Int.toNat_natCast, starRingEnd_apply, star_star]
      ring
    · simp only [mixedGeomAt, ↓reduceIte, sameSignMixedGeometry,
        mixedPhysicalGeometricSum, Complex.real_smul, Finset.mul_sum, starRingEnd_apply, star_star]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
  have hterm_int_t : ∀ (m : DIMellin.frequencyWindow P) (n : DIMellin.frequencyWindow Q)
      (q : MixedModulus u v) (s : ℝ),
      Integrable (fun t : ℝ =>
        typeISecondLogPhiDensity DICutoff.order s *
        typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase t z_shift *
        (a m.val * b n.val *
          (star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
            ((1 / mixedRealModulus q : ℝ) : ℂ) *
            geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
            geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
            (mellinBumpTest Y hY (s + t)).physical
              (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q)))) := by
    intro m n q s
    let C₀ := ‖typeISecondLogPhiDensity DICutoff.order s‖ *
      ‖a m.val * b n.val *
        (star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
          ((1 / mixedRealModulus q : ℝ) : ℂ))‖ *
      ‖(typeISecondWideBump DICutoff.order Y hY).physical
        (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q)‖
    have hx_pos : 0 < mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q :=
      mixedPhysicalArgument_pos hu (by exact_mod_cast (frequencyWindow_pos n.property).ne')
        (by have hm0 : 0 < m.val := frequencyWindow_pos m.property; cases same <;> simp [hm0.ne']) q
    refine (hphi_int.const_mul C₀).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hc1 := typeISecondLogPhiDensity_continuous
      have hc2 : Continuous (fun t : ℝ => geometricMellinPhase t z_shift) := by
        unfold geometricMellinPhase; fun_prop
      have hc3 : Continuous (fun t : ℝ => geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P)) := by
        unfold geometricMellinPhase; fun_prop
      have hc4 : Continuous (fun t : ℝ => geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q)) := by
        unfold geometricMellinPhase; fun_prop
      have hc5 : Continuous (fun t : ℝ => (mellinBumpTest Y hY (s + t)).physical
          (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q)) := by
        simp_rw [mellinBumpTest, LogTest.mellinTwist_physical _ _ hYpos hx_pos]
        fun_prop
      fun_prop
    · refine Eventually.of_forall fun t => ?_
      rw [mellinBumpTest, LogTest.mellinTwist_physical _ _ hYpos hx_pos]
      have htw_norm : ‖Complex.exp (-Complex.I * ((2 * Real.pi * (s + t) : ℝ) : ℂ) *
          (Real.log (Y * mixedPhysicalArgument (n.val : ℤ)
            (if same then (m.val : ℤ) else -(m.val : ℤ)) q) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      dsimp only [C₀]
      simp only [norm_mul, geometricMellinPhase_norm, htw_norm, mul_one]
      exact le_of_eq (by ring)
  have hterm_int_s : ∀ (m : DIMellin.frequencyWindow P) (n : DIMellin.frequencyWindow Q)
      (q : MixedModulus u v),
      Integrable (fun s : ℝ => ∫ t : ℝ,
        typeISecondLogPhiDensity DICutoff.order s *
        typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase t z_shift *
        (a m.val * b n.val *
          (star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
            ((1 / mixedRealModulus q : ℝ) : ℂ) *
            geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
            geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
            (mellinBumpTest Y hY (s + t)).physical
              (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q)))) := by
    intro m n q
    have hm_pos : (0 : ℝ) < (m.val : ℝ) := by exact_mod_cast frequencyWindow_pos m.property
    have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast frequencyWindow_pos n.property
    have hq_nat : 0 < q.val := Nat.pos_of_mul_pos_left q.property.1
    have hq_pos : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast hq_nat
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hS_pos : 0 < (q.val : ℝ) / C_c := div_pos hq_pos hCc
    let x := mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q
    have hx_eq : x = 4 * Real.pi * Real.sqrt ((m.val : ℝ) * (n.val : ℝ)) /
        (Real.sqrt (u : ℝ) * (v : ℝ) * (q.val : ℝ)) := by
      dsimp only [x]; unfold mixedPhysicalArgument mixedRealModulus
      cases same
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, Nat.cast_mul]
        rw [mul_comm ((n.val : ℝ)) ((m.val : ℝ))]; ring
      · simp only [↓reduceIte, Int.natAbs_natCast, Nat.cast_mul]
        rw [mul_comm ((n.val : ℝ)) ((m.val : ℝ))]; ring
    have hx_pos : 0 < x := by rw [hx_eq]; positivity
    have hYx_eq : Y * x = Real.sqrt (((m.val : ℝ) / P) * ((n.val : ℝ) / Q)) / ((q.val : ℝ) / C_c) := by
      rw [hx_eq]; dsimp only [Y, spectralHeight]
      rw [show ((m.val : ℝ) / P) * ((n.val : ℝ) / Q) = ((m.val : ℝ) * (n.val : ℝ)) / (P * Q) by ring,
        Real.sqrt_div (by positivity)]
      field_simp
    let c₀ : ℂ := a m.val * b n.val *
      (star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
        ((1 / mixedRealModulus q : ℝ) : ℂ)) *
      (typeISecondWideBump DICutoff.order Y hY).physical x *
      (∫ t : ℝ, geometricMellinPhase t (z_shift * ((q.val : ℝ) / C_c)) *
        typeISecondLogPhiDensity DICutoff.order t)
    have hrew : (fun s : ℝ => ∫ t : ℝ,
        typeISecondLogPhiDensity DICutoff.order s *
        typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase t z_shift *
        (a m.val * b n.val *
          (star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
            ((1 / mixedRealModulus q : ℝ) : ℂ) *
            geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
            geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
            (mellinBumpTest Y hY (s + t)).physical x))) =
        fun s : ℝ => c₀ * (geometricMellinPhase s ((q.val : ℝ) / C_c) *
          typeISecondLogPhiDensity DICutoff.order s) := by
      funext s
      have hpt : ∀ t : ℝ,
          typeISecondLogPhiDensity DICutoff.order s *
          typeISecondLogPhiDensity DICutoff.order t *
          geometricMellinPhase t z_shift *
          (a m.val * b n.val *
            (star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
              ((1 / mixedRealModulus q : ℝ) : ℂ) *
              geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
              geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
              (mellinBumpTest Y hY (s + t)).physical x)) =
          (a m.val * b n.val *
            (star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
              ((1 / mixedRealModulus q : ℝ) : ℂ)) *
            (typeISecondWideBump DICutoff.order Y hY).physical x *
            (geometricMellinPhase s ((q.val : ℝ) / C_c) * typeISecondLogPhiDensity DICutoff.order s)) *
          (geometricMellinPhase t (z_shift * ((q.val : ℝ) / C_c)) *
            typeISecondLogPhiDensity DICutoff.order t) := by
        intro t
        have hp := mellin_phase_factor_id hY hx_pos (div_pos hm_pos hP) (div_pos hn_pos hQ)
          hS_pos hz hYx_eq s t
        linear_combination (typeISecondLogPhiDensity DICutoff.order s *
          typeISecondLogPhiDensity DICutoff.order t *
          a m.val * b n.val *
          star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
          ((1 / mixedRealModulus q : ℝ) : ℂ)) * hp
      simp_rw [hpt, integral_const_mul]
      dsimp only [c₀]; ring
    rw [hrew]
    refine (hphi_int.const_mul ‖c₀‖).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hc1 := typeISecondLogPhiDensity_continuous
      have hc2 : Continuous (fun s : ℝ => geometricMellinPhase s ((q.val : ℝ) / C_c)) := by
        unfold geometricMellinPhase; fun_prop
      fun_prop
    · refine Eventually.of_forall fun s => ?_
      rw [norm_mul c₀, norm_mul (geometricMellinPhase s _), geometricMellinPhase_norm, one_mul]
  simp_rw [hgeom_expand]
  have hswap1 : ∀ s : ℝ,
      (∫ t : ℝ,
        typeISecondLogPhiDensity DICutoff.order s *
        typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase t z_shift *
        ∑ m : DIMellin.frequencyWindow P, ∑ n : DIMellin.frequencyWindow Q,
          a m.val * b n.val *
            ∑ q ∈ mixedPhysicalModuli hu hv (n := (n.val : ℤ))
                (m := if same then (m.val : ℤ) else -(m.val : ℤ))
                (by exact_mod_cast (frequencyWindow_pos n.property).ne')
                (by have hm0 : 0 < m.val := frequencyWindow_pos m.property; cases same <;> simp [hm0.ne'])
                (div_pos (Real.exp_pos (-10)) hYpos),
              star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
                ((1 / mixedRealModulus q : ℝ) : ℂ) *
                geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
                geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
                (mellinBumpTest Y hY (s + t)).physical
                  (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q)) =
      ∑ m : DIMellin.frequencyWindow P, ∑ n : DIMellin.frequencyWindow Q,
        ∑ q ∈ mixedPhysicalModuli hu hv (n := (n.val : ℤ))
            (m := if same then (m.val : ℤ) else -(m.val : ℤ))
            (by exact_mod_cast (frequencyWindow_pos n.property).ne')
            (by have hm0 : 0 < m.val := frequencyWindow_pos m.property; cases same <;> simp [hm0.ne'])
            (div_pos (Real.exp_pos (-10)) hYpos),
          ∫ t : ℝ,
            typeISecondLogPhiDensity DICutoff.order s *
            typeISecondLogPhiDensity DICutoff.order t *
            geometricMellinPhase t z_shift *
            (a m.val * b n.val *
              (star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
                ((1 / mixedRealModulus q : ℝ) : ℂ) *
                geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
                geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
                (mellinBumpTest Y hY (s + t)).physical
                  (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q))) := by
    intro s
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ =>
      integrable_finsetSum _ (fun q _ => hterm_int_t m n q s)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ (fun n _ =>
      integrable_finsetSum _ (fun q _ => hterm_int_t m n q s))]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact integral_finsetSum _ (fun q _ => hterm_int_t m n q s)
  simp_rw [hswap1]
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ =>
    integrable_finsetSum _ (fun q _ => hterm_int_s m n q)))]
  rw [Finset.mul_sum]
  unfold smoothKloostermanSum
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ (fun n _ =>
    integrable_finsetSum _ (fun q _ => hterm_int_s m n q)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ (fun q _ => hterm_int_s m n q), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hp := smoothKloosterman_pointwise_mellin same hu hv hP hQ hCc hz hY m n q
  have hpull :
      (∫ s : ℝ, ∫ t : ℝ,
        typeISecondLogPhiDensity DICutoff.order s *
        typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase t z_shift *
        (a m.val * b n.val *
          (star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
            ((1 / mixedRealModulus q : ℝ) : ℂ) *
            geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
            geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
            (mellinBumpTest Y hY (s + t)).physical
              (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q)))) =
      a m.val * b n.val *
        star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
        ((1 / mixedRealModulus q : ℝ) : ℂ) *
        ∫ s : ℝ, ∫ t : ℝ,
          typeISecondLogPhiDensity DICutoff.order s *
          typeISecondLogPhiDensity DICutoff.order t *
          geometricMellinPhase t z_shift *
          geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
          geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
          (mellinBumpTest Y hY (s + t)).physical
            (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q) := by
    have hrew_in : ∀ s t : ℝ,
        typeISecondLogPhiDensity DICutoff.order s *
        typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase t z_shift *
        (a m.val * b n.val *
          (star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
            ((1 / mixedRealModulus q : ℝ) : ℂ) *
            geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
            geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
            (mellinBumpTest Y hY (s + t)).physical
              (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q))) =
        (a m.val * b n.val *
          star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
          ((1 / mixedRealModulus q : ℝ) : ℂ)) *
        (typeISecondLogPhiDensity DICutoff.order s *
         typeISecondLogPhiDensity DICutoff.order t *
         geometricMellinPhase t z_shift *
         geometricMellinPhase ((s + t) / 2) ((m.val : ℝ) / P) *
         geometricMellinPhase ((s + t) / 2) ((n.val : ℝ) / Q) *
         (mellinBumpTest Y hY (s + t)).physical
           (mixedPhysicalArgument (n.val : ℤ) (if same then (m.val : ℤ) else -(m.val : ℤ)) q)) := by
      intros; ring
    simp_rw [hrew_in, integral_const_mul]
  rw [hpull]
  linear_combination (a m.val * b n.val *
    star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ))) * hp

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in



private theorem double_integral_family_bound {ι : Type*} (Idx : Finset ι)
    (F : ι → ℝ → ℝ) (hF_nn : ∀ i ∈ Idx, ∀ τ, 0 ≤ F i τ)
    (hF_cont : ∀ i ∈ Idx, Continuous (F i))
    {B_total : ℝ} (hB_nn : 0 ≤ B_total)
    (hsum : ∀ τ : ℝ, (∑ i ∈ Idx, F i τ) ≤ (1 + |τ|) ^ 10 * B_total) :
    (∀ i ∈ Idx, Integrable (fun s : ℝ => ∫ t : ℝ,
        (‖typeISecondLogPhiDensity DICutoff.order s‖ * ‖typeISecondLogPhiDensity DICutoff.order t‖) *
          F i (s + t))) ∧
    (∑ i ∈ Idx, ∫ s : ℝ, ∫ t : ℝ,
        (‖typeISecondLogPhiDensity DICutoff.order s‖ * ‖typeISecondLogPhiDensity DICutoff.order t‖) *
          F i (s + t)) ≤
      ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) ^ 2 * B_total := by
  have hC0_pos : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  let W_int : ℝ → ℝ → ℝ := fun s t =>
    ‖typeISecondLogPhiDensity DICutoff.order s‖ * ‖typeISecondLogPhiDensity DICutoff.order t‖
  have hW_nn : ∀ s t, 0 ≤ W_int s t := fun _ _ => by dsimp only [W_int]; positivity
  have h10_11 : ∀ u : ℝ, (1 + |u|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order u‖ ≤
      (2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 / (1 + u ^ 2) := fun u =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [abs_nonneg u]) (by decide))
      (norm_nonneg _)).trans (logPhiDensity_weighted11_le u)
  have hst10 : ∀ s t : ℝ, (1 + |s + t|) ^ 10 ≤ (1 + |s|) ^ 10 * (1 + |t|) ^ 10 := fun s t => by
    have hst : 1 + |s + t| ≤ (1 + |s|) * (1 + |t|) := by
      have := abs_add_le s t; nlinarith [abs_nonneg s, abs_nonneg t]
    calc
      (1 + |s + t|) ^ 10 ≤ ((1 + |s|) * (1 + |t|)) ^ 10 := pow_le_pow_left₀ (by positivity) hst 10
      _ = _ := mul_pow _ _ _
  have h1d_int : (∫ s : ℝ, (1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖) ≤
      (2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi := by
    have hdom : Integrable (fun s : ℝ => (2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 / (1 + s ^ 2)) := by
      simpa only [div_eq_mul_inv] using
        integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3)
    calc
      (∫ s : ℝ, (1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖)
        ≤ ∫ s : ℝ, (2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 / (1 + s ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) hdom
            (Eventually.of_forall h10_11)
      _ = (2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * ∫ s : ℝ, (1 + s ^ 2)⁻¹ := by
          simp_rw [div_eq_mul_inv, integral_const_mul]
      _ = (2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi := by
          rw [integral_univ_inv_one_add_sq]
  have hint_t : ∀ i ∈ Idx, ∀ s : ℝ, Integrable (fun t : ℝ => W_int s t * F i (s + t)) := by
    intro i hi s
    have hdom : Integrable (fun t : ℝ =>
        (‖typeISecondLogPhiDensity DICutoff.order s‖ * (1 + |s|) ^ 10 * B_total) *
        ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 / (1 + t ^ 2))) := by
      simpa only [div_eq_mul_inv] using
        (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3)).const_mul _
    refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact Continuous.aestronglyMeasurable
        ((continuous_const.mul typeISecondLogPhiDensity_continuous.norm).mul
          ((hF_cont i hi).comp (continuous_const.add continuous_id)))
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW_nn s t) (hF_nn i hi _))]
      have hsingle : F i (s + t) ≤ (1 + |s + t|) ^ 10 * B_total :=
        (Finset.single_le_sum (fun j hj => hF_nn j hj _) hi).trans (hsum (s + t))
      calc
        W_int s t * F i (s + t)
          ≤ W_int s t * ((1 + |s|) ^ 10 * (1 + |t|) ^ 10 * B_total) :=
            mul_le_mul_of_nonneg_left (hsingle.trans (mul_le_mul_of_nonneg_right (hst10 s t) hB_nn)) (hW_nn s t)
        _ = (‖typeISecondLogPhiDensity DICutoff.order s‖ * (1 + |s|) ^ 10 * B_total) *
              ((1 + |t|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order t‖) := by dsimp only [W_int]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h10_11 t) (by positivity)
  have hint_s : ∀ i ∈ Idx, Integrable (fun s : ℝ => ∫ t : ℝ, W_int s t * F i (s + t)) := by
    intro i hi
    have hdom : Integrable (fun s : ℝ =>
        ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi * B_total) *
        ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 / (1 + s ^ 2))) := by
      simpa only [div_eq_mul_inv] using
        (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3)).const_mul _
    have hmeas : AEStronglyMeasurable (fun s : ℝ => ∫ t : ℝ, W_int s t * F i (s + t)) := by
      refine StronglyMeasurable.aestronglyMeasurable ?_
      apply StronglyMeasurable.integral_prod_right
      refine Continuous.stronglyMeasurable ?_
      exact ((typeISecondLogPhiDensity_continuous.comp continuous_fst).norm.mul
        (typeISecondLogPhiDensity_continuous.comp continuous_snd).norm).mul
          ((hF_cont i hi).comp continuous_add)
    refine hdom.mono' hmeas (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => mul_nonneg (hW_nn s t) (hF_nn i hi _))]
    have hdom_t : Integrable (fun t : ℝ =>
        (‖typeISecondLogPhiDensity DICutoff.order s‖ * (1 + |s|) ^ 10 * B_total) *
        ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 / (1 + t ^ 2))) := by
      simpa only [div_eq_mul_inv] using
        (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3)).const_mul _
    have hbd_t : (∫ t : ℝ, W_int s t * F i (s + t)) ≤
        (‖typeISecondLogPhiDensity DICutoff.order s‖ * (1 + |s|) ^ 10 * B_total) *
          ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) := by
      calc
        _ ≤ ∫ t : ℝ, (‖typeISecondLogPhiDensity DICutoff.order s‖ * (1 + |s|) ^ 10 * B_total) *
              ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 / (1 + t ^ 2)) := by
            refine integral_mono_of_nonneg
              (Eventually.of_forall fun t => mul_nonneg (hW_nn s t) (hF_nn i hi _))
              hdom_t (Eventually.of_forall fun t => ?_)
            have hsingle : F i (s + t) ≤ (1 + |s + t|) ^ 10 * B_total :=
              (Finset.single_le_sum (fun j hj => hF_nn j hj _) hi).trans (hsum (s + t))
            calc
              W_int s t * F i (s + t)
                ≤ W_int s t * ((1 + |s|) ^ 10 * (1 + |t|) ^ 10 * B_total) :=
                  mul_le_mul_of_nonneg_left (hsingle.trans (mul_le_mul_of_nonneg_right (hst10 s t) hB_nn)) (hW_nn s t)
              _ = (‖typeISecondLogPhiDensity DICutoff.order s‖ * (1 + |s|) ^ 10 * B_total) *
                    ((1 + |t|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order t‖) := by dsimp only [W_int]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (h10_11 t) (by positivity)
        _ = (‖typeISecondLogPhiDensity DICutoff.order s‖ * (1 + |s|) ^ 10 * B_total) *
              ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * ∫ t : ℝ, (1 + t ^ 2)⁻¹) := by
            simp_rw [div_eq_mul_inv, integral_const_mul]
        _ = _ := by rw [integral_univ_inv_one_add_sq]
    refine hbd_t.trans ?_
    calc
      (‖typeISecondLogPhiDensity DICutoff.order s‖ * (1 + |s|) ^ 10 * B_total) *
          ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi)
        = ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi * B_total) *
            ((1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h10_11 s) (by positivity)
  refine ⟨hint_s, ?_⟩
  rw [← integral_finsetSum Idx hint_s]
  have hswap_inner : ∀ s : ℝ,
      (∑ i ∈ Idx, ∫ t : ℝ, W_int s t * F i (s + t)) ≤
      ((1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖) *
        (((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) * B_total) := by
    intro s
    rw [← integral_finsetSum Idx (fun i hi => hint_t i hi s)]
    have hdom_t : Integrable (fun t : ℝ =>
        ((1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖ * B_total) *
        ((1 + |t|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order t‖)) := by
      have hdom2 : Integrable (fun t : ℝ =>
          ((1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖ * B_total) *
          ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 / (1 + t ^ 2))) := by
        simpa only [div_eq_mul_inv] using
          (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3)).const_mul _
      refine hdom2.mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact Continuous.aestronglyMeasurable
          (continuous_const.mul (((continuous_const.add continuous_abs).pow 10).mul
            typeISecondLogPhiDensity_continuous.norm))
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (h10_11 t) (by positivity)
    calc
      (∫ t : ℝ, ∑ i ∈ Idx, W_int s t * F i (s + t))
        ≤ ∫ t : ℝ, ((1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖ * B_total) *
            ((1 + |t|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order t‖) := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun t => Finset.sum_nonneg fun i hi => mul_nonneg (hW_nn s t) (hF_nn i hi _))
            hdom_t (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [← Finset.mul_sum]
          calc
            W_int s t * ∑ i ∈ Idx, F i (s + t)
              ≤ W_int s t * ((1 + |s + t|) ^ 10 * B_total) :=
                mul_le_mul_of_nonneg_left (hsum (s + t)) (hW_nn s t)
            _ ≤ W_int s t * ((1 + |s|) ^ 10 * (1 + |t|) ^ 10 * B_total) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hst10 s t) hB_nn) (hW_nn s t)
            _ = _ := by dsimp only [W_int]; ring
      _ = ((1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖ * B_total) *
            (∫ t : ℝ, (1 + |t|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order t‖) :=
          integral_const_mul _ _
      _ ≤ ((1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖ * B_total) *
            ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) :=
          mul_le_mul_of_nonneg_left h1d_int (by positivity)
      _ = _ := by ring
  have hdom_s : Integrable (fun s : ℝ =>
      ((1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖) *
        (((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) * B_total)) := by
    have hdom2 : Integrable (fun s : ℝ =>
        ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 / (1 + s ^ 2)) *
          (((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) * B_total)) := by
      simpa only [div_eq_mul_inv] using
        (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3)).mul_const _
    refine hdom2.mono' ?_ (Eventually.of_forall fun s => ?_)
    · exact Continuous.aestronglyMeasurable
        ((((continuous_const.add continuous_abs).pow 10).mul
          typeISecondLogPhiDensity_continuous.norm).mul continuous_const)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (h10_11 s) (by positivity)
  calc
    (∫ s : ℝ, ∑ i ∈ Idx, ∫ t : ℝ, W_int s t * F i (s + t))
      ≤ ∫ s : ℝ, ((1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖) *
          (((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) * B_total) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun s => Finset.sum_nonneg fun i hi =>
            integral_nonneg fun t => mul_nonneg (hW_nn s t) (hF_nn i hi _))
          hdom_s (Eventually.of_forall hswap_inner)
    _ = (∫ s : ℝ, (1 + |s|) ^ 10 * ‖typeISecondLogPhiDensity DICutoff.order s‖) *
          (((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) * B_total) :=
        integral_mul_const _ _
    _ ≤ ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) *
          (((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) * B_total) :=
        mul_le_mul_of_nonneg_right h1d_int (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in







theorem family_smooth_kloosterman_bound {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (same : Bool)
    (u v : ι → ℕ) (hu : ∀ i ∈ Idx, 1 < u i) (hv : ∀ i ∈ Idx, 0 < v i)
    (hcop : ∀ i ∈ Idx, (u i).Coprime (v i))
    (C_c : ι → ℝ) (hCc : ∀ i ∈ Idx, 0 < C_c i)
    (a b : ι → ℕ → ℂ)
    {P Q z_shift C_scale Y_max G M_lev E_A E_B E_M1 E_M2 : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hz : 0 < z_shift)
    (hC_scale : 0 ≤ C_scale) (hY_max : 1 ≤ Y_max) (hG : 1 ≤ G)
    (hM_lev : 0 < M_lev)
    (hE_A : 0 ≤ E_A) (hE_B : 0 ≤ E_B) (_hE_M1 : 0 ≤ E_M1) (_hE_M2 : 0 ≤ E_M2)
    (Z₁ Z₂ : ι → ℝ) (hZ₁ : ∀ i ∈ Idx, 0 < Z₁ i) (hZ₂ : ∀ i ∈ Idx, 0 < Z₂ i)
    (hY_lo : ∀ i ∈ Idx, 100 * Real.exp 6 ≤ spectralHeight (u i) (v i) (C_c i) P Q)
    (hY_hi : ∀ i ∈ Idx, spectralHeight (u i) (v i) (C_c i) P Q ≤ Y_max)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((u i * v i : ℕ) : ℝ))
    (hC_hi : ∀ i ∈ Idx, Real.sqrt (u i : ℝ) * (v i : ℝ) * C_c i ≤ C_scale)
    (hscale : ∀ i ∈ Idx, spectralHeight (u i) (v i) (C_c i) P Q ^ 2 ≤ G ^ 4 * (Z₁ i * Z₂ i))
    (hEA_sum : (∑ i ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P, ‖a i m‖ ^ 2) ≤ E_A)
    (hEB_sum : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2) ≤ E_B)
    (hM1_sum : ∀ τ : ℝ,
      (∑ i ∈ Idx.attach,
        IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans (hu i.val i.property)) (hv i.val i.property))
          (Z₁ i.val) (natCarrier (DIMellin.frequencyWindow P))
          (fun n => if same
            then natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
            else star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
          (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))) ≤
        (1 + |τ|) ^ 2 * E_M1)
    (hM2_sum : ∀ τ : ℝ,
      (∑ i ∈ Idx.attach,
        IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans (hu i.val i.property)) (hv i.val i.property))
          (Z₂ i.val) (natCarrier (DIMellin.frequencyWindow Q))
          (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
          (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
        (1 + |τ|) ^ 6 * E_M2) :
    (∑ i ∈ Idx.attach,
      ‖smoothKloostermanSum same (zero_lt_one.trans (hu i.val i.property)) (hv i.val i.property)
        hP hQ (hCc i.val i.property) z_shift (a i.val) (b i.val)‖) ≤
      (10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
        (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
         G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
             Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2)) := by
  have hlogY : 0 ≤ 1 + Real.log (2 * Y_max) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y_max by linarith)]
  have hC0_pos : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  have hdb : ∀ (Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (τ : ℝ),
      derivativeBudget (mellinBumpTest Y hY τ) ≤
        448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * (1 + |τ|) ^ 6 := by
    intro Y hY τ
    have htw := derivativeBudget_mellinTwist (typeISecondWideBump DICutoff.order Y hY) (2 * Real.pi * τ)
    have hp : 1 + |2 * Real.pi * τ| ≤ 8 * (1 + |τ|) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_lt_four, abs_nonneg τ]
    refine htw.trans ?_
    calc
      448 * (1 + |2 * Real.pi * τ|) ^ 6 * derivativeBudget (typeISecondWideBump DICutoff.order Y hY)
        ≤ 448 * (8 * (1 + |τ|)) ^ 6 * fixedSourceConstant ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 6) (by norm_num))
            (typeISecondWideBump_budget hY) (derivativeBudget_nonneg _) (by positivity)
      _ = _ := by ring
  let W_int : ℝ → ℝ → ℝ := fun s t =>
    ‖typeISecondLogPhiDensity DICutoff.order s‖ * ‖typeISecondLogPhiDensity DICutoff.order t‖
  have hW_nn : ∀ s t, 0 ≤ W_int s t := fun _ _ => by dsimp only [W_int]; positivity
  let B_total : ℝ :=
    (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2) *
      (400 * Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
       Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
         Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
         Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))
  have hB_nn : 0 ≤ B_total := by dsimp only [B_total]; positivity
  have hsum_tau : ∀ τ : ℝ,
      (∑ i ∈ Idx.attach,
        ‖mixedGeomAt same (zero_lt_one.trans (hu i.val i.property)) (hv i.val i.property)
          (hY_lo i.val i.property) (a i.val) (b i.val) τ‖) ≤
      (1 + |τ|) ^ 10 * B_total := by
    intro τ
    have h1τ : (1 : ℝ) ≤ 1 + |τ| := by linarith [abs_nonneg τ]
    let A0 : {i // i ∈ Idx} → ℝ := fun i => (1 + P / M_lev) * ∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2
    let B0 : {i // i ∈ Idx} → ℝ := fun i => (1 + Q / M_lev) * ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2
    let M1 : {i // i ∈ Idx} → ℝ := fun i =>
      IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans (hu i.val i.property)) (hv i.val i.property))
        (Z₁ i.val) (natCarrier (DIMellin.frequencyWindow P))
        (fun n => if same
          then natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
          else star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
        (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))
    let M2 : {i // i ∈ Idx} → ℝ := fun i =>
      IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans (hu i.val i.property)) (hv i.val i.property))
        (Z₂ i.val) (natCarrier (DIMellin.frequencyWindow Q))
        (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
    have hpt_i : ∀ i ∈ Idx.attach,
        ‖mixedGeomAt same (zero_lt_one.trans (hu i.val i.property)) (hv i.val i.property)
          (hY_lo i.val i.property) (a i.val) (b i.val) τ‖ ≤
        (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * (1 + |τ|) ^ 6) *
          (400 * Real.sqrt (A0 i) * Real.sqrt (B0 i) +
           Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
             Real.sqrt (Real.exp 301000 * A0 i + M1 i) *
             Real.sqrt (Real.exp 301000 * B0 i + M2 i)) := by
      intro i _
      have hi := i.property
      have hui := hu i.val hi
      have hvi := hv i.val hi
      have hY_ge1 : 1 ≤ spectralHeight (u i.val) (v i.val) (C_c i.val) P Q := by
        have := hY_lo i.val hi
        have he : (1 : ℝ) ≤ 100 * Real.exp 6 := by
          have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6); linarith
        linarith
      have hlog_i_nn : 0 ≤ 1 + Real.log (2 * spectralHeight (u i.val) (v i.val) (C_c i.val) P Q) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * spectralHeight (u i.val) (v i.val) (C_c i.val) P Q by linarith)]
      have hlog_i : 1 + Real.log (2 * spectralHeight (u i.val) (v i.val) (C_c i.val) P Q) ≤
          1 + Real.log (2 * Y_max) := by
        gcongr; exact hY_hi i.val hi
      have hdivP : 1 + P / ((u i.val * v i.val : ℕ) : ℝ) ≤ 1 + P / M_lev := by
        gcongr; exact hmod_lo i.val hi
      have hdivQ : 1 + Q / ((u i.val * v i.val : ℕ) : ℝ) ≤ 1 + Q / M_lev := by
        gcongr; exact hmod_lo i.val hi
      have hnorm_a : ∀ m ∈ DIMellin.frequencyWindow P,
          ‖a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)‖ ^ 2 = ‖a i.val m‖ ^ 2 := fun m _ => by
        rw [norm_mul, geometricMellinPhase_norm, mul_one]
      have hnorm_b : ∀ n ∈ DIMellin.frequencyWindow Q,
          ‖b i.val n * geometricMellinPhase (τ / 2) ((n : ℝ) / Q)‖ ^ 2 = ‖b i.val n‖ ^ 2 := fun n _ => by
        rw [norm_mul, geometricMellinPhase_norm, mul_one]
      have hdb_i := hdb (spectralHeight (u i.val) (v i.val) (C_c i.val) P Q) (hY_lo i.val hi) τ
      have hM1_nn : 0 ≤ M1 i := IntervalMean.surfaceMass_nonneg _ (hZ₁ i.val hi).le _ _ _
      have hM2_nn : 0 ≤ M2 i := IntervalMean.surfaceMass_nonneg _ (hZ₂ i.val hi).le _ _ _
      cases same
      · simp only [mixedGeomAt, Bool.false_eq_true, ↓reduceIte]
        have ho := singleLevel_opposite_logTest_bound hui hvi (hcop i.val hi)
          (DIMellin.frequencyWindow P) (DIMellin.frequencyWindow Q)
          (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P))
          (fun n => b i.val n * geometricMellinPhase (τ / 2) ((n : ℝ) / Q))
          hP hQ hY_ge1 (hZ₁ i.val hi) (hZ₂ i.val hi) hG (hscale i.val hi)
          (mellinBumpTest _ (hY_lo i.val hi) τ)
          (fun _ hm => frequencyWindow_pos hm) (fun _ hn => frequencyWindow_pos hn)
          (fun _ hm => (frequencyWindow_bounds hP.le hm).2)
          (fun _ hn => (frequencyWindow_bounds hQ.le hn).2)
        rw [Finset.sum_congr rfl hnorm_a, Finset.sum_congr rfl hnorm_b] at ho
        refine ho.trans ?_
        have hM1_eq : IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans hui) hvi) (Z₁ i.val)
            (natCarrier (DIMellin.frequencyWindow P))
            (fun n => star (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
            (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) = M1 i := by
          dsimp only [M1]; simp
        have hM2_eq : IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans hui) hvi) (Z₂ i.val)
            (natCarrier (DIMellin.frequencyWindow Q))
            (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
            (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) = M2 i := rfl
        rw [hM1_eq, hM2_eq]
        have hA_le : Real.exp 301000 * (1 + P / ((u i.val * v i.val : ℕ) : ℝ)) *
            (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) + M1 i ≤ Real.exp 301000 * A0 i + M1 i := by
          dsimp only [A0]; rw [mul_assoc (Real.exp 301000)]; gcongr
        have hB_le : Real.exp 301000 * (1 + Q / ((u i.val * v i.val : ℕ) : ℝ)) *
            (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) + M2 i ≤ Real.exp 301000 * B0 i + M2 i := by
          dsimp only [B0]; rw [mul_assoc (Real.exp 301000)]; gcongr
        have hholo_nn : 0 ≤ 400 * Real.sqrt (A0 i) * Real.sqrt (B0 i) := by positivity
        calc
          Real.pi / 2 * (2 * (Real.exp 200 *
              (1 + Real.log (2 * spectralHeight (u i.val) (v i.val) (C_c i.val) P Q)) *
              derivativeBudget (mellinBumpTest _ (hY_lo i.val hi) τ)) * G *
              Real.sqrt (Real.exp 301000 * (1 + P / ((u i.val * v i.val : ℕ) : ℝ)) *
                (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) + M1 i) *
              Real.sqrt (Real.exp 301000 * (1 + Q / ((u i.val * v i.val : ℕ) : ℝ)) *
                (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) + M2 i))
            = derivativeBudget (mellinBumpTest _ (hY_lo i.val hi) τ) *
                (Real.pi * (Real.exp 200 *
                  (1 + Real.log (2 * spectralHeight (u i.val) (v i.val) (C_c i.val) P Q))) * G *
                  Real.sqrt (Real.exp 301000 * (1 + P / ((u i.val * v i.val : ℕ) : ℝ)) *
                    (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) + M1 i) *
                  Real.sqrt (Real.exp 301000 * (1 + Q / ((u i.val * v i.val : ℕ) : ℝ)) *
                    (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) + M2 i)) := by ring
          _ ≤ (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * (1 + |τ|) ^ 6) *
                (Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
                  Real.sqrt (Real.exp 301000 * A0 i + M1 i) *
                  Real.sqrt (Real.exp 301000 * B0 i + M2 i)) := by gcongr
          _ ≤ (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * (1 + |τ|) ^ 6) *
                (400 * Real.sqrt (A0 i) * Real.sqrt (B0 i) +
                 Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
                  Real.sqrt (Real.exp 301000 * A0 i + M1 i) *
                  Real.sqrt (Real.exp 301000 * B0 i + M2 i)) := by
              refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hholo_nn) (by positivity)
      · simp only [mixedGeomAt, ↓reduceIte]
        have hs := singleLevel_sameSign_logTest_bound hui hvi (hcop i.val hi)
          (DIMellin.frequencyWindow P) (DIMellin.frequencyWindow Q)
          (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P))
          (fun n => b i.val n * geometricMellinPhase (τ / 2) ((n : ℝ) / Q))
          hP hQ hY_ge1 (hZ₁ i.val hi) (hZ₂ i.val hi) hG (hscale i.val hi)
          (mellinBumpTest _ (hY_lo i.val hi) τ)
          (fun _ hm => frequencyWindow_pos hm) (fun _ hn => frequencyWindow_pos hn)
          (fun _ hm => (frequencyWindow_bounds hP.le hm).2)
          (fun _ hn => (frequencyWindow_bounds hQ.le hn).2)
        rw [Finset.sum_congr rfl hnorm_a, Finset.sum_congr rfl hnorm_b] at hs
        refine hs.trans ?_
        have hM1_eq : IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans hui) hvi) (Z₁ i.val)
            (natCarrier (DIMellin.frequencyWindow P))
            (natCoefficient (fun m => a i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)))
            (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) = M1 i := by
          dsimp only [M1]; simp
        have hM2_eq : IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans hui) hvi) (Z₂ i.val)
            (natCarrier (DIMellin.frequencyWindow Q))
            (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
            (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) = M2 i := rfl
        rw [hM1_eq, hM2_eq]
        have h2pi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hA0_le : (1 + P / ((u i.val * v i.val : ℕ) : ℝ)) *
            (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) ≤ A0 i := by dsimp only [A0]; gcongr
        have hB0_le : (1 + Q / ((u i.val * v i.val : ℕ) : ℝ)) *
            (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) ≤ B0 i := by dsimp only [B0]; gcongr
        have hA_le : Real.exp 301000 * (1 + P / ((u i.val * v i.val : ℕ) : ℝ)) *
            (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) + M1 i ≤ Real.exp 301000 * A0 i + M1 i := by
          dsimp only [A0]; rw [mul_assoc (Real.exp 301000)]; gcongr
        have hB_le : Real.exp 301000 * (1 + Q / ((u i.val * v i.val : ℕ) : ℝ)) *
            (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) + M2 i ≤ Real.exp 301000 * B0 i + M2 i := by
          dsimp only [B0]; rw [mul_assoc (Real.exp 301000)]; gcongr
        calc
          400 * derivativeBudget (mellinBumpTest _ (hY_lo i.val hi) τ) *
              Real.sqrt ((1 + P / ((u i.val * v i.val : ℕ) : ℝ)) * ∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) *
              Real.sqrt ((1 + Q / ((u i.val * v i.val : ℕ) : ℝ)) * ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) +
            2 * (Real.exp 200 *
              (1 + Real.log (2 * spectralHeight (u i.val) (v i.val) (C_c i.val) P Q)) *
              derivativeBudget (mellinBumpTest _ (hY_lo i.val hi) τ)) * G *
              Real.sqrt (Real.exp 301000 * (1 + P / ((u i.val * v i.val : ℕ) : ℝ)) *
                (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) + M1 i) *
              Real.sqrt (Real.exp 301000 * (1 + Q / ((u i.val * v i.val : ℕ) : ℝ)) *
                (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) + M2 i)
            = derivativeBudget (mellinBumpTest _ (hY_lo i.val hi) τ) *
                (400 * Real.sqrt ((1 + P / ((u i.val * v i.val : ℕ) : ℝ)) * ∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) *
                   Real.sqrt ((1 + Q / ((u i.val * v i.val : ℕ) : ℝ)) * ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) +
                 2 * (Real.exp 200 *
                   (1 + Real.log (2 * spectralHeight (u i.val) (v i.val) (C_c i.val) P Q))) * G *
                   Real.sqrt (Real.exp 301000 * (1 + P / ((u i.val * v i.val : ℕ) : ℝ)) *
                     (∑ m ∈ DIMellin.frequencyWindow P, ‖a i.val m‖ ^ 2) + M1 i) *
                   Real.sqrt (Real.exp 301000 * (1 + Q / ((u i.val * v i.val : ℕ) : ℝ)) *
                     (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) + M2 i)) := by ring
          _ ≤ (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * (1 + |τ|) ^ 6) *
                (400 * Real.sqrt (A0 i) * Real.sqrt (B0 i) +
                 Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
                   Real.sqrt (Real.exp 301000 * A0 i + M1 i) *
                   Real.sqrt (Real.exp 301000 * B0 i + M2 i)) := by gcongr
    refine (Finset.sum_le_sum hpt_i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hcs : ∀ (f g : {i // i ∈ Idx} → ℝ), (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) →
        (∑ i ∈ Idx.attach, Real.sqrt (f i) * Real.sqrt (g i)) ≤
          Real.sqrt (∑ i ∈ Idx.attach, f i) * Real.sqrt (∑ i ∈ Idx.attach, g i) := by
      intro f g hf hg
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Idx.attach (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i))
      simp_rw [Real.sq_sqrt (hf _), Real.sq_sqrt (hg _)] at h1
      have hl : 0 ≤ ∑ i ∈ Idx.attach, Real.sqrt (f i) * Real.sqrt (g i) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hr : 0 ≤ Real.sqrt (∑ i ∈ Idx.attach, f i) * Real.sqrt (∑ i ∈ Idx.attach, g i) := by positivity
      apply (sq_le_sq₀ hl hr).mp
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hf i),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => hg i)]
      exact h1
    have hA0_sum : (∑ i ∈ Idx.attach, A0 i) ≤ (1 + P / M_lev) * E_A := by
      dsimp only [A0]; rw [← Finset.mul_sum, Finset.sum_attach Idx (fun i => ∑ m ∈ DIMellin.frequencyWindow P, ‖a i m‖ ^ 2)]
      gcongr
    have hB0_sum : (∑ i ∈ Idx.attach, B0 i) ≤ (1 + Q / M_lev) * E_B := by
      dsimp only [B0]; rw [← Finset.mul_sum, Finset.sum_attach Idx (fun i => ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2)]
      gcongr
    have hS1 : (∑ i ∈ Idx.attach, 400 * Real.sqrt (A0 i) * Real.sqrt (B0 i)) ≤
        400 * Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) := by
      have hrew : (∑ i ∈ Idx.attach, 400 * Real.sqrt (A0 i) * Real.sqrt (B0 i)) =
          400 * ∑ i ∈ Idx.attach, Real.sqrt (A0 i) * Real.sqrt (B0 i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      have h1 := hcs A0 B0 (fun i => by dsimp only [A0]; positivity) (fun i => by dsimp only [B0]; positivity)
      calc
        400 * ∑ i ∈ Idx.attach, Real.sqrt (A0 i) * Real.sqrt (B0 i)
          ≤ 400 * (Real.sqrt (∑ i ∈ Idx.attach, A0 i) * Real.sqrt (∑ i ∈ Idx.attach, B0 i)) := by gcongr
        _ ≤ 400 * (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B)) := by gcongr
        _ = _ := by ring
    have hS2 :
        (∑ i ∈ Idx.attach, Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
          Real.sqrt (Real.exp 301000 * A0 i + M1 i) * Real.sqrt (Real.exp 301000 * B0 i + M2 i)) ≤
        (1 + |τ|) ^ 4 * (Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
          Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
          Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2)) := by
      have hrew :
          (∑ i ∈ Idx.attach, Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
            Real.sqrt (Real.exp 301000 * A0 i + M1 i) * Real.sqrt (Real.exp 301000 * B0 i + M2 i)) =
          (Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G) *
            ∑ i ∈ Idx.attach, Real.sqrt (Real.exp 301000 * A0 i + M1 i) *
              Real.sqrt (Real.exp 301000 * B0 i + M2 i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      have h1 := hcs (fun i => Real.exp 301000 * A0 i + M1 i) (fun i => Real.exp 301000 * B0 i + M2 i)
        (fun i => add_nonneg (by dsimp only [A0]; positivity)
          (IntervalMean.surfaceMass_nonneg _ (hZ₁ i.val i.property).le _ _ _))
        (fun i => add_nonneg (by dsimp only [B0]; positivity)
          (IntervalMean.surfaceMass_nonneg _ (hZ₂ i.val i.property).le _ _ _))
      have hL1 : (∑ i ∈ Idx.attach, (Real.exp 301000 * A0 i + M1 i)) ≤
          (1 + |τ|) ^ 2 * (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1sq : (1 : ℝ) ≤ (1 + |τ|) ^ 2 := one_le_pow₀ h1τ
        calc
          Real.exp 301000 * (∑ i ∈ Idx.attach, A0 i) + ∑ i ∈ Idx.attach, M1 i
            ≤ Real.exp 301000 * ((1 + P / M_lev) * E_A) + (1 + |τ|) ^ 2 * E_M1 := add_le_add (mul_le_mul_of_nonneg_left hA0_sum (by positivity)) (hM1_sum τ)

          _ ≤ (1 + |τ|) ^ 2 * (Real.exp 301000 * ((1 + P / M_lev) * E_A)) + (1 + |τ|) ^ 2 * E_M1 := add_le_add (le_mul_of_one_le_left (by positivity) h1sq) le_rfl

          _ = _ := by ring
      have hL2 : (∑ i ∈ Idx.attach, (Real.exp 301000 * B0 i + M2 i)) ≤
          (1 + |τ|) ^ 6 * (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h16 : (1 : ℝ) ≤ (1 + |τ|) ^ 6 := one_le_pow₀ h1τ
        calc
          Real.exp 301000 * (∑ i ∈ Idx.attach, B0 i) + ∑ i ∈ Idx.attach, M2 i
            ≤ Real.exp 301000 * ((1 + Q / M_lev) * E_B) + (1 + |τ|) ^ 6 * E_M2 := add_le_add (mul_le_mul_of_nonneg_left hB0_sum (by positivity)) (hM2_sum τ)

          _ ≤ (1 + |τ|) ^ 6 * (Real.exp 301000 * ((1 + Q / M_lev) * E_B)) + (1 + |τ|) ^ 6 * E_M2 := add_le_add (le_mul_of_one_le_left (by positivity) h16) le_rfl

          _ = _ := by ring
      have hsq1 : Real.sqrt (∑ i ∈ Idx.attach, (Real.exp 301000 * A0 i + M1 i)) ≤
          (1 + |τ|) * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) := by
        calc
          _ ≤ Real.sqrt ((1 + |τ|) ^ 2 * (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1)) :=
              Real.sqrt_le_sqrt hL1
          _ = (1 + |τ|) * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith [abs_nonneg τ])]
      have hsq2 : Real.sqrt (∑ i ∈ Idx.attach, (Real.exp 301000 * B0 i + M2 i)) ≤
          (1 + |τ|) ^ 3 * Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2) := by
        calc
          _ ≤ Real.sqrt (((1 + |τ|) ^ 3) ^ 2 * (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2)) :=
              Real.sqrt_le_sqrt (hL2.trans_eq (by ring))
          _ = (1 + |τ|) ^ 3 * Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      calc
        (Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G) *
            ∑ i ∈ Idx.attach, Real.sqrt (Real.exp 301000 * A0 i + M1 i) *
              Real.sqrt (Real.exp 301000 * B0 i + M2 i)
          ≤ (Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G) *
              (((1 + |τ|) * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1)) *
               ((1 + |τ|) ^ 3 * Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))) := by
              refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul hsq1 hsq2
                (Real.sqrt_nonneg _) (by positivity))) (by positivity)
        _ = _ := by ring
    have h14 : (1 : ℝ) ≤ (1 + |τ|) ^ 4 := one_le_pow₀ h1τ
    have hS1' : 400 * Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) ≤
        (1 + |τ|) ^ 4 * (400 * Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B)) :=
      le_mul_of_one_le_left (by positivity) h14
    calc
      (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * (1 + |τ|) ^ 6) *
          ((∑ i ∈ Idx.attach, 400 * Real.sqrt (A0 i) * Real.sqrt (B0 i)) +
           ∑ i ∈ Idx.attach, Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
             Real.sqrt (Real.exp 301000 * A0 i + M1 i) * Real.sqrt (Real.exp 301000 * B0 i + M2 i))
        ≤ (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * (1 + |τ|) ^ 6) *
            ((1 + |τ|) ^ 4 * (400 * Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B)) +
             (1 + |τ|) ^ 4 * (Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
               Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
               Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))) :=
          mul_le_mul_of_nonneg_left (add_le_add (hS1.trans hS1') hS2) (by positivity)
      _ = (1 + |τ|) ^ 10 * B_total := by dsimp only [B_total]; ring
  let F_fam : {i // i ∈ Idx} → ℝ → ℝ := fun i τ =>
    ‖mixedGeomAt same (zero_lt_one.trans (hu i.val i.property)) (hv i.val i.property)
      (hY_lo i.val i.property) (a i.val) (b i.val) τ‖
  obtain ⟨hint_s_all, hfinal_int⟩ := double_integral_family_bound Idx.attach F_fam
    (fun _ _ _ => norm_nonneg _)
    (fun i _ => (mixedGeomAt_continuous same _ _ _ _ _).norm)
    hB_nn hsum_tau
  have hterm_le : ∀ i ∈ Idx.attach,
      ‖smoothKloostermanSum same (zero_lt_one.trans (hu i.val i.property)) (hv i.val i.property)
        hP hQ (hCc i.val i.property) z_shift (a i.val) (b i.val)‖ ≤
      C_scale * ∫ s : ℝ, ∫ t : ℝ, W_int s t * F_fam i (s + t) := by
    intro i hi_att
    rw [smoothKloostermanSum_eq_integral same (zero_lt_one.trans (hu i.val i.property))
      (hv i.val i.property) hP hQ (hCc i.val i.property) hz (hY_lo i.val i.property) (a i.val) (b i.val),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := hCc i.val i.property; positivity)]
    refine mul_le_mul (hC_hi i.val i.property) ?_ (norm_nonneg _) hC_scale
    refine (norm_integral_le_integral_norm _).trans ?_
    have hinner : ∀ s : ℝ,
        ‖∫ t : ℝ, typeISecondLogPhiDensity DICutoff.order s *
            typeISecondLogPhiDensity DICutoff.order t * geometricMellinPhase t z_shift *
            mixedGeomAt same (zero_lt_one.trans (hu i.val i.property)) (hv i.val i.property)
              (hY_lo i.val i.property) (a i.val) (b i.val) (s + t)‖ ≤
        ∫ t : ℝ, W_int s t * F_fam i (s + t) := by
      intro s
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [norm_mul, geometricMellinPhase_norm, mul_one, W_int, F_fam]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hint_s_all i hi_att) (Eventually.of_forall hinner)
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hfinal_int hC_scale).trans ?_
  have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
  have h400_le : 400 ≤ 400 * (Real.exp 200 * (1 + Real.log (2 * Y_max))) := by
    have he : (1 : ℝ) ≤ Real.exp 200 := Real.one_le_exp (by norm_num)
    have hl : (1 : ℝ) ≤ 1 + Real.log (2 * Y_max) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y_max by linarith)]
    nlinarith [one_le_mul_of_one_le_of_one_le he hl]
  have hB_le : B_total ≤
      (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * 400 * Real.exp 200 * (1 + Real.log (2 * Y_max))) *
        (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
         G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
             Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2)) := by
    dsimp only [B_total]
    have h1 : 400 * Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) ≤
        (400 * Real.exp 200 * (1 + Real.log (2 * Y_max))) *
          (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B)) := by
      calc
        400 * Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B)
          = 400 * (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B)) := by ring
        _ ≤ (400 * (Real.exp 200 * (1 + Real.log (2 * Y_max)))) *
              (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B)) :=
            mul_le_mul_of_nonneg_right h400_le (by positivity)
        _ = _ := by ring
    have h2 : Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
        Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
        Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2) ≤
        (400 * Real.exp 200 * (1 + Real.log (2 * Y_max))) *
          (G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
               Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2)) := by
      have hpi400 : Real.pi ≤ 400 := hpi4.trans (by norm_num)
      calc
        _ = Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) *
              (G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
                   Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2)) := by ring
        _ ≤ 400 * (Real.exp 200 * (1 + Real.log (2 * Y_max))) *
              (G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
                   Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2)) := by gcongr
        _ = _ := by ring
    calc
      (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2) *
          (400 * Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
           Real.pi * (Real.exp 200 * (1 + Real.log (2 * Y_max))) * G *
             Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
             Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))
        ≤ (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2) *
            ((400 * Real.exp 200 * (1 + Real.log (2 * Y_max))) *
              (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B)) +
             (400 * Real.exp 200 * (1 + Real.log (2 * Y_max))) *
              (G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
                   Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = _ := by ring
  have hnum : ((2 : ℝ) ^ 13 * 4) ^ 2 * (448 * (8 : ℝ) ^ 6 * 400) ≤ (10 : ℝ) ^ 20 := by norm_num
  have hC_const :
      ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) ^ 2 *
        (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * 400) ≤
      (10 : ℝ) ^ 20 * fixedSourceConstant ^ 8 := by
    calc
      ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) ^ 2 *
          (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * 400)
        ≤ ((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * 4) ^ 2 *
            (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * 400) := by gcongr
      _ = (((2 : ℝ) ^ 13 * 4) ^ 2 * (448 * (8 : ℝ) ^ 6 * 400)) * fixedSourceConstant ^ 8 := by ring
      _ ≤ (10 : ℝ) ^ 20 * fixedSourceConstant ^ 8 := by gcongr
  calc
    C_scale * (((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) ^ 2 * B_total)
      ≤ C_scale * (((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) ^ 2 *
          ((448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * 400 * Real.exp 200 * (1 + Real.log (2 * Y_max))) *
            (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
             G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
                 Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2)))) := by gcongr
    _ = (((2 : ℝ) ^ 13 * fixedSourceConstant ^ 3 * Real.pi) ^ 2 *
          (448 * (8 : ℝ) ^ 6 * fixedSourceConstant ^ 2 * 400)) *
        Real.exp 200 * C_scale * (1 + Real.log (2 * Y_max)) *
        (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
         G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
             Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2)) := by ring
    _ ≤ ((10 : ℝ) ^ 20 * fixedSourceConstant ^ 8) *
        Real.exp 200 * C_scale * (1 + Real.log (2 * Y_max)) *
        (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
         G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
             Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2)) := by gcongr
    _ = _ := by ring

end
end Conjectures.Goldbach.Maynard11over21.SingleLevelKloosterman
